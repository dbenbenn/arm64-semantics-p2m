// sailstep: execute one AArch64 instruction per input line in Sail-ARM (Armv9.4, the REMS
// translation of Arm's ASL) under Isla, from a fully concrete initial state, and print the final
// state in the line format of the difftest harness (v2-work/difftest in arm64-semantics-p2m).
//
// Input line (difftest Case.line()):
//   id word pc x0..x30 sp nzcv fpsr v0..v31 membase perms woff winhex [tpidr]
// Output line:
//   id ok pc x0..x30 sp nzcv fpsr v0..v31 mem tpidr (mem: changed bytes "off:bb,..." or "-")
//   (pc: the PC after the step, _PC if the instruction branched (__BranchTaken), else pc + 4)
//   id exc:EC[:ISS]                                (an exception was taken; EC from ESR_EL1)
//   id err:<text>                                  (Isla failed; not an architectural result)
//
// The instruction runs at EL0 (AArch64, SP_EL0) with the stage 1 MMU on: identity-mapped
// 4 KiB pages, Normal write-back memory, the data window's two pages mapped per the case's
// permissions (w: EL0 RW, r: EL0 RO, n/u: invalid descriptor). FP/SIMD is enabled
// (CPACR_EL1.FPEN = 0b11), FPCR = 0. As under Linux, TCR_EL1.TBI0 = 1 (top byte ignored for EL0
// data and instruction addresses, TBID0 = 0) and the pointer-authentication keys are disabled
// (SCTLR_EL1.EnIA/EnIB/EnDA/EnDB = 0, so the PAC hints are NOPs, as v1 models them).
// Store-exclusives pass: Sail-ARM's monitor is a stub (IsExclusiveLocal = true) and
// __exclusive_always_succeeds is set, the state after a matching load-exclusive.

use crossbeam::channel;
use sha2::Sha256;
use std::collections::{BTreeMap, HashMap};
use std::io::{self, BufRead, Write};
use std::sync::{Arc, Mutex};

use isla_lib::bitvector::b129::B129;
use isla_lib::bitvector::BV;
use isla_lib::config::ISAConfig;
use isla_lib::executor::{self, LocalFrame, Run, TaskId, TaskState};
use isla_lib::init::initialize_architecture;
use isla_lib::ir::*;
use isla_lib::ir_lexer::new_ir_lexer;
use isla_lib::ir_parser;
use isla_lib::memory::Memory;
use isla_lib::smt::smtlib::Exp;
use isla_lib::smt::{Checkpoint, Event, Model, ModelVal, SmtResult, Solver};
use isla_lib::source_loc::SourceLoc;
use isla_lib::zencode;

type B = B129;

const PT_BASE: u64 = 0x7c000_0000; // L0 at +0, L1 +0x1000, L2 +0x2000, L3 +0x3000

struct Case {
    id: String,
    word: u32,
    pc: u64,
    x: [u64; 31],
    sp: u64,
    nzcv: u64,
    fpsr: u64,
    v: [u128; 32],
    membase: u64,
    perms: Vec<u8>,
    woff: usize,
    win: Vec<u8>,
    tpidr: u64,
}

fn hx(s: &str) -> u64 {
    u64::from_str_radix(s, 16).expect("hex")
}

fn parse_case(line: &str) -> Case {
    let f: Vec<&str> = line.split_whitespace().collect();
    let mut x = [0u64; 31];
    for i in 0..31 {
        x[i] = hx(f[3 + i]);
    }
    let mut v = [0u128; 32];
    for i in 0..32 {
        v[i] = u128::from_str_radix(f[37 + i], 16).unwrap();
    }
    let win: Vec<u8> = (0..f[72].len() / 2).map(|i| u8::from_str_radix(&f[72][2 * i..2 * i + 2], 16).unwrap()).collect();
    Case {
        id: f[0].to_string(),
        word: hx(f[1]) as u32,
        pc: hx(f[2]),
        x,
        sp: hx(f[34]),
        nzcv: hx(f[35]),
        fpsr: hx(f[36]),
        v,
        membase: hx(f[69]),
        perms: f[70].as_bytes().to_vec(),
        woff: hx(f[71]) as usize,
        win,
        tpidr: if f.len() > 73 { hx(f[73]) } else { 0 },
    }
}

fn bits(v: u64, n: u32) -> Val<B> {
    Val::Bits(B::new(v, n))
}

fn bits128(v: u128) -> Val<B> {
    // B129 holds up to 129 bits; build from two halves.
    let hi = B::new((v >> 64) as u64, 64);
    let lo = B::new(v as u64, 64);
    Val::Bits(hi.append(lo).unwrap())
}

fn sreg(symtab: &Symtab, name: &str) -> Name {
    symtab.get(&zencode::encode(name)).unwrap_or_else(|| panic!("no register {}", name))
}

/// Initial memory: page tables plus the case's data pages.
fn build_memory(c: &Case) -> (Memory<B>, Vec<u8>) {
    let mut mem = Memory::new();
    let mut pt: HashMap<u64, u8> = HashMap::new();
    let mut put64 = |addr: u64, val: u64| {
        for k in 0..8 {
            pt.insert(addr + k, (val >> (8 * k)) as u8);
        }
    };
    let va = c.membase;
    let l0i = (va >> 39) & 0x1ff;
    let l1i = (va >> 30) & 0x1ff;
    let l2i = (va >> 21) & 0x1ff;
    let l3i = (va >> 12) & 0x1ff;
    for i in 0..512u64 {
        put64(PT_BASE + 8 * i, 0);
        put64(PT_BASE + 0x1000 + 8 * i, 0);
        put64(PT_BASE + 0x2000 + 8 * i, 0);
        put64(PT_BASE + 0x3000 + 8 * i, 0);
    }
    put64(PT_BASE + 8 * l0i, (PT_BASE + 0x1000) | 3);
    put64(PT_BASE + 0x1000 + 8 * l1i, (PT_BASE + 0x2000) | 3);
    put64(PT_BASE + 0x2000 + 8 * l2i, (PT_BASE + 0x3000) | 3);
    for (p, perm) in c.perms.iter().enumerate() {
        let pa = va + 0x1000 * p as u64;
        // AF | SH=inner | AttrIndx 0 | page; AP[2:1]=01 (EL0 RW) or 11 (EL0 RO)
        let base = pa | (1 << 10) | (3 << 8) | 3;
        let d = match perm {
            b'w' => base | (1 << 6),
            b'r' => base | (3 << 6),
            _ => 0,
        };
        put64(PT_BASE + 0x3000 + 8 * (l3i + p as u64), d);
    }
    mem.add_concrete_region(PT_BASE..PT_BASE + 0x4000, pt);
    let n = c.perms.len();
    let mut init = vec![0u8; n * 0x1000];
    init[c.woff..c.woff + c.win.len()].copy_from_slice(&c.win);
    let mut data: HashMap<u64, u8> = HashMap::new();
    for (i, b) in init.iter().enumerate() {
        data.insert(va + i as u64, *b);
    }
    mem.add_concrete_region(va..va + (n as u64) * 0x1000, data);
    (mem, init)
}

const PSTATE_FIELDS: [(&str, u32); 32] = [
    ("A", 1), ("ALLINT", 1), ("BTYPE", 2), ("C", 1), ("D", 1), ("DIT", 1), ("E", 1), ("EL", 2),
    ("EXLOCK", 1), ("F", 1), ("GE", 4), ("I", 1), ("IL", 1), ("IT", 8), ("J", 1), ("M", 5),
    ("N", 1), ("PAN", 1), ("PM", 1), ("PPEND", 1), ("Q", 1), ("SM", 1), ("SP", 1), ("SS", 1),
    ("SSBS", 1), ("T", 1), ("TCO", 1), ("UAO", 1), ("V", 1), ("Z", 1), ("ZA", 1), ("nRW", 1),
];

const ZERO_REGS: [&str; 12] = [
    "TCR2_EL1", "SCTLR2_EL1", "PIRE0_EL1", "PIR_EL1", "POR_EL0", "POR_EL1", "MAIR2_EL1",
    "HCRX_EL2", "GCSCRE0_EL1", "GCSCR_EL1", "ZCR_EL1", "SMCR_EL1",
];

struct Regs {
    names: HashMap<String, Name>,
    r: Vec<Name>,
    sp_el0: Name,
    pstate: Name,
    f_n: Name,
    f_z: Name,
    f_c: Name,
    f_v: Name,
    f_el: Name,
    f_sp: Name,
    fpsr: Name,
    fpcr: Name,
    z: Name,
    pc: Name,
    branch_taken: Name,
    tpidr_el0: Name,
    excl_always: Name,
    esr_el1: Name,
    bits: Name,
    sctlr_el1: Name,
    tcr_el1: Name,
    ttbr0_el1: Name,
    mair_el1: Name,
    cpacr_el1: Name,
}

fn cval(v: &Val<B>, model: &mut Option<Model<B>>) -> Result<Vec<bool>, String> {
    match v {
        Val::Bits(bv) => Ok(bv.to_vec()),
        Val::Bool(b) => Ok(vec![*b]),
        Val::Symbolic(s) => match model.as_mut() {
            None => Err("symbolic value, no model".to_string()),
            Some(m) => match m.get_var(*s) {
                Ok(ModelVal::Exp(Exp::Bits64(bv))) => Ok(bv.to_vec()),
                Ok(ModelVal::Exp(Exp::Bits(bs))) => Ok(bs),
                Ok(ModelVal::Exp(Exp::Bool(b))) => Ok(vec![b]),
                Ok(_) => Err("arbitrary model value".to_string()),
                Err(e) => Err(format!("model error {:?}", e)),
            },
        },
        Val::MixedBits(segs) => {
            // most significant segment first
            let mut out: Vec<bool> = Vec::new();
            for s in segs.iter().rev() {
                let part = cval(&Val::from(s), model)?;
                out.extend(part);
            }
            Ok(out)
        }
        other => Err(format!("unexpected value {:?}", other)),
    }
}

fn to_u128(bs: &[bool], lo: usize, n: usize) -> u128 {
    let mut r = 0u128;
    for i in 0..n {
        if lo + i < bs.len() && bs[lo + i] {
            r |= 1u128 << i;
        }
    }
    r
}

impl Regs {
    fn sym(&self, n: &str) -> Name {
        *self.names.get(n).unwrap_or_else(|| panic!("no symbol {}", n))
    }
}

struct Out {
    line: String,
}

// Sail-ARM's decoder implements ASL `SEE` by throwing Error_See after recording the clause
// tried in the register SEE; its top level (__DecodeExecute, fetch.sail) then decodes again,
// skipping clauses already tried. isla_footprint catches every exception, so do the retry
// here: rerun with SEE preset (isla_footprint_common resets SEE to -1 and then applies the
// reset_registers map, which sets it back).
fn run_case<'ir>(
    c: &Case,
    rg: &Regs,
    shared_state: &SharedState<'ir, B>,
    regs: &isla_lib::register::RegisterBindings<'ir, B>,
    lets: &Bindings<'ir, B>,
    fun: Name,
) -> Out {
    isla_lib::primop::real::INT_CLAMPS.with(|k| k.set(0));
    let mut see: Option<i128> = None;
    let mut line = String::new();
    for _ in 0..4 {
        line = run_attempt(c, rg, shared_state, regs, lets, fun, see);
        if std::env::var("SAILSTEP_SEE_DEBUG").is_ok() {
            eprintln!("attempt see={:?}: {}", see, &line[..line.len().min(120)]);
        }
        match line.split_once(" see:") {
            Some((_, n)) => see = Some(n.trim().parse().unwrap()),
            None => break,
        }
    }
    let clamps = isla_lib::primop::real::INT_CLAMPS.with(|k| k.get());
    let line = if clamps > 0 { format!("{} clamp={}", line, clamps) } else { line };
    Out { line }
}

fn run_attempt<'ir>(
    c: &Case,
    rg: &Regs,
    shared_state: &SharedState<'ir, B>,
    regs: &isla_lib::register::RegisterBindings<'ir, B>,
    lets: &Bindings<'ir, B>,
    fun: Name,
    see: Option<i128>,
) -> String {
    let (memory, init) = build_memory(c);
    let mut reset: HashMap<Loc<Name>, Reset<B>> = HashMap::new();
    let mut put = |loc: Loc<Name>, v: Val<B>| {
        reset.insert(loc, Arc::new(move |_, _, _| Ok(v.clone())));
    };
    for i in 0..31 {
        put(Loc::Id(rg.r[i]), bits(c.x[i], 64));
    }
    put(Loc::Id(rg.sp_el0), bits(c.sp, 64));
    put(Loc::Id(rg.pc), bits(c.pc, 64));
    put(Loc::Id(rg.branch_taken), Val::Bool(false));
    put(Loc::Id(rg.tpidr_el0), bits(c.tpidr, 64));
    put(Loc::Id(rg.excl_always), Val::Bool(true));
    put(Loc::Id(rg.sym("isla_eoi")), Val::Bool(false));
    if let Some(n) = see {
        put(Loc::Id(rg.sym("SEE")), Val::I128(n));
    }
    // PSTATE: every field concrete (reset leaves several UNKNOWN, which Isla makes symbolic):
    // AArch64 EL0t, DAIF masked, NZCV from the case, everything else 0.
    {
        let mut ps = HashMap::default();
        for (name, width) in PSTATE_FIELDS.iter() {
            let f = rg.sym(name);
            let v: u64 = match *name {
                "N" => (c.nzcv >> 3) & 1,
                "Z" => (c.nzcv >> 2) & 1,
                "C" => (c.nzcv >> 1) & 1,
                "V" => c.nzcv & 1,
                "A" | "D" | "F" | "I" => 1,
                _ => 0,
            };
            ps.insert(f, bits(v, *width));
        }
        put(Loc::Id(rg.pstate), Val::Struct(ps));
    }
    let st = |v: Val<B>| -> Val<B> {
        let mut m = HashMap::default();
        m.insert(rg.bits, v);
        Val::Struct(m)
    };
    put(Loc::Id(rg.fpsr), st(bits(c.fpsr, 64)));
    put(Loc::Id(rg.fpcr), st(bits(0, 64)));
    // stage 1 translation for EL1&0
    // SCTLR_EL1: M C I, UMA (9) and UCI (26) from the isla config; as Linux sets them for EL0:
    // SA0 (4, SP alignment check), DZE (14, DC ZVA allowed), UCT (15, CTR_EL0), nTWE (18). nTWI
    // (16) is set too: Linux traps an EL0 WFI and skips it, which nTWI = 1 models as a no-op.
    put(Loc::Id(rg.sctlr_el1), st(bits(0x4000200 | 1 | 4 | (1 << 12) | (1 << 4) | (1 << 14) | (1 << 15) | (1 << 16) | (1 << 18), 64)));
    // TCR_EL1: T0SZ=16, IRGN0=ORGN0=01, SH0=11, TG0=4K, EPD1=1, IPS=48-bit
    let tcr: u64 = 16 | (1 << 8) | (1 << 10) | (3 << 12) | (1 << 23) | (5u64 << 32) | (1u64 << 37);
    put(Loc::Id(rg.tcr_el1), st(bits(tcr, 64)));
    put(Loc::Id(rg.ttbr0_el1), st(bits128(PT_BASE as u128)));
    // TTBR0_EL1_read takes bits 63:0 from the AArch32 TTBR0_NS
    put(Loc::Id(rg.sym("TTBR0_NS")), st(bits(PT_BASE, 64)));
    // registers of features whose controls must be off; reset leaves them UNKNOWN
    for r in ZERO_REGS.iter() {
        put(Loc::Id(rg.sym(r)), st(bits(0, 64)));
    }
    put(Loc::Id(rg.mair_el1), st(bits(0xff, 64)));
    // DCZID_EL0.BS = 4 (64-byte DC ZVA blocks), as on the qemu CPU (neoverse-n2) and the value
    // v1 pins; Sail-ARM's IMPLEMENTATION DEFINED reset value is 8.
    put(Loc::Id(rg.sym("DCZID_EL0")), st(bits(4, 64)));
    put(Loc::Id(rg.cpacr_el1), st(bits(3 << 20, 64)));
    // V registers: isla_V : vector(32, bits(128)), see tools/patch_ir.py
    let vs: Vec<Val<B>> = c.v.iter().map(|v| bits128(*v)).collect();
    put(Loc::Id(rg.z), Val::Vector(vs));

    let opcode = bits(c.word as u64, 32);
    let task_state = TaskState::new().with_reset_registers(reset);
    let (args, ret_ty, instrs) = shared_state.functions.get(&fun).unwrap();
    let task = LocalFrame::new(fun, args, ret_ty, Some(&[opcode]), instrs)
        .add_lets(lets)
        .add_regs(regs)
        .set_memory(memory)
        .task_with_checkpoint(TaskId::fresh(), &task_state, Checkpoint::new());

    let results: Mutex<Vec<Result<String, String>>> = Mutex::new(Vec::new());
    let id = c.id.clone();
    let pc0 = c.pc;
    let membase = c.membase;
    let npages = c.perms.len();
    executor::start_single(task, shared_state, &results, &|_tid, _task_id, result, _ss, mut solver, results| {
        let r = (|| -> Result<String, String> {
            if std::env::var("SAILSTEP_DEBUG").is_ok() {
                let mut evs: Vec<Event<B>> = solver.trace().to_vec().into_iter().cloned().collect();
                evs.reverse();
                let stderr = std::io::stderr();
                let mut h = stderr.lock();
                let _ = isla_lib::simplify::write_events_with_opts(&mut h, &evs, _ss, &isla_lib::simplify::WriteOpts::default());
                if let Err((e, bt)) = &result {
                    let _ = writeln!(h, "ERROR {:?}\n{}", e, executor::backtrace_string(bt, &_ss.symtab));
                }
            }
            let (run, frame) = result.map_err(|(e, _)| format!("{:?}", e))?;
            let retval = match run {
                Run::Finished(v) => v,
                Run::Dead => return Err("dead".into()),
                Run::Exit => return Err("exit".into()),
                Run::Suspended => return Err("suspended".into()),
            };
            match solver.check_sat(SourceLoc::unknown()) {
                SmtResult::Sat => (),
                _ => return Err("unsat".into()),
            }
            let mut model = Some(Model::new(&solver));
            if let Some(m) = model.as_mut() {
                m.set_complete_model(true)
            }
            let regsf = frame.regs();
            let get = |n: Name| regsf.get_last_if_initialized(n).cloned().ok_or_else(|| format!("uninit {:?}", n));
            let ok = match retval {
                Val::Bool(b) => b,
                other => return Err(format!("return {:?}", other)),
            };
            // ExecuteA64 takes faults architecturally (to EL1) and returns normally.
            let el = match get(rg.pstate)? {
                Val::Struct(m) => to_u128(&cval(m.get(&rg.f_el).ok_or("no EL")?, &mut model)?, 0, 2),
                _ => return Err("pstate not a struct".into()),
            };
            // ASL EndOfInstruction() (e.g. PSB CSYNC, ESB without their features: the hint ends as a
            // NOP) throws Error_ExceptionTaken without taking an exception; tools/patch_ir.py makes it
            // set isla_eoi. The instruction has then completed at EL0 and the PC advances.
            let end_of_instruction = !ok && el == 0 && matches!(get(rg.sym("isla_eoi")), Ok(Val::Bool(true)));
            if (!ok && !end_of_instruction) || el != 0 {
                if ok {
                    let esr = get(rg.esr_el1)?;
                    if let Val::Struct(m) = &esr {
                        let b = cval(m.get(&rg.bits).unwrap(), &mut model)?;
                        let full = to_u128(&b, 0, 64) as u64;
                        return Ok(format!("{} exc:{:02x}:{:x}", id, (full >> 26) & 0x3f, full & 0x1ffffff));
                    }
                    return Err("esr".into());
                }
                if std::env::var("SAILSTEP_SEE_DEBUG").is_ok() {
                    eprintln!("exception: {:?}", frame.get_exception().map(|(v, s)| (format!("{:?}", v), s.to_string())));
                }
                if let Some((Val::Ctor(ctor, _), _)) = frame.get_exception() {
                    if *ctor == rg.sym("Error_See") {
                        let n = match get(rg.sym("SEE"))? {
                            Val::I128(n) => n,
                            Val::I64(n) => n as i128,
                            other => return Err(format!("SEE {:?}", other)),
                        };
                        return Ok(format!("{} see:{}", id, n));
                    }
                }
                let esr = get(rg.esr_el1)?;
                let ec = match &esr {
                    Val::Struct(m) => {
                        let b = cval(m.get(&rg.bits).unwrap(), &mut model)?;
                        let full = to_u128(&b, 0, 64) as u64;
                        format!("{:02x}:{:x}", (full >> 26) & 0x3f, full & 0x1ffffff)
                    }
                    _ => "?".into(),
                };
                return Ok(format!("{} exc:{}", id, ec));
            }
            let taken = match get(rg.branch_taken)? {
                Val::Bool(b) => b,
                other => cval(&other, &mut model)?[0],
            };
            let pc1 = if taken {
                to_u128(&cval(&get(rg.pc)?, &mut model)?, 0, 64) as u64
            } else {
                pc0.wrapping_add(4)
            };
            let mut out = vec![id.clone(), "ok".into(), format!("{:016x}", pc1)];
            for i in 0..31 {
                let b = cval(&get(rg.r[i])?, &mut model)?;
                out.push(format!("{:016x}", to_u128(&b, 0, 64)));
            }
            let b = cval(&get(rg.sp_el0)?, &mut model)?;
            out.push(format!("{:016x}", to_u128(&b, 0, 64)));
            let ps = get(rg.pstate)?;
            let mut nzcv = 0u64;
            if let Val::Struct(m) = &ps {
                for (k, f) in [rg.f_n, rg.f_z, rg.f_c, rg.f_v].iter().enumerate() {
                    let b = cval(m.get(f).ok_or("no pstate field")?, &mut model)?;
                    if b[0] {
                        nzcv |= 8 >> k;
                    }
                }
            } else {
                return Err("pstate not a struct".into());
            }
            out.push(format!("{:x}", nzcv));
            let fp = get(rg.fpsr)?;
            let fpsr = match &fp {
                Val::Struct(m) => to_u128(&cval(m.get(&rg.bits).unwrap(), &mut model)?, 0, 64) as u64,
                _ => return Err("fpsr".into()),
            };
            out.push(format!("{:08x}", fpsr & 0xffffffff));
            let z = get(rg.z)?;
            match &z {
                Val::Vector(es) => {
                    for e in es.iter() {
                        let b = cval(e, &mut model)?;
                        out.push(format!("{:032x}", to_u128(&b, 0, 128)));
                    }
                }
                _ => return Err("isla_V not a vector".into()),
            }
            // memory: apply the trace's writes in order
            let mut fin = init.clone();
            let mut outside: Vec<String> = Vec::new();
            let mut evs: Vec<Event<B>> = solver.trace().to_vec().into_iter().cloned().collect();
            evs.reverse();
            for ev in evs.iter() {
                if let Event::WriteMem { address, data, bytes, .. } = ev {
                    let a = to_u128(&cval(address, &mut model)?, 0, 64) as u64;
                    let d = cval(data, &mut model)?;
                    for k in 0..(*bytes as u64) {
                        let byte = to_u128(&d, 8 * k as usize, 8) as u8;
                        let addr = a + k;
                        if addr >= membase && addr < membase + 0x1000 * npages as u64 {
                            fin[(addr - membase) as usize] = byte;
                        } else {
                            outside.push(format!("{:x}:{:02x}", addr, byte));
                        }
                    }
                }
            }
            let mut diffs: Vec<String> = Vec::new();
            for i in 0..fin.len() {
                if fin[i] != init[i] {
                    diffs.push(format!("{:04x}:{:02x}", i, fin[i]));
                }
            }
            diffs.extend(outside);
            out.push(if diffs.is_empty() { "-".into() } else { diffs.join(",") });
            out.push(format!("{:016x}", to_u128(&cval(&get(rg.tpidr_el0)?, &mut model)?, 0, 64)));
            Ok(out.join(" "))
        })();
        results.lock().unwrap().push(r);
    });
    let rs = results.into_inner().unwrap();
    let line = if rs.is_empty() {
        format!("{} err:no-path", c.id)
    } else {
        let oks: Vec<&String> = rs.iter().filter_map(|r| r.as_ref().ok()).collect();
        if oks.len() == rs.len() && oks.iter().all(|o| *o == oks[0]) {
            oks[0].clone()
        } else if oks.len() == rs.len() {
            format!("{} err:paths-disagree-{}", c.id, rs.len())
        } else {
            let e = rs.iter().find_map(|r| r.as_ref().err()).unwrap();
            format!("{} err:{}", c.id, e.replace(' ', "_").chars().take(200).collect::<String>())
        }
    };
    line
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        eprintln!("usage: sailstep IR CONFIG [THREADS]");
        std::process::exit(1)
    }
    let threads: usize = args.get(3).map(|s| s.parse().unwrap()).unwrap_or(8);
    let contents: &'static str = Box::leak(std::fs::read_to_string(&args[1]).expect("read IR").into_boxed_str());
    let mut symtab = Symtab::new();
    let arch: Vec<Def<Name, B>> = match ir_parser::IrParser::new().parse(&mut symtab, new_ir_lexer(contents)) {
        Ok(ir) => ir,
        Err(e) => {
            eprintln!("parse error {}", e);
            std::process::exit(1)
        }
    };
    let arch: &'static mut Vec<Def<Name, B>> = Box::leak(Box::new(arch));
    let type_info = IRTypeInfo::new(arch);
    let mut hasher = Sha256::default();
    let isa_config = ISAConfig::<B>::from_file(&mut hasher, &args[2], None, &symtab, &type_info).expect("config");
    let iarch = initialize_architecture(arch, symtab, type_info, &isa_config, AssertionMode::Optimistic, true);
    let shared_state = &iarch.shared_state;
    let symtab = &shared_state.symtab;
    let field = |n: &str| symtab.get(&zencode::encode(n)).unwrap_or_else(|| panic!("no field {}", n));
    let mut names = HashMap::new();
    for n in PSTATE_FIELDS.iter().map(|(n, _)| n.to_string()).chain(ZERO_REGS.iter().map(|n| n.to_string())).chain(["TTBR0_NS", "SEE", "Error_See", "DCZID_EL0", "isla_eoi"].iter().map(|n| n.to_string())) {
        names.insert(n.clone(), symtab.get(&zencode::encode(&n)).unwrap_or_else(|| panic!("no symbol {}", n)));
    }
    let rg = Regs {
        names,
        r: (0..31).map(|i| sreg(symtab, &format!("R{}", i))).collect(),
        sp_el0: sreg(symtab, "SP_EL0"),
        pstate: sreg(symtab, "PSTATE"),
        f_n: field("N"),
        f_z: field("Z"),
        f_c: field("C"),
        f_v: field("V"),
        f_el: field("EL"),
        f_sp: field("SP"),
        fpsr: sreg(symtab, "FPSR"),
        fpcr: sreg(symtab, "FPCR"),
        z: sreg(symtab, "isla_V"),
        pc: sreg(symtab, "_PC"),
        branch_taken: sreg(symtab, "__BranchTaken"),
        tpidr_el0: sreg(symtab, "TPIDR_EL0"),
        excl_always: sreg(symtab, "__exclusive_always_succeeds"),
        esr_el1: sreg(symtab, "ESR_EL1"),
        bits: field("bits"),
        sctlr_el1: sreg(symtab, "SCTLR_EL1"),
        tcr_el1: sreg(symtab, "TCR_EL1"),
        ttbr0_el1: sreg(symtab, "_TTBR0_EL1"),
        mair_el1: sreg(symtab, "MAIR_EL1"),
        cpacr_el1: sreg(symtab, "CPACR_EL1"),
    };
    let fun = symtab.lookup(&zencode::encode(&std::env::var("SAILSTEP_FN").unwrap_or("isla_footprint".into())));
    eprintln!("sailstep: model loaded, {} threads", threads);

    let (tx, rx) = channel::unbounded::<(usize, Case)>();
    let (otx, orx) = channel::unbounded::<(usize, String)>();
    std::thread::scope(|s| {
        for _ in 0..threads {
            let rx = rx.clone();
            let otx = otx.clone();
            let rg = &rg;
            let regs = &iarch.regs;
            let lets = &iarch.lets;
            s.spawn(move || {
                while let Ok((seq, c)) = rx.recv() {
                    let id = c.id.clone();
                    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        run_case(&c, rg, shared_state, regs, lets, fun).line
                    }));
                    let line = r.unwrap_or_else(|_| format!("{} err:panic", id));
                    otx.send((seq, line)).unwrap();
                }
            });
        }
        drop(otx);
        s.spawn(move || {
            let stdout = io::stdout();
            let mut next = 0usize;
            let mut pending: BTreeMap<usize, String> = BTreeMap::new();
            while let Ok((seq, line)) = orx.recv() {
                pending.insert(seq, line);
                let mut h = stdout.lock();
                while let Some(l) = pending.remove(&next) {
                    writeln!(h, "{}", l).unwrap();
                    next += 1;
                }
                h.flush().unwrap();
            }
        });
        let stdin = io::stdin();
        let mut seq = 0usize;
        for line in stdin.lock().lines() {
            let line = line.unwrap();
            if line.trim().is_empty() {
                continue;
            }
            tx.send((seq, parse_case(&line))).unwrap();
            seq += 1;
        }
        drop(tx);
    });
}
