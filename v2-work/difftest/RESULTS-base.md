# v1's general-purpose instruction set: differential test results (2026-12-01)

v1 = DeepMind's `Arm64.Trusted` as republished in the `Def_Arm64_*` bundles, run by `diffstep empty`
(v2's `execDecoded` on v1's decoder; v2 changes nothing for these words except gating by `AT_HWCAP`
bits and the emulated `MIDR_EL1` read). One instruction per case, from a random state, compared with:

- **qemu-user 10.2.4**, CPU `neoverse-n2,pauth=off` (v2 gated with that CPU's `AT_HWCAP`s and run with
  its `MIDR_EL1`), and **Unicorn 2.1.4** (QEMU 5 based): `runbase.sh`, reports `results/base-*.txt`;
- **Sail-ARM v9.4** (the REMS translation of Arm's ASL) under Isla, with qemu as the third side:
  `../sailcheck/difftest/runbase.sh`, reports `../sailcheck/difftest/results/base-*.txt`;
- **real hardware**: five core designs in two phones and a Raspberry Pi 400, one core type at a time:
  `rundevice-pixel11.sh`, `rundevice-pixel4.sh`, `rundevice-base.sh` over ssh, reports
  `results/pixel11-*-base-*.txt`, `results/pixel4-*-base-*.txt`, `results/pi400-base-*.txt` (section 6).

Compared after every step: X0-X30, SP, **PC**, NZCV, V0-V31, FPSR (v1's bits), TPIDR_EL0 and every
changed byte of the two data pages; faults are compared as faults. Reports list per mnemonic the
counts, every kind of disagreement with an example (value mismatches reduced to a minimal input),
the v1-only faults by reason and the emulators' disagreements with each other.

**Summary.** No case where v1 computes a wrong value under its own modelling assumptions, and no case
where v1 executes an instruction that the architecture makes fault. Every disagreement falls into one
of these classes (section 4): (a) the modelling choices upstream states — no Top-Byte-Ignore and no
pointer authentication — which real Linux user space does not share: a branch to a tagged address
lands elsewhere, a tagged data address faults in v1 only, and the PAC hints are NOPs in v1 but sign,
authenticate (and trap, with FEAT_FPAC) on a CPU whose kernel enables the keys, which is Linux's
default; (b) documented fail-closed behaviour (FP16 scalar, unmodelled system registers, non-zero
FPCR, unaligned atomics and RCpc accesses that FEAT_LSE2 allows); (c) CPU parameters (`MIDR_EL1`,
`DCZID_EL0`); (d) emulator bugs (Unicorn) and oracle limits (Isla). The one point that bears on what
the bundles claim is (a) for v2 (section 4.3).

## 1. What upstream already tests

From upstream's `arm64-semantics/Arm64/Testing/README.md` and code at `8c8d371f` (clone it into
`code-verification/` as the top README says):

- **Oracles: Sail Armv9.4-A** (the C model built from the same REMS translation) **and Unicorn**
  (`UC_CPU_ARM64_MAX`, `unicorn-engine` 2.1.3), stepped in lockstep with the Lean model through one
  Rust trait (`tools/isa-oracle`). qemu-aarch64 is used only for whole-program, loader and syscall
  tests, not for single instructions. **Real hardware: none** ("currently pending", README
  section intro).
- **Multi-instruction lockstep suite**: 224 cases, 10,526 instruction words (VIXL and Unicorn test
  vectors, 65 hand-written vectors including LDAR/STLR, LDXR/STXR, CAS/CASP, all LSE ops, LDAPR/LDAPUR,
  CRC32, MRS/MSR of TPIDR_EL0/NZCV/FPCR/FPSR, DC ZVA; 100 random 8-instruction integer blocks; 14
  compiled Rust functions).
- **Single-instruction fuzzing** (`tools/run-trusted-tests/src/fuzz_gen.rs`): 500 edge-biased cases
  for each of **49 instruction families** per CI pass (24,500, plus 500 RISU cases; longer runs
  100,000 per family), covering ADR/ADRP, every integer class, **B/BL, B.cond, CBZ/CBNZ, TBZ/TBNZ,
  BR/BLR/RET**, every load/store class (literal ones with the PC placed so the literal is in the
  scratch region), exclusives, LSE, RCpc, MRS/MSR of TPIDR_EL0/FPCR/FPSR, DC ZVA, scalar FP and
  conversions. PC, SP, X, V, NZCV, FPSR and a **64-byte scratch region** are compared.
- What the fuzzing does not compare: **faults** (cases where Lean faults or does not decode are
  counted and skipped, `Harness/Compare.lean` rules 1-2, so a wrong fault in Lean would not be seen);
  memory outside the 64-byte scratch region; **non-NOP hints** (PAC/BTI hint encodings are
  rewritten to NOP before the oracles run, `non_nop_hint_neutralized`; the fuzzer draws hint
  immediates only from {0, 1, 4, 5, 16, 20, 22}); branches to tagged addresses (the model "makes the
  modeling choice of an untagged 48-bit canonical user address space without pointer authentication
  or Top-Byte Ignore", README section 1, which also notes that Linux enables TBI0).
- Scalar FP is also checked against Berkeley SoftFloat 3e on about 480,000 vectors.

## 2. What these runs add

- **qemu 10.2.4** as an oracle (upstream's Unicorn is QEMU 5), and **Arm's ASL as of 2026-09** for
  every disagreement (`../sailcheck/tools/asl.py`).
- **Faults compared**: page permissions (rw / ro / PROT_NONE / unmapped second page), alignment,
  undefined encodings, SP alignment (Sail, and hardware), whole two-page memory diffs.
- **Every instruction form v1 decodes**, sampled from the encoding space (not from templates):
  2,233 data-processing (register) forms, 1,945 load/store forms, every condition code and SP/ZR
  operand shape (section 3).
- **Branches executed for real**: the runner places the word at any PC and reports where the next
  fetch went (section 3), including targets that are misaligned, tagged, in non-executable memory,
  unmapped, or the instruction itself; X30 of BL/BLR is compared.
- **The hint space and system registers as the CPU runs them** (no neutralisation): PAC hints with the
  keys enabled and disabled, XPACLRI, BTI, MRS/MSR of every register v1 decodes (the ones it does not
  execute must fail closed).
- **Store-exclusives with an armed monitor** (the runner executes the matching load-exclusive first),
  so the success path is compared too.
- **Real hardware**: the same runner natively on five core designs (section 6): no emulator in the loop.

## 3. How the cases are built

**What v1 decodes** (`Definitions/Def_Arm64_ISA_Decode.lean`, `Arm64.decode`): NOP, SVC/BRK, the whole
hint space (`HINT #imm`, executed as NOP), UDF #imm (not #0), DC ZVA; ADR/ADRP, add/sub/logical
immediate, MOVN/MOVZ/MOVK, SBFM/BFM/UBFM, EXTR; B/BL, CBZ/CBNZ, TBZ/TBNZ, B.cond, BR/BLR/RET (not the
PAC forms BRAA..RETAB, not BC.cond); logical and add/sub shifted register, add/sub extended register,
ADC/SBC(S), CCMP/CCMN (register and immediate), CSEL/CSINC/CSINV/CSNEG, RBIT/REV16/REV32/REV/CLZ/CLS,
CRC32/CRC32C, UDIV/SDIV/LSLV/LSRV/ASRV/RORV, MADD/MSUB/SMADDL/SMSUBL/SMULH/UMADDL/UMSUBL/UMULH; LDNP/STNP,
LDP/LDPSW/STP (CONSTRAINED UNPREDICTABLE overlaps rejected), PRFM/PRFUM, the LSE atomics and SWP,
LDAPR, LDAPUR/STLUR, LDR/STR in every GPR addressing mode, LDR/LDRSW/PRFM literal, SIMD&FP LDR literal,
LDAR/STLR, LDXR/STXR, LDXP/STXP, CAS, CASP; MRS/MSR (register form, op0 = 2 or 3: all decode, `NZCV`,
`FPCR` (writes of 0 only), `FPSR`, `TPIDR_EL0`, `DCZID_EL0` execute, `MIDR_EL1` through v2, the rest
fail closed); DMB/DSB/ISB/CLREX/SSBB/PSSBB; SIMD&FP loads/stores (single, pair, non-temporal); FMOV
between general and SIMD&FP registers and the FP<->integer conversions, scalar FP data processing,
compare, conditional compare/select, FMOV immediate, fixed-point conversions (FP16 forms decode but fail
closed). (The AdvSIMD/crypto classes were tested before, `RESULTS.md`.)

**Spaces** (`BASE_SPACES` in `difftest.py`, `--space base-dpimm|dpreg|branch|pcrel|ldst|fp|sys`): each
class's encoding space (top-level A64 groups) plus rows for small subspaces that matter; 400,000 random
words per run, kept when v1 decodes them (`diffstep --decode` = `b`) minus SVC, MSR SVCR and the AdvSIMD
structure loads/stores; then drawn round-robin over **instruction forms** (llvm-mc mnemonic and operand
shapes, with register numbers and immediates erased but SP/ZR, W/X, extend/shift kinds and condition
codes kept; system registers other than the ones v1 or Linux give a meaning collapsed), so every form
in the pool is drawn about equally often.

**States**: as for the SIMD runs (random X with 35% window pointers, NZCV random, V lanes with integer
and FP edge values, two data pages with the second rw/ro/PROT_NONE/unmapped and random bytes straddling
the boundary, Rn/Rm aliased with Rd in a quarter of the words), plus: X edge values in 15% of registers
(0, 1, 2, 3, 31-33, 63-65, 127, 128, 255, 256, 0x7fff, 0x8000, 0xffff, 0x10000, INT32_MAX/MIN, 0xffffffff,
2^32, INT64_MAX/MIN, -1, -2, alternating bits, ...), a pointer into the window with a random top byte in
5%, load/store base registers aligned to 16 (50%) or 8 (20%), TPIDR_EL0 random in half the cases, an
optional misaligned SP (`--sp-misalign`).

**PC-dependent words**: branches and BR/BLR/RET get a random PC in 40% of the cases (page starts and
ends, near 4 GiB and 1 MiB boundaries, anywhere below 2^39), ADR/ADRP in 60%. Branch offsets are
random (45%), small (40%, landing on the code page), 0 (3%, a branch to itself) or +4 (12%); CBZ and TBZ
registers often 0, 2^32, 2^63 or all ones. BR/BLR/RET targets: the code page around the PC (40%), the
PC itself, misaligned, tagged (top byte set), the data window (not executable), 0, or random. Literal
loads get an offset of 16 KiB to 1 MiB and a PC that puts the literal in the data window or just across
into the second page (85%), else a random offset.

**The runner** (`qemu/runner.c`, `qemu/tramp.S`; README "The runner: PC after the step"): the word sits
on its own code pages, filled with `UDF #0`, at the case's PC; whatever it does, the next fetch traps
(SIGILL on the code pages, SIGSEGV on non-executable or unmapped memory, SIGBUS for a misaligned PC, a
virtual-time timer for a branch to itself), and the handler records that PC as the PC after the step
and saves every register from the signal context. Lean reports `s.pc`, Sail `_PC` if `__BranchTaken`
else PC + 4, Unicorn its PC after one instruction. A store-exclusive gets the matching load-exclusive
just before it (runner and Unicorn) when that load cannot fault; Sail-ARM's monitor is a stub that
passes (`__exclusive_always_succeeds`), and v1 succeeds unless its `exclFails` oracle says otherwise.

## Runs

Columns: match / both fault / v1 faults (v1 raises an Exception, the oracle executes) / oracle faults (v1
executes) / value mismatch. "forms" = distinct instruction forms drawn, "mnemonics" = llvm-mc mnemonics.
`base-*` runs on `neoverse-n2,pauth=off` use `--pac off`; `base-pac-on` keeps the keys (qemu `max`),
`base-dczva-max` and `base-all-max` run on qemu `max` (512-byte DC ZVA blocks). `fp-fpvals` fills the V
registers with FP special values. Below each table, every value mismatch by cause.

**qemu-user 10.2.4 and Unicorn 2.1.4** (`runbase.sh`, 374,000 cases):

| run | cpu | cases | forms | mnemonics | v1 vs qemu: match / both fault / v1 faults / qemu faults / mismatch | v1 vs unicorn: match / both fault / v1 faults / unicorn faults / mismatch | qemu vs unicorn |
|---|---|---|---|---|---|---|---|
| base-all-max | max,pauth=off | 40000 | 3523 | 398 | 32429 / 5507 / 2046 / 0 / **18** | 32203 / 5899 / 1654 / 0 / **244** | match 33726, both fault 5437, fault differs 532, mismatch 305 |
| base-branch | neoverse-n2,pauth=off | 40000 | 41 | 25 | 39413 / 0 / 0 / 0 / **587** | 40000 / 0 / 0 / 0 / **0** | match 39413, both fault 0, fault differs 0, mismatch 587 |
| base-dczva-max | max,pauth=off | 2000 | 27 | 2 | 814 / 427 / 667 / 0 / **92** | 906 / 642 / 452 / 0 / **0** | match 888, both fault 419, fault differs 231, mismatch 462 |
| base-dpimm | neoverse-n2,pauth=off | 30000 | 188 | 28 | 30000 / 0 / 0 / 0 / **0** | 30000 / 0 / 0 / 0 / **0** | match 30000, both fault 0, fault differs 0, mismatch 0 |
| base-dpreg | neoverse-n2,pauth=off | 80000 | 2233 | 69 | 80000 / 0 / 0 / 0 / **0** | 80000 / 0 / 0 / 0 / **0** | match 80000, both fault 0, fault differs 0, mismatch 0 |
| base-fp | neoverse-n2,pauth=off | 30000 | 496 | 49 | 17604 / 2961 / 9435 / 0 / **0** | 17604 / 3022 / 9374 / 0 / **0** | match 26978, both fault 2961, fault differs 61, mismatch 0 |
| base-fp-fpvals | neoverse-n2,pauth=off | 30000 | 498 | 49 | 17480 / 2941 / 9579 / 0 / **0** | 17480 / 3002 / 9518 / 0 / **0** | match 26998, both fault 2941, fault differs 61, mismatch 0 |
| base-ldst | neoverse-n2,pauth=off | 80000 | 1945 | 225 | 51233 / 25272 / 3495 / 0 / **0** | 49444 / 27206 / 1561 / 0 / **1789** | match 50754, both fault 25021, fault differs 2436, mismatch 1789 |
| base-pac-on | max | 4000 | 20 | 17 | 1533 / 0 / 0 / 1188 / **1279** | 4000 / 0 / 0 / 0 / **0** | match 1533, both fault 0, fault differs 1188, mismatch 1279 |
| base-pcrel | neoverse-n2,pauth=off | 20000 | 38 | 5 | 18482 / 1518 / 0 / 0 / **0** | 18482 / 1515 / 3 / 0 / **0** | match 18482, both fault 1515, fault differs 3, mismatch 0 |
| base-sys | neoverse-n2,pauth=off | 20000 | 106 | 42 | 16094 / 2020 / 1886 / 0 / **0** | 15905 / 2763 / 1143 / 0 / **189** | match 16087, both fault 1814, fault differs 1155, mismatch 944 |

base-all-max, qemu mismatches: 11 DCZID_EL0 value (v1 pins 4); 5 TBI: branch to a tagged address (v1 keeps the tag in PC; Linux EL0 has TBI0 = 1); 2 DC ZVA block size (DCZID_EL0.BS; v1 pins 64 bytes)
base-all-max, unicorn mismatches: 244 LD/ST SMIN/SMAX: Unicorn (QEMU 5) compares unsigned (Lean, qemu 10 and Sail agree)
base-branch, qemu mismatches: 587 TBI: branch to a tagged address (v1 keeps the tag in PC; Linux EL0 has TBI0 = 1)
base-dczva-max, qemu mismatches: 74 DCZID_EL0 value (v1 pins 4); 18 DC ZVA block size (DCZID_EL0.BS; v1 pins 64 bytes)
base-ldst, unicorn mismatches: 1789 LD/ST SMIN/SMAX: Unicorn (QEMU 5) compares unsigned (Lean, qemu 10 and Sail agree)
base-pac-on, qemu mismatches: 1197 PAC hint with the keys enabled (Linux default): the CPU signs/authenticates; v1: NOP; 82 XPACLRI strips the PAC field on a CPU with FEAT_PAuth (keys enabled or not); v1: NOP
base-sys, unicorn mismatches: 189 MIDR_EL1 value (a CPU parameter of v2; the oracle reports its own)

**Sail-ARM v9.4 under Isla, qemu as the third side** (`../sailcheck/difftest/runbase.sh`, 38,500 cases;
`ldst-spmisalign` has SP misaligned in 30% of the cases):

| run | cpu | cases | forms | mnemonics | v1 vs sail: match / both fault / v1 faults / sail faults / mismatch | v1 vs qemu: match / both fault / v1 faults / qemu faults / mismatch | sail vs qemu |
|---|---|---|---|---|---|---|---|
| base-branch | neoverse-n2,pauth=off | 4000 | 41 | 25 | 3931 / 0 / 0 / 0 / **69** | 3931 / 0 / 0 / 0 / **69** | match 4000, both fault 0, fault differs 0, mismatch 0 |
| base-dpimm | neoverse-n2,pauth=off | 3000 | 186 | 28 | 3000 / 0 / 0 / 0 / **0** | 3000 / 0 / 0 / 0 / **0** | match 3000, both fault 0, fault differs 0, mismatch 0 |
| base-dpreg | neoverse-n2,pauth=off | 10000 | 2224 | 69 | 10000 / 0 / 0 / 0 / **0** | 10000 / 0 / 0 / 0 / **0** | match 10000, both fault 0, fault differs 0, mismatch 0 |
| base-fp | neoverse-n2,pauth=off | 5000 | 497 | 48 | 2916 / 491 / 1580 / 0 / **13** | 2929 / 491 / 1580 / 0 / **0** | match 4496, both fault 491, fault differs 0, mismatch 13 |
| base-fp-fpvals | neoverse-n2,pauth=off | 3000 | 496 | 49 | 1739 / 295 / 963 / 0 / **3** | 1742 / 295 / 963 / 0 / **0** | match 2702, both fault 295, fault differs 0, mismatch 3 |
| base-ldst | neoverse-n2,pauth=off | 6000 | 1905 | 227 | 3837 / 2143 / 8 / 12 / **0** | 3849 / 1877 / 274 / 0 / **0** | match 3845, both fault 1877, fault differs 278, mismatch 0 |
| base-ldst-spmisalign | neoverse-n2,pauth=off | 1500 | 581 | 17 | 848 / 649 / 3 / 0 / **0** | 848 / 537 / 115 / 0 / **0** | match 851, both fault 537, fault differs 112, mismatch 0 |
| base-pcrel | neoverse-n2,pauth=off | 3000 | 38 | 5 | 2777 / 223 / 0 / 0 / **0** | 2777 / 223 / 0 / 0 / **0** | match 2777, both fault 223, fault differs 0, mismatch 0 |
| base-sys | neoverse-n2,pauth=off | 3000 | 106 | 42 | 2229 / 332 / 253 / 178 / **8** | 2415 / 303 / 282 / 0 / **0** | match 2405, both fault 303, fault differs 207, mismatch 85 |

base-branch, sail mismatches: 69 TBI: branch to a tagged address (v1 keeps the tag in PC; Linux EL0 has TBI0 = 1)
base-branch, qemu mismatches: 69 TBI: branch to a tagged address (v1 keeps the tag in PC; Linux EL0 has TBI0 = 1)
base-fp, sail mismatches: 13 Isla integer limit (clamp counter > 0; a harness limit, see sailcheck/RESULTS.md section 4)
base-fp-fpvals, sail mismatches: 3 Isla integer limit (clamp counter > 0; a harness limit, see sailcheck/RESULTS.md section 4)
base-sys, sail mismatches: 8 XPACLRI strips the PAC field on a CPU with FEAT_PAuth (keys enabled or not); v1: NOP

Every form drawn in the qemu runs was also drawn against Sail except some rare operand shapes of the
large classes (dpreg 2,224 of 2,233 forms, ldst 1,905 of 1,945); all 3,523 forms of `base` appear in
`base-all-max`.

## 4. Disagreements and verdicts

Each class below is identified mechanically in the reports (`value mismatches by cause`, `lean
faults by reason`; `explain` and `lean_fault_reason` in `difftest.py`); no value mismatch is left
unexplained. Columns of the tables: v1 faults = v1 raises an Exception and the oracle executes;
<oracle> faults = the oracle faults and v1 executes.

### 4.1 Branch to a tagged address (TBI): a stated modelling choice

`BR`/`BLR`/`RET` to an address with a nonzero top byte (587 of 40,000 qemu branch cases, 69 of 4,000
Sail ones, every one of them): v1 sets `PC` to the full 64-bit value; qemu and Sail-ARM (with Linux's
`TCR_EL1.TBI0 = 1`) land at the address with bits 63:56 replaced by copies of bit 55. Arm's ASL
(2026-09, `AArch64_BranchAddr`): `if (el IN {EL0, EL1} ...) && vaddress[msbit] == '1' then return
SignExtend(vaddress[msbit:0]) else return ZeroExtend(vaddress[msbit:0])` with `msbit = AddrTop(...) =
55` when TBI applies. Reproducers: `d61f02c0 br x22` with `x22 = 9b00004b5c3d2888` at `pc 4b5c3d2800`: v1 `pc
9b00004b5c3d2888`, qemu `pc 4b5c3d2888` (`results/base-branch.txt`); `d61f0220 br x17` with `x17 =
d400004b5c3d2948`: v1 `pc d400004b5c3d2948`, Sail and qemu `pc 4b5c3d2948`
(`../sailcheck/difftest/results/base-branch.txt`).

**Verdict: the hardware/ASL is right for Linux user space; v1 is right for its stated model**
(upstream README section 1: "an untagged 48-bit canonical user address space without pointer
authentication or Top-Byte Ignore (`TBI0`; Linux user space enables `TBI0` by default)"). The effect is
fail-closed: after such a branch, v1's next fetch is from an address no memory maps, so `Step` halts
(`halt_unmapped`), where the CPU would continue at the untagged address. Unicorn does not apply TBI and
agrees with v1.

**Tagged data addresses**, the same choice for loads and stores: when the base register, or base plus
offset register, has a nonzero top byte, v1 raises a permission fault and qemu/Sail access the untagged
address (ldst: 91 + 27 cases with a tagged base, 56 with a tagged sum; DC ZVA: 6 in sys). Fail-closed.

### 4.2 Pointer authentication hints with the keys enabled: a stated modelling choice

`--pac os` on qemu `max` (FEAT_PAuth, FEAT_PAuth2, FEAT_FPAC; qemu-user enables the keys, as Linux does
by default for every process on a CPU reporting `HWCAP_PACA`): run `base-pac-on`, 4,000 cases over the
hint space's PAC forms. v1 executes `PACIA1716`/`PACIB1716`/`PACIAZ`/`PACIASP`/`PACIBZ`/`PACIBSP` as NOP;
the CPU writes a PAC into the top bits of X17 or X30 (1,197 mismatches, all but a few cases where the
computed PAC field happens to equal the input bits; reproducer `d503233f
paciasp` with `x30 = 0`, `sp = 7e00010f0`: v1 `x30 = 0`, qemu `x30 = 0044000000000000`; the PAC
depends on qemu's random per-process keys). `AUTI*`/`AUTIB*`
of a value without a valid PAC: the CPU (FEAT_FPAC) raises SIGILL, v1 executes a NOP (1,188 "qemu faults,
v1 executes" cases, all `AUT*`; with FEAT_FPAC absent the CPU would instead corrupt the pointer's top bits).
ASL: `AddPACIA(x, y)`: `if !IsAPIAKeyEnabled() then return x; else return AddPAC(x, y, APIAKey_EL1, FALSE)`
(`IsAPIAKeyEnabled` reads `SCTLR_EL1.EnIA` at EL0), and `AuthIA` likewise.

With the keys disabled (`--pac off`: qemu `pauth=off`; on hardware the runner calls
`prctl(PR_PAC_SET_ENABLED_KEYS)`; Sail with `SCTLR_EL1.EnIA/EnIB = 0`) every PAC hint matches v1's NOP,
in all runs: v1 is right for that configuration, which is upstream's stated model ("without pointer
authentication"; its own fuzzer rewrites these hints to NOP before comparing).

**`XPACLRI`** is different: it strips the PAC field from X30 whenever FEAT_PAuth is implemented, keys or
not (ASL `XPACLRI`: `if !IsFeatureImplemented(FEAT_PAuth) then EndOfDecode(Decode_NOP)`, else
`X[30] = Strip(X[30], FALSE)`). Sail (FEAT_PAuth implemented, keys off) clears bits 54:48 of X30 where v1
keeps them: 8 of 3,000 Sail sys cases (`d50320ff xpaclri`, `x30 = 86351398aec7e1cb`: v1 unchanged, Sail
`86001398aec7e1cb`); qemu `max` with the keys on: 82 of 200 XPACLRI cases (qemu-user strips bits 63:48,
i.e. treats instruction addresses with TBID0 = 1). For an X30 holding a canonical user address (bits
55:48 zero, the only kind v1's model has) the strip changes nothing, so this shows only for X30 values
v1's programs cannot produce as return addresses; with `pauth=off` (no FEAT_PAuth) qemu agrees with v1.

### 4.3 What 4.2 means for the bundles (v2)

v2's `Def_Arm64V2_BaseReqs` says "Instructions in the hint space (`BTI`, `PACIASP`, ...) execute as `NOP`
on every CPU and need nothing", and the v2 summary in the top README says a capability bit Linux reports
means the instruction runs, "the model may raise `SIGILL` where hardware would not, never the reverse".
On a CPU that reports `HWCAP_PACA` (every Armv8.3+ phone, the Pixel 11 included) Linux enables the
address keys by default, so `PACIASP` writes a signed X30 and an `AUTIASP` that fails raises SIGILL
(FEAT_FPAC) or corrupts X30, while v2, like v1, continues with a NOP. Compiled code with
`-mbranch-protection=standard` (Debian's arm64 packages) pairs `PACIASP`/`AUTIASP` around a stack frame:
when the pair matches, the registers after the `AUTIASP` are the same either way, but the LR saved in the
frame in between is the signed value on such a CPU, not the raw one v1 stores. So v1/v2 statements about
code that uses the PAC hints hold for a process whose keys are disabled (`PR_PAC_SET_ENABLED_KEYS`), or
for a CPU without FEAT_PAuth; they are not literally true of the default Linux process on a PAuth CPU,
and the sentence in `BaseReqs` is wrong for such CPUs. Nothing was edited (published, frozen); this is
for the maintainers to state as an assumption or to fail closed on (e.g. treat the PAC hints as needing
`!HWCAP_PACA`) in a later version.

### 4.4 Documented fail-closed forms

v1 raises an Exception where the oracles execute, as its source says it will:
- **FP16 scalar** (`FADD H`, `FCSEL H`, `FCVT* Hn`, `SCVTF H`, `FMOV H, W`, ...), `FJCVTZS`, `FRINT32/64*`,
  `BFCVT`, `FCVT` to/from half: "unsupported FP/SIMD ... FP16 or architecturally UNDEFINED" (base-fp:
  9,435 of 30,000 cases, all such).
- **System registers v1 does not model** (`DIT`, `SSBS`, `TCO`, `TPIDRRO_EL0`, `CTR_EL0`, `CNTVCT_EL0`,
  `CNTFRQ_EL0`, `RNDR`, `FPMR`, ...): "unmodeled system register"; **non-zero FPCR writes**: "unsupported
  FPCR value" (v1 pins FPCR = 0).
- **Unaligned atomics, exclusives and RCpc accesses that FEAT_LSE2 allows** (an access within one 16-byte
  granule): v1 requires natural alignment ("a conservative under-approximation of FEAT_LSE2", Eval.lean);
  qemu's neoverse-n2 has LSE2 and executes them (3,030 ldst cases). ASL `AArch64_UnalignedAccessFaults`:
  `elsif (accdesc.exclusive || accdesc.atomicop) then return (!IsFeatureImplemented(FEAT_LSE2) ||
  !AllInSCAGranule(address, size))`. Sail's configuration has FEAT_LSE2 off and faults with v1.
- **A store-exclusive to an address the monitor was not armed for** (the runner arms it only when the
  matching load cannot fault, so these are writes to read-only or unmapped pages): v1 raises a permission
  fault; qemu returns status 1 without one (291 ldst cases); Sail faults like v1. Both are allowed: ASL
  `STXR`, "If AArch64_ExclusiveMonitorsPass() returns FALSE and the memory address, if accessed, would
  generate a synchronous Data Abort ..., it is IMPLEMENTATION DEFINED whether the exception is generated."
- **SP alignment** (`--sp-misalign 0.3`, Sail run `base-ldst-spmisalign`): v1 and Sail (SCTLR_EL1.SA0 = 1,
  as Linux sets it) fault together; qemu-user does not check SP alignment (99 cases).

### 4.5 CPU parameters

- **`MIDR_EL1`** is v2's `cpu.midr` (Linux traps the EL0 read and emulates it): Lean runs with the qemu
  CPU's value and matches; Unicorn reports its own (189 sys cases); Sail traps to EL1 (EC 0x18), which is
  what Linux emulates.
- **`DCZID_EL0` / `DC ZVA`**: v1 pins `DCZID_EL0 = 4` (64-byte blocks, upstream's stated choice); qemu's
  `max` CPU has BS = 7 (512 bytes), so `base-dczva-max` mismatches (74 MRS DCZID_EL0, 18 DC ZVA), while
  `neoverse-n2` (BS = 4), Unicorn and Sail (configured to 4) agree. A CPU with another block size differs
  from v1 the same way.

### 4.6 Emulator bugs and oracle limits (no bearing on v1)

- **Unicorn 2.1.4 (QEMU 5): `LDSMAX`/`LDSMIN`/`STSMAX`/`STSMIN` compare unsigned** for byte, halfword and
  word sizes: 1,789 ldst mismatches, all of these mnemonics; v1, qemu 10 and Sail agree with each other
  (ASL `MemAtomic` with `MemAtomicOp_SMAX`: a signed comparison). Unicorn also executes some loads that
  cross into PROT_NONE pages (known from the SIMD runs) and does not apply TBI.
- **qemu-user**: no SP alignment check (above); STXR status 1 without a fault (allowed, above).
- **Isla/Sail harness**: FRINT* of values >= 2^126 exceed Isla's i128 integers (13 + 3 fp cases, flagged by
  the clamp counter; qemu = v1 on all of them); `PACIASP`/`AUTIASP`/`PACIBSP`/`AUTIBSP`/`XPACLRI` sometimes
  stop on an assertion about an `undefined` register number (`n : int = undefined` in Sail-ARM's decode of
  the SP forms), reported `err`; `CASP` of 64-bit pairs needs a 16-byte concrete read, which Isla refuses
  (12 ldst cases, `err:BadRead`). None of these is a Sail-ARM or v1 finding.

### 4.7 Harness issues found and fixed during the runs (recorded for the record)

A first version of the runner kept its trampoline at 0x200000000, where a store with base `0x1ffffffff`
overwrote it and spoiled the rest of a run (thousands of false mismatches); it now sits at 0x2c7a6c3000
with its code page read-only. A store whose address summed to the code page (`strh w26, [x26, x26, lsl
#1]` with `x26 = 2^32`) changed the code page; the code pages are now read-only while the word runs and
base cases use PC 0x4b5c3d2800. `BLR X30` to itself is not idempotent under the loop timer and is not
generated. STXP with base x9 was not armed (the pad reloads x9 now). All reports in `results/` were
produced after these fixes.

## 5. What is not covered

- **Real hardware**: five core designs (section 6); every CPU tested is an Arm or Arm-derived design
  of 2018 or later.
- **SVC** (system calls; a separate layer, upstream tests it with qemu-aarch64 and the host kernel),
  **MSR SVCR** (would switch the runner into SME streaming mode), and the AdvSIMD structure loads/stores
  (tested with v1's SIMD classes, `RESULTS.md`) are not sampled. `UDF #0` is not decoded by v1.
- **BTI guarded pages**: the runner's code page is not guarded (`PROT_BTI`), so a BR/BLR landing on a
  non-BTI instruction does not raise the Branch Target exception a guarded page would (Linux maps a
  binary's text guarded when its ELF notes say so). v1 executes BTI as NOP and has no guarded pages;
  this is the same kind of modelling choice as PAC, not tested here.
- **Multi-instruction behaviour**: single steps only. The exclusive monitor is exercised only as "load-
  exclusive then store-exclusive" (armed) and "store-exclusive alone" (unarmed); v1's `exclFails` oracle
  (spurious failures) is not driven, so v1 always succeeds when the store succeeds on the CPU.
- **FPCR != 0**: neither v1 (fails closed) nor qemu-user models it; not compared.
- **Concurrency, memory ordering, acquire/release semantics** beyond single-threaded values: out of scope
  (v1 is a single-core sequential model).
- **Faults are compared as faults**, not by kind (v1's "permission fault" for an unmapped page is SIGSEGV on
  the CPU and a translation fault in Sail); partial stores before a fault are not compared.
- **Isla limits** above: Sail's verdict is missing for 64-bit CASP, some PAC SP forms, and FRINT of huge
  values (qemu covers them).

## 6. Hardware runs (2026-12-01)

The same runs, natively, with the device as the only oracle. Each phone was run one core type at a time
(`taskset`, `DEVICE_CPUS`), and Lean ran with that core's `AT_HWCAP`s and `MIDR_EL1`, so a run tests
one core design:

| device | cores | MIDR part | OS, kernel | transport |
|---|---|---|---|---|
| Pixel 11 | 0-5 | 0xd8b (Arm) | Android 17, Linux 6.12.69 | adb over Wi-Fi |
| Pixel 11 | 6 | 0xd8c (Arm) | same | same |
| Pixel 4 | 0-3 | 0x805 (Qualcomm Kryo 485 Silver, Cortex-A55 derived) | GrapheneOS, Android 13, Linux 4.14 | adb over USB |
| Pixel 4 | 4-7 | 0x804 (Qualcomm Kryo 485 Gold, Cortex-A76 derived) | same | same |
| Raspberry Pi 400 | 0-3 | 0xd08 (Arm Cortex-A72) | Raspberry Pi OS 11 (32-bit userland), Linux 5.15.74-v8 (`arm_64bit=1`) | ssh, one shared connection |

The Pixel 11 has FEAT_PAuth (`HWCAP_PACA`), SHA3, SM3, SM4; the Pixel 4 has neither PAuth nor SHA3, SM3,
SM4. The Pi 400 (BCM2711) has none of the cryptography extensions: no AES, PMULL (64-bit), SHA1/2/3,
SM3, SM4, and no FP16, RDM or DotProd. The 11 runs of `rundevice-base.sh` per core type, 248,000 cases each (columns as in section 4:
match / both fault / v1 faults, device executes / device faults, v1 executes / value mismatch):

| core | match | both fault | v1 faults | device faults | mismatch | mismatch causes |
|---|---|---|---|---|---|---|
| Pixel 11, 0xd8b | 199,247 | 28,161 | 17,743 | 1,200 | 1,649 | PAC keys on 1,200; TBI 292; XPACLRI 157 |
| Pixel 11, 0xd8c | 199,247 | 28,161 | 17,743 | 1,200 | 1,649 | same |
| Pixel 4, 0x805 | 200,774 | 32,799 | 14,134 | 0 | 293 | TBI 292; spurious store-exclusive failure 1 |
| Pixel 4, 0x804 | 200,775 | 32,799 | 14,134 | 0 | 292 | TBI 292 |
| Pi 400, Cortex-A72 | 187,357 | 59,223 | 1,128 | 0 | 292 | TBI 292 |

Every value mismatch has a known cause, and none is a v1 error:
- **TBI** (4.1): branches to a tagged address.
- **PAC hints with the keys enabled** (4.2), in the `pac-on` run only, on the Pixel 11: the CPU signs X30/X17;
  the 1,200 "device faults" are the six AUT* forms authenticating an unsigned pointer (SIGILL, FEAT_FPAC),
  200 each.
- **XPACLRI** (4.2): the Pixel 11 strips the PAC field even with the keys off. Its kernel uses a 39-bit
  VA and sets TBID0, so the field is bits 63:39 (the classifier first assumed 48 bits).
- **Spurious store-exclusive failure**: an STLXR on a Silver core failed (status 1, nothing stored)
  although the harness had armed the monitor. The architecture allows this. v1 models it with
  `State.exclFails`, which the harness leaves empty. Two more such failures in the first Silver `ldst`
  run did not recur on its rerun with the same seed.

The "v1 faults, device executes" cases are the documented fail-closed forms of 4.4 and tagged data
addresses (4.1). Seven mnemonics among them (byte atomics, `ldurb`, `ldursb`, `stlr`) did not occur in
the qemu runs, which used other seeds; qemu on the identical cases (seed 104) refuses the same way, as
tagged base and tagged base-plus-offset addresses. The run with SP misaligned (`ldst-spmisalign`) agrees
too: the phones enforce SP alignment (SCTLR_EL1.SA0), as v1 does, and qemu-user does not.

The v2 suite of `rundevice.sh` (`../difftest/RESULTS.md`) also ran on every core type. The Pixel 4
lacks SM3 and SM4, so all 60,000 SM3/SM4 cases per core type SIGILL on the device and fail in v2
(feature gating, compared on silicon). The Pi 400 lacks every cryptography extension: AESE/AESD/AESMC/
AESIMC, EOR3, BCAX and the 64-bit PMULL SIGILL on the Pi and in v2 alike, while the 8-bit PMULL (base
Advanced SIMD) runs and matches.

The Pi needed a 64-bit kernel (its Raspberry Pi OS 11 was the 32-bit edition; `arm_64bit=1` in
`config.txt` boots the 64-bit kernel under the same userland, enough for the static runner), and it
refused new ssh connections after a burst of about five, so the ssh transport now shares one
connection (`ControlMaster`) across a run.

How to run (reports `results/<NAME>-base-*.txt`, monitor section `<NAME>-base-difftest`):

```
cd v2-work/difftest
lake build diffstep && qemu/build.sh                                  # once: the Lean exe and the static runner
ADB_SERIAL=100.x.y.z:PORT ./rundevice-pixel11.sh                      # both phones' drivers, per core type
DEVICE_CPUS=f0 NAME=mydevice ADB_SERIAL=... ./rundevice-base.sh       # any adb device, pinned to cores 4-7
DEVICE_SSH=pi@raspberrypi NAME=pi ./rundevice-base.sh                 # a Linux board over ssh (key login)
```

The runner keeps every page W^X: GrapheneOS refuses anonymous executable memory, so the code pages
are executable views of a memfd (or an unlinked file), written through a separate writable view.
`python3 difftest.py one --backends device --base WORD` copies the runner over and checks one case.
