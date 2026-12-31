/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Process/MtSignal.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_Process_MtState
public import Definitions.Def_Arm64v101_Syscalls
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Kernel_Signal
public import Definitions.Def_Arm64v101_AsmCore_Linux_Env

/-!
# Multi-Threaded Linux AArch64 Signal Delivery, `rt_sigreturn`, & Open Environment Steps (`Arm64.Trusted.Process.MtSignal`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Purpose & Key Exports**:
  1. Linux 7.3 AArch64 `rt_sigframe` / `ucontext_t` / `sigcontext` / `fpsimd_context` layout
     constants and serialization (`arch/arm64/kernel/signal.c`, `arch/arm64/include/uapi/asm/ucontext.h`,
     `arch/arm64/include/uapi/asm/sigcontext.h`, `arch/arm64/include/uapi/asm/ptrace.h`).
  2. Multi-threaded `SYS_tgkill` (`131`, `MtTgkillStep`) supporting `sig = 0` liveness probes,
     standard POSIX signals `1..31` queued onto target `ThreadState.sigPending`, and backward-compatible
     single-thread `SIGABRT` (`6`) delegation.
  3. Multi-threaded `SYS_rt_sigprocmask` (`135`, `MtRtSigprocmaskStep`) and `SYS_rt_sigaction`
     flush (`MtRtSigactionFlushStep`) preserving pending POSIX signals `1..31` across per-thread
     `sigPending` and process-wide `sharedSigPending`.
  4. Asynchronous POSIX signal `1..31` delivery (`MtDeliverSigStep`, mirroring `get_signal` +
     `setup_rt_frame` + `setup_return` + `signal_delivered` in `arch/arm64/kernel/signal.c` and
     `kernel/signal.c`), `FUTEX_WAIT` signal wakeup (`MtFutexSignalWakeStep`, `-EINTR` / `SA_RESTART`),
     and `SYS_rt_sigreturn` (`139`, `MtSigReturnStep`, mirroring `restore_sigframe` +
     `parse_user_sigframe` + `restore_altstack`) including the canonical `KERNEL_RT_SIGRETURN_PC`
     vDSO trampoline when `SA_RESTORER = 0`.
  5. Monotonic logical-clock `clock_gettime` hook (`MtClockGettimeStep`) and reactive external
     environment injection transitions (`MtEnvStep`, `mtStepExtOutputs`).
- **Intentional Scope (`[INTENTIONAL_SCOPE]`)**:
  - Standard POSIX signals `1..31` are modeled across both thread-directed `ts.sigPending` and
    process-directed `shared.sharedSigPending`; real-time queued signals (`32..64`) and default
    job-control stop dispositions (`SIGSTOP`/`SIGTSTP`/`SIGTTIN`/`SIGTTOU` with `SIG_DFL`) fail
    closed with `.Exception`.
  - `MtSigReturnStep` validates `FPSIMD_MAGIC` (`0x46508001`) and `ESR_MAGIC` (`0x45535201`)
    records in `uc_mcontext.__reserved[4096]` and validates `FPCR` with `fpcrUnsupportedExtMask` /
    `cpu.fpcrWriteMask` (matching `MSR FPCR` in `Arm64.Trusted.ISA.Eval`); unmodeled SVE/SME/ZA
    extension records fail closed.
  - Because `Loader.lean` maps no `[vdso]` page (`AuxvValid.no_vdso`), when `SA_RESTORER = 0`
    signal delivery sets `X30` (`LR`) to `KERNEL_RT_SIGRETURN_PC = USER_VA_LIMIT` (`2^48`, above
    all user virtual addresses), and `MtStep.exec_rt_sigreturn_trampoline` executes the exact
    2-instruction kernel vDSO `__kernel_rt_sigreturn` (`mov x8, #139; svc #0`,
    `arch/arm64/kernel/vdso/sigreturn.S:71-78`) via `MtSigReturnStep`.
-/

namespace Arm64.Process

open Arm64
open AsmCore

@[expose] public section

export AsmCore (PipeId ConnId ExtEvent)

/-! ### Linux 7.3 AArch64 Signal & `rt_sigframe` Constants -/

/-- 64-bit signal mask bit for `SIGURG` (`1 << (23 - 1) = 0x400000`). -/
def SIGURG_MASK : BitVec 64 := 1#64 <<< 22

/-- AArch64 Linux syscall number for `rt_sigreturn` (`139`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_RT_SIGRETURN : BitVec 64 := 139#64

/-- `SA_SIGINFO` (`0x00000004`, `include/uapi/asm-generic/signal-defs.h`). -/
def SA_SIGINFO : BitVec 64 := 0x00000004#64

/-- `SA_RESTORER` (`0x04000000`, `arch/arm64/include/uapi/asm/signal.h:21`). -/
def SA_RESTORER : BitVec 64 := 0x04000000#64

/-- `SA_ONSTACK` (`0x08000000`, `include/uapi/asm-generic/signal-defs.h`). -/
def SA_ONSTACK : BitVec 64 := 0x08000000#64

/-- `SA_RESTART` (`0x10000000`, `include/uapi/asm-generic/signal-defs.h`). -/
def SA_RESTART : BitVec 64 := 0x10000000#64

/-- `SA_NODEFER` (`0x40000000`, `include/uapi/asm-generic/signal-defs.h`). -/
def SA_NODEFER : BitVec 64 := 0x40000000#64

/-- `SA_RESETHAND` (`0x80000000`, `include/uapi/asm-generic/signal-defs.h`). -/
def SA_RESETHAND : BitVec 64 := 0x80000000#64

/-- `SI_USER` (`0`, `include/uapi/asm-generic/siginfo.h`: process-directed external signal). -/
def SI_USER : BitVec 32 := 0#32

/-- `SI_TKILL` (`-6`, `include/uapi/asm-generic/siginfo.h`: thread-directed `tkill`/`tgkill`). -/
def SI_TKILL : BitVec 32 := BitVec.ofInt 32 (-6)

/-- `FPSIMD_MAGIC` (`0x46508001`, `arch/arm64/include/uapi/asm/sigcontext.h:75`). -/
def FPSIMD_MAGIC : BitVec 32 := 0x46508001#32

/-- `sizeof(struct fpsimd_context)` (`0x210 = 528` bytes, `sigcontext.h:77-82`). -/
def FPSIMD_CONTEXT_SIZE : BitVec 32 := 0x210#32

/-- `ESR_MAGIC` (`0x45535201`, `arch/arm64/include/uapi/asm/sigcontext.h:89`). -/
def ESR_MAGIC : BitVec 32 := 0x45535201#32

/-- `sizeof(struct rt_sigframe)` (`0x1250 = 4688` bytes, `arch/arm64/kernel/signal.c:45-48`). -/
def RT_SIGFRAME_SIZE : Nat := 0x1250

/-- Total stack footprint reserved by `get_sigframe` for a baseline FPSIMD `rt_sigframe`:
    `sizeof(struct rt_sigframe)` (`0x1250`) + `sizeof(struct frame_record)` (`0x10`) = `0x1260`
    (`4704` bytes, `arch/arm64/kernel/signal.c:171-174,1423-1427`). -/
def RT_SIGFRAME_TOTAL_BYTES : Nat := 0x1260

/-- Canonical kernel vDSO `__kernel_rt_sigreturn` trampoline PC (`2^48 = USER_VA_LIMIT`),
    strictly above all valid user-space virtual addresses. -/
def KERNEL_RT_SIGRETURN_PC : BitVec 64 := BitVec.ofNat 64 USER_VA_LIMIT

/-- `struct rt_sigframe` field byte offsets (`arch/arm64/kernel/signal.c`,
    `arch/arm64/include/uapi/asm/ucontext.h:22-31`, `sigcontext.h:28-36`). -/
def OFF_SF_INFO : BitVec 64 := 0x000#64
def OFF_SF_UC : BitVec 64 := 0x080#64
def OFF_SF_UC_STACK : BitVec 64 := 0x090#64
def OFF_SF_UC_SIGMASK : BitVec 64 := 0x0a8#64
def OFF_SF_MC_FAULT_ADDR : BitVec 64 := 0x130#64
def OFF_SF_MC_REGS : BitVec 64 := 0x138#64
def OFF_SF_MC_SP : BitVec 64 := 0x230#64
def OFF_SF_MC_PC : BitVec 64 := 0x238#64
def OFF_SF_MC_PSTATE : BitVec 64 := 0x240#64
def OFF_SF_MC_RESERVED : BitVec 64 := 0x250#64
def OFF_SF_FPSIMD : BitVec 64 := 0x250#64
def OFF_SF_END_REC : BitVec 64 := 0x460#64
def OFF_SF_NEXT_FRAME : BitVec 64 := 0x1250#64

/-- Size of `uc_mcontext.__reserved` (`4096` bytes, `sigcontext.h:36`). -/
def SIGCONTEXT_RESERVED_SIZE : Nat := 0x1000

/-- `valid_native_regs` forbidden `PSTATE` bits (`MODE_MASK 0xf | MODE32 0x10 | F|I|A|D 0x3c0`,
    `arch/arm64/kernel/ptrace.c:2548-2579`, `arch/arm64/include/uapi/asm/ptrace.h:32-44`). -/
def PSTATE_INVALID_USER_MASK : BitVec 64 := 0x3df#64

/-! ### `PSTATE` Encoding / Decoding -/

/-- Encode `PState` (`NZCV`, bits `31:28`) and `DIT` (bit `24`) into a Linux AArch64 `sigcontext.pstate`
    64-bit word (`arch/arm64/include/uapi/asm/ptrace.h:32-58`). -/
def encodePstate (ps : PState) (dit : Bool) : BitVec 64 :=
  (if ps.n then 0x80000000#64 else 0#64) |||
  (if ps.z then 0x40000000#64 else 0#64) |||
  (if ps.c then 0x20000000#64 else 0#64) |||
  (if ps.v then 0x10000000#64 else 0#64) |||
  (if dit  then 0x01000000#64 else 0#64)

/-- Validate and decode a Linux AArch64 `sigcontext.pstate` word (`valid_native_regs`,
    `arch/arm64/kernel/ptrace.c:2548-2579`). Returns `none` if any privileged/AArch32/DAIF bit
    in `PSTATE_INVALID_USER_MASK` (`0x3df`) is set; otherwise extracts `NZCV` and `DIT`. -/
def decodePstate? (v : BitVec 64) : Option (PState × Bool) :=
  if (v &&& PSTATE_INVALID_USER_MASK) != 0#64 then
    none
  else
    some (
      { n := (v &&& 0x80000000#64) != 0#64
        z := (v &&& 0x40000000#64) != 0#64
        c := (v &&& 0x20000000#64) != 0#64
        v := (v &&& 0x10000000#64) != 0#64 },
      (v &&& 0x01000000#64) != 0#64)

/-! ### `rt_sigframe` Serialization & Parsing -/

/-- Serialize `regs[0..30]` (31 × 8 bytes LE = 248 bytes) for `uc_mcontext.regs`. -/
def encodeRegs31 (regs : RegFile) : List (BitVec 8) :=
  (List.range 31).flatMap fun i => leBytes64 (regs.read (BitVec.ofNat 5 i))

/-- Serialize `vregs[0..31]` (32 × 16 bytes LE = 512 bytes) for `fpsimd_context.vregs`. -/
def encodeVRegs32 (vregs : VRegFile) : List (BitVec 8) :=
  (List.range 32).flatMap fun i => leBytes128 (vregs.read (BitVec.ofNat 5 i))

/-- Serialize a 128-byte `struct siginfo` (`si_signo` `+0`, `si_errno = 0` `+4`, `si_code` `+8`,
    4B pad, `si_pid` `+0x10`, `si_uid` `+0x14`, remainder zeroed;
    `include/uapi/asm-generic/siginfo.h:117-139`, `kernel/signal.c:4003-4012`). -/
def encodeSiginfo (sig siCode siPid : BitVec 32) (siUid : BitVec 32 := 0#32) : List (BitVec 8) :=
  leBytes32 sig ++
  leBytes32 0#32 ++
  leBytes32 siCode ++
  leBytes32 0#32 ++
  leBytes32 siPid ++
  leBytes32 siUid ++
  List.replicate 104 0#8

/-- Serialize a 128-byte `struct siginfo` for `tgkill`-delivered signal `sig`
    (`si_code = SI_TKILL (-6)`, `si_pid = mainTid`). -/
def encodeTkSiginfo (sig : BitVec 32) : List (BitVec 8) :=
  encodeSiginfo sig SI_TKILL (BitVec.ofNat 32 mainTid)

/-- Serialize a 528-byte `struct fpsimd_context` (`arch/arm64/include/uapi/asm/sigcontext.h:77-82`,
    `arch/arm64/kernel/signal.c:278-296`): `magic = FPSIMD_MAGIC`, `size = 0x210`,
    `fpsr`, `fpcr`, `vregs[0..31]`. -/
def encodeFpsimdContext (ts : ThreadState) : List (BitVec 8) :=
  leBytes32 FPSIMD_MAGIC ++
  leBytes32 FPSIMD_CONTEXT_SIZE ++
  leBytes32 ts.fpsr ++
  leBytes32 ts.fpcr ++
  encodeVRegs32 ts.vregs

/-- Populate the Linux 7.3 AArch64 `rt_sigframe` and synthetic `next_frame` record at `frameAddr`,
    writing only the fields populated by `setup_rt_frame` + `setup_sigframe`
    (`arch/arm64/kernel/signal.c:1277-1408,1543-1581`) and leaving untouched padding/tail bytes
    unchanged. When `fromShared = true`, populates `siginfo` with `SI_USER` and `(siPid, siUid)`;
    otherwise uses `SI_TKILL` (`si_pid = mainTid`, `si_uid = 0`). -/
def writeRtSigFrame (mem : Memory) (frameAddr : BitVec 64) (sig : BitVec 32)
    (sa : SigAction) (ts : ThreadState) (fromShared : Bool := false)
    (siPid : BitVec 32 := 0#32) (siUid : BitVec 32 := 0#32) : Memory :=
  let m0 :=
    if (sa.flags &&& SA_SIGINFO) != 0#64 then
      let siBytes :=
        if fromShared then encodeSiginfo sig SI_USER siPid siUid else encodeTkSiginfo sig
      mem.writeBytes (frameAddr + OFF_SF_INFO) siBytes
    else
      mem
  -- `uc_flags = 0`, `uc_link = 0`, `uc_stack` (24 B), `uc_sigmask` (8 B): 48 bytes at `+0x080`.
  let ucHeaderBytes : List (BitVec 8) :=
    leBytes64 0#64 ++
    leBytes64 0#64 ++
    ts.sigAltStack.toBytes ts.sp ++
    leBytes64 ts.sigMask
  let m1 := m0.writeBytes (frameAddr + OFF_SF_UC) ucHeaderBytes
  -- `fault_address = 0`, `regs[0..30]`, `sp`, `pc`, `pstate`: 280 bytes at `+0x130`.
  let scCoreBytes : List (BitVec 8) :=
    leBytes64 0#64 ++
    encodeRegs31 ts.regs ++
    leBytes64 ts.sp ++
    leBytes64 ts.pc ++
    leBytes64 (encodePstate ts.pstate ts.dit)
  let m2 := m1.writeBytes (frameAddr + OFF_SF_MC_FAULT_ADDR) scCoreBytes
  -- `fpsimd_context` (528 B at `+0x250`) followed immediately by `{magic = 0, size = 0}` (8 B at `+0x460`).
  let m3 := m2.writeBytes (frameAddr + OFF_SF_FPSIMD)
    (encodeFpsimdContext ts ++ leBytes32 0#32 ++ leBytes32 0#32)
  -- Synthetic `next_frame` `{ fp := X29, lr := X30 }` (16 B at `+0x1250`).
  m3.writeBytes (frameAddr + OFF_SF_NEXT_FRAME)
    (leBytes64 (ts.regs.read 29#5) ++ leBytes64 (ts.regs.read 30#5))

/-- Read 31 64-bit GPRs (`X0..X30`) from `uc_mcontext.regs` at `base`. -/
def readRegs31 (mem : Memory) (base : BitVec 64) : RegFile :=
  (List.range 31).foldl
    (fun rf i => rf.write (BitVec.ofNat 5 i) (mem.read64 (base + BitVec.ofNat 64 (8 * i))))
    RegFile.empty

/-- Read 32 128-bit SIMD/FP registers (`V0..V31`) from `fpsimd_context.vregs` at `base`. -/
def readVRegs32 (mem : Memory) (base : BitVec 64) : VRegFile :=
  (List.range 32).foldl
    (fun vf i => vf.write (BitVec.ofNat 5 i) (mem.read128 (base + BitVec.ofNat 64 (16 * i))))
    VRegFile.empty

/-- Outcome of parsing `uc_mcontext.__reserved[4096]` during `rt_sigreturn`
    (`parse_user_sigframe`, `arch/arm64/kernel/signal.c:791-1017`). -/
inductive ParseSigFrameResult where
  | ok (fpsr : BitVec 32) (fpcr : BitVec 32) (vregs : VRegFile)
  | badFrame
  | unmodeled (msg : String)

/-- Walk 16-byte-aligned `_aarch64_ctx` extension records inside `uc_mcontext.__reserved[4096]`,
    requiring a unique valid `FPSIMD_MAGIC` (`0x46508001`, size `0x210`) record and ignoring valid
    `ESR_MAGIC` (`0x45535201`, size `0x10`) records until the `{0, 0}` terminator. `FPCR` is
    validated against `fpcrUnsupportedExtMask` and masked by `cpu.fpcrWriteMask` matching
    `MSR FPCR`. -/
def parseReservedRecs (mem : Memory) (cpu : CpuProfile) (resBase : BitVec 64) :
    Nat → Nat → Option (BitVec 32 × BitVec 32 × VRegFile) → ParseSigFrameResult
  | 0, _, _ => .badFrame
  | fuel + 1, off, fpFound =>
    if off + 8 > SIGCONTEXT_RESERVED_SIZE then
      .badFrame
    else
      let recAddr := resBase + BitVec.ofNat 64 off
      let magic := mem.read32 recAddr
      let size := mem.read32 (recAddr + 4#64)
      if magic == 0#32 && size == 0#32 then
        match fpFound with
        | some (fpsr, fpcr, vregs) => .ok fpsr fpcr vregs
        | none => .badFrame
      else if size.toNat < 8 || size.toNat % 16 != 0 || off + size.toNat > SIGCONTEXT_RESERVED_SIZE then
        .badFrame
      else if magic == FPSIMD_MAGIC then
        if fpFound.isSome || size != FPSIMD_CONTEXT_SIZE then
          .badFrame
        else
          let fpsrRaw := mem.read32 (recAddr + 8#64)
          let fpcrRaw := mem.read32 (recAddr + 12#64)
          if (fpcrRaw &&& fpcrUnsupportedExtMask) != 0#32 then
            .unmodeled "unsupported FPCR extension bits in rt_sigreturn fpsimd_context"
          else
            let vregs := readVRegs32 mem (recAddr + 16#64)
            parseReservedRecs mem cpu resBase fuel (off + size.toNat)
              (some (fpsrRaw &&& fpsrMask, fpcrRaw &&& cpu.fpcrWriteMask, vregs))
      else if magic == ESR_MAGIC then
        if size != 16#32 then .badFrame
        else parseReservedRecs mem cpu resBase fuel (off + 16) fpFound
      else
        .unmodeled "unmodeled aarch64 sigcontext extension record in rt_sigreturn"

/-- Restore `sigAltStack` from `uc.uc_stack` (`restore_altstack` -> `do_sigaltstack`,
    `kernel/signal.c:4529-4538`), using the restored stack pointer `sp'` and ignoring non-`EFAULT`
    errors (memory readability of the full `rt_sigframe` is checked before calling this). -/
def restoreAltStack (mem : Memory) (ucStackAddr sp' : BitVec 64) (cur : SigAltStack) : SigAltStack :=
  let ssSp    := mem.read64 ucStackAddr
  let ssFlags := mem.read32 (ucStackAddr + 8#64)
  let ssSize  := mem.read64 (ucStackAddr + 16#64)
  let ssMode  := ssFlags &&& ~~~SS_AUTODISARM
  if cur.onSigStack sp' then
    cur
  else if ssMode != SS_DISABLE && ssMode != SS_ONSTACK && ssMode != 0#32 then
    cur
  else if ssMode != SS_DISABLE && ssSize.toNat < MINSIGSTKSZ &&
      cur != { sp := ssSp, size := ssSize, ssFlags } then
    cur
  else if ssMode == SS_DISABLE then
    { sp := 0#64, size := 0#64, ssFlags }
  else
    { sp := ssSp, size := ssSize, ssFlags }

/-! ### POSIX 1..31 Signal Deliverability & Multi-Threaded Signal Syscalls -/

/-- Effective blocked mask for thread `ts` (always stripping unblockable `SIGKILL`/`SIGSTOP`). -/
def effectiveSigMask (ts : ThreadState) : BitVec 64 :=
  ts.sigMask &&& ~~~SIG_UNBLOCKABLE_MASK

/-- 64-bit bitmask of standard POSIX signals (`1..31`) currently pending (in either per-thread
    `ts.sigPending` or process-wide `ms.shared.sharedSigPending`) and unmasked on `ts`. -/
def deliverableStdSigs (ms : MtState) (ts : ThreadState) : BitVec 64 :=
  ((ts.sigPending ||| ms.shared.sharedSigPending) &&& ~~~effectiveSigMask ts) &&& POSIX_STD_SIG_MASK

/-- True iff standard POSIX signal `sig` (`1..31`) is pending (thread-private or process-wide)
    and unmasked on thread `ts`. -/
def isDeliverableSig (ms : MtState) (ts : ThreadState) (sig : BitVec 32) : Bool :=
  isStdSig sig && (deliverableStdSigs ms ts &&& sigMaskBit sig) != 0#64

/-- True iff thread `ts` has any deliverable standard POSIX signal (`1..31`). -/
def hasDeliverableSig (ms : MtState) (ts : ThreadState) : Bool :=
  deliverableStdSigs ms ts != 0#64

/-- Whether thread `ts` currently has thread-directed `SIGURG` pending and unmasked. -/
def hasDeliverableSigUrg (ts : ThreadState) : Bool :=
  ((ts.sigPending &&& ~~~ts.sigMask) &&& SIGURG_MASK) != 0#64

/-- Return-value helper for multi-threaded syscalls that leave memory and other threads unchanged,
    setting `X0 := ret`, `PC += 4`, clearing `exclMon`, and applying SVE syscall ABI havoc. -/
def mtRetVal (ms : MtState) (tid : Tid) (ts : ThreadState) (ret : BitVec 64) (ms' : MtState) : Prop :=
  ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
    ms' = ms.setThread tid
      { ts with
        regs := ts.regs.write 0#5 ret
        pc := ts.pc + 4#64
        exclMon := none
        sve := sve' }

/-- Multi-threaded `SYS_tgkill(tgid, tid, sig)` (`SYSCALL_DEFINE3(tgkill)` -> `do_tkill` ->
    `do_send_specific`, `kernel/signal.c:4194-4249`).
    Supports:
    - Exact `-EINVAL` / `-ESRCH` error checks matching Linux 7.3 argument order.
    - `sig = 0` liveness probe on any live thread in the process.
    - Single-threaded `SIGABRT` (`6`) with `SIG_DFL`/`SIG_IGN`: delegates to `evalSvcRel prog.svc`
      for backward compatibility with synchronous single-thread `abort()` proofs.
    - All standard POSIX signals `1..31`: drops silently when ignored and unmasked (or when
      `SIG_DFL`/`SIG_IGN` on default-ignore signals), otherwise queues `sigMaskBit sig` onto
      target thread `tts.sigPending` (coalescing matching Linux).
    - Unmodeled external `tgid` or real-time signals (`32..64`): fails closed with `.Exception`. -/
def MtTgkillStep (prog : Arm64.Program) (ms : MtState) (tid : Tid) (ts : ThreadState) (ms' : MtState) : Prop :=
  let s := ms.toThreadSingle ts
  let tgid      := (ts.regs.read 0#5).truncate 32
  let targetTid := (ts.regs.read 1#5).truncate 32
  let sig       := (ts.regs.read 2#5).truncate 32
  if targetTid.sle 0#32 || tgid.sle 0#32 then
    mtRetVal ms tid ts (-EINVAL) ms'
  else if tgid != BitVec.ofNat 32 mainTid then
    match ms.threads targetTid.toNat with
    | some tts =>
      if tts.status == .Running then
        mtRetVal ms tid ts (-ESRCH) ms'
      else if targetTid.toNat > PID_MAX_LIMIT then
        mtRetVal ms tid ts (-ESRCH) ms'
      else
        ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception "unmodeled tgkill to external tgid")) none false
    | none =>
      if targetTid.toNat > PID_MAX_LIMIT then
        mtRetVal ms tid ts (-ESRCH) ms'
      else
        ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception "unmodeled tgkill to external tgid")) none false
  else
    match ms.threads targetTid.toNat with
    | none => mtRetVal ms tid ts (-ESRCH) ms'
    | some tts =>
      if tts.status != .Running then
        mtRetVal ms tid ts (-ESRCH) ms'
      else if sig.slt 0#32 || sig.toNat > 64 then
        mtRetVal ms tid ts (-EINVAL) ms'
      else if sig == 0#32 then
        mtRetVal ms tid ts 0#64 ms'
      else if sig == LINUX_SIGABRT && tid == mainTid && targetTid.toNat == mainTid &&
          ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL ||
           (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN) then
        (ms.noOtherLiveThreads mainTid ∧
          ∃ s', evalSvcRel prog.svc s s' ∧
            ms' = ms.applyThreadSingle tid ts s' none true) ∨
        (¬ ms.noOtherLiveThreads mainTid ∧
          let bit := sigMaskBit sig
          let sa := ms.shared.sigActions sig
          if isSigIgnoredByAction sig sa && (tts.sigMask &&& bit) == 0#64 then
            mtRetVal ms tid ts 0#64 ms'
          else
            ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
              let tsCaller : ThreadState :=
                { ts with
                  regs := ts.regs.write 0#5 0#64
                  pc := ts.pc + 4#64
                  sigPending := ts.sigPending ||| bit
                  exclMon := none
                  sve := sve' }
              ms' = ms.setThread tid tsCaller)
      else if isStdSig sig then
        let sa := ms.shared.sigActions sig
        let bit := sigMaskBit sig
        if isSigIgnoredByAction sig sa && (tts.sigMask &&& bit) == 0#64 then
          mtRetVal ms tid ts 0#64 ms'
        else
          ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
            let tsCaller : ThreadState :=
              { ts with
                regs := ts.regs.write 0#5 0#64
                pc := ts.pc + 4#64
                sigPending := if targetTid.toNat == tid then ts.sigPending ||| bit else ts.sigPending
                exclMon := none
                sve := sve' }
            let ms1 := ms.setThread tid tsCaller
            ms' =
              if targetTid.toNat == tid then ms1
              else ms1.setThread targetTid.toNat { tts with sigPending := tts.sigPending ||| bit }
      else
        ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception "unmodeled tgkill real-time signal")) none false

/-- True when `SYS_rt_sigaction` installs an ignored disposition (`SIG_IGN`, or `SIG_DFL` for a
    default-ignore signal such as `SIGURG`/`SIGCHLD`/`SIGWINCH`), which on Linux flushes that
    signal from `shared_pending` and every thread's `sigPending` (`kernel/signal.c:4421-4435`). -/
def isMtRtSigactionFlush (s : Arm64.State) : Bool :=
  let signum := (s.readReg64 Reg.x0).truncate 32
  let act := s.readReg64 Reg.x1
  let sigsetsize := s.readReg64 Reg.x3
  sigsetsize == 8#64 &&
  act != 0#64 &&
  decide (act.toNat + 32 ≤ USER_VA_LIMIT) &&
  s.mem.canRead act 32 &&
  !signum.sle 0#32 && signum.toNat ≤ 64 &&
  isSigIgnoredByAction signum { handler := s.mem.read64 act }

/-- Multi-threaded `SYS_rt_sigaction` flush step (`kernel/signal.c:do_sigaction`): executes the
    action update via `evalSvcRel prog.svc` and clears `sigMaskBit signum` from process-wide
    `sharedSigPending` and every thread's `sigPending`. -/
def MtRtSigactionFlushStep (prog : Arm64.Program) (ms : MtState) (tid : Tid) (ts : ThreadState)
    (ms' : MtState) : Prop :=
  let s := ms.toThreadSingle ts
  let signum := (ts.regs.read 0#5).truncate 32
  let bit := sigMaskBit signum
  ∃ s', evalSvcRel prog.svc s s' ∧
    let ms1 := ms.applyThreadSingle tid ts s' none true
    ms' = {
      shared := { ms1.shared with sharedSigPending := ms1.shared.sharedSigPending &&& ~~~bit }
      threads := fun t => (ms1.threads t).map fun tts =>
        if tts.status == .Running then { tts with sigPending := tts.sigPending &&& ~~~bit } else tts
    }

/-- Clear any unmasked standard POSIX signals (`1..31`) in `pending` that are ignored by
    `sigActions` (`isSigIgnoredByAction`). -/
def clearIgnoredPending (sigActions : BitVec 32 → SigAction) (mask pending : BitVec 64) : BitVec 64 :=
  (List.range 31).foldl
    (fun acc i =>
      let sig := BitVec.ofNat 32 (i + 1)
      let bit := sigMaskBit sig
      if (mask &&& bit) == 0#64 && isSigIgnoredByAction sig (sigActions sig) then
        acc &&& ~~~bit
      else
        acc)
    pending

/-- Multi-threaded `SYS_rt_sigprocmask` (`135`, `kernel/signal.c:3310-3355`):
    delegates to `evalSvcRel prog.svc` when `sharedSigPending = 0` and no non-`SIGABRT` (or
    custom-handler `SIGABRT`) signal is pending on `tid` (preserving backward-compatible
    synchronous `abort()` delivery); otherwise updates `sigMask` (and `oldset` if non-null),
    clears newly unblocked ignored signals from `ts.sigPending`, keeps remaining standard POSIX
    signals (`1..31`) pending for asynchronous `MtStep.deliver_sig`, and traps only on unmodeled
    real-time signals (`32..64`). -/
def MtRtSigprocmaskStep (prog : Arm64.Program) (ms : MtState) (tid : Tid) (ts : ThreadState) (ms' : MtState) : Prop :=
  let saAbrt := ms.shared.sigActions LINUX_SIGABRT
  let useLegacySync :=
    ms.shared.sharedSigPending == 0#64 &&
    (ts.sigPending &&& ~~~SIGABRT_MASK) == 0#64 &&
    ((ts.sigPending &&& SIGABRT_MASK) == 0#64 || saAbrt.handler == SIG_DFL || saAbrt.handler == SIG_IGN)
  if useLegacySync then
    let s := ms.toThreadSingle ts
    ∃ s', evalSvcRel prog.svc s s' ∧
      ms' = ms.applyThreadSingle tid ts s' none true
  else
    let s          := ms.toThreadSingle ts
    let how        := (ts.regs.read 0#5).truncate 32
    let set        := ts.regs.read 1#5
    let oldset     := ts.regs.read 2#5
    let sigsetsize := ts.regs.read 3#5
    let mem        := ms.shared.mem
    if sigsetsize != 8#64 then
      mtRetVal ms tid ts (-EINVAL) ms'
    else if set != 0#64 && !decide (set.toNat + 8 ≤ USER_VA_LIMIT) then
      mtRetVal ms tid ts EFAULT_RET ms'
    else if set != 0#64 && !mem.allPerm (·.r) set 8 then
      mtRetVal ms tid ts EFAULT_RET ms'
    else if set != 0#64 && !mem.canRead set 8 then
      ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception "rt_sigprocmask set in lazy-free memory")) none false
    else if set != 0#64 && how != 0#32 && how != 1#32 && how != 2#32 then
      mtRetVal ms tid ts (-EINVAL) ms'
    else
      let oldMask := ts.sigMask
      let newMask :=
        if set == 0#64 then oldMask
        else
          let m := mem.read64 set
          (if how == 0#32 then oldMask ||| m
           else if how == 1#32 then oldMask &&& ~~~m
           else m) &&& ~~~SIG_UNBLOCKABLE_MASK
      if oldset != 0#64 && decide (oldset.toNat + 8 ≤ USER_VA_LIMIT) &&
          mem.canWrite oldset 1 && !mem.canWrite oldset 8 then
        ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception "unmodeled rt_sigprocmask partial-fault oldset")) none false
      else
      let (mem2, ret2) :=
        if oldset == 0#64 then
          (mem, 0#64)
        else if !decide (oldset.toNat + 8 ≤ USER_VA_LIMIT) || !mem.canWrite oldset 8 then
          (mem, EFAULT_RET)
        else
          (mem.writeBytes oldset (leBytes64 oldMask), 0#64)
      let pending1 := clearIgnoredPending ms.shared.sigActions newMask ts.sigPending
      let rtDeliverable := ((pending1 ||| ms.shared.sharedSigPending) &&& ~~~newMask) &&& ~~~POSIX_STD_SIG_MASK
      if rtDeliverable != 0#64 then
        ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception "unmodeled pending signal delivery")) none false
      else
        ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
          let ts' : ThreadState :=
            { ts with
              regs := ts.regs.write 0#5 ret2
              pc := ts.pc + 4#64
              sigMask := newMask
              sigPending := pending1
              exclMon := none
              sve := sve' }
          let threads1 :=
            if oldset != 0#64 && ret2 == 0#64 then
              MtState.invalidateOtherMonitors ms.threads tid mem mem2
            else
              ms.threads
          let ms1 : MtState :=
            { ms with shared := { ms.shared with mem := mem2 }, threads := threads1 }
          ms' = ms1.setThread tid ts'

/-- Stack-bounds and writability check for allocating the Linux AArch64 `rt_sigframe` + `next_frame`
    record (`RT_SIGFRAME_TOTAL_BYTES`) during asynchronous delivery of signal `sig` (`setup_rt_frame`). -/
def sigDeliverOkBounds (ms : MtState) (ts : ThreadState) (sig : BitVec 32) : Bool :=
  let sa := ms.shared.sigActions sig
  let useAlt :=
    (sa.flags &&& SA_ONSTACK) != 0#64 &&
    ts.sigAltStack.size != 0#64 &&
    !ts.sigAltStack.onSigStack ts.sp
  let spTop := if useAlt then ts.sigAltStack.sp + ts.sigAltStack.size else ts.sp
  let nextFrame := (spTop - 16#64) &&& ~~~15#64
  let frameAddr := nextFrame - BitVec.ofNat 64 RT_SIGFRAME_SIZE
  decide (frameAddr.toNat + RT_SIGFRAME_TOTAL_BYTES ≤ USER_VA_LIMIT) &&
  decide (frameAddr.toNat ≤ spTop.toNat) &&
  ms.shared.mem.canWrite frameAddr RT_SIGFRAME_TOTAL_BYTES

/-- True iff `cpu` enables hardware extensions (`FEAT_SVE` / `FEAT_SVE2`) for which Linux adds
    extra `rt_sigframe` extension records beyond the baseline `fpsimd_context` layout. -/
def cpuHasExtraSigFrameRecords (cpu : CpuProfile) : Bool :=
  cpu.sve || cpu.sve2

/-- Next state on forced `SIGSEGV` (`force_sigsegv` / `arm64_notify_segfault`): terminates the
    thread group with `.Signaled 11#7` when `SIGSEGV` is `SIG_DFL`, `SIG_IGN`, or blocked on `ts`
    (where Linux resets `SIGSEGV` to `SIG_DFL` and kills the process), and fails closed with
    `.Exception` when an unblocked custom `SIGSEGV` handler is installed. -/
def forceSigsegvState (ms : MtState) (ts : ThreadState) (msg : String) : MtState :=
  let saSegv := ms.shared.sigActions LINUX_SIGSEGV
  let segvBlocked := (ts.sigMask &&& sigMaskBit LINUX_SIGSEGV) != 0#64
  if saSegv.handler == SIG_DFL || saSegv.handler == SIG_IGN || segvBlocked then
    { ms with shared := { ms.shared with groupExit := some (.Signaled 11#7) } }
  else
    { ms with shared := { ms.shared with groupExit := some (.Exception msg) } }

/-- Asynchronous delivery of pending unmasked standard POSIX signal `sig` (`1..31`) to runnable
    thread `tid` (`get_signal` + `setup_rt_frame` + `setup_return` + `signal_delivered`,
    `arch/arm64/kernel/signal.c:1277-1581`, `kernel/signal.c:3011-3161`).
    Dequeues from thread-private `ts.sigPending` first, else from process-wide `sharedSigPending`. -/
def MtDeliverSigStep (ms : MtState) (tid : Tid) (ts : ThreadState) (sig : BitVec 32)
    (ms' : MtState) : Prop :=
  let bit := sigMaskBit sig
  let fromPriv := (ts.sigPending &&& bit) != 0#64
  let privPending' := if fromPriv then ts.sigPending &&& ~~~bit else ts.sigPending
  let sharedPending' := if fromPriv then ms.shared.sharedSigPending else ms.shared.sharedSigPending &&& ~~~bit
  let sa := ms.shared.sigActions sig
  if sig == LINUX_SIGKILL then
    -- `SIGKILL` is unblockable and uncatchable; terminates the whole thread group immediately.
    ms' = {
      shared := { ms.shared with sharedSigPending := sharedPending', groupExit := some (.Signaled 9#7) }
      threads := fun t => if t == tid then some { ts with sigPending := privPending' } else ms.threads t
    }
  else if sig == LINUX_SIGSTOP then
    ms' = {
      shared := { ms.shared with sharedSigPending := sharedPending', groupExit := some (.Exception "unmodeled job-control stop signal") }
      threads := fun t => if t == tid then some { ts with sigPending := privPending' } else ms.threads t
    }
  else if sa.handler == SIG_IGN then
    ms' = {
      shared := { ms.shared with sharedSigPending := sharedPending' }
      threads := fun t => if t == tid then some { ts with sigPending := privPending' } else ms.threads t
    }
  else if sa.handler == SIG_DFL then
    match defaultSigDisposition sig with
    | .ignore =>
      ms' = {
        shared := { ms.shared with sharedSigPending := sharedPending' }
        threads := fun t => if t == tid then some { ts with sigPending := privPending' } else ms.threads t
      }
    | .terminate =>
      ms' = {
        shared := { ms.shared with sharedSigPending := sharedPending', groupExit := some (.Signaled (sig.truncate 7)) }
        threads := fun t => if t == tid then some { ts with sigPending := privPending' } else ms.threads t
      }
    | .stop =>
      ms' = {
        shared := { ms.shared with sharedSigPending := sharedPending', groupExit := some (.Exception "unmodeled job-control stop signal") }
        threads := fun t => if t == tid then some { ts with sigPending := privPending' } else ms.threads t
      }
  else if cpuHasExtraSigFrameRecords ms.shared.cpu then
    -- Fail closed when CPU enables SVE (extra `sve_context` record grows `rt_sigframe` beyond the
    -- baseline FPSIMD layout).
    ms' = { ms with shared := { ms.shared with groupExit := some (.Exception "unmodeled SVE signal frame delivery") } }
  else
    let useAlt :=
      (sa.flags &&& SA_ONSTACK) != 0#64 &&
      ts.sigAltStack.size != 0#64 &&
      !ts.sigAltStack.onSigStack ts.sp
    let spTop := if useAlt then ts.sigAltStack.sp + ts.sigAltStack.size else ts.sp
    let nextFrame := (spTop - 16#64) &&& ~~~15#64
    let frameAddr := nextFrame - BitVec.ofNat 64 RT_SIGFRAME_SIZE
    let okBounds :=
      decide (frameAddr.toNat + RT_SIGFRAME_TOTAL_BYTES ≤ USER_VA_LIMIT) &&
      decide (frameAddr.toNat ≤ spTop.toNat) &&
      ms.shared.mem.canWrite frameAddr RT_SIGFRAME_TOTAL_BYTES
    if !okBounds then
      -- `force_sigsegv` on unmapped/overflowed signal stack (`arch/arm64/kernel/signal.c:1580`).
      ms' = forceSigsegvState ms ts "unmodeled custom SIGSEGV handler on rt_sigframe setup fault"
    else
      ∃ (sve' : SveState) (siPid siUid : BitVec 32),
        sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        let mem' := writeRtSigFrame ms.shared.mem frameAddr sig sa ts (!fromPriv) siPid siUid
        let lrVal :=
          if (sa.flags &&& SA_RESTORER) != 0#64 then sa.restorer else KERNEL_RT_SIGRETURN_PC
        let regs1 := ((ts.regs.write 0#5 (sig.zeroExtend 64)).write 29#5 nextFrame).write 30#5 lrVal
        let regs' :=
          if (sa.flags &&& SA_SIGINFO) != 0#64 then
            (regs1.write 1#5 frameAddr).write 2#5 (frameAddr + OFF_SF_UC)
          else
            regs1
        let newMask :=
          (ts.sigMask ||| sa.mask |||
            (if (sa.flags &&& SA_NODEFER) == 0#64 then bit else 0#64)) &&&
          ~~~SIG_UNBLOCKABLE_MASK
        let newAltStack := if ts.sigAltStack.autodisarm then {} else ts.sigAltStack
        let newSigActions :=
          if (sa.flags &&& SA_RESETHAND) != 0#64 then
            fun s => if s == sig then { ms.shared.sigActions s with handler := SIG_DFL }
                     else ms.shared.sigActions s
          else
            ms.shared.sigActions
        let ts' : ThreadState :=
          { ts with
            regs := regs'
            sp := frameAddr
            pc := sa.handler
            sigAltStack := newAltStack
            sigMask := newMask
            sigPending := privPending'
            sigTrampolineDepth :=
              if (sa.flags &&& SA_RESTORER) == 0#64 then ts.sigTrampolineDepth + 1
              else ts.sigTrampolineDepth
            exclMon := none
            sve := sve' }
        let threads1 := MtState.invalidateOtherMonitors ms.threads tid ms.shared.mem mem'
        let ms1 : MtState :=
          { ms with
            shared := { ms.shared with
              mem := mem'
              sigActions := newSigActions
              sharedSigPending := sharedPending' }
            threads := threads1 }
        ms' = ms1.setThread tid ts'

/-- `SYS_rt_sigreturn` (`139`, `SYSCALL_DEFINE0(rt_sigreturn)` -> `restore_sigframe` +
    `parse_user_sigframe` + `restore_altstack`, `arch/arm64/kernel/signal.c:1019-1169`).
    Invoked both via direct `SVC #0` with `X8 = 139` and via `MtStep.exec_rt_sigreturn_trampoline`
    at `KERNEL_RT_SIGRETURN_PC`. -/
def MtSigReturnStep (ms : MtState) (tid : Tid) (ts : ThreadState) (ms' : MtState)
    (fromTrampoline : Bool := false) : Prop :=
  let frameAddr := ts.sp
  let mem := ms.shared.mem
  if (frameAddr &&& 15#64) != 0#64 ||
      !decide (frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) ||
      !mem.allPerm (·.r) frameAddr RT_SIGFRAME_SIZE then
    -- `badframe` -> `arm64_notify_segfault` (`SIGSEGV`).
    ms' = forceSigsegvState ms ts "unmodeled custom SIGSEGV handler on rt_sigreturn badframe"
  else if !mem.canRead frameAddr RT_SIGFRAME_SIZE then
    -- Readable permission bits present, but page is `MADV_FREE` lazy-free (`allMetaReadable = false`):
    -- Linux `copy_from_user` succeeds on `MADV_FREE` pages rather than sending `SIGSEGV`; fail closed.
    ms' = ms.setThread tid { ts with status := .Exception "rt_sigreturn frame in lazy-free memory" }
  else
    let pstateRaw := mem.read64 (frameAddr + OFF_SF_MC_PSTATE)
    match decodePstate? pstateRaw with
    | none =>
      ms' = forceSigsegvState ms ts "unmodeled custom SIGSEGV handler on rt_sigreturn badframe"
    | some (ps', dit') =>
      match parseReservedRecs mem ms.shared.cpu (frameAddr + OFF_SF_MC_RESERVED) 256 0 none with
      | .badFrame =>
        ms' = forceSigsegvState ms ts "unmodeled custom SIGSEGV handler on rt_sigreturn badframe"
      | .unmodeled msg =>
        ms' = ms.setThread tid { ts with status := .Exception msg }
      | .ok fpsr' fpcr' vregs' =>
        ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
          let regs' := readRegs31 mem (frameAddr + OFF_SF_MC_REGS)
          let sp'   := mem.read64 (frameAddr + OFF_SF_MC_SP)
          let pc'   := mem.read64 (frameAddr + OFF_SF_MC_PC)
          let mask' := (mem.read64 (frameAddr + OFF_SF_UC_SIGMASK)) &&& ~~~SIG_UNBLOCKABLE_MASK
          let alt'  := restoreAltStack mem (frameAddr + OFF_SF_UC_STACK) sp' ts.sigAltStack
          let ts' : ThreadState :=
            { ts with
              regs := regs'
              vregs := vregs'
              sp := sp'
              pc := pc'
              pstate := ps'
              fpsr := fpsr'
              fpcr := fpcr'
              dit := dit'
              sigAltStack := alt'
              sigMask := mask'
              sigTrampolineDepth :=
                if fromTrampoline then ts.sigTrampolineDepth - 1 else ts.sigTrampolineDepth
              exclMon := none
              sve := sve' }
          ms' = ms.setThread tid ts'

/-- Wakeup of a `FUTEX_WAIT` / `FUTEX_WAIT_BITSET` sleeper upon an unmasked pending standard
    POSIX signal `sig` (`1..31`) (`futex_wait_queue` -> `-ERESTARTSYS`/`-ERESTART_RESTARTBLOCK` ->
    `handle_restart`, `kernel/futex/waitwake.c`, `arch/arm64/kernel/signal.c:1671-1710`).
    Over-approximates Linux restart semantics soundly: always allows returning `-EINTR` (`-4`)
    with `PC += 4`, and when `SA_RESTART` is set on a custom handler for catchable `sig` also
    allows restarting at the `SVC #0` PC with `X0` intact (leaving `sig` pending for delivery). -/
def MtFutexSignalWakeStep (ms : MtState) (tid : Tid) (ts : ThreadState) (sig : BitVec 32)
    (ms' : MtState) : Prop :=
  ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
    let sa := ms.shared.sigActions sig
    let eintrState : MtState :=
      ms.setThread tid
        { ts with
          regs := ts.regs.write 0#5 (-EINTR)
          pc := ts.pc + 4#64
          futexWait := none
          exclMon := none
          sve := sve' }
    let restartState : MtState :=
      ms.setThread tid
        { ts with
          futexWait := none
          exclMon := none
          sve := sve' }
    ms' = eintrState ∨
      (sig ≠ LINUX_SIGKILL ∧ sig ≠ LINUX_SIGSTOP ∧
        ((sa.flags &&& SA_RESTART) != 0#64) = true ∧
        sa.handler ≠ SIG_DFL ∧ sa.handler ≠ SIG_IGN ∧
        ms' = restartState)

/-! ### Monotonic Clock Hook & Reactive Open-Environment Transitions -/

/-- True iff `clk` is `CLOCK_MONOTONIC` (`1`), the sole clock ID served deterministically from
    `SharedLinuxState.monoNs` when logical time is active; `CLOCK_MONOTONIC_RAW` (`4`),
    `CLOCK_MONOTONIC_COARSE` (`6`), and `CLOCK_BOOTTIME` (`7`) remain relational via `evalSvcRel`. -/
def isMonotonicClockId (clk : BitVec 32) : Bool :=
  clk == 1#32

/-- Deterministic `clock_gettime(CLOCK_MONOTONIC, tp)` step reading
    `SharedLinuxState.monoNs = some ns`. -/
def MtClockGettimeStep (ms : MtState) (tid : Tid) (ts : ThreadState) (ns : Nat)
    (ms' : MtState) : Prop :=
  let tp := ts.regs.read 1#5
  if !ms.shared.mem.canWrite tp TIMESPEC_SIZE then
    mtRetVal ms tid ts EFAULT_RET ms'
  else
    ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
      let mem' := ms.shared.mem.writeBytes tp (encodeTimespec (Timespec.ofNs ns))
      let ts' : ThreadState :=
        { ts with
          regs := ts.regs.write 0#5 0#64
          pc := ts.pc + 4#64
          exclMon := none
          sve := sve' }
      let threads1 := MtState.invalidateOtherMonitors ms.threads tid ms.shared.mem mem'
      let ms1 : MtState :=
        { ms with shared := { ms.shared with mem := mem' }, threads := threads1 }
      ms' = ms1.setThread tid ts'

/-- External environment injection transition `MtEnvStep ev ms ms'` for `MtOpenStep.external`:
    - `.extSignal sig none`: queues standard POSIX signal `sig` (`1..31`) onto process-wide
      `sharedSigPending` (coalescing in the 64-bit bitmask) and records `ev` in `ioTrace`.
    - `.extSignal sig (some tid)`: queues standard POSIX signal `sig` (`1..31`) onto live thread
      `tid`'s `sigPending` (coalescing) and records `ev` in `ioTrace`.
    - `.extTick deltaNs`: advances logical monotonic clock `monoNs` by `deltaNs` nanoseconds
      (`none → some deltaNs`, `some ns → some (ns + deltaNs)`) and records `ev` in `ioTrace`.
    - Other `ExtEvent` variants are uninhabited in v1 (output events are never injected; dynamic
      pipe/network inputs plug in when OFD pipes / `NetWorld` land). -/
def MtEnvStep (ev : ExtEvent) (ms ms' : MtState) : Prop :=
  ms.shared.groupExit = none ∧
  match ev with
  | .extSignal sig none =>
    isStdSig sig = true ∧
    ms' = { ms with
      shared := { ms.shared with
        sharedSigPending := ms.shared.sharedSigPending ||| sigMaskBit sig
        ioTrace := ms.shared.ioTrace ++ [ev] } }
  | .extSignal sig (some targetTid) =>
    isStdSig sig = true ∧
    ∃ tts, ms.threads targetTid = some tts ∧ tts.status = .Running ∧
      let ms1 : MtState := { ms with
        shared := { ms.shared with ioTrace := ms.shared.ioTrace ++ [ev] } }
      ms' = ms1.setThread targetTid { tts with sigPending := tts.sigPending ||| sigMaskBit sig }
  | .extTick deltaNs =>
    ms' = { ms with
      shared := { ms.shared with
        monoNs := some (ms.shared.monoNs.getD 0 + deltaNs)
        ioTrace := ms.shared.ioTrace ++ [ev] } }
  | _ => False

/-- Extract newly emitted external output events (`outWrite`, `outExit`) from an internal step
    `ms → ms'`. -/
def mtStepExtOutputs (ms ms' : MtState) : List ExtEvent :=
  let delta := ms'.shared.trace.drop ms.shared.trace.length
  let exit? := if ms.shared.groupExit.isNone then ms'.shared.groupExit else none
  ExtEvent.ofTraceDelta delta exit?

/-- Append `evs` to `ms.shared.ioTrace` (no-op when `evs = []`). -/
def mtAppendIoTrace (ms : MtState) (evs : List ExtEvent) : MtState :=
  if evs.isEmpty then ms
  else { ms with shared := { ms.shared with ioTrace := ms.shared.ioTrace ++ evs } }

end

end Arm64.Process
