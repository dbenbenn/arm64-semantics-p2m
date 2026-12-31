/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Process/MtState.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Process_MtState
public import Definitions.Def_Arm64v101_Linux_State
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi

/-!
# Multi-Threaded Single-Process AArch64 Machine State (`Arm64.Trusted.Process.MtState`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Purpose & Key Exports**: Factors the single-threaded `Arm64.State` cleanly onto the shared
  `AsmCore.Process.MtState` plumbing (`Tid`, `mainTid`, `SharedLinuxState`, `toLinuxOsState`,
  `noOtherLiveThreads`):
  1. `ThreadState`: per-thread architectural registers (`regs`, `vregs`, `sp`, `pc`, `pstate`,
     `tpidrEl0`, `fpsr`, `dit`, `sve`), per-thread exclusive reservation monitor (`ExclMonitor` +
     `exclFails`), per-thread `status`, and per-thread Linux kernel state (`sigAltStack`,
     `sigMask`, `sigPending`, `clearChildTid`, `futexWait`).
  2. `SharedState`: extends `AsmCore.Process.SharedLinuxState` with AArch64 instruction-cache
     coherency state (`icache : BitVec 64 → ICacheState`) and hardware cache-granule geometry
     (`zvaGranule`, `cacheLine : CacheLineSize`).
  3. `MtState`: single-process multi-threaded configuration (`shared`, `threads : Tid → Option ThreadState`)
     with lossless single-thread embedding (`MtState.ofSingle`) and per-thread
     projection (`MtState.toThreadSingle` / `MtState.applyThreadSingle`) so `Arm64.execInstPure`
     and `Syscall.standard` are reused unmodified.
-/

@[expose] public section

namespace Arm64.Process

open Arm64

export AsmCore.Process (Tid mainTid SharedLinuxState)

namespace SharedLinuxState
export AsmCore.Process.SharedLinuxState (ofLinuxOs ofSingle procStatus toLinuxOsState)
end SharedLinuxState

export Arm64 (ExclMonitor)

/-- Per-thread architectural CPU state plus per-thread Linux kernel state.
    All fields except `clearChildTid` and `futexWait` correspond 1-to-1 to
    fields already present in `Arm64.State`. -/
@[ext]
structure ThreadState where
  regs          : RegFile := RegFile.empty
  vregs         : VRegFile := VRegFile.empty
  sp            : BitVec 64 := 0#64
  pc            : BitVec 64 := 0#64
  pstate        : PState := PState.zero
  tpidrEl0      : BitVec 64 := 0#64
  fpsr          : BitVec 32 := 0#32
  fpcr          : BitVec 32 := 0#32
  tbi0          : Bool := false
  dit           : Bool := false
  exclFails     : List Bool := []
  sve           : SveState := {}
  exclMon       : Option ExclMonitor := none
  status        : ExecStatus := .Running
  sigAltStack   : SigAltStack := {}
  sigMask       : BitVec 64 := 0#64
  sigPending    : BitVec 64 := 0#64
  /-- Address registered by `set_tid_address` or `CLONE_CHILD_CLEARTID` to zero on thread exit. -/
  clearChildTid : Option (BitVec 64) := none
  /-- If `some uaddr`, this thread is currently blocked in `FUTEX_WAIT` / `FUTEX_WAIT_BITSET` on `uaddr`. -/
  futexWait     : Option (BitVec 64) := none
  /-- Bitset mask associated with an active `futexWait` (`FUTEX_BITSET_MATCH_ANY` for
      `FUTEX_WAIT`, or the non-zero `val3` mask for `FUTEX_WAIT_BITSET`). -/
  futexBitset        : BitVec 32 := 0xffffffff#32
  /-- Whether an active `futexWait` used `FUTEX_PRIVATE_FLAG` (`true`) or a shared futex key
      (`false`). Linux private and shared futex keys (`FUT_OFF_MMSHARED = 2`) never match. -/
  futexPrivate       : Bool := true
  /-- Number of active kernel-delivered signal frames on this thread whose return address (`X30`)
      was set to `KERNEL_RT_SIGRETURN_PC` (when `SA_RESTORER = 0`). Prevents unmapped user jumps
      outside an active signal delivery from firing `exec_rt_sigreturn_trampoline`. -/
  sigTrampolineDepth : Nat := 0

instance : Inhabited ThreadState := ⟨{}⟩

namespace ThreadState

/-- Construct a `ThreadState` from a single-threaded `Arm64.State`. -/
def ofSingle (s : Arm64.State) : ThreadState where
  regs          := s.regs
  vregs         := s.vregs
  sp            := s.sp
  pc            := s.pc
  pstate        := s.pstate
  tpidrEl0      := s.tpidrEl0
  fpsr          := s.fpsr
  fpcr          := s.fpcr
  tbi0          := s.tbi0
  dit           := s.dit
  exclFails     := s.exclFails
  sve           := s.sve
  exclMon       := s.exclMon
  status        := s.status
  sigAltStack   := s.os.sigAltStack
  sigMask       := s.os.sigMask
  sigPending    := s.os.sigPending
  clearChildTid      := none
  futexWait          := none
  sigTrampolineDepth := 0

/-- True iff this thread is eligible to execute user-space instructions (running and not
    blocked in `FUTEX_WAIT`). -/
def isRunnable (ts : ThreadState) : Bool :=
  ts.status == .Running && ts.futexWait.isNone

/-- Clear the thread's exclusive reservation monitor unconditionally. -/
def clearExclMon (ts : ThreadState) : ThreadState :=
  { ts with exclMon := none }

/-- True iff any byte in `[addr, addr + n)` changed value, permission, or VM metadata
    between `m1` and `m2`. -/
def memChangedOnRange (m1 m2 : Memory) (addr : BitVec 64) : Nat → Bool
  | 0 => false
  | n + 1 =>
    (m1.read8 addr != m2.read8 addr || m1.perm addr != m2.perm addr ||
     m1.vmMeta addr != m2.vmMeta addr) ||
    memChangedOnRange m1 m2 (addr + 1#64) n

/-- Clear `ts.exclMon` iff any byte of the reserved range `[mon.addr, mon.addr + mon.size)`
    changed between `m1` and `m2`. Preserving monitors on disjoint ranges avoids
    under-approximating disjoint-ERG `STXR`/`STXP` commits (`Ws := 0`), while `exclFails`
    nondeterministically covers same-ERG or spurious failures (`Ws := 1`). -/
def invalidateExclMonIfChanged (m1 m2 : Memory) (ts : ThreadState) : ThreadState :=
  { ts with exclMon :=
      match ts.exclMon with
      | none => none
      | some mon => if memChangedOnRange m1 m2 mon.addr mon.size then none else some mon }

end ThreadState

/-- Process-wide state shared by all threads in the address space (`CLONE_VM | CLONE_FS |
    CLONE_FILES | CLONE_SIGHAND | CLONE_THREAD`), extending `AsmCore.Process.SharedLinuxState`
    with AArch64 instruction-cache coherency (`icache`) and the fixed-before-execution hardware
    profile (`cpu : CpuProfile`). -/
@[ext]
structure SharedState extends SharedLinuxState where
  icache : BitVec 64 → ICacheState := fun _ => .synced
  cpu    : CpuProfile := CpuProfile.baseline

instance : Inhabited SharedState := ⟨{}⟩

namespace SharedState

/-- Hardware `DC ZVA` zero-block granule from `sh.cpu`. -/
@[inline] def zvaGranule (sh : SharedState) : CacheLineSize := sh.cpu.zvaGranule

/-- Hardware minimum cache-line granule from `sh.cpu`. -/
@[inline] def cacheLine (sh : SharedState) : CacheLineSize := sh.cpu.cacheLine

/-- Project the process-wide shared state out of a single-threaded `Arm64.State`. -/
def ofSingle (s : Arm64.State) : SharedState where
  toSharedLinuxState := AsmCore.Process.SharedLinuxState.ofSingle s.mem s.os s.status
  icache             := s.icache
  cpu                := s.cpu

end SharedState

/-- Complete single-process, multi-threaded AArch64 Linux machine state. -/
@[ext]
structure MtState where
  shared  : SharedState
  threads : Tid → Option ThreadState

instance : Inhabited MtState := ⟨{ shared := {}, threads := fun _ => none }⟩

namespace MtState

/-- Embed a single-threaded `Arm64.State` as a 1-thread `MtState` with `mainTid = 1`. -/
def ofSingle (s : Arm64.State) : MtState where
  shared  := SharedState.ofSingle s
  threads := fun tid => if tid == mainTid then some (ThreadState.ofSingle s) else none

/-- Process-level execution status compatible with `AsmCore.Process.Machine.statusOf`. -/
def procStatus (ms : MtState) : ExecStatus :=
  ms.shared.procStatus

/-- Reconstruct a `LinuxOsState` for `AsmCore.Process.Machine.osOf` (used by `ProcessOutcome`
    to read `stdout`, `stderr`, `fs`, and `trace` on termination). -/
def toLinuxOsState (ms : MtState) : LinuxOsState :=
  AsmCore.Process.toLinuxOsState ms.shared.toSharedLinuxState ms.threads
    ThreadState.sigAltStack ThreadState.sigMask ThreadState.sigPending

/-- Materialize thread `ts` together with `ms.shared` as a temporary single-threaded
    `Arm64.State`, enabling unmodified reuse of `Arm64.execInstPure` and single-thread syscalls. -/
def toThreadSingle (ms : MtState) (ts : ThreadState) : Arm64.State where
  regs      := ts.regs
  vregs     := ts.vregs
  sp        := ts.sp
  pc        := ts.pc
  pstate    := ts.pstate
  mem       := ms.shared.mem
  tpidrEl0  := ts.tpidrEl0
  fpsr      := ts.fpsr
  fpcr      := ts.fpcr
  tbi0      := ts.tbi0
  dit       := ts.dit
  exclFails  := ts.exclFails
  exclMon    := ts.exclMon
  cpu        := ms.shared.cpu
  sve        := ts.sve
  icache     := ms.shared.icache
  status    := ts.status
  os        := ms.shared.toLinuxOsState ts.sigAltStack ts.sigMask ts.sigPending

/-- Update a single thread entry `tid` in `ms.threads`. -/
def setThread (ms : MtState) (tid : Tid) (ts : ThreadState) : MtState :=
  { ms with threads := fun t => if t == tid then some ts else ms.threads t }

/-- Clear exclusive reservation monitors on threads other than `writerTid` whose reserved
    range changed between `m1` and `m2`. -/
def invalidateOtherMonitors (threads : Tid → Option ThreadState) (writerTid : Tid)
    (m1 m2 : Memory) : Tid → Option ThreadState :=
  fun t =>
    if t == writerTid then threads t
    else (threads t).map (ThreadState.invalidateExclMonIfChanged m1 m2)

/-- Apply the post-state `s'` of a single-threaded instruction or non-threading syscall executed
    by `tid` (which started from `ts`) back into `ms`.
    - Updates `shared` (`mem`, `brk`, `fs`, `trace`, `sigActions`, `physMemAvail`, `rlimits`,
      `totalVm`).
    - Updates thread `tid`'s registers, `pc`, `tpidrEl0`, `sve`, `exclFails`, `status`, and
      per-thread signal state, setting `exclMon := newMon`.
    - When `invalidateOthers` is `true` (any potentially memory-writing instruction or syscall),
      clears the exclusive reservation monitors of other threads `t ≠ tid` whose reserved bytes
      changed between `ms.shared.mem` and `s'.mem`.
    - When `s'.status ≠ .Running`, propagates fatal termination (`.Halted`, `.Signaled`,
      `.Panicked`, `.OutOfMemory`, `.Exception`, `.Exited`) to `shared.groupExit`. -/
def applyThreadSingle (ms : MtState) (tid : Tid) (ts : ThreadState) (s' : Arm64.State)
    (newMon : Option ExclMonitor := s'.exclMon) (invalidateOthers : Bool := false) : MtState :=
  let ts' : ThreadState := {
    regs          := s'.regs
    vregs         := s'.vregs
    sp            := s'.sp
    pc            := s'.pc
    pstate        := s'.pstate
    tpidrEl0      := s'.tpidrEl0
    fpsr          := s'.fpsr
    fpcr          := s'.fpcr
    tbi0          := s'.tbi0
    dit           := s'.dit
    exclFails     := s'.exclFails
    sve           := s'.sve
    exclMon       := newMon
    status        := s'.status
    sigAltStack   := s'.os.sigAltStack
    sigMask       := s'.os.sigMask
    sigPending    := s'.os.sigPending
    clearChildTid      := ts.clearChildTid
    futexWait          := none
    sigTrampolineDepth := ts.sigTrampolineDepth
  }
  let threads1 := fun t => if t == tid then some ts' else ms.threads t
  let threads2 :=
    if invalidateOthers then invalidateOtherMonitors threads1 tid ms.shared.mem s'.mem
    else threads1
  let groupExit' :=
    match s'.status with
    | .Running => ms.shared.groupExit
    | st       => some st
  { ms with
    shared  := { toSharedLinuxState := ms.shared.toSharedLinuxState.updateFromLinuxOs s'.mem s'.os groupExit'
                 icache             := s'.icache
                 cpu                := s'.cpu }
    threads := threads2 }

/-- True iff no thread other than `tid` is currently live (`.Running`). -/
def noOtherLiveThreads (ms : MtState) (tid : Tid) : Prop :=
  AsmCore.Process.noOtherLiveThreads ThreadState.status ms.threads tid

end MtState

end Arm64.Process
