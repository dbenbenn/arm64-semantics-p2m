/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Process/MtSemantics.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_Process_MtState
public import Definitions.Def_Arm64v101_Process_MtSignal
public import Definitions.Def_Arm64v101_Syscalls
public import Definitions.Def_Arm64v101_Linux_Effects
public import Definitions.Def_Arm64v101_AsmCore_Process_Semantics
public import Definitions.Def_Arm64v101_AsmCore_Process_MtSemantics

/-!
# Unified Multi-Threaded Single-Process AArch64 Operational Semantics (`Arm64.Trusted.Process.MtSemantics`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Purpose & Key Exports**:
  1. The single unified interleaving sequentially consistent (SC) operational semantics
     (`MtStep`, `mtStepEffects`, and the `AsmCore.Process` multi-step closures `MtStepU`,
     `MtSteps`, `MtStepReaches`, `MtStepsTrace`, `MtStepReachesTrace`) over `MtState` and
     `Arm64.Program`, reusing `Arm64.execInstPure`, `Arm64.instrMayWriteMem`,
     `CpuProgram.fetchState`, `Arm64.stepEffects`, and `Syscall.standard` unmodified.
  2. Multi-threaded exclusive reservation monitor (`ExclMonitor`) for `LDXR*`/`STXR*`/`LDXP*`/
     `STXP*`/`CLREX` with cross-thread invalidation on memory writes.
  3. Thread-aware Linux AArch64 syscalls (`SYS_clone` delegating to `AsmCore.Syscalls.Kernel.Fork`,
     per-thread `SYS_exit`, whole-process `SYS_exit_group`, per-thread `SYS_gettid`,
     `SYS_set_tid_address`, and blocking/spurious-wake `SYS_futex`
     `FUTEX_WAIT` / `FUTEX_WAIT_BITSET` / `FUTEX_WAKE` / `FUTEX_WAKE_BITSET` /
     `FUTEX_REQUEUE` / `FUTEX_CMP_REQUEUE` / `FUTEX_WAKE_OP`)
     enabled whenever `prog.threading = .multiThread`.
-/

@[expose] public section

namespace Arm64.Process

open Arm64

export Arm64 (
  SYS_CLONE CLONE_VM CLONE_FS CLONE_FILES CLONE_SIGHAND CLONE_THREAD CLONE_SYSVSEM
  CLONE_SETTLS CLONE_PARENT_SETTID CLONE_CHILD_CLEARTID CLONE_DETACHED
  CLONE_THREAD_REQUIRED CLONE_SUPPORTED_MASK
  validUserWrite4Addr partialUserWrite4Addr instrMayWriteMem
)

export AsmCore (
  PID_MAX_LIMIT
  FUTEX_WAIT FUTEX_WAKE FUTEX_REQUEUE FUTEX_CMP_REQUEUE FUTEX_WAKE_OP
  FUTEX_WAIT_BITSET FUTEX_WAKE_BITSET FUTEX_CLOCK_REALTIME
  FUTEX_REQUEUE_PRIVATE FUTEX_CMP_REQUEUE_PRIVATE FUTEX_WAKE_OP_PRIVATE
  FUTEX_WAIT_BITSET_PRIVATE FUTEX_WAKE_BITSET_PRIVATE FUTEX_BITSET_MATCH_ANY
  FUTEX_OP_SET FUTEX_OP_ADD FUTEX_OP_OR FUTEX_OP_ANDN FUTEX_OP_XOR FUTEX_OP_OPARG_SHIFT
  FUTEX_OP_CMP_EQ FUTEX_OP_CMP_NE FUTEX_OP_CMP_LT FUTEX_OP_CMP_LE FUTEX_OP_CMP_GT FUTEX_OP_CMP_GE
)

/-! ## Exclusive-Monitor Instruction Stepping -/

/-- Apply a post-state `s'` produced by `Arm64.execInst` on thread `tid` (`ts`) back into `ms`,
    preserving `s'.exclMon` (updated directly by `execInstPure` for `LDXR`/`LDXP`/`STXR`/`STXP`,
    `CLREX`, and same-thread stores) and triggering cross-thread monitor invalidation when `inst`
    may have written shared memory. -/
def applyThreadExec (ms : MtState) (tid : Tid) (ts : ThreadState) (inst : Instr)
    (s' : Arm64.State) : MtState :=
  let didWrite :=
    match inst with
    | .stxr .. | .stxp .. =>
      s'.status == .Running && ts.exclMon.isSome && !ts.exclFails.headD false
    | _ => instrMayWriteMem inst
  ms.applyThreadSingle tid ts s' s'.exclMon didWrite

/-- Execute one deterministic non-`SVC #0` AArch64 instruction on thread `tid` (currently `ts`),
    reusing `Arm64.execInstPure` directly together with `applyThreadExec`. -/
def execThreadPure (ms : MtState) (tid : Tid) (ts : ThreadState) (inst : Instr) : MtState :=
  applyThreadExec ms tid ts inst (execInstPure inst (ms.toThreadSingle ts))

/-! ## Multi-Threaded Syscall Transitions -/

/-- Perform a thread-aware `SYS_clone` (`220`) step on `(ms, tid, ts)` producing `ms'`.
    Models Linux AArch64 `clone(flags, child_stack, ptid, tls, ctid)` for single-process threads
    (`CLONE_VM | CLONE_FS | CLONE_FILES | CLONE_SIGHAND | CLONE_THREAD`), delegating flag
    validation, existential TID allocation, and `CLONE_PARENT_SETTID` `put_user` checks to
    `AsmCore.Syscalls.Kernel.Fork`. -/
def MtCloneStep (ms : MtState) (tid : Tid) (ts : ThreadState) (ms' : MtState) : Prop :=
  let s := ms.toThreadSingle ts
  let flags      := s.readReg64 Reg.x0
  let childStack := s.readReg64 Reg.x1
  let ptidAddr   := s.readReg64 Reg.x2
  let tlsAddr    := s.readReg64 Reg.x3
  let ctidAddr   := s.readReg64 Reg.x4
  if cloneFlagsUnsupported flags then
    -- Process creation (`fork`) and unmodeled clone flags fail closed.
    ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception "unmodeled clone flags")) none false
  else
    ∃ sveParent' : SveState, sveParent'.vlLen = ts.sve.vlLen ∧ sveParent'.pendingMovprfx = none ∧
    let setTls  := (flags &&& CLONE_SETTLS) != 0#64
    let clrCtid := (flags &&& CLONE_CHILD_CLEARTID) != 0#64
    cloneAllocAndPtid USER_VA_LIMIT mainTid flags ptidAddr ms.shared.mem
      (fun childTid => ∀ ts', ms.threads childTid = some ts' → ts'.status ≠ .Running)
      (fun err =>
        ms' = ms.setThread tid
          { ts with regs := ts.regs.write 0#5 err, pc := ts.pc + 4#64, exclMon := none, sve := sveParent' })
      (ms' = ms.applyThreadSingle tid ts
        (s.setStatus (.Exception "unmodeled partial-fault 4-byte user write")) none false)
      (fun childTid didWrite mem1 =>
        ∃ (childExclFails : List Bool) (sveChild' : SveState),
          sveChild'.vlLen = ts.sve.vlLen ∧ sveChild'.pendingMovprfx = none ∧
          let parentTs : ThreadState := {
            ts with
            regs := ts.regs.write 0#5 (BitVec.ofNat 64 childTid)
            pc := ts.pc + 4#64
            exclMon := none
            sve := sveParent'
          }
          let childTs : ThreadState := {
            ts with
            regs := ts.regs.write 0#5 0#64
            sp := if childStack == 0#64 then ts.sp else childStack
            pc := ts.pc + 4#64
            tpidrEl0 := if setTls then tlsAddr else ts.tpidrEl0
            exclFails := childExclFails
            sve := sveChild'
            exclMon := none
            status := .Running
            sigAltStack := {}
            sigPending := 0#64
            sigTrampolineDepth := 0
            clearChildTid := if clrCtid && ctidAddr != 0#64 then some ctidAddr else none
            futexWait := none
          }
          let threadsBase :=
            if didWrite then MtState.invalidateOtherMonitors ms.threads tid ms.shared.mem mem1
            else ms.threads
          let threads' := fun t =>
            if t == childTid then some childTs
            else if t == tid then some parentTs
            else threadsBase t
          ms' = {
            shared := { ms.shared with mem := mem1 }
            threads := threads'
          })

/-- Perform a thread-aware `SYS_exit` (`93`) step: terminates only the calling thread `tid`,
    terminating the whole process (`groupExit := some (.Exited code)`) iff no other thread remains
    live. When another thread remains live (matching Linux `kernel/fork.c:mm_release`
    `mm->mm_users > 1`), clears `*clearChildTid := 0` if registered and writable (failing closed
    on page-straddling partial-fault 4-byte `put_user`). -/
def MtExitThreadStep (ms : MtState) (tid : Tid) (ts : ThreadState) (ms' : MtState) : Prop :=
  let s := ms.toThreadSingle ts
  let code := s.readReg64 Reg.x0 &&& 0xff#64
  ∃ (isLast : Bool) (sve' : SveState),
    sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
    (isLast = true ↔ ms.noOtherLiveThreads tid) ∧
    if !isLast && (match ts.clearChildTid with
        | some ctid => !validUserWrite4Addr ms.shared.mem ctid && partialUserWrite4Addr ms.shared.mem ctid
        | none => false) then
      ms' = ms.applyThreadSingle tid ts
        (s.setStatus (.Exception "unmodeled partial-fault 4-byte user write")) none false
    else
      let (mem', didClear) :=
        if isLast then (ms.shared.mem, false)
        else
          match ts.clearChildTid with
          | some ctid =>
            if validUserWrite4Addr ms.shared.mem ctid then
              (ms.shared.mem.writeBytes ctid (leBytes32 0#32), true)
            else
              (ms.shared.mem, false)
          | none => (ms.shared.mem, false)
      let ts' : ThreadState := { ts with status := .Exited code, exclMon := none, futexWait := none, sve := sve' }
      let threadsBase :=
        if didClear then MtState.invalidateOtherMonitors ms.threads tid ms.shared.mem mem'
        else ms.threads
      -- `kernel/fork.c:1490-1501` (`mm_release`): when `mm_users > 1` and `clear_child_tid != NULL`,
      -- runs `do_futex(clear_child_tid, FUTEX_WAKE, 1, NULL, NULL, 0, 0)` (shared wake, even if
      -- `put_user` faulted). Propagates `futexKeyCheck` traps fail-closed (e.g. read-only shared page).
      let ctidWakeCheck : FsResolve Bool :=
        if isLast then .ok false
        else
          match ts.clearChildTid with
          | some ctid =>
            match futexKeyCheck USER_VA_LIMIT mem' ctid false false with
            | .ok () => .ok true
            | .errno _ => .ok false
            | .trap msg => .trap msg
          | none => .ok false
      match ctidWakeCheck with
      | .trap msg =>
        ms' = {
          ms with
          shared := { ms.shared with mem := mem', groupExit := some (.Exception msg) }
          threads := fun t => if t == tid then some { ts' with status := .Exception msg } else threadsBase t
        }
      | .ok false | .errno _ =>
        let threads' := fun t => if t == tid then some ts' else threadsBase t
        ms' = {
          ms with
          shared := {
            ms.shared with
            mem := mem'
            groupExit := if isLast then some (.Exited code) else ms.shared.groupExit
          }
          threads := threads'
        }
      | .ok true =>
        ∃ (woken : List Tid) (wokenSves : Tid → SveState),
          woken.Nodup ∧
          woken.length ≤ 1 ∧
          (∀ wt ∈ woken, wt ≠ tid ∧ ∃ wts, ms.threads wt = some wts ∧ wts.status = .Running ∧
            wts.futexWait = ts.clearChildTid ∧ wts.futexPrivate = false ∧
            (wokenSves wt).vlLen = wts.sve.vlLen ∧ (wokenSves wt).pendingMovprfx = none) ∧
          let threads' := fun t =>
            if t == tid then some ts'
            else if t ∈ woken then
              (threadsBase t).map fun wts =>
                { wts with regs := wts.regs.write 0#5 0#64, pc := wts.pc + 4#64, futexWait := none, exclMon := none, sve := wokenSves t }
            else threadsBase t
          ms' = {
            ms with
            shared := {
              ms.shared with
              mem := mem'
              groupExit := if isLast then some (.Exited code) else ms.shared.groupExit
            }
            threads := threads'
          }

/-- Perform a whole-process `SYS_exit_group` (`94`) step: immediately terminates the process
    with `code = x0 &&& 0xff#64`. -/
def MtExitGroupStep (ms : MtState) (tid : Tid) (ts : ThreadState) (ms' : MtState) : Prop :=
  let code := (ms.toThreadSingle ts).readReg64 Reg.x0 &&& 0xff#64
  ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
    let ts' : ThreadState := { ts with status := .Exited code, exclMon := none, futexWait := none, sve := sve' }
    ms' = {
      ms with
      shared := {
        ms.shared with
        groupExit := some (.Exited code)
      }
      threads := fun t => if t == tid then some ts' else ms.threads t
    }

/-- Perform a thread-aware `SYS_futex` (`98`) step supporting all non-PI Linux `7.3` futex
    operations (`kernel/futex/syscalls.c:108-211`, `waitwake.c:178-361,701-755`,
    `requeue.c:390-707`):
    - `FUTEX_WAIT[_PRIVATE]` and `FUTEX_WAIT_BITSET[_PRIVATE]` (with optional `FUTEX_CLOCK_REALTIME`
      on `WAIT_BITSET`, `timeout = 0`, and arbitrary non-zero 32-bit bitset `val3`):
      `[INTENTIONAL_SCOPE]` fails closed if `timeout` (`X3`) is non-null (`SYSCALL_DEFINE6(futex)`
      parses `utime` before `do_futex`). `val3 = 0` on `WAIT_BITSET` returns `-EINVAL` before
      `uaddr` validation per `__futex_wait`. Otherwise validates alignment & read permission,
      returns `-EAGAIN` if `*uaddr ≠ val`, or blocks thread `tid` with `futexWait := some uaddr`
      and `futexBitset := waitBitset`.
    - `FUTEX_WAKE[_PRIVATE]` and `FUTEX_WAKE_BITSET[_PRIVATE]`: `val3 = 0` on `WAKE_BITSET`
      returns `-EINVAL` before `uaddr` validation (`waitwake.c:185`). Validates `uaddr` via
      `futexKeyCheck` (`get_futex_key(..., FUTEX_READ)`), wakes a duplicate-free list `woken` of
      up to `maxWake` waiters on `uaddr` whose `futexBitset` overlaps `wakeBitset`
      (`(wts.futexBitset &&& wakeBitset) ≠ 0`), and returns `woken.length`.
    - `FUTEX_REQUEUE[_PRIVATE]` and `FUTEX_CMP_REQUEUE[_PRIVATE]`: validates `nr_wake ≥ 0` and
      `nr_requeue ≥ 0` (`X2`, `X3` as signed 32-bit `int`, `-EINVAL` if negative), validates both
      `uaddr` and `uaddr2` (`X4`) via `futexKeyCheck(..., FUTEX_READ)`, checks `*uaddr == val3`
      (`-EFAULT`/`-EAGAIN`) for `FUTEX_CMP_REQUEUE`, wakes up to `nr_wake` waiters on `uaddr`,
      requeues up to `nr_requeue` remaining waiters from `uaddr` to `uaddr2` (preserving
      `futexBitset`, only when `woken.length = nr_wake`), and returns `woken.length + requeued.length`.
    - `FUTEX_WAKE_OP[_PRIVATE]`: validates `uaddr` (`FUTEX_READ`) and `uaddr2` (`FUTEX_WRITE`) via
      `futexKeyCheck`, decodes `val3` via `futexWakeOpDecode`, atomically applies `SET`/`ADD`/`OR`/
      `ANDN`/`XOR` to `*uaddr2` (returning `-ENOSYS` on unknown `op` before touching `*uaddr2`,
      `-EFAULT` on unreadable/unwritable `*uaddr2`, and invalidating other threads' `ExclMonitor`s),
      evaluates the signed 32-bit comparison (`EQ`/`NE`/`LT`/`LE`/`GT`/`GE`, returning `-ENOSYS`
      after updating `*uaddr2` on unknown `cmp`), wakes up to `max 1 nr_wake` waiters on `uaddr`
      and (when the comparison holds) up to `max 1 nr_wake2` disjoint waiters on `uaddr2`, and
      returns `woken1.length + woken2.length`. -/
def MtFutexStep (ms : MtState) (tid : Tid) (ts : ThreadState) (ms' : MtState) : Prop :=
  let s := ms.toThreadSingle ts
  let uaddr        := s.readReg64 Reg.x0
  let op           := (s.readReg64 Reg.x1).truncate 32
  let val          := (s.readReg64 Reg.x2).truncate 32
  let timeout      := s.readReg64 Reg.x3
  let val2         := timeout.truncate 32
  let uaddr2       := s.readReg64 Reg.x4
  let val3         := (s.readReg64 Reg.x5).truncate 32
  let isPrivate    := (op &&& FUTEX_PRIVATE_FLAG) != 0#32
  let cmd          := op &&& 0xffffff7f#32
  let isWaitBitset := (cmd &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET
  let isWakeBitset := cmd == FUTEX_WAKE_BITSET
  let isCmpRequeue := cmd == FUTEX_CMP_REQUEUE
  if cmd == FUTEX_WAIT || isWaitBitset then
    if timeout != 0#64 then
      ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception "unmodeled futex wait timeout")) none false
    else
      ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
      if isWaitBitset && val3 == 0#32 then
        ms' = ms.setThread tid { ts with regs := ts.regs.write 0#5 (-EINVAL), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
      else
        match futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr isPrivate false with
        | .errno e =>
          ms' = ms.setThread tid { ts with regs := ts.regs.write 0#5 (-e), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
        | .trap msg =>
          ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception msg)) none false
        | .ok () =>
          if !ms.shared.mem.allPerm (·.r) uaddr 4 then
            ms' = ms.setThread tid { ts with regs := ts.regs.write 0#5 EFAULT_RET, pc := ts.pc + 4#64, exclMon := none, sve := sve' }
          else if !ms.shared.mem.canRead uaddr 4 then
            ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception "unmodeled futex wait on lazy-free page")) none false
          else if ms.shared.mem.read32 uaddr != val then
            ms' = ms.setThread tid { ts with regs := ts.regs.write 0#5 (-EAGAIN), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
          else
            let waitBitset := if isWaitBitset then val3 else FUTEX_BITSET_MATCH_ANY
            -- Block in `FUTEX_WAIT` / `FUTEX_WAIT_BITSET` (`pc` stays at `SVC #0` until woken, then advances `+ 4` with `X0 := 0`).
            ms' = ms.setThread tid { ts with futexWait := some uaddr, futexBitset := waitBitset, futexPrivate := isPrivate, exclMon := none, sve := sve' }
  else if cmd == FUTEX_WAKE || isWakeBitset then
    ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
    if isWakeBitset && val3 == 0#32 then
      ms' = ms.setThread tid { ts with regs := ts.regs.write 0#5 (-EINVAL), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
    else
      match futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr isPrivate false with
      | .errno e =>
        ms' = ms.setThread tid { ts with regs := ts.regs.write 0#5 (-e), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
      | .trap msg =>
        ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception msg)) none false
      | .ok () =>
        let wakeBitset := if isWakeBitset then val3 else FUTEX_BITSET_MATCH_ANY
        -- Linux `futex_wake` (`kernel/futex/waitwake.c:195,218-220`) without `FLAGS_STRICT`
        -- checks `if (++ret >= nr_wake) break;` after waking, so `val ≤ 0` wakes up to 1 waiter.
        let maxWake : Nat := if val.toInt ≤ 0 then 1 else val.toNat
        ∃ (woken : List Tid) (wokenSves : Tid → SveState),
          woken.Nodup ∧
          woken.length ≤ maxWake ∧
          (∀ wt ∈ woken, ∃ wts, ms.threads wt = some wts ∧ wts.status = .Running ∧
            wts.futexWait = some uaddr ∧ wts.futexPrivate = isPrivate ∧
            (wts.futexBitset &&& wakeBitset) ≠ 0#32 ∧
            (wokenSves wt).vlLen = wts.sve.vlLen ∧ (wokenSves wt).pendingMovprfx = none) ∧
          let parentTs := { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 woken.length), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
          let threads' := fun t =>
            if t == tid then some parentTs
            else if t ∈ woken then
              (ms.threads t).map fun wts =>
                { wts with regs := wts.regs.write 0#5 0#64, pc := wts.pc + 4#64, futexWait := none, exclMon := none, sve := wokenSves t }
            else ms.threads t
          ms' = { ms with threads := threads' }
  else if cmd == FUTEX_REQUEUE || isCmpRequeue then
    ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
    if val.slt 0#32 || val2.slt 0#32 then
      ms' = ms.setThread tid { ts with regs := ts.regs.write 0#5 (-EINVAL), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
    else
      match futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr isPrivate false with
      | .errno e =>
        ms' = ms.setThread tid { ts with regs := ts.regs.write 0#5 (-e), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
      | .trap msg =>
        ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception msg)) none false
      | .ok () =>
        match futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr2 isPrivate false with
        | .errno e =>
          ms' = ms.setThread tid { ts with regs := ts.regs.write 0#5 (-e), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
        | .trap msg =>
          ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception msg)) none false
        | .ok () =>
          if isCmpRequeue && !ms.shared.mem.allPerm (·.r) uaddr 4 then
            ms' = ms.setThread tid { ts with regs := ts.regs.write 0#5 EFAULT_RET, pc := ts.pc + 4#64, exclMon := none, sve := sve' }
          else if isCmpRequeue && !ms.shared.mem.canRead uaddr 4 then
            ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception "unmodeled futex cmp_requeue on lazy-free page")) none false
          else if isCmpRequeue && ms.shared.mem.read32 uaddr != val3 then
            ms' = ms.setThread tid { ts with regs := ts.regs.write 0#5 (-EAGAIN), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
          else
            let maxWake : Nat := val.toNat
            let maxRequeue : Nat := val2.toNat
            ∃ (woken requeued : List Tid) (wokenSves : Tid → SveState),
              woken.Nodup ∧ requeued.Nodup ∧
              (∀ rt ∈ requeued, rt ∉ woken) ∧
              woken.length ≤ maxWake ∧ requeued.length ≤ maxRequeue ∧
              (requeued = [] ∨ woken.length = maxWake) ∧
              (∀ wt ∈ woken, ∃ wts, ms.threads wt = some wts ∧ wts.status = .Running ∧
                wts.futexWait = some uaddr ∧ wts.futexPrivate = isPrivate ∧
                (wokenSves wt).vlLen = wts.sve.vlLen ∧
                (wokenSves wt).pendingMovprfx = none) ∧
              (∀ rt ∈ requeued, ∃ rts, ms.threads rt = some rts ∧ rts.status = .Running ∧
                rts.futexWait = some uaddr ∧ rts.futexPrivate = isPrivate) ∧
              let parentTs := { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 (woken.length + requeued.length)), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
              let threads' := fun t =>
                if t == tid then some parentTs
                else if t ∈ woken then
                  (ms.threads t).map fun wts =>
                    { wts with regs := wts.regs.write 0#5 0#64, pc := wts.pc + 4#64, futexWait := none, exclMon := none, sve := wokenSves t }
                else if t ∈ requeued then
                  (ms.threads t).map fun rts => { rts with futexWait := some uaddr2 }
                else ms.threads t
              ms' = { ms with threads := threads' }
  else if cmd == FUTEX_WAKE_OP then
    ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
    match futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr isPrivate false with
    | .errno e =>
      ms' = ms.setThread tid { ts with regs := ts.regs.write 0#5 (-e), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
    | .trap msg =>
      ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception msg)) none false
    | .ok () =>
      match futexKeyCheck USER_VA_LIMIT ms.shared.mem uaddr2 isPrivate true with
      | .errno e =>
        ms' = ms.setThread tid { ts with regs := ts.regs.write 0#5 (-e), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
      | .trap msg =>
        ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception msg)) none false
      | .ok () =>
        let (opCode, cmpCode, oparg, cmparg) := futexWakeOpDecode val3
        match futexWakeOpCompute opCode 0#32 oparg with
        | none =>
          ms' = ms.setThread tid { ts with regs := ts.regs.write 0#5 (-ENOSYS), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
        | some _ =>
          if !ms.shared.mem.allPerm (·.r) uaddr2 4 || !ms.shared.mem.canWrite uaddr2 4 then
            ms' = ms.setThread tid { ts with regs := ts.regs.write 0#5 EFAULT_RET, pc := ts.pc + 4#64, exclMon := none, sve := sve' }
          else if !ms.shared.mem.canRead uaddr2 4 then
            ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception "unmodeled futex wake_op on lazy-free page")) none false
          else
            let oldVal := ms.shared.mem.read32 uaddr2
            let newVal := (futexWakeOpCompute opCode oldVal oparg).getD oldVal
            let mem1 := ms.shared.mem.writeBytes uaddr2 (leBytes32 newVal)
            let threadsBase := MtState.invalidateOtherMonitors ms.threads tid ms.shared.mem mem1
            match futexWakeOpCmp cmpCode oldVal cmparg with
            | none =>
              let parentTs := { ts with regs := ts.regs.write 0#5 (-ENOSYS), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
              ms' = { shared := { ms.shared with mem := mem1 },
                      threads := fun t => if t == tid then some parentTs else threadsBase t }
            | some doWake2 =>
              let maxWake1 : Nat := if val.toInt ≤ 0 then 1 else val.toNat
              let maxWake2 : Nat := if !doWake2 then 0 else if val2.toInt ≤ 0 then 1 else val2.toNat
              ∃ (woken1 woken2 : List Tid) (wokenSves : Tid → SveState),
                woken1.Nodup ∧ woken2.Nodup ∧
                (∀ wt ∈ woken2, wt ∉ woken1) ∧
                woken1.length ≤ maxWake1 ∧ woken2.length ≤ maxWake2 ∧
                (∀ wt ∈ woken1, ∃ wts, ms.threads wt = some wts ∧ wts.status = .Running ∧
                  wts.futexWait = some uaddr ∧ wts.futexPrivate = isPrivate ∧
                  (wokenSves wt).vlLen = wts.sve.vlLen ∧
                  (wokenSves wt).pendingMovprfx = none) ∧
                (∀ wt ∈ woken2, ∃ wts, ms.threads wt = some wts ∧ wts.status = .Running ∧
                  wts.futexWait = some uaddr2 ∧ wts.futexPrivate = isPrivate ∧
                  (wokenSves wt).vlLen = wts.sve.vlLen ∧
                  (wokenSves wt).pendingMovprfx = none) ∧
                let parentTs := { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 (woken1.length + woken2.length)), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
                let threads' := fun t =>
                  if t == tid then some parentTs
                  else if t ∈ woken1 ∨ t ∈ woken2 then
                    (ms.threads t).map fun wts =>
                      { wts with regs := wts.regs.write 0#5 0#64, pc := wts.pc + 4#64, futexWait := none, exclMon := none, sve := wokenSves t }
                  else threadsBase t
                ms' = { shared := { ms.shared with mem := mem1 }, threads := threads' }
  else
    ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception "unmodeled futex op")) none false

/-- Thread-aware `SVC #0` transition relation for thread `tid` under `prog : Arm64.Program`.
    When `prog.threading = .multiThread` (`Program.pureMem` / `Program.linux`), handles threading
    and multi-threaded signal/clock syscalls (`clone`, `exit`, `exit_group`, `gettid`,
    `set_tid_address`, `futex`, `tgkill`, `rt_sigprocmask`, `rt_sigreturn`, ignored-disposition
    `rt_sigaction` flushes, and `CLOCK_MONOTONIC` `clock_gettime` when `monoNs.isSome`) natively on
    `MtState` (with AArch64 Linux syscall SVE ABI havoc matching `evalSvcRel`), fails closed on
    multi-threaded `tkill`, and delegates all other Linux syscalls (`write`, `read`, `mmap`, `brk`,
    `openat`, `getrandom`, relational `clock_gettime`, ...) directly to `prog.svc` via
    `toThreadSingle` / `applyThreadSingle`.
    When `prog.threading = .singleThread` (restricted minimal bundles such as `Program.noSyscalls`
    or `Program.stdioCli`), delegates every `SVC #0` directly to `evalSvcRel prog.svc`. -/
def MtSvcStep (prog : Arm64.Program) (ms : MtState) (tid : Tid) (ts : ThreadState) (ms' : MtState) : Prop :=
  let s := ms.toThreadSingle ts
  let nr := s.readReg64 Reg.x8
  match prog.threading with
  | .multiThread =>
    if nr == SYS_CLONE then
      MtCloneStep ms tid ts ms'
    else if nr == SYS_EXIT then
      MtExitThreadStep ms tid ts ms'
    else if nr == SYS_EXIT_GROUP then
      MtExitGroupStep ms tid ts ms'
    else if nr == SYS_GETTID then
      ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        let ts' := { ts with regs := ts.regs.write 0#5 (BitVec.ofNat 64 tid), pc := ts.pc + 4#64, exclMon := none, sve := sve' }
        ms' = ms.setThread tid ts'
    else if nr == SYS_SET_TID_ADDRESS then
      let tidptr := s.readReg64 Reg.x0
      ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        let ts' := { ts with
          regs := ts.regs.write 0#5 (BitVec.ofNat 64 tid)
          pc := ts.pc + 4#64
          clearChildTid := if tidptr == 0#64 then none else some tidptr
          exclMon := none
          sve := sve' }
        ms' = ms.setThread tid ts'
    else if nr == SYS_FUTEX then
      MtFutexStep ms tid ts ms'
    else if nr == SYS_TGKILL then
      MtTgkillStep prog ms tid ts ms'
    else if nr == SYS_RT_SIGPROCMASK then
      MtRtSigprocmaskStep prog ms tid ts ms'
    else if nr == SYS_RT_SIGRETURN then
      MtSigReturnStep ms tid ts ms'
    else if nr == SYS_RT_SIGACTION && isMtRtSigactionFlush s then
      MtRtSigactionFlushStep prog ms tid ts ms'
    else if nr == SYS_CLOCK_GETTIME && ms.shared.monoNs.isSome &&
        isMonotonicClockId ((ts.regs.read 0#5).truncate 32) then
      MtClockGettimeStep ms tid ts (ms.shared.monoNs.getD 0) ms'
    else if nr == SYS_TKILL then
      (tid = mainTid ∧ ms.noOtherLiveThreads mainTid ∧
        ∃ s', evalSvcRel prog.svc s s' ∧
          ms' = ms.applyThreadSingle tid ts s' none true) ∨
      (¬(tid = mainTid ∧ ms.noOtherLiveThreads mainTid) ∧
        ms' = ms.applyThreadSingle tid ts
          (s.setStatus (.Exception "unmodeled tkill in multi-threaded state")) none false)
    else
      ∃ s', evalSvcRel prog.svc s s' ∧
        ms' = ms.applyThreadSingle tid ts s' none true
  | .singleThread =>
    ∃ s', evalSvcRel prog.svc s s' ∧
      ms' = ms.applyThreadSingle tid ts s' none true

/-- Labeled interleaving small-step operational semantics `MtStep prog ms tid ms'`:
    process is not yet group-exited, thread `tid` is scheduled, and takes one atomic step. -/
inductive MtStep (prog : Arm64.Program) : MtState → Tid → MtState → Prop where
  /-- Execute one non-`SVC #0` instruction fetched from synced executable shared memory via
      `Arm64.execInst` (`ExecResult.Rel`). -/
  | exec {ms : MtState} {tid : Tid} {ts : ThreadState} {inst : Instr} {s' : Arm64.State}
      (h_proc : ms.shared.groupExit = none)
      (h_tid : ms.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_awake : ts.futexWait = none)
      (h_fetch : prog.fetchState (ms.toThreadSingle ts) = some inst)
      (h_not_svc : inst ≠ .system false 0#16)
      (h_exec : (execInst inst (ms.toThreadSingle ts)).Rel s') :
      MtStep prog ms tid (applyThreadExec ms tid ts inst s')
  /-- Execute one supervisor call `SVC #0` on thread `tid` when no `MOVPRFX` is pending. -/
  | exec_svc {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
      (h_proc : ms.shared.groupExit = none)
      (h_tid : ms.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_awake : ts.futexWait = none)
      (h_fetch : prog.fetchState (ms.toThreadSingle ts) = some (.system false 0#16))
      (h_no_mp : ts.sve.pendingMovprfx = none)
      (h_svc : MtSvcStep prog ms tid ts ms') :
      MtStep prog ms tid ms'
  /-- Fail closed if `SVC #0` immediately follows an SVE `MOVPRFX` on thread `tid`. -/
  | exec_svc_movprfx {ms : MtState} {tid : Tid} {ts : ThreadState}
      (h_proc : ms.shared.groupExit = none)
      (h_tid : ms.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_awake : ts.futexWait = none)
      (h_fetch : prog.fetchState (ms.toThreadSingle ts) = some (.system false 0#16))
      (h_mp : ts.sve.pendingMovprfx.isSome = true) :
      MtStep prog ms tid (ms.applyThreadSingle tid ts
        ((ms.toThreadSingle ts).setStatus (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX")) ts.exclMon false)
  /-- Halt process when a runnable thread fetches an unmapped/non-exec/unsynced/undecodable PC
      (excluding an active `KERNEL_RT_SIGRETURN_PC` trampoline when `prog.threading = .multiThread`). -/
  | halt_unmapped {ms : MtState} {tid : Tid} {ts : ThreadState}
      (h_proc : ms.shared.groupExit = none)
      (h_tid : ms.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_awake : ts.futexWait = none)
      (h_not_sigret : prog.threading = .multiThread → ts.sigTrampolineDepth > 0 → ts.pc ≠ KERNEL_RT_SIGRETURN_PC)
      (h_fetch : prog.fetchState (ms.toThreadSingle ts) = none) :
      MtStep prog ms tid (ms.applyThreadSingle tid ts { ms.toThreadSingle ts with status := .Halted } ts.exclMon false)
  /-- Asynchronous delivery of a pending unmasked standard POSIX signal `sig` (`1..31`, from
      either per-thread `ts.sigPending` or process-wide `ms.shared.sharedSigPending`) to an awake
      runnable thread (`arch/arm64/kernel/signal.c:1277-1581`). -/
  | deliver_sig {ms ms' : MtState} {tid : Tid} {ts : ThreadState} {sig : BitVec 32}
      (h_threads : prog.threading = .multiThread)
      (h_proc : ms.shared.groupExit = none)
      (h_tid : ms.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_awake : ts.futexWait = none)
      (h_no_mp : ts.sve.pendingMovprfx = none)
      (h_sig : isDeliverableSig ms ts sig = true)
      (h_deliver : MtDeliverSigStep ms tid ts sig ms') :
      MtStep prog ms tid ms'
  /-- Execute the kernel vDSO `__kernel_rt_sigreturn` trampoline (`mov x8, #139; svc #0`,
      `arch/arm64/kernel/vdso/sigreturn.S:71-78`) when a signal handler returns to
      `KERNEL_RT_SIGRETURN_PC` (installed in `X30` when `SA_RESTORER = 0`). -/
  | exec_rt_sigreturn_trampoline {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
      (h_threads : prog.threading = .multiThread)
      (h_proc : ms.shared.groupExit = none)
      (h_tid : ms.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_awake : ts.futexWait = none)
      (h_depth : ts.sigTrampolineDepth > 0)
      (h_pc : ts.pc = KERNEL_RT_SIGRETURN_PC)
      (h_sigret : MtSigReturnStep ms tid ts ms' true) :
      MtStep prog ms tid ms'
  /-- Wake a `FUTEX_WAIT` / `FUTEX_WAIT_BITSET` sleeper upon an unmasked pending standard POSIX
      signal `sig` (`1..31`), returning `-EINTR` or (when `SA_RESTART` is set on a custom handler)
      restarting at the `SVC #0` PC. -/
  | futex_signal_wake {ms ms' : MtState} {tid : Tid} {ts : ThreadState} {uaddr : BitVec 64}
      {sig : BitVec 32}
      (h_threads : prog.threading = .multiThread)
      (h_proc : ms.shared.groupExit = none)
      (h_tid : ms.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_wait : ts.futexWait = some uaddr)
      (h_sig : isDeliverableSig ms ts sig = true)
      (h_wake : MtFutexSignalWakeStep ms tid ts sig ms') :
      MtStep prog ms tid ms'
  /-- Spurious `FUTEX_WAIT` wakeup (permitted by Linux `futex(2)` at any point while blocked):
      returns `0` to thread `tid`, advances `PC += 4`, and applies syscall SVE ABI havoc. -/
  | futex_spurious_wake {ms : MtState} {tid : Tid} {ts : ThreadState} {uaddr : BitVec 64}
      {sve' : SveState}
      (h_proc : ms.shared.groupExit = none)
      (h_tid : ms.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_wait : ts.futexWait = some uaddr)
      (h_sve : sve'.vlLen = ts.sve.vlLen)
      (h_sve_mp : sve'.pendingMovprfx = none) :
      MtStep prog ms tid (ms.setThread tid { ts with
        regs := ts.regs.write 0#5 0#64
        pc := ts.pc + 4#64
        futexWait := none
        exclMon := none
        sve := sve' })
  /-- Deadlock stutter when no thread is runnable and at least one live thread is blocked in
      `FUTEX_WAIT`: models the real Linux behavior where a deadlocked futex waiter may sleep
      forever rather than receiving a spurious wakeup, preventing `MtStepReaches` from proving
      termination of deadlocking programs. -/
  | futex_deadlock_stutter {ms : MtState} {tid : Tid} {ts : ThreadState} {uaddr : BitVec 64}
      (h_proc : ms.shared.groupExit = none)
      (h_tid : ms.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_wait : ts.futexWait = some uaddr)
      (h_none_runnable : ∀ t ts', ms.threads t = some ts' → ts'.isRunnable = false)
      (h_no_sig : prog.threading = .multiThread →
        ∀ t ts', ms.threads t = some ts' → hasDeliverableSig ms ts' = false) :
      MtStep prog ms tid ms

/-- Detect whether a transition `(ms, tid, ms')` with an awake thread `ts` is a non-architectural
    asynchronous signal delivery (`MtStep.deliver_sig`) rather than an instruction or syscall. -/
def isDeliverSigTransition (ms : MtState) (ts ts' : ThreadState) (ms' : MtState) : Bool :=
  let deliv := deliverableStdSigs ms ts
  let clearedPriv := ((ts.sigPending &&& ~~~ts'.sigPending) &&& deliv) != 0#64
  let clearedSh   := ((ms.shared.sharedSigPending &&& ~~~ms'.shared.sharedSigPending) &&& deliv) != 0#64
  let nonSvcJump  := ts'.pc != ts.pc + 4#64 || ts'.sp != ts.sp || ts'.regs.read 29#5 != ts.regs.read 29#5
  let sigKilled   := ms.shared.groupExit.isNone &&
    (match ms'.shared.groupExit with
     | some (.Signaled _) => true
     | some (.Exception "unmodeled job-control stop signal") => true
     | some (.Exception "unmodeled custom SIGSEGV handler on rt_sigframe setup fault") => true
     | some (.Exception "unmodeled SVE signal frame delivery") => true
     | _ => false) &&
    ts'.pc == ts.pc
  ((clearedPriv || clearedSh) && nonSvcJump) || sigKilled

/-- Architectural/syscall effects emitted by one labeled transition `MtStep prog ms tid ms'`.
    Reuses `Arm64.stepEffects` on the scheduled thread's single-thread view (`toThreadSingle`),
    emitting `[]` for non-architectural futex wake/stutter, asynchronous signal delivery, and vDSO
    `__kernel_rt_sigreturn` trampoline transitions, and suppressing spurious whole-process
    `.syscall (.exit code)` (while recording any `clearChildTid` write) on a non-last `SYS_exit`
    thread termination (`ms'.shared.groupExit = none`). -/
def mtStepEffects (prog : Arm64.Program) (ms : MtState) (tid : Tid) (ms' : MtState) : List Effect :=
  match ms.threads tid with
  | none => []
  | some ts =>
    if ts.futexWait.isSome ||
        ((prog.threading == .multiThread) && ts.sigTrampolineDepth > 0 && ts.pc == KERNEL_RT_SIGRETURN_PC) then []
    else
      let ts' := match ms'.threads tid with
        | some t => t
        | none => ts
      if (prog.threading == .multiThread) && hasDeliverableSig ms ts &&
          isDeliverSigTransition ms ts ts' ms' then []
      else
        let s := ms.toThreadSingle ts
        let s' := match ms'.threads tid with
          | some t => ms'.toThreadSingle t
          | none => s
        match prog.fetchState s with
        | some (.system false 0#16) =>
          match ms'.shared.groupExit, s'.status with
          | none, .Exited _ =>
            let nr := s.readReg64 Reg.x8
            let a0 := s.readReg64 Reg.x0
            let clearEv :=
              match ts.clearChildTid with
              | some ctid =>
                (if validUserWrite4Addr ms.shared.mem ctid then [.memWrite ctid 4] else []) ++ [.varTime]
              | none => []
            if nr == SYS_EXIT then
              .pc s.pc :: .svcObs nr [a0] :: clearEv
            else
              [.pc s.pc, .varTime]
          | _, _ => stepEffects prog s s'
        | _ => stepEffects prog s s'

/-! ## Multi-Step Closures (Instantiating `AsmCore.Process.MtSemantics`) -/

/-- Unlabeled interleaving step (`∃ tid, MtStep prog ms tid ms'`). -/
abbrev MtStepU (prog : Arm64.Program) (ms ms' : MtState) : Prop :=
  AsmCore.Process.MtStepU (MtStep prog) ms ms'

/-- Reflexive-transitive closure of `MtStepU`. -/
abbrev MtSteps (prog : Arm64.Program) : MtState → MtState → Prop :=
  AsmCore.Process.MtSteps (MtStep prog)

namespace MtSteps
export AsmCore.Process.MtSteps (refl step)
end MtSteps

/-- Demonic total-correctness reachability over `MtStepU`. -/
abbrev MtStepReaches (prog : Arm64.Program) (done : MtState → Prop) : MtState → Prop :=
  AsmCore.Process.MtStepReaches MtState.procStatus (MtStep prog) done

namespace MtStepReaches
export AsmCore.Process.MtStepReaches (here step)
end MtStepReaches

/-- Reflexive-transitive closure of `MtStep` accumulating `mtStepEffects prog ms1 tid ms2`. -/
abbrev MtStepsTrace (prog : Arm64.Program) : MtState → MtState → List Effect → Prop :=
  AsmCore.Process.MtStepsTrace (MtStep prog) (mtStepEffects prog)

namespace MtStepsTrace
export AsmCore.Process.MtStepsTrace (refl step)
end MtStepsTrace

/-- Inductive demonic reachability over `MtStep` accumulating the emitted `Effect` trace prefix
    `tr` (`tr ++ mtStepEffects prog ms tid ms'` at each step). -/
abbrev MtStepReachesTrace (prog : Arm64.Program) (done : MtState → List Effect → Prop) :
    MtState → List Effect → Prop :=
  AsmCore.Process.MtStepReachesTrace MtState.procStatus (MtStep prog) (mtStepEffects prog) done

namespace MtStepReachesTrace
export AsmCore.Process.MtStepReachesTrace (here step)
end MtStepReachesTrace

/-! ## Open-Environment Reactive Multi-Step Closures (`EnvModel`) -/

/-- Coupled open-system small-step transition `(ms, es) → (ms', es')` pairing `MtStep prog` with
    external environment automaton `env : EnvModel` over `MtEnvStep` and `mtStepExtOutputs`. -/
abbrev MtOpenStep (prog : Arm64.Program) (env : AsmCore.EnvModel) :
    (MtState × env.EnvState) → (MtState × env.EnvState) → Prop :=
  AsmCore.Process.MtOpenStep MtState.procStatus (MtStep prog) MtEnvStep mtStepExtOutputs
    (fun ms => ms.shared.ioTrace) mtAppendIoTrace env

namespace MtOpenStep
export AsmCore.Process.MtOpenStep (internal external)
end MtOpenStep

/-- Reflexive-transitive closure of `MtOpenStep prog env`. -/
abbrev MtOpenSteps (prog : Arm64.Program) (env : AsmCore.EnvModel) :
    (MtState × env.EnvState) → (MtState × env.EnvState) → Prop :=
  AsmCore.Process.MtOpenSteps MtState.procStatus (MtStep prog) MtEnvStep mtStepExtOutputs
    (fun ms => ms.shared.ioTrace) mtAppendIoTrace env

namespace MtOpenSteps
export AsmCore.Process.MtOpenSteps (refl step)
end MtOpenSteps

/-- Demonic total-correctness reachability over `MtOpenStep prog env`. -/
abbrev MtOpenStepReaches (prog : Arm64.Program) (env : AsmCore.EnvModel)
    (done : (MtState × env.EnvState) → Prop) : (MtState × env.EnvState) → Prop :=
  AsmCore.Process.MtOpenStepReaches MtState.procStatus (MtStep prog) MtEnvStep mtStepExtOutputs
    (fun ms => ms.shared.ioTrace) mtAppendIoTrace env done

namespace MtOpenStepReaches
export AsmCore.Process.MtOpenStepReaches (here step)
end MtOpenStepReaches

/-- Reflexive-transitive closure of `MtOpenStep prog env` accumulating architectural `Effect`s. -/
abbrev MtOpenStepsTrace (prog : Arm64.Program) (env : AsmCore.EnvModel) :
    (MtState × env.EnvState) → (MtState × env.EnvState) → List Effect → Prop :=
  AsmCore.Process.MtOpenStepsTrace MtState.procStatus (MtStep prog) (mtStepEffects prog)
    MtEnvStep mtStepExtOutputs (fun ms => ms.shared.ioTrace) mtAppendIoTrace env

namespace MtOpenStepsTrace
export AsmCore.Process.MtOpenStepsTrace (refl internal external)
end MtOpenStepsTrace

/-- Demonic reachability over `MtOpenStep prog env` accumulating architectural `Effect`s. -/
abbrev MtOpenStepReachesTrace (prog : Arm64.Program) (env : AsmCore.EnvModel)
    (done : (MtState × env.EnvState) → List Effect → Prop) :
    (MtState × env.EnvState) → List Effect → Prop :=
  AsmCore.Process.MtOpenStepReachesTrace MtState.procStatus (MtStep prog) (mtStepEffects prog)
    MtEnvStep mtStepExtOutputs (fun ms => ms.shared.ioTrace) mtAppendIoTrace env done

namespace MtOpenStepReachesTrace
export AsmCore.Process.MtOpenStepReachesTrace (here step)
end MtOpenStepReachesTrace

end Arm64.Process
