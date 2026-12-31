/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Kernel/Fork.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common

/-!
# Linux Thread Creation (`clone`) UAPI Constants & Shared Helpers (`AsmCore.Syscalls.Kernel.Fork`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `include/uapi/linux/sched.h` (`CLONE_VM` .. `CLONE_DETACHED`)
  - `kernel/fork.c` (`copy_process`, `kernel_clone`, `mm_release` `put_user(int, ...)` TID writes)
- **Purpose & Key Exports**: Shared `CLONE_*` flag constants (`CLONE_VM`, `CLONE_FS`,
  `CLONE_FILES`, `CLONE_SIGHAND`, `CLONE_THREAD`, `CLONE_SYSVSEM`, `CLONE_SETTLS`,
  `CLONE_PARENT_SETTID`, `CLONE_CHILD_CLEARTID`, `CLONE_DETACHED`, `CLONE_THREAD_REQUIRED`,
  `CLONE_SUPPORTED_MASK`), shared 4-byte `put_user` user-write checks (`validUserWrite4Addr`,
  `partialUserWrite4Addr`), and the ISA-neutral `clone(2)` flag-validation and thread-allocation /
  `CLONE_PARENT_SETTID` transition core (`cloneFlagsUnsupported`, `cloneAllocAndPtid`).
-/

@[expose] public section

namespace AsmCore

/-- `CLONE_VM` (`0x00000100`, share virtual address space). -/
def CLONE_VM : BitVec 64 := 0x00000100#64
/-- `CLONE_FS` (`0x00000200`, share filesystem root/cwd/umask). -/
def CLONE_FS : BitVec 64 := 0x00000200#64
/-- `CLONE_FILES` (`0x00000400`, share file-descriptor table). -/
def CLONE_FILES : BitVec 64 := 0x00000400#64
/-- `CLONE_SIGHAND` (`0x00000800`, share signal dispositions). -/
def CLONE_SIGHAND : BitVec 64 := 0x00000800#64
/-- `CLONE_THREAD` (`0x00010000`, same thread group / single process). -/
def CLONE_THREAD : BitVec 64 := 0x00010000#64
/-- `CLONE_SYSVSEM` (`0x00040000`, share System V SEM_UNDO semantics — no-op in our model). -/
def CLONE_SYSVSEM : BitVec 64 := 0x00040000#64
/-- `CLONE_SETTLS` (`0x00080000`, set child TLS register from `tls` arg). -/
def CLONE_SETTLS : BitVec 64 := 0x00080000#64
/-- `CLONE_PARENT_SETTID` (`0x00100000`, write `childTid` to `*ptid`). -/
def CLONE_PARENT_SETTID : BitVec 64 := 0x00100000#64
/-- `CLONE_CHILD_CLEARTID` (`0x00200000`, zero `*ctid` and futex-wake on child exit). -/
def CLONE_CHILD_CLEARTID : BitVec 64 := 0x00200000#64
/-- `CLONE_DETACHED` (`0x00400000`, ignored legacy flag on Linux ≥ 2.6.2). -/
def CLONE_DETACHED : BitVec 64 := 0x00400000#64

/-- Required `clone` flags for single-process threads. Multi-process `fork`/`clone` without
    these flags fails closed as out of scope. -/
def CLONE_THREAD_REQUIRED : BitVec 64 :=
  CLONE_VM ||| CLONE_FS ||| CLONE_FILES ||| CLONE_SIGHAND ||| CLONE_THREAD

/-- Bitmask of all `clone` flags modeled by multi-threaded `SYS_clone`. Any bit outside this mask
    (e.g., `CLONE_VFORK`, `CLONE_PIDFD`, `CLONE_PTRACE`, `CLONE_NEWNS`, `CLONE_CHILD_SETTID`)
    fails closed. -/
def CLONE_SUPPORTED_MASK : BitVec 64 :=
  CLONE_THREAD_REQUIRED ||| CLONE_SYSVSEM ||| CLONE_SETTLS |||
  CLONE_PARENT_SETTID ||| CLONE_CHILD_CLEARTID ||| CLONE_DETACHED

/-- Check if `addr` is a valid 4-byte writable user address within `vaLimit` (no alignment
    requirement, matching Linux `put_user(int, ...)`). -/
def validUserWrite4Addr (vaLimit : Nat) (mem : Memory) (addr : BitVec 64) : Bool :=
  decide (addr.toNat + 4 ≤ vaLimit) && mem.canWrite addr 4

/-- Check if any byte of `[addr, addr + 4)` within `vaLimit` has raw write permission (used to
    fail closed on page-straddling, VA-boundary-straddling, or `MADV_FREE` partial-fault 4-byte
    `put_user` writes where a partial store could overwrite bytes before faulting). -/
def partialUserWrite4Addr (vaLimit : Nat) (mem : Memory) (addr : BitVec 64) : Bool :=
  [0, 1, 2, 3].any fun i =>
    decide (addr.toNat + i < vaLimit) && (mem.perm (addr + BitVec.ofNat 64 i)).w

/-- True iff `flags` either omits a mandatory single-process thread flag (`CLONE_THREAD_REQUIRED`)
    or sets an unmodeled flag bit outside `CLONE_SUPPORTED_MASK`. -/
abbrev cloneFlagsUnsupported (flags : BitVec 64) : Bool :=
  (flags &&& CLONE_THREAD_REQUIRED) != CLONE_THREAD_REQUIRED ||
  (flags &&& ~~~CLONE_SUPPORTED_MASK) != 0#64

/-- ISA-neutral Linux `clone(2)` (`kernel/fork.c:2796-2797`) thread-allocation and
    `CLONE_PARENT_SETTID` `put_user` step core:
    - Either `copy_process()` fails transiently with `-EAGAIN` / `-ENOMEM` (`onErr`), or
    - `alloc_pid()` chooses any positive non-leader `childTid < PID_MAX_LIMIT` satisfying
      `tidFree childTid`, checks `put_user(childTid, ptidAddr)` against `vaLimit` (failing closed
      via `onPartialFault` on partial-fault writes, otherwise writing `leBytes32 tid32` when
      `setPtid && validUserWrite4Addr`), and delegates thread creation to `onSpawn`. -/
abbrev cloneAllocAndPtid (vaLimit mainTid : Nat) (flags ptidAddr : BitVec 64) (mem : Memory)
    (tidFree : Nat → Prop)
    (onErr : BitVec 64 → Prop)
    (onPartialFault : Prop)
    (onSpawn : Nat → Bool → Memory → Prop) : Prop :=
  let setPtid := (flags &&& CLONE_PARENT_SETTID) != 0#64
  (∃ err : BitVec 64, (err = -EAGAIN ∨ err = -ENOMEM) ∧ onErr err) ∨
  (∃ childTid : Nat,
    childTid ≠ 0 ∧ childTid ≠ mainTid ∧ childTid < PID_MAX_LIMIT ∧
    tidFree childTid ∧
    let tid32 : BitVec 32 := BitVec.ofNat 32 childTid
    if setPtid && !validUserWrite4Addr vaLimit mem ptidAddr &&
        partialUserWrite4Addr vaLimit mem ptidAddr then
      onPartialFault
    else
      let didWrite := setPtid && validUserWrite4Addr vaLimit mem ptidAddr
      let mem1 := if didWrite then mem.writeBytes ptidAddr (leBytes32 tid32) else mem
      onSpawn childTid didWrite mem1)

end AsmCore
