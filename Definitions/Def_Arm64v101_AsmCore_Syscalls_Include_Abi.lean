/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Include/Abi.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_ExecStatus
public import Definitions.Def_Arm64v101_AsmCore_Linux_State
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Include_Errno
public import Definitions.Def_Arm64v101_AsmCore_Pure_Bytes

/-!
# ISA-Agnostic Linux Syscall ABI & Result Types (`AsmCore.Syscalls.Include.Abi`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Purpose & Key Exports**: Shared Linux UAPI limits (`SIM_TID`, `INT_MAX`, `MAX_RW_COUNT`,
  `PATH_MAX`, `NAME_MAX`, `MAXSYMLINKS`, `TIMESPEC_NSEC_OFF`), shared `AT_*` / `O_*` flags
  (`AT_FDCWD_W32`, `AT_SYMLINK_NOFOLLOW_W32`, `AT_EMPTY_PATH_W32`, `O_NONBLOCK_W32`,
  `O_CLOEXEC_W32`), UAPI struct decoders (`readTimespec`, `decodeSockaddrIn?`,
  `decodeSockaddrInOrUnspec?`),
  architecture-parameterized ABI record (`SyscallAbi`), register-neutral argument and result
  records (`SyscallArgs`, `SyscallResult`), deterministic and relational handler abbreviations
  (`SyscallHandler`, `SyscallHandlerRel`), and explicit `(nr, rel)` table dispatch
  (`Syscall.dispatch`).
-/

@[expose] public section

namespace AsmCore

/-- Deterministic process and thread ID (`1`) returned by single-thread identity syscalls
    (`[INTENTIONAL_SCOPE]`: `kernel/sys.c:966` `sys_getpid`, `kernel/sys.c:979` `sys_gettid`). -/
def SIM_TID : BitVec 64 := 1#64

/-- Maximum Linux 64-bit PID/TID ceiling (`PID_MAX_LIMIT = 4 * 1024 * 1024 = 0x400000`,
    `include/linux/threads.h:35`), bounding allocated thread IDs well below `2^31` and above which
    `find_task_by_vpid` always returns `NULL` (`-ESRCH`). -/
def PID_MAX_LIMIT : Nat := 0x400000

/-- Largest signed 32-bit integer (`INT_MAX = 2 ^ 31 - 1 = 0x7fffffff`, `include/vdso/limits.h`). -/
def INT_MAX : Nat := 0x7fffffff

/-- Largest byte count a single read or write transfers (`MAX_RW_COUNT = INT_MAX & PAGE_MASK =
    0x7ffff000`, `include/linux/fs.h:2447`). -/
def MAX_RW_COUNT : Nat := 0x7ffff000

/-- Maximum user pathname scan length including NUL (`PATH_MAX = 4096`;
    `include/uapi/linux/limits.h:13`, `fs/namei.c` `getname_flags`). -/
def PATH_MAX : Nat := 4096

/-- Maximum length in bytes of one pathname component (`NAME_MAX = 255`,
    `include/uapi/linux/limits.h:12`), enforced per component at lookup time. -/
def NAME_MAX : Nat := 255

/-- Maximum symbolic link traversal depth (`MAXSYMLINKS = 40`, `include/linux/namei.h:14`). -/
def MAXSYMLINKS : Nat := 40

/-- Byte offset of `tv_nsec` in 64-bit Linux `struct __kernel_timespec` (`8`,
    `include/uapi/linux/time_types.h`). -/
abbrev TIMESPEC_NSEC_OFF : BitVec 64 := 8#64

/-- Shared `*at` and file-status flag bits (`include/uapi/linux/fcntl.h`,
    `include/uapi/asm-generic/fcntl.h`). -/
def AT_FDCWD_W32            : BitVec 32 := 0xffffff9c#32
def AT_SYMLINK_NOFOLLOW_W32 : BitVec 32 := 0x100#32
def AT_EMPTY_PATH_W32       : BitVec 32 := 0x1000#32
def O_NONBLOCK_W32          : BitVec 32 := 0x00800#32
def O_CLOEXEC_W32           : BitVec 32 := 0x80000#32

/-- Read a 16-byte little-endian `struct __kernel_timespec` from user memory `m` at `ptr`
    (`kernel/time/time.c` `get_timespec64`). Returns `.errno EFAULT` on wrap/unreadable memory,
    `.trap` on lazy-free memory, and `.ok (tv_sec, tv_nsec)` otherwise. -/
def readTimespec (m : Memory) (ptr : BitVec 64) : FsResolve (BitVec 64 × BitVec 64) :=
  if !decide (ptr.toNat + TIMESPEC_SIZE ≤ 2 ^ 64) || !m.allPerm (·.r) ptr TIMESPEC_SIZE then
    .errno EFAULT
  else if !m.canRead ptr TIMESPEC_SIZE then
    .trap "timespec in lazy-free memory"
  else
    .ok (m.read64 ptr, m.read64 (ptr + TIMESPEC_NSEC_OFF))

/-- Decode a 16-byte Linux `struct sockaddr_in` (`include/uapi/linux/in.h:260`):
    - bytes `[0..1]`: little-endian `sin_family` (must equal `AF_INET = 2`);
    - bytes `[2..3]`: network-byte-order (big-endian) `sin_port`;
    - bytes `[4..7]`: network-byte-order (big-endian) `sin_addr.s_addr`. -/
def decodeSockaddrIn? (bs : List (BitVec 8)) : Option SockaddrIn :=
  if bs.length == 16 && word16OfBytesLE bs 0 == 2#16 then
    some { addr := word32OfBytesBE bs 4, port := word16OfBytesBE bs 2 }
  else
    none

/-- Decode a 16-byte Linux `struct sockaddr_in` accepting either `AF_INET` (`2`) or `AF_UNSPEC`
    (`0`) in `sin_family` (matching Linux `net/ipv4/udp.c` `udp_sendmsg` on IPv4 `sendto`). -/
def decodeSockaddrInOrUnspec? (bs : List (BitVec 8)) : Option SockaddrIn :=
  if bs.length == 16 then
    let fam := word16OfBytesLE bs 0
    if fam == 2#16 || fam == 0#16 then
      some { addr := word32OfBytesBE bs 4, port := word16OfBytesBE bs 2 }
    else
      none
  else
    none

/-- Architecture-specific wire layout of Linux `struct epoll_event`
    (`include/uapi/linux/eventpoll.h:77-86`). -/
inductive EpollEventLayout where
  /-- Natural 64-bit alignment (`16` bytes, `data` at offset `+8`): AArch64 and other non-x86-64
      64-bit architectures. -/
  | natural16
  /-- Packed layout (`__attribute__((packed))`, `12` bytes, `data` at offset `+4`): x86-64. -/
  | packed12
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Architecture-specific Linux UAPI parameters consumed by the ISA-neutral syscall handlers:
    - `userVaLimit`: upper bound of the user virtual address space (`TASK_SIZE` / `access_ok`).
    - `untagAddr`: pointer-untagging transform applied by VM syscalls (`untagged_addr`, e.g. TBI
      stripping on AArch64 or identity on ISAs without address tagging).
    - `oDirectory`, `oNofollow`, `oLargefile`: architecture-specific `openat` flag bits
      (`include/uapi/asm-generic/fcntl.h` vs per-arch `uapi/asm/fcntl.h`).
    - `encodeStat`: architecture-specific `struct stat` byte serializer (e.g. `128` bytes on
      `asm-generic/stat.h`).
    - `encodeDevStat`: architecture-specific `struct stat` byte serializer for character/device
      files given `(st_mode, st_rdev)` (defaults to the `128`-byte `asm-generic/stat.h` layout).
    - `minSigStkSz`: architecture minimum alternate signal stack size (`MINSIGSTKSZ`).
    - `uapiSaFlags`: architecture `UAPI_SA_FLAGS` mask kept by `do_sigaction`.
    - `epollEventLayout`: wire layout of `struct epoll_event` (`.packed12` on x86-64: 12 bytes,
      `data` at `+4`; `.natural16` on AArch64 and other 64-bit ISAs: 16 bytes, `data` at `+8`;
      `include/uapi/linux/eventpoll.h:77-86`). -/
structure SyscallAbi where
  userVaLimit      : BitVec 64
  untagAddr        : BitVec 64 → BitVec 64
  oDirectory       : BitVec 64
  oNofollow        : BitVec 64
  oLargefile       : BitVec 64
  encodeStat       : InodeId → FsInode → Nat → List (BitVec 8)
  encodeDevStat    : BitVec 32 → BitVec 64 → List (BitVec 8) := fun mode rdev =>
    leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes32 mode ++ leBytes32 1#32 ++
    leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes64 rdev ++ leBytes64 0#64 ++
    leBytes64 0#64 ++ leBytes32 4096#32 ++ leBytes32 0#32 ++ leBytes64 0#64 ++
    List.replicate 56 0#8
  minSigStkSz      : BitVec 64
  uapiSaFlags      : BitVec 64
  epollEventLayout : EpollEventLayout := .natural16

/-- ISA-neutral Linux 6-argument syscall invocation frame plus current stack pointer `sp`
    (needed by `sigaltstack` to compute `on_sig_stack`). -/
structure SyscallArgs where
  a0 : BitVec 64 := 0#64
  a1 : BitVec 64 := 0#64
  a2 : BitVec 64 := 0#64
  a3 : BitVec 64 := 0#64
  a4 : BitVec 64 := 0#64
  a5 : BitVec 64 := 0#64
  sp : BitVec 64 := 0#64
  deriving DecidableEq, Repr, Inhabited, BEq

/-- ISA-neutral outcome of a Linux kernel syscall handler. Architecture adapters apply `mem`, `os`,
    and `status`, write `ret` to the ABI return register when `writeRet = true`, and advance the
    program counter past the syscall instruction when `advancePc = true`. -/
structure SyscallResult where
  mem       : Memory
  os        : LinuxOsState
  status    : ExecStatus := .Running
  ret       : BitVec 64 := 0#64
  writeRet  : Bool := true
  advancePc : Bool := true

namespace SyscallResult

/-- Normal syscall return with return register value `ret`, `status := .Running`, and PC advance. -/
def retVal (mem : Memory) (os : LinuxOsState) (ret : BitVec 64) : SyscallResult :=
  { mem, os, status := .Running, ret, writeRet := true, advancePc := true }

/-- Fail-closed trap (`.Exception msg`) without writing the return register or advancing PC. -/
def trap (mem : Memory) (os : LinuxOsState) (msg : String) : SyscallResult :=
  { mem, os, status := .Exception msg, ret := 0#64, writeRet := false, advancePc := false }

/-- Physical or virtual memory exhaustion (`.OutOfMemory`) without writing return or advancing PC. -/
def oom (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  { mem, os, status := .OutOfMemory, ret := 0#64, writeRet := false, advancePc := false }

/-- Terminal status transition (`.Exited`, `.Signaled`, etc.) without writing return or advancing PC. -/
def halt (mem : Memory) (os : LinuxOsState) (status : ExecStatus) : SyscallResult :=
  { mem, os, status, ret := 0#64, writeRet := false, advancePc := false }

end SyscallResult

/-- Signature of a deterministic ISA-neutral Linux syscall handler. -/
abbrev SyscallHandler := SyscallAbi → SyscallArgs → Memory → LinuxOsState → SyscallResult

/-- Signature of a relational ISA-neutral Linux syscall handler in continuation form:
    `h abi args mem os post` holds iff some non-deterministic `SyscallResult` outcome satisfies
    `post`. Instantiating `post := fun r => s' = applySyscallResult s r` yields a direct
    `State → State → Prop` transition relation without an intermediate existential wrapper. -/
abbrev SyscallHandlerRel :=
  SyscallAbi → SyscallArgs → Memory → LinuxOsState → (SyscallResult → Prop) → Prop

/-- Lift a deterministic `SyscallHandler` to a relational `SyscallHandlerRel`. -/
def SyscallHandlerRel.ofFn (h : SyscallHandler) : SyscallHandlerRel :=
  fun abi args mem os post => post (h abi args mem os)

namespace Syscall

/-- Lift a deterministic `SyscallHandler` to a state-level `S → S` handler using architecture
    adapters `(abi, getArgs, getMem, getOs, apply)`. -/
abbrev liftHandler {S : Type} (abi : SyscallAbi) (getArgs : S → SyscallArgs)
    (getMem : S → Memory) (getOs : S → LinuxOsState) (apply : S → SyscallResult → S)
    (h : SyscallHandler) (s : S) : S :=
  apply s (h abi (getArgs s) (getMem s) (getOs s))

/-- Lift a relational `SyscallHandlerRel` to a state-level `S → S → Prop` transition relation using
    architecture adapters `(abi, getArgs, getMem, getOs, apply)`. -/
abbrev liftRel {S : Type} (abi : SyscallAbi) (getArgs : S → SyscallArgs)
    (getMem : S → Memory) (getOs : S → LinuxOsState) (apply : S → SyscallResult → S)
    (h : SyscallHandlerRel) (s s' : S) : Prop :=
  h abi (getArgs s) (getMem s) (getOs s) (fun r => s' = apply s r)

/-- Lift an entire ISA-neutral `(nr, SyscallHandlerRel)` dispatch table into a state-level
    `(nr, S → S → Prop)` table. Because `liftRel` is transparent, concrete list entries reduce
    directly under `dsimp` / `rfl`. -/
def liftTable {S : Type} (abi : SyscallAbi) (getArgs : S → SyscallArgs)
    (getMem : S → Memory) (getOs : S → LinuxOsState) (apply : S → SyscallResult → S)
    (table : List (BitVec 64 × SyscallHandlerRel)) : List (BitVec 64 × (S → S → Prop)) :=
  table.map fun (nr, h) => (nr, liftRel abi getArgs getMem getOs apply h)

/-- Replace the handler for syscall number `targetNr` in a dispatch table `table` with `h'`,
    preserving order and all other entries (used for architecture-specific hooks such as AArch64
    `mprotect` I-cache invalidation). -/
def overrideEntry {R : Type} (targetNr : BitVec 64) (h' : R) :
    List (BitVec 64 × R) → List (BitVec 64 × R)
  | [] => []
  | (nr, h) :: rest =>
    (nr, if nr == targetNr then h' else h) :: overrideEntry targetNr h' rest

/-- Dispatch a state-level syscall table on `getNr s`, failing closed via `onUnmodeled s` when
    no entry matches. -/
abbrev dispatchState {S : Type} (getNr : S → BitVec 64) (onUnmodeled : S → S)
    (table : List (BitVec 64 × (S → S → Prop))) (s s' : S) : Prop :=
  match table.find? (·.1 == getNr s) with
  | some (_, h) => h s s'
  | none        => s' = onUnmodeled s

/-- Dispatch a Linux syscall number `nr` over an explicit `(nr, rel)` table.
    - `[INTENTIONAL_SCOPE]`: Any syscall number absent from `table` fails closed with
      `.Exception "unmodeled syscall"`. -/
def dispatch (table : List (BitVec 64 × SyscallHandlerRel)) (abi : SyscallAbi)
    (nr : BitVec 64) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : SyscallResult → Prop) : Prop :=
  match table.find? (·.1 == nr) with
  | some (_, h) => h abi args mem os post
  | none        => post (SyscallResult.trap mem os "unmodeled syscall")

end Syscall

end AsmCore
