/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Fs/Fcntl.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Open

/-!
# Linux `fcntl` Syscall (`AsmCore.Syscalls.Fs.Fcntl`)

Models the Linux `fcntl` syscall (`fs/fcntl.c:590`, `include/uapi/asm-generic/fcntl.h:111`) for
`F_DUPFD` (`0`), `F_GETFD` (`1`), `F_SETFD` (`2`, `FD_CLOEXEC = 1`), `F_GETFL` (`3`), and
`F_DUPFD_CLOEXEC` (`1030`).
-/

@[expose] public section

namespace AsmCore

/-- Linux `fcntl.h` commands `F_DUPFD` (`0`), `F_GETFD` (`1`), `F_SETFD` (`2`), `F_GETFL` (`3`),
    and `F_DUPFD_CLOEXEC` (`1030`, `include/uapi/linux/fcntl.h:22`). -/
def F_DUPFD_W32         : BitVec 32 := 0#32
def F_GETFD_W32         : BitVec 32 := 1#32
def F_SETFD_W32         : BitVec 32 := 2#32
def F_GETFL_W32         : BitVec 32 := 3#32
def F_DUPFD_CLOEXEC_W32 : BitVec 32 := 1030#32

/-- Linux file status flags returned by `fcntl(fd, F_GETFL)` (`fs/fcntl.c:476`):
    - `.oPath`: `O_PATH` (`0x200000`, without `O_LARGEFILE`, `fs/open.c:1463`);
    - `.socket _`: access mode (`O_RDWR = 2`) plus `O_NONBLOCK` when `desc.nonblock = true`
      (without `O_LARGEFILE`, `net/socket.c:557`);
    - `.localFile`, `.localDir`, `.memfd`: access mode (`O_RDONLY = 0`, `O_WRONLY = 1`,
      `O_RDWR = 2`), `O_APPEND` (`0x400`), `O_NONBLOCK` (`0x800`), and `abi.oLargefile`
      (`fs/open.c` `force_o_largefile()`, `mm/memfd.c:484`).
    - `[INTENTIONAL_SCOPE]`: Open-time `O_DIRECTORY` / `O_NOFOLLOW` flags are not tracked on
      `FdEntry`. -/
def fdStatusFlags (abi : SyscallAbi) (desc : FdEntry) : BitVec 64 :=
  match desc.kind with
  | .oPath => O_PATH_W32.zeroExtend 64
  | _ =>
    let accBits : BitVec 64 :=
      match desc.accMode with
      | .rdonly => 0#64
      | .wronly => 1#64
      | .rdwr   => 2#64
    let appBits : BitVec 64 := if desc.append then 0x400#64 else 0#64
    let nbBits  : BitVec 64 := if desc.nonblock then O_NONBLOCK_W32.zeroExtend 64 else 0#64
    let largeBits : BitVec 64 :=
      match desc.kind with
      | .stdio | .socket _ | .eventfd _ | .epoll _ | .pipeEnd _ _ => 0#64
      | _ => abi.oLargefile
    accBits ||| appBits ||| nbBits ||| largeBits

/-- Linux file status flags returned by `fcntl(fd, F_GETFL)` (`fs/fcntl.c`, `fs/pipe.c:1028`) on
    a `.stdio` descriptor:
    - if the stream has configured non-negative inherited status flags (`stdinFlags` /
      `stdoutFlags` / `stderrFlags`, e.g., `O_NONBLOCK` on a pipe), returns those flags;
    - otherwise defaults to access mode only (`accBits`, no `O_LARGEFILE`) for `.pipe`, or
      `accBits ||| abi.oLargefile` for `.tty` / `.regFile`. -/
def stdioStatusFlags (abi : SyscallAbi) (fs : FsState) (fd : BitVec 64) (desc : FdEntry) : BitVec 64 :=
  let accBits : BitVec 64 :=
    match desc.accMode with
    | .rdonly => 0#64
    | .wronly => 1#64
    | .rdwr   => 2#64
  let override? :=
    if desc.accMode.canRead then fs.stdinFlags
    else if fd == 2#64 then fs.stderrFlags
    else fs.stdoutFlags
  match override? with
  | some fl => fl.zeroExtend 64
  | none =>
    match fs.stdioKindOf fd desc with
    | .pipe => accBits
    | .tty | .regFile => accBits ||| abi.oLargefile

/-- `fcntl(fd, cmd, arg)` (`fs/fcntl.c:590` `SYSCALL_DEFINE3(fcntl)` -> `do_fcntl`):
    - models `F_GETFD` (`1`), `F_SETFD` (`2`, updating per-FD Layer-1 `FdSlot.cloexec`), and
      `F_GETFL` (`3`) on all non-`.custom _` descriptors;
    - models `F_DUPFD` (`0`) / `F_DUPFD_CLOEXEC` (`1030`, truncating `arg` to 32 bits as in
      `fs/fcntl.c` `f_dupfd`) across all non-`.custom _` descriptors, sharing the Layer-2 kernel
      `OpenFileDesc` (`slot.ofd`) with independent per-FD `cloexec`;
    - returns `-EBADF` on negative or closed fds and fails closed on `.custom _` descriptors or
      unmodeled commands. -/
def execFcntl (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let cmd := args.a1.truncate 32
  let arg := args.a2
  match os.fs.lookupFdSlot (args.a0.truncate 32) with
  | .errno err => SyscallResult.retVal mem os (-err)
  | .trap msg  => SyscallResult.trap mem os msg
  | .ok (fd, slot, ofd) =>
    let desc := FdEntry.ofSlotOfd slot ofd
    if match desc.kind with | .custom _ => true | _ => false then
      SyscallResult.trap mem os "unmodeled non-file fd"
    else if cmd == F_GETFD_W32 then
      SyscallResult.retVal mem os (if slot.cloexec then 1#64 else 0#64)
    else if cmd == F_SETFD_W32 then
      let fs' := os.fs.setFdCloexec fd ((arg &&& 1#64) != 0#64)
      SyscallResult.retVal mem (os.setFs fs') 0#64
    else if cmd == F_DUPFD_W32 || cmd == F_DUPFD_CLOEXEC_W32 then
      let minFd := (arg.truncate 32).toNat
      if minFd ≥ FsState.maxOpenFds then
        SyscallResult.retVal mem os (-EINVAL)
      else
        match os.fs.allocFdFrom minFd with
        | none => SyscallResult.retVal mem os (-EMFILE)
        | some newFd =>
          let fs' := os.fs.dupSlot newFd slot.ofd (cmd == F_DUPFD_CLOEXEC_W32)
          SyscallResult.retVal mem (os.setFs fs') newFd
    else if cmd == F_GETFL_W32 then
      let flags := if desc.kind == .stdio then stdioStatusFlags abi os.fs fd desc else fdStatusFlags abi desc
      SyscallResult.retVal mem os flags
    else SyscallResult.trap mem os "unmodeled fcntl cmd"

/-- `dup(oldfd)` (`fs/file.c:ksys_dup`): duplicates `oldfd` onto the lowest unused descriptor
    sharing the same Layer-2 `OfdId` with `cloexec := false`. -/
def execDup (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  match os.fs.lookupFdSlot (args.a0.truncate 32) with
  | .errno err => SyscallResult.retVal mem os (-err)
  | .trap msg  => SyscallResult.trap mem os msg
  | .ok (_fd, slot, ofd) =>
    if match ofd.kind with | .custom _ => true | _ => false then
      SyscallResult.trap mem os "unmodeled non-file fd"
    else
      match os.fs.allocFdFrom 0 with
      | none => SyscallResult.retVal mem os (-EMFILE)
      | some newFd =>
        let fs' := os.fs.dupSlot newFd slot.ofd false
        SyscallResult.retVal mem (os.setFs fs') newFd

/-- `dup3(oldfd, newfd, flags)` (`fs/file.c:ksys_dup3`): duplicates `oldfd` onto `newfd`
    (atomically replacing any previous binding at `newfd`), sharing `slot.ofd` and setting
    per-FD `cloexec` from `O_CLOEXEC`. Returns `-EINVAL` on unknown flags or `oldfd == newfd`. -/
def execDup3 (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let rawOld := args.a0.truncate 32
  let rawNew := args.a1.truncate 32
  let flags  := args.a2.truncate 32
  if (flags &&& ~~~O_CLOEXEC_W32) != 0#32 then
    SyscallResult.retVal mem os (-EINVAL)
  else if rawNew.slt 0#32 || rawNew.toNat ≥ FsState.maxOpenFds then
    SyscallResult.retVal mem os (-EBADF)
  else
    match os.fs.lookupFdSlot rawOld with
    | .errno err => SyscallResult.retVal mem os (-err)
    | .trap msg  => SyscallResult.trap mem os msg
    | .ok (oldFd, slot, ofd) =>
      if match ofd.kind with | .custom _ => true | _ => false then
        SyscallResult.trap mem os "unmodeled non-file fd"
      else
        let newFd := rawNew.zeroExtend 64
        if oldFd == newFd then
          SyscallResult.retVal mem os (-EINVAL)
        else
          let cloexec := (flags &&& O_CLOEXEC_W32) != 0#32
          let fs' := os.fs.dupSlot newFd slot.ofd cloexec
          SyscallResult.retVal mem (os.setFs fs') newFd

end AsmCore
