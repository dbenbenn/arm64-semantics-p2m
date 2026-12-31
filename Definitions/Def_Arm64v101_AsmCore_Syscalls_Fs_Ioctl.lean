/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Fs/Ioctl.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common

/-!
# Linux VFS `ioctl` Syscall (`AsmCore.Syscalls.Fs.Ioctl`)

Models Linux `ioctl` (`fs/ioctl.c` `SYSCALL_DEFINE3(ioctl)` and `do_vfs_ioctl`), covering `-EBADF`
on `O_PATH` descriptors (`CLASS(fd, f)(fd)` -> `fdget` rejecting `FMODE_PATH`), `FIOCLEX` /
`FIONCLEX` on `.localFile`, `.localDir`, `.stdio`, `.memfd`, and `.socket _` descriptors, `FIONREAD`
and `-ENOTTY` for terminal-only `'T'` commands on regular files, and tty ioctls on `.stdio`.
-/

@[expose] public section

namespace AsmCore

/-- Generic VFS ioctl commands (`include/uapi/asm-generic/ioctls.h:46,53,85-87,106`): `FIONREAD`
    (`0x541B`), `FIONBIO` (`0x5421`), `FIONCLEX` (`0x5450`), `FIOCLEX` (`0x5451`), `FIOASYNC`
    (`0x5452`), and `FIOQSIZE` (`0x5460`), all handled by `do_vfs_ioctl` before `vfs_ioctl`. -/
def FIONREAD_W32   : BitVec 32 := 0x541B#32
def FIONBIO_W32    : BitVec 32 := 0x5421#32
def FIONCLEX_W32   : BitVec 32 := 0x5450#32
def FIOCLEX_W32    : BitVec 32 := 0x5451#32
def FIOASYNC_W32   : BitVec 32 := 0x5452#32
def FIOQSIZE_W32   : BitVec 32 := 0x5460#32
/-- Linux `TCGETS` (`0x5401`) and `TIOCGWINSZ` (`0x5413`, `include/uapi/asm-generic/ioctls.h`). -/
def TCGETS_W32     : BitVec 32 := 0x5401#32
def TIOCGWINSZ_W32 : BitVec 32 := 0x5413#32

/-- `cmd` is a terminal (`_IOC_TYPE(cmd) == 'T'`, `include/uapi/asm-generic/ioctls.h`) command
    that `do_vfs_ioctl` (`fs/ioctl.c:492`) does not handle itself, so on a regular file it falls
    through `file_ioctl` -> `vfs_ioctl` and returns `-ENOTTY`. -/
def isTtyOnlyIoctl (cmd : BitVec 32) : Bool :=
  ((cmd >>> 8) &&& 0xFF#32) == 0x54#32 && (cmd >>> 16) == 0#32 &&
    !(cmd == FIONREAD_W32 || cmd == FIONBIO_W32 || cmd == FIONCLEX_W32 ||
      cmd == FIOCLEX_W32 || cmd == FIOASYNC_W32 || cmd == FIOQSIZE_W32)

/-- `ioctl(fd, cmd, arg)` (`fs/ioctl.c:583` `SYSCALL_DEFINE3(ioctl)` -> `do_vfs_ioctl` at
    `fs/ioctl.c:492`), reading the low 32 bits of `a1` as `unsigned int cmd`:
    - negative, closed, and `.oPath` descriptors return `-EBADF` (`CLASS(fd, f)(fd)` calls
      `fdget(fd)` which rejects `FMODE_PATH`, `fs/file.c:1080,1206`);
    - `FIOCLEX` / `FIONCLEX` on open `.localFile`, `.localDir`, `.stdio`, `.memfd`, and `.socket _`
      descriptors set / clear `FdEntry.cloexec` and return `0` (`set_close_on_exec`);
    - `FIONREAD` on `.localFile` stores the 32-bit `int` `i_size - f_pos` (truncated, as by
      `put_user(i_size_read(inode) - filp->f_pos, (int __user *)argp)`) at `arg` and returns `0`,
      or returns `-EFAULT` if `arg` is not 4-byte writable;
    - terminal-only `cmd`s (`isTtyOnlyIoctl`, e.g. `TCGETS`, `TIOCGWINSZ`) on `.localFile` return
      `-ENOTTY`, assuming the file system's `unlocked_ioctl` handles no `'T'` commands;
    - `[INTENTIONAL_SCOPE]`: other `cmd`s on `.localFile` (`FIONBIO`, `FIOASYNC`, `FIOQSIZE`,
      `FIGETBSZ`, `FS_IOC_*`, ...), unmodeled stdio fds, other `cmd`s on `.localDir`/`.memfd`/
      `.socket _`, and `.custom _` descriptors trap fail-closed. -/
def execIoctl (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let cmd := args.a1.truncate 32
  let arg := args.a2
  let vaLim := abi.userVaLimit.toNat
  let writeOut (bytes : List (BitVec 8)) : SyscallResult :=
    if !decide (arg.toNat + bytes.length ≤ vaLim) then
      SyscallResult.retVal mem os EFAULT_RET
    else if !mem.canWrite arg bytes.length then
      if mem.canWrite arg 1 then
        SyscallResult.trap mem os "unmodeled ioctl partial-fault arg"
      else
        SyscallResult.retVal mem os EFAULT_RET
    else
      SyscallResult.retVal (mem.writeBytes arg bytes) os 0#64
  match os.fs.lookupFd (args.a0.truncate 32) with
  | .errno err => SyscallResult.retVal mem os (-err)
  | .trap msg  => SyscallResult.trap mem os msg
  | .ok (fd, desc) =>
    if desc.kind == .oPath then
      SyscallResult.retVal mem os (-EBADF)
    else if match desc.kind with | .custom _ => true | _ => false then
      SyscallResult.trap mem os "unmodeled non-file fd"
    else if cmd == FIOCLEX_W32 || cmd == FIONCLEX_W32 then
      let fs' := os.fs.setFdCloexec fd (cmd == FIOCLEX_W32)
      SyscallResult.retVal mem (os.setFs fs') 0#64
    else if desc.kind == .stdio then
      if isTtyOnlyIoctl cmd then
        match os.fs.stdioKindOf fd desc with
        | .pipe | .regFile => SyscallResult.retVal mem os (-ENOTTY)
        | .tty =>
          if cmd == TIOCGWINSZ_W32 then
            writeOut os.fs.ttyWinsize.toBytes
          else if cmd == TCGETS_W32 then
            writeOut os.fs.ttyTermios.toBytes
          else SyscallResult.trap mem os "unmodeled tty ioctl cmd"
      else SyscallResult.trap mem os "unmodeled stdio ioctl cmd"
    else if desc.kind != .localFile then
      SyscallResult.trap mem os "unmodeled non-file fd"
    else if cmd == FIONREAD_W32 then
      let fileLen := match os.fs.tree.inodes desc.ino with
        | some inode => inode.content.size
        | none => 0
      let avail : BitVec 32 := BitVec.ofNat 32 fileLen - BitVec.ofNat 32 desc.offset
      writeOut (leBytes32 avail)
    else if isTtyOnlyIoctl cmd then
      SyscallResult.retVal mem os (-ENOTTY)
    else
      SyscallResult.trap mem os "unmodeled ioctl cmd"

end AsmCore
