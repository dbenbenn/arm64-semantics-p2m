/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Fs/Utimes.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Path

/-!
# Linux `utimensat` Syscall (`AsmCore.Syscalls.Fs.Utimes`)

Models Linux `utimensat` (`fs/utimes.c:13-159` `SYSCALL_DEFINE4(utimensat)` -> `do_utimes` ->
`do_utimes_fd` / `do_utimes_path` -> `vfs_utimes`) and UAPI `UTIME_NOW`/`UTIME_OMIT` constants
(`include/linux/stat.h:15-16`).
-/

@[expose] public section

namespace AsmCore

/-- Special `tv_nsec` sentinel requesting the current time (`(1 << 30) - 1`, `include/linux/stat.h:15`). -/
def UTIME_NOW : BitVec 64 := 0x3fffffff#64

/-- Special `tv_nsec` sentinel leaving a timestamp unchanged (`(1 << 30) - 2`, `include/linux/stat.h:16`). -/
def UTIME_OMIT : BitVec 64 := 0x3ffffffe#64

/-- Validate a `tv_nsec` field for `utimensat` (`fs/utimes.c:13-19` `nsec_valid`):
    accepts `UTIME_NOW`, `UTIME_OMIT`, or `0 ≤ ns < NSEC_PER_SEC`. -/
def isValidUtimeNsec (ns : BitVec 64) : Bool :=
  ns == UTIME_NOW || ns == UTIME_OMIT || (!ns.slt 0#64 && ns.toNat < NSEC_PER_SEC)

/-- Execute `utimensat(dfd, pathname, times, flags)` (`fs/utimes.c:142` `SYSCALL_DEFINE4(utimensat)`
    -> `do_utimes` -> `do_utimes_fd` / `do_utimes_path` -> `vfs_utimes`):
    - when `times != NULL`, reads two 16-byte `struct __kernel_timespec` records (`readTimespec`,
      `-EFAULT` on wrap/unreadable memory, `.trap` on lazy-free); if both `tv_nsec` values equal
      `UTIME_OMIT`, returns `0` immediately without inspecting `dfd`, `pathname`, or `flags`
      (`fs/utimes.c:152-155`);
    - when `pathname == NULL && dfd != AT_FDCWD`, runs `do_utimes_fd`: rejects `flags != 0` with
      `-EINVAL`, requires an open non-`.oPath` descriptor (`-EBADF` otherwise), and
      validates both `tv_nsec` fields (`-EINVAL`);
    - otherwise runs `do_utimes_path`: rejects flags outside `AT_SYMLINK_NOFOLLOW | AT_EMPTY_PATH`
      with `-EINVAL`, reads `pathname` via `readCString` (`-EFAULT` when `pathname == NULL` with
      `dfd == AT_FDCWD`), resolves via `resolveAtPath` (enforcing owner `S_IXUSR` traversal on
      ancestor directories; the file owner may always set timestamps regardless of target mode
      bits), verifies the target inode exists (`-ENOENT`), and validates both `tv_nsec` fields
      (`-EINVAL`);
    - `[INTENTIONAL_SCOPE]`: stateless timestamp model (inode timestamps are reported as zero in
      `stat`/`statx`), and fails closed on `.stdio`/`.socket _`/`.custom _` descriptors in
      `do_utimes_fd` or unmodeled `AT_EMPTY_PATH` descriptor kinds. -/
def execUtimensat (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let dfd      := args.a0.truncate 32
  let pathname := args.a1
  let times    := args.a2
  let flags    := args.a3.truncate 32
  let vaLim    := abi.userVaLimit.toNat
  let timesCheck : FsResolve (Bool × Bool) :=
    if times == 0#64 then .ok (false, true)
    else if !decide (times.toNat + 16 ≤ vaLim) then .errno EFAULT
    else
      match readTimespec mem times with
      | .errno e  => .errno e
      | .trap msg => .trap msg
      | .ok t0 =>
        if !decide (times.toNat + 32 ≤ vaLim) then .errno EFAULT
        else
          match readTimespec mem (times + 16#64) with
          | .errno e  => .errno e
          | .trap msg => .trap msg
          | .ok t1 =>
            .ok (t0.2 == UTIME_OMIT && t1.2 == UTIME_OMIT,
                 isValidUtimeNsec t0.2 && isValidUtimeNsec t1.2)
  match timesCheck with
  | .errno e  => SyscallResult.retVal mem os (-e)
  | .trap msg => SyscallResult.trap mem os msg
  | .ok (bothOmit, nsecOk) =>
    if bothOmit then
      SyscallResult.retVal mem os 0#64
    else if pathname == 0#64 && dfd != AT_FDCWD_W32 then
      if flags != 0#32 then
        SyscallResult.retVal mem os (-EINVAL)
      else
        match os.fs.lookupFd dfd with
        | .errno err => SyscallResult.retVal mem os (-err)
        | .trap msg  => SyscallResult.trap mem os msg
        | .ok (_, desc) =>
          match desc.kind with
          | .localFile | .localDir | .memfd =>
            if !nsecOk then SyscallResult.retVal mem os (-EINVAL)
            else SyscallResult.retVal mem os 0#64
          | .oPath => SyscallResult.retVal mem os (-EBADF)
          | .stdio | .socket _ | .devUrandom | .eventfd _ | .epoll _ | .pipeEnd _ _ | .custom _ => SyscallResult.trap mem os "unmodeled non-file fd"
    else
      if (flags &&& ~~~(AT_SYMLINK_NOFOLLOW_W32 ||| AT_EMPTY_PATH_W32)) != 0#32 then
        SyscallResult.retVal mem os (-EINVAL)
      else
        match readCString mem pathname with
        | .errno e  => SyscallResult.retVal mem os (-e)
        | .trap msg => SyscallResult.trap mem os msg
        | .ok rawPath =>
          let followLast := (flags &&& AT_SYMLINK_NOFOLLOW_W32) == 0#32
          let allowEmpty := (flags &&& AT_EMPTY_PATH_W32) != 0#32
          match resolveAtPath os.fs dfd rawPath (followLast := followLast) (allowEmpty := allowEmpty) with
          | .errno e  => SyscallResult.retVal mem os (-e)
          | .trap msg => SyscallResult.trap mem os msg
          | .ok (_, _, none) => SyscallResult.retVal mem os (-ENOENT)
          | .ok (_, _, some targetIno) =>
            match os.fs.tree.inodes targetIno with
            | none => SyscallResult.retVal mem os (-ENOENT)
            | some _ =>
              if !nsecOk then SyscallResult.retVal mem os (-EINVAL)
              else SyscallResult.retVal mem os 0#64

end AsmCore
