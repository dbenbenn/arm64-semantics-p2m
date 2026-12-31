/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Fs/Stat.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Path

/-!
# Linux `fstat`, `statx`, `readlinkat`, `fchmod`, & `fchmodat` Syscalls (`AsmCore.Syscalls.Fs.Stat`)

Models Linux `fstat` (`fs/stat.c` `newfstat`), `statx` (`fs/stat.c` `SYSCALL_DEFINE5(statx)`),
`readlinkat` (`fs/stat.c` `do_readlinkat`), `fchmod` (`fs/open.c` `SYSCALL_DEFINE2(fchmod)`), and
`fchmodat` (`fs/open.c` `SYSCALL_DEFINE3(fchmodat)`), parameterized by `SyscallAbi.encodeStat` for
the architecture-specific `struct stat` layout (e.g., 128-byte `include/uapi/asm-generic/stat.h`).
-/

@[expose] public section

namespace AsmCore

/-- Serialize a 128-byte little-endian `asm-generic` Linux `struct stat`
    (`include/uapi/asm-generic/stat.h:24`, `fs/stat.c:405` `cp_new_stat`) from inode number `ino`,
    `inode` (`st_mode`, `st_size`, `st_blocks`), and link count `nlink`. -/
def encodeGenericStat (ino : InodeId) (inode : FsInode) (nlink : Nat) : List (BitVec 8) :=
  let mode : BitVec 32 := inode.stMode.zeroExtend 32
  let sz : Nat := inode.content.size
  let blks : BitVec 64 := match inode.content.kind with
    | .regFile => BitVec.ofNat 64 ((sz + 511) / 512)
    | _        => 0#64
  leBytes64 0#64 ++ leBytes64 (BitVec.ofNat 64 ino) ++ leBytes32 mode ++
  leBytes32 (BitVec.ofNat 32 nlink) ++
  leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes64 0#64 ++ leBytes64 0#64 ++
  leBytes64 (BitVec.ofNat 64 sz) ++ leBytes32 4096#32 ++ leBytes32 0#32 ++ leBytes64 blks ++
  List.replicate 56 0#8

/-- Mode (`S_IFCHR | 0o666 = 0x21b6`) and device ID (`makedev(1, 9) = 0x109`) for `/dev/urandom`
    (`drivers/char/mem.c`, `drivers/char/random.c`). -/
def DEV_URANDOM_MODE : BitVec 32 := 0x21b6#32
def DEV_URANDOM_RDEV : BitVec 64 := 0x109#64

/-- Serialize a 128-byte little-endian `asm-generic` Linux `struct stat` for a character device
    (`include/uapi/asm-generic/stat.h:24`, `fs/stat.c:405` `cp_new_stat`) with `st_mode = mode`
    and `st_rdev = rdev` (`st_nlink = 1`, `st_size = 0`, `st_blksize = 4096`; synthetic `st_dev = 0`,
    `st_ino = 1`, and zero timestamps matching `encodeGenericStat`). -/
def encodeGenericDevStat (mode : BitVec 32) (rdev : BitVec 64) : List (BitVec 8) :=
  leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes32 mode ++ leBytes32 1#32 ++
  leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes64 rdev ++ leBytes64 0#64 ++
  leBytes64 0#64 ++ leBytes32 4096#32 ++ leBytes32 0#32 ++ leBytes64 0#64 ++
  List.replicate 56 0#8

/-- Execute `fstat(fd, statbuf)` (`fs/stat.c:525` `newfstat`). Models `.localFile`, `.localDir`,
    `.memfd`, `.oPath`, `.devUrandom`, and `.stdio` descriptors (`.pipe`, `.tty`, `.regFile`),
    returning `-EBADF` on closed fds and raising `.Exception` on unmodeled descriptors. -/
def execFstat (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let statbuf := args.a1
  let vaLim := abi.userVaLimit.toNat
  let writeStat (statBytes : List (BitVec 8)) : SyscallResult :=
    if !decide (statbuf.toNat + statBytes.length ≤ vaLim) then
      SyscallResult.retVal mem os EFAULT_RET
    else if !mem.canWrite statbuf statBytes.length then
      if mem.canWrite statbuf 1 then
        SyscallResult.trap mem os "unmodeled fstat partial-fault statbuf"
      else
        SyscallResult.retVal mem os EFAULT_RET
    else
      SyscallResult.retVal (mem.writeBytes statbuf statBytes) os 0#64
  match os.fs.lookupFd (args.a0.truncate 32) with
  | .errno err => SyscallResult.retVal mem os (-err)
  | .trap msg  => SyscallResult.trap mem os msg
  | .ok (fd, desc) =>
    if desc.kind == .stdio then
      let statBytes := match os.fs.stdioKindOf fd desc with
        | .regFile => abi.encodeStat rootInodeId (FsInode.ofFsEntry (.file os.fs.allStdin)) 1
        | .pipe    => abi.encodeDevStat 0x1180#32 0#64
        | .tty     => abi.encodeDevStat 0x2190#32 0#64
      writeStat statBytes
    else if desc.kind == .devUrandom then
      writeStat (abi.encodeDevStat DEV_URANDOM_MODE DEV_URANDOM_RDEV)
    else if !(desc.kind == .localFile || desc.kind == .localDir ||
              desc.kind == .memfd || desc.kind == .oPath) then
      SyscallResult.trap mem os "unmodeled non-file fd"
    else
      let inode := match os.fs.tree.inodes desc.ino with
        | some i => i
        | none   => if desc.kind == .localDir then FsInode.ofFsEntry .dir else FsInode.ofFsEntry (.file [])
      writeStat (abi.encodeStat desc.ino inode (os.fs.tree.linkCount desc.ino))

/-- Linux `STATX_BASIC_STATS` mask (`0x07ff`, `include/uapi/linux/stat.h:214`). -/
def STATX_BASIC_STATS : BitVec 32 := 0x07ff#32

/-- Serialize a 256-byte (`0x100`) little-endian Linux `struct statx`
    (`include/uapi/linux/stat.h:99-193`, `fs/stat.c:700` `cp_statx`) from inode number `ino`,
    `inode` (`stx_mode`, `stx_size`, `stx_blocks`), and link count `nlink`. -/
def encodeStatx (ino : InodeId) (inode : FsInode) (nlink : Nat) : List (BitVec 8) :=
  let sz : Nat := inode.content.size
  let blks : BitVec 64 := match inode.content.kind with
    | .regFile => BitVec.ofNat 64 ((sz + 511) / 512)
    | _        => 0#64
  leBytes32 STATX_BASIC_STATS ++
  leBytes32 4096#32 ++
  leBytes64 0#64 ++
  leBytes32 (BitVec.ofNat 32 nlink) ++
  leBytes32 0#32 ++
  leBytes32 0#32 ++
  leBytes16 inode.stMode ++
  leBytes16 0#16 ++
  leBytes64 (BitVec.ofNat 64 ino) ++
  leBytes64 (BitVec.ofNat 64 sz) ++
  leBytes64 blks ++
  leBytes64 0#64 ++
  List.replicate 192 0#8

/-- Execute `statx(dfd, pathname, flags, mask, statxbuf)` (`fs/stat.c:804` `SYSCALL_DEFINE5(statx)`
    -> `do_statx` / `do_statx_fd` -> `vfs_statx` -> `cp_statx`):
    - rejects `mask & STATX__RESERVED` (`0x80000000`), mutually exclusive `AT_STATX_SYNC_TYPE`
      (`0x6000`), and flags outside `AT_SYMLINK_NOFOLLOW | AT_NO_AUTOMOUNT | AT_EMPTY_PATH |
      AT_STATX_SYNC_TYPE` (`0x7900`) with `-EINVAL`;
    - handles `pathname == NULL` with `AT_EMPTY_PATH` (`getname_maybe_null` returns `NULL`:
      `dfd ≥ 0` takes `do_statx_fd`, while `dfd == AT_FDCWD < 0` falls through `do_statx` ->
      `filename_lookup` -> `path_init` on `cwd` and other negative `dfd`s return `-EBADF`),
      otherwise reads `pathname` via `readCString` and resolves via `resolveAtPath`;
    - writes the 256-byte `encodeStatx` payload to `statxbuf`, returning `-EFAULT` on
      unwritable/out-of-VA buffers and failing closed on partial-fault `copy_to_user`;
    - `[INTENTIONAL_SCOPE]`: fails closed on `AT_EMPTY_PATH` against non-inode descriptors
      (`.stdio`, `.socket _`, `.custom _`), opaque symlink traversal, or partial-fault
      `copy_to_user`. -/
def execStatx (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let dfd      := args.a0.truncate 32
  let pathname := args.a1
  let flags    := args.a2.truncate 32
  let mask     := args.a3.truncate 32
  let statxbuf := args.a4
  let knownFlags : BitVec 32 := AT_SYMLINK_NOFOLLOW_W32 ||| 0x0800#32 ||| AT_EMPTY_PATH_W32 ||| 0x6000#32
  if (mask &&& 0x80000000#32) != 0#32 || (flags &&& 0x6000#32) == 0x6000#32 ||
      (flags &&& ~~~knownFlags) != 0#32 then
    SyscallResult.retVal mem os (-EINVAL)
  else
    let allowEmpty := (flags &&& AT_EMPTY_PATH_W32) != 0#32
    let followLast := (flags &&& AT_SYMLINK_NOFOLLOW_W32) == 0#32
    let pathRes : FsResolve String :=
      if pathname == 0#64 && allowEmpty then .ok ""
      else readCString mem pathname
    match pathRes with
    | .errno e  => SyscallResult.retVal mem os (-e)
    | .trap msg => SyscallResult.trap mem os msg
    | .ok rawPath =>
      match resolveAtPath os.fs dfd rawPath (followLast := followLast) (allowEmpty := allowEmpty) with
      | .errno e  => SyscallResult.retVal mem os (-e)
      | .trap msg => SyscallResult.trap mem os msg
      | .ok (_, _, none) => SyscallResult.retVal mem os (-ENOENT)
      | .ok (_, _, some targetIno) =>
        match os.fs.tree.inodes targetIno with
        | none => SyscallResult.retVal mem os (-ENOENT)
        | some inode =>
          let vaLim := abi.userVaLimit.toNat
          if !decide (statxbuf.toNat + 256 ≤ vaLim) || !mem.canWrite statxbuf 256 then
            if !decide (statxbuf.toNat + 256 ≤ vaLim) || !mem.canWrite statxbuf 1 then
              SyscallResult.retVal mem os EFAULT_RET
            else
              SyscallResult.trap mem os "unmodeled statx partial-fault copy_to_user"
          else
            let bytes := encodeStatx targetIno inode (os.fs.tree.linkCount targetIno)
            SyscallResult.retVal (mem.writeBytes statxbuf bytes) os 0#64

/-- Relational `readlinkat(dfd, pathname, buf, bufsiz)` (`fs/stat.c:559,596` `do_readlinkat` ->
    `vfs_readlink` -> `fs/namei.c:6372` `readlink_copy`):
    - checks signed 32-bit `bufsiz <= 0` (`-EINVAL`) before pathname lookup;
    - reads `pathname` via `readCString` and resolves directly via `resolveAtPath` (preserving any
      trailing `'/'` so `lookup_last` follows symlinks before trailing `'/'`) with
      `followLast := false`, `allowEmpty := true` (`LOOKUP_EMPTY`, returning `-ENOENT` on empty
      path targeting a non-symlink and `-EINVAL` on non-empty path targeting a non-symlink);
    - on `.symlink bs`: deterministically writes raw `bs.take n` (`n := min bufsiz.toNat bs.length`,
      no NUL terminator) to `buf` and returns `n`;
    - on `.opaqueSymlink len` (`[INTENTIONAL_OVERAPPROX]`): non-deterministically allows any
      NUL-free `outBytes : List (BitVec 8)` of length `n := min bufsiz.toNat len` written to
      `buf` and returns `n`;
    - `[INTENTIONAL_SCOPE]`: fails closed on partial-fault `copy_to_user`, opaque intermediate
      symlink traversal, or unmodeled `AT_EMPTY_PATH` descriptor kinds. -/
def execReadlinkatRel (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : SyscallResult → Prop) : Prop :=
  let dfd      := args.a0.truncate 32
  let pathname := args.a1
  let buf      := args.a2
  let bufsiz   := args.a3.truncate 32
  if bufsiz.sle 0#32 then
    post (SyscallResult.retVal mem os (-EINVAL))
  else
    match readCString mem pathname with
    | .errno e  => post (SyscallResult.retVal mem os (-e))
    | .trap msg => post (SyscallResult.trap mem os msg)
    | .ok rawPath =>
      match resolveAtPath os.fs dfd rawPath (followLast := false) (allowEmpty := true) with
      | .errno e  => post (SyscallResult.retVal mem os (-e))
      | .trap msg => post (SyscallResult.trap mem os msg)
      | .ok (_, _, none) => post (SyscallResult.retVal mem os (-ENOENT))
      | .ok (_, _, some targetIno) =>
        match os.fs.tree.inodes targetIno with
        | none => post (SyscallResult.retVal mem os (-ENOENT))
        | some inode =>
          let vaLim := abi.userVaLimit.toNat
          match inode.content with
          | .symlink bs =>
            let n := min bufsiz.toNat bs.length
            if !decide (buf.toNat + n ≤ vaLim) || !mem.canWrite buf n then
              if !decide (buf.toNat + n ≤ vaLim) || !mem.canWrite buf 1 then
                post (SyscallResult.retVal mem os EFAULT_RET)
              else
                post (SyscallResult.trap mem os "unmodeled readlinkat partial-fault copy_to_user")
            else
              post (SyscallResult.retVal (mem.writeBytes buf (bs.take n)) os (BitVec.ofNat 64 n))
          | .opaqueSymlink len =>
            let n := min bufsiz.toNat len
            if !decide (buf.toNat + n ≤ vaLim) || !mem.canWrite buf n then
              if !decide (buf.toNat + n ≤ vaLim) || !mem.canWrite buf 1 then
                post (SyscallResult.retVal mem os EFAULT_RET)
              else
                post (SyscallResult.trap mem os "unmodeled readlinkat partial-fault copy_to_user")
            else
              ∃ outBytes : List (BitVec 8),
                outBytes.length = n ∧ 0#8 ∉ outBytes ∧
                post (SyscallResult.retVal (mem.writeBytes buf outBytes) os (BitVec.ofNat 64 n))
          | _ =>
            post (SyscallResult.retVal mem os (if rawPath.isEmpty then -ENOENT else -EINVAL))

/-- Execute `fchmod(fd, mode)` (`fs/open.c:706` `SYSCALL_DEFINE2(fchmod)` -> `vfs_fchmod` ->
    `chmod_common`):
    - returns `-EBADF` on negative/unmapped fds and on `.oPath` (`FMODE_PATH`) fds;
    - updates the target inode's permission bits to `mode.truncate 16 &&& S_IALLUGO` and returns
      `0` (or `-EOPNOTSUPP` if the inode is a symlink, `fs/attr.c:457`);
    - `[INTENTIONAL_SCOPE]`: fails closed on unmodeled `.stdio`, `.socket _`, and `.custom _` fds
      (in Linux `fchmod` on non-`O_PATH` `pipefs`/`sockfs`/owned stdio fds invokes `chmod_common`
      rather than returning `-EBADF`). -/
def execFchmod (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let newMode := args.a1.truncate 16 &&& S_IALLUGO
  match os.fs.lookupFd (args.a0.truncate 32) with
  | .errno err => SyscallResult.retVal mem os (-err)
  | .trap msg  => SyscallResult.trap mem os msg
  | .ok (_, desc) =>
    match desc.kind with
    | .localFile | .localDir | .memfd =>
      match os.fs.tree.inodes desc.ino with
      | some inode =>
        if inode.content.kind == .symlink then
          SyscallResult.retVal mem os (-EOPNOTSUPP)
        else
          let fs' := os.fs.setTree (os.fs.tree.updateInode desc.ino fun i => { i with mode := newMode })
          SyscallResult.retVal mem (os.setFs fs') 0#64
      | none =>
        let fs' := os.fs.setTree (os.fs.tree.updateInode desc.ino fun i => { i with mode := newMode })
        SyscallResult.retVal mem (os.setFs fs') 0#64
    | .oPath =>
      SyscallResult.retVal mem os (-EBADF)
    | .stdio | .socket _ | .devUrandom | .eventfd _ | .epoll _ | .pipeEnd _ _ | .custom _ =>
      SyscallResult.trap mem os "unmodeled non-file fd"

/-- Execute `fchmodat(dfd, pathname, mode)` (`fs/open.c:747` `SYSCALL_DEFINE3(fchmodat)` ->
    `do_fchmodat(dfd, pathname, mode, 0)` -> `chmod_common`):
    - 3-argument Linux syscall (`a3` is completely ignored);
    - reads `pathname` via `readCString` and resolves with `followLast := true`,
      `allowEmpty := false`;
    - updates the target inode's permission bits to `mode.truncate 16 &&& S_IALLUGO` and returns
      `0` (or `-EOPNOTSUPP` if the resolved inode is a symlink, `fs/attr.c:457`). -/
def execFchmodat (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let dfd      := args.a0.truncate 32
  let pathname := args.a1
  let newMode  := args.a2.truncate 16 &&& S_IALLUGO
  match readCString mem pathname with
  | .errno e  => SyscallResult.retVal mem os (-e)
  | .trap msg => SyscallResult.trap mem os msg
  | .ok rawPath =>
    match resolveAtPath os.fs dfd rawPath (followLast := true) with
    | .errno e  => SyscallResult.retVal mem os (-e)
    | .trap msg => SyscallResult.trap mem os msg
    | .ok (_, _, none) => SyscallResult.retVal mem os (-ENOENT)
    | .ok (_, _, some targetIno) =>
      match os.fs.tree.inodes targetIno with
      | none => SyscallResult.retVal mem os (-ENOENT)
      | some inode =>
        if inode.content.kind == .symlink then
          SyscallResult.retVal mem os (-EOPNOTSUPP)
        else
          let fs' := os.fs.setTree (os.fs.tree.updateInode targetIno fun i => { i with mode := newMode })
          SyscallResult.retVal mem (os.setFs fs') 0#64

/-- `newfstatat(dfd, pathname, statbuf, flags)` (`fs/stat.c:488` `SYSCALL_DEFINE4(newfstatat)` ->
    `vfs_fstatat` -> `cp_new_stat`): supports `AT_FDCWD` / open-directory `dfd`,
    `AT_SYMLINK_NOFOLLOW`, and `AT_EMPTY_PATH` on open descriptors, serializing via
    `abi.encodeStat`. Unmodeled flag bits fail closed (`[INTENTIONAL_SCOPE]`). -/
def execNewfstatat (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let dfd     := args.a0.truncate 32
  let pathPtr := args.a1
  let statbuf := args.a2
  let flags   := args.a3.truncate 32
  let knownMask := AT_SYMLINK_NOFOLLOW_W32 ||| AT_EMPTY_PATH_W32
  let vaLim := abi.userVaLimit.toNat
  if (flags &&& (~~~knownMask)) != 0#32 then
    SyscallResult.trap mem os "unmodeled newfstatat flags"
  else
    let allowEmpty := (flags &&& AT_EMPTY_PATH_W32) != 0#32
    let followLast := (flags &&& AT_SYMLINK_NOFOLLOW_W32) == 0#32
    -- Linux `vfs_fstatat` (`fs/stat.c:365-374`) uses `filename_maybe_null`, permitting
    -- `pathname == NULL` when `AT_EMPTY_PATH` is set.
    let pathRes :=
      if pathPtr == 0#64 && allowEmpty then .ok ""
      else readCString mem pathPtr
    match pathRes with
    | .trap msg  => SyscallResult.trap mem os msg
    | .errno err => SyscallResult.retVal mem os (-err)
    | .ok rawPath =>
      if rawPath.isEmpty && allowEmpty && !dfd.slt 0#32 then
        execFstat abi { args with a0 := args.a0, a1 := statbuf } mem os
      else
        match resolveAtPath os.fs dfd rawPath (followLast := followLast) (allowEmpty := allowEmpty) with
        | .trap msg  => SyscallResult.trap mem os msg
        | .errno err => SyscallResult.retVal mem os (-err)
        | .ok (_, _, none) => SyscallResult.retVal mem os (-ENOENT)
        | .ok (_, _, some targetIno) =>
          match os.fs.tree.inodes targetIno with
          | none => SyscallResult.retVal mem os (-ENOENT)
          | some inode =>
            let statBytes := abi.encodeStat targetIno inode (os.fs.tree.linkCount targetIno)
            if !decide (statbuf.toNat + statBytes.length ≤ vaLim) then
              SyscallResult.retVal mem os EFAULT_RET
            else if !mem.canWrite statbuf statBytes.length then
              if mem.canWrite statbuf 1 then
                SyscallResult.trap mem os "unmodeled newfstatat partial-fault statbuf"
              else
                SyscallResult.retVal mem os EFAULT_RET
            else
              SyscallResult.retVal (mem.writeBytes statbuf statBytes) os 0#64

/-- Legacy `stat(pathname, statbuf)` (`fs/stat.c:455`) forwarded to
    `newfstatat(AT_FDCWD, pathname, statbuf, 0)`. -/
def execStat (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  execNewfstatat abi
    { a0 := AT_FDCWD_W32.signExtend 64, a1 := args.a0, a2 := args.a1, a3 := 0#64, sp := args.sp }
    mem os

/-- Legacy `lstat(pathname, statbuf)` (`fs/stat.c:469`) forwarded to
    `newfstatat(AT_FDCWD, pathname, statbuf, AT_SYMLINK_NOFOLLOW)`. -/
def execLstat (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  execNewfstatat abi
    { a0 := AT_FDCWD_W32.signExtend 64, a1 := args.a0, a2 := args.a1,
      a3 := AT_SYMLINK_NOFOLLOW_W32.zeroExtend 64, sp := args.sp }
    mem os

end AsmCore
