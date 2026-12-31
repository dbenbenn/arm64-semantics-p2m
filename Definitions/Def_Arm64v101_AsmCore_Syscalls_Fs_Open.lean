/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Fs/Open.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Path

/-!
# Linux VFS `openat`, `openat2`, `close`, & `fchdir` Syscalls (`AsmCore.Syscalls.Fs.Open`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `fs/open.c:571` (`SYSCALL_DEFINE1(fchdir, unsigned int, fd)`)
  - `fs/open.c:1185-1355` (`build_open_how`, `build_open_flags`)
  - `fs/open.c:1408-1467` (`do_sys_openat2`, `SYSCALL_DEFINE4(openat)`, `SYSCALL_DEFINE4(openat2)`)
  - `fs/open.c:1545` (`SYSCALL_DEFINE1(close, unsigned int, fd)` -> `file_close_fd`)
  - `fs/namei.c:4231` (`may_open`), `fs/namei.c:4703` (`lookup_fast_for_open`),
    `fs/namei.c:4788` (`do_open`), `fs/namei.c:4967` (`do_o_path`)
  - `include/uapi/asm-generic/fcntl.h:19` (`O_RDONLY .. O_PATH`, `AT_FDCWD = -100`)
  - `include/uapi/linux/openat2.h:19` (`struct open_how`, `RESOLVE_*`)
  - `include/uapi/linux/stat.h:32` (`S_IRUSR | S_IWUSR = 0o600` owner read-write mode bits)
-/

@[expose] public section

namespace AsmCore

/-- Architecture-independent Linux `openat` constants (`include/uapi/asm-generic/fcntl.h`).
    Architecture-varying flags (`O_DIRECTORY`, `O_NOFOLLOW`, `O_LARGEFILE`) come from `SyscallAbi`. -/
def O_CREAT_W32  : BitVec 32 := 0x00040#32
def O_EXCL_W32   : BitVec 32 := 0x00080#32
def O_NOCTTY_W32 : BitVec 32 := 0x00100#32
def O_TRUNC_W32  : BitVec 32 := 0x00200#32
def O_APPEND_W32 : BitVec 32 := 0x00400#32
def O_PATH_W32   : BitVec 32 := 0x200000#32

/-- Linux `openat2(2)` `struct open_how.resolve` flags (`include/uapi/linux/openat2.h:33-44`). -/
def RESOLVE_NO_XDEV       : BitVec 64 := 0x01#64
def RESOLVE_NO_MAGICLINKS : BitVec 64 := 0x02#64
def RESOLVE_NO_SYMLINKS   : BitVec 64 := 0x04#64
def RESOLVE_BENEATH       : BitVec 64 := 0x08#64
def RESOLVE_IN_ROOT       : BitVec 64 := 0x10#64

/-- Mask of modeled `openat` flags for `abi` (combining generic flags with `abi.oDirectory`,
    `abi.oNofollow`, and `abi.oLargefile`). -/
def openatKnownMask (abi : SyscallAbi) : BitVec 32 :=
  0x3#32 ||| O_CREAT_W32 ||| O_EXCL_W32 ||| O_NOCTTY_W32 ||| O_TRUNC_W32 |||
  O_APPEND_W32 ||| O_NONBLOCK_W32 ||| abi.oDirectory.truncate 32 ||| abi.oNofollow.truncate 32 |||
  abi.oLargefile.truncate 32 ||| O_CLOEXEC_W32 ||| O_PATH_W32

/-- True when `rawPath` ends with `'/'` after a non-`"."`/non-`".."` final segment (`LAST_NORM` +
    trailing slash in Linux `fs/namei.c:4707`, e.g. `"dir/"`, `"reg/"`, `"newslash/"`). -/
def trailingNormSlash (rawPath : String) : Bool :=
  if !hasTrailingSlash rawPath then false
  else
    match ((splitSlash rawPath).filter (!·.isEmpty)).reverse with
    | last :: _ => last != "." && last != ".."
    | [] => false

/-- True when `rawPath` is an absolute path normalizing to `/dev/urandom` (including redundant
    `'/'` or internal `'.'` segments; trailing `'/'` or `'.'` forms are rejected in `openatPure`).
    - `[INTENTIONAL_SCOPE]`: Relative `"dev/urandom"` resolves against the working-directory
      `FsTree`, while unnormalized `".."` absolute paths (e.g. `"/dev/../dev/urandom"`), opening
      `"/dev"` directly, non-readonly (`O_WRONLY`/`O_RDWR`) or `O_PATH` opens of `/dev/urandom`,
      path-based `statx`/`newfstatat` on `"/dev/urandom"`, and `openat2` with `RESOLVE_NO_XDEV`
      (Linux returns `-EXDEV` when `/dev` is a separate `devtmpfs` mount, which this model does
      not track) fail closed with `.Exception`. -/
def isDevUrandomPath (rawPath : String) : Bool :=
  hasLeadingSlash rawPath && normalizePath rawPath == ["dev", "urandom"]

/-- Outcome of `openat` / `openat2` against `fs : FsState`:
    - `opened fd fs' changedPath?`: allocates `fd` in `fs'`, optionally appending
      `TraceEvent.fileChanged path` when a file was newly created or truncated (`O_TRUNC`);
    - `errno err`: returns negative errno `-err`, leaving `fs` and `trace` unchanged;
    - `trap msg`: sets `status := .Exception msg` when inputs fall outside the modeled scope. -/
inductive OpenVerdict where
  | opened (fd : BitVec 64) (fs' : FsState) (changedPath? : Option String)
  | errno  (err : BitVec 64)
  | trap   (msg : String)
  deriving Inhabited

/-- Validate `openat` `flags` before copying the user pathname (`fs/open.c:1185-1414`
    `build_open_how` -> `build_open_flags` before `getname_flags`):
    - returns `some (.trap "unmodeled openat flags")` on unknown flag bits or (when `O_PATH` is
      not set) invalid access mode `3`;
    - when `O_PATH` is set (`openat(2)` semantics in `build_open_how`), ignores non-`O_PATH_FLAGS`
      bits (`O_CREAT`, `O_TRUNC`, access mode);
    - otherwise returns `some (.errno EINVAL)` when both `O_CREAT` and `O_DIRECTORY` are set. -/
def checkOpenFlags (abi : SyscallAbi) (flags : BitVec 32) : Option OpenVerdict :=
  let oDir := abi.oDirectory.truncate 32
  if (flags &&& ~~~(openatKnownMask abi)) != 0#32 then
    some (.trap "unmodeled openat flags")
  else if (flags &&& O_PATH_W32) != 0#32 then
    none
  else if (flags &&& 3#32) == 3#32 then
    some (.trap "unmodeled openat flags")
  else if (flags &&& O_CREAT_W32) != 0#32 && (flags &&& oDir) != 0#32 then
    some (.errno EINVAL)
  else
    none

/-- Unified pure `openat` / `openat2` decision core over `fs` backed by `resolveAtPath`:
    - validates `flags` via `checkOpenFlags`, then allocates the lowest free descriptor via
      `fs.allocFdFrom 0` (`-EMFILE` if full);
    - honors `fs.cwd`, `fs.umask`, `O_PATH` (ignoring `O_CREAT`/`O_TRUNC` and skipping
      target r/w DAC checks), `O_NOFOLLOW`, `O_CREAT | O_EXCL` (`followLast := false` so existing
      symlinks return `-EEXIST`), `O_CREAT` + trailing `'/'` (`-EISDIR` before final `NAME_MAX`,
      after validating parent path via `resolveAtPath`), and `openat2` `RESOLVE_*` scoping flags;
    - enforces owner DAC via `checkOwnerPerm` (parent `S_IWUSR` on creation without checking the
      newly created file's mode; `S_IRUSR`/`S_IWUSR` on existing targets, with `O_TRUNC` requiring
      `S_IWUSR` even under `O_RDONLY | O_TRUNC`);
    - updates `fs.tree` directly on creation (`O_CREAT`) and truncation (`O_TRUNC`) and invalidates
      parent directory snapshots on creation. -/
def openatPure (abi : SyscallAbi) (fs : FsState) (dfd : BitVec 32)
    (rawPath : String) (flags mode : BitVec 32) (resolveFlags : BitVec 64 := 0#64) :
    OpenVerdict :=
  match checkOpenFlags abi flags with
  | some v => v
  | none =>
    match fs.allocFdFrom 0 with
    | none => .errno EMFILE
    | some fd =>
      let hasPath     := (flags &&& O_PATH_W32) != 0#32
      let hasCreat    := !hasPath && (flags &&& O_CREAT_W32) != 0#32
      let hasExcl     := !hasPath && (flags &&& O_EXCL_W32) != 0#32
      let hasTrunc    := !hasPath && (flags &&& O_TRUNC_W32) != 0#32
      let hasAppend   := !hasPath && (flags &&& O_APPEND_W32) != 0#32
      let hasNonblock := !hasPath && (flags &&& O_NONBLOCK_W32) != 0#32
      let hasDir      := (flags &&& abi.oDirectory.truncate 32) != 0#32
      let hasNoFollow := (flags &&& abi.oNofollow.truncate 32) != 0#32
      let hasCloexec  := (flags &&& O_CLOEXEC_W32) != 0#32
      let acc : FdAccessMode :=
        if (flags &&& 3#32) == 0#32 then .rdonly
        else if (flags &&& 3#32) == 1#32 then .wronly
        else .rdwr
      let noMagiclinks := (resolveFlags &&& RESOLVE_NO_MAGICLINKS) != 0#64
      let noSymlinks   := (resolveFlags &&& RESOLVE_NO_SYMLINKS) != 0#64
      let beneath      := (resolveFlags &&& RESOLVE_BENEATH) != 0#64
      let inRoot       := (resolveFlags &&& RESOLVE_IN_ROOT) != 0#64
      let noXdev       := (resolveFlags &&& RESOLVE_NO_XDEV) != 0#64
      let followLast   := !hasNoFollow && !(hasCreat && hasExcl)
      if isDevUrandomPath rawPath && !beneath && !inRoot && !noXdev then
        let trailingDot := match ((splitSlash rawPath).filter (!·.isEmpty)).reverse with
          | "." :: _ => true
          | _ => false
        let trailingSlash := trailingNormSlash rawPath
        if hasPath then
          .trap "unmodeled O_PATH on /dev/urandom"
        else if trailingDot then
          .errno ENOTDIR
        else if hasCreat && trailingSlash then
          .errno EISDIR
        else if trailingSlash || hasDir then
          .errno ENOTDIR
        else if hasCreat && hasExcl then
          .errno EEXIST
        else if acc != .rdonly then
          .trap "unmodeled non-readonly open of /dev/urandom"
        else
          let fs' := fs.setFd fd
            (some { ino := 0, accMode := .rdonly, append := hasAppend,
                    cloexec := hasCloexec, nonblock := hasNonblock, offset := 0,
                    kind := .devUrandom })
          .opened fd fs' none
      else if hasCreat && trailingNormSlash rawPath then
        let parentSegs := ((splitSlash rawPath).filter (!·.isEmpty)).dropLast
        let parentQuery :=
          (if hasLeadingSlash rawPath then "/" else "") ++
            FsPath.toPathString (parentSegs ++ ["."])
        match resolveAtPath fs dfd parentQuery (followLast := true)
            (beneath := beneath) (inRoot := inRoot) (noSymlinks := noSymlinks)
            (noMagiclinks := noMagiclinks) with
        | .trap msg => .trap msg
        | .errno err => .errno err
        | .ok _ => .errno EISDIR
      else
        match resolveAtPath fs dfd rawPath (followLast := followLast)
            (beneath := beneath) (inRoot := inRoot) (noSymlinks := noSymlinks)
            (noMagiclinks := noMagiclinks) with
        | .trap msg => .trap msg
        | .errno err => .errno err
        | .ok (parentPath?, targetPath?, none) =>
          if !hasCreat then .errno ENOENT
          else
            match parentPath?, targetPath? with
            | some parentPath, some newPath =>
              match fs.tree.lookupName parentPath with
              | none => .errno ENOENT
              | some parentIno =>
                match fs.tree.inodes parentIno with
                | none => .errno ENOENT
                | some parentInode =>
                  match checkOwnerPerm parentInode S_IWUSR with
                  | .errno e => .errno e
                  | .trap msg => .trap msg
                  | .ok () =>
                    let newMode := (mode.truncate 16 &&& S_IALLUGO) &&& ~~~fs.umask
                    let (t1, newIno) := fs.tree.allocInode { mode := newMode, content := .file [] }
                    let t2 := t1.setName newPath (some newIno)
                    let fs1 := (fs.setTree t2).invalidateDirSnapshots parentIno
                    let fs2 := fs1.setFd fd
                      (some { ino := newIno, accMode := acc, append := hasAppend,
                              cloexec := hasCloexec, nonblock := hasNonblock, offset := 0,
                              kind := .localFile })
                    .opened fd fs2 (some newPath.toPathString)
            | _, _ => .errno ENOENT
        | .ok (_, targetPath?, some targetIno) =>
          match fs.tree.inodes targetIno with
          | none => .errno ENOENT
          | some inode =>
            if hasPath then
              if hasDir && inode.content != .dir then .errno ENOTDIR
              else
                let fs' := fs.setFd fd
                  (some { ino := targetIno, accMode := .rdonly, append := false,
                          cloexec := hasCloexec, nonblock := false, offset := 0,
                          kind := .oPath })
                .opened fd fs' none
            else if hasCreat && hasExcl then
              .errno EEXIST
            else
              match inode.content with
              | .dir =>
                if hasCreat || acc != .rdonly || hasTrunc then .errno EISDIR
                else
                  match checkOwnerPerm inode S_IRUSR with
                  | .errno e => .errno e
                  | .trap msg => .trap msg
                  | .ok () =>
                    let fs' := fs.setFd fd
                      (some { ino := targetIno, accMode := .rdonly, append := hasAppend,
                              cloexec := hasCloexec, nonblock := hasNonblock, offset := 0,
                              kind := .localDir })
                    .opened fd fs' none
              | .symlink _ | .opaqueSymlink _ =>
                if hasDir then .errno ENOTDIR else .errno ELOOP
              | .file _ | .opaqueFile _ =>
                if hasDir then .errno ENOTDIR
                else
                  let reqBits : BitVec 16 :=
                    (if acc.canRead then S_IRUSR else 0#16) |||
                    (if acc.canWrite || hasTrunc then S_IWUSR else 0#16)
                  match checkOwnerPerm inode reqBits with
                  | .errno e => .errno e
                  | .trap msg => .trap msg
                  | .ok () =>
                    let path? := targetPath?.orElse fun _ => fs.tree.pathOf targetIno
                    let fs1 :=
                      if hasTrunc then
                        fs.setTree (fs.tree.updateInode targetIno fun i => { i with content := .file [] })
                      else fs
                    let fs2 := fs1.setFd fd
                      (some { ino := targetIno, accMode := acc, append := hasAppend,
                              cloexec := hasCloexec, nonblock := hasNonblock, offset := 0,
                              kind := .localFile })
                    .opened fd fs2 (if hasTrunc then path?.map FsPath.toPathString else none)

/-- Apply an `OpenVerdict` to `(mem, os)` yielding a `SyscallResult`. -/
def applyOpenVerdict (mem : Memory) (os : LinuxOsState) : OpenVerdict → SyscallResult
  | .opened fd fs' none     => SyscallResult.retVal mem (os.setFs fs') fd
  | .opened fd fs' (some p) => SyscallResult.retVal mem ((os.setFs fs').appendTrace [.fileChanged p]) fd
  | .errno err              => SyscallResult.retVal mem os (-err)
  | .trap msg               => SyscallResult.trap mem os msg

/-- `openat(dfd, filename, flags, mode)` (`fs/open.c:1434` `SYSCALL_DEFINE4(openat)` ->
    `do_sys_open` -> `do_sys_openat2` -> `do_file_open`):
    - validates `flags` via `checkOpenFlags` before copying `filename` (`build_open_flags` before
      `getname_flags`);
    - checks `os.fs.allocFdFrom 0` (`-EMFILE`) before surfacing `readCString` errors or walking
      path components (matching `FD_ADD` in `do_sys_openat2`);
    - delegates resolution, DAC checks, creation/truncation, and fd allocation to `openatPure` +
      `applyOpenVerdict`. -/
def execOpenat (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let dfd   := args.a0.truncate 32
  let fname := args.a1
  let flags := args.a2.truncate 32
  let mode  := args.a3.truncate 32
  match checkOpenFlags abi flags with
  | some v => applyOpenVerdict mem os v
  | none =>
    match readCString mem fname with
    | .trap msg => SyscallResult.trap mem os msg
    | .errno err =>
      match os.fs.allocFdFrom 0 with
      | none => SyscallResult.retVal mem os (-EMFILE)
      | some _ => SyscallResult.retVal mem os (-err)
    | .ok rawPath =>
      applyOpenVerdict mem os
        (openatPure abi os.fs dfd rawPath flags mode 0#64)

/-- `close(fd)` (`fs/open.c:1545` `SYSCALL_DEFINE1(close)` -> `file_close_fd`):
    Closes open `.localFile`, `.localDir`, `.stdio`, `.pipeEnd`, `.memfd`, `.oPath`, `.devUrandom`,
    `.eventfd`, `.epoll`, and `.socket _` descriptors (marking any closed `fd < 3` slot in
    `FsState.stdioClosed` regardless of descriptor kind and preserving shared `stdinPos`),
    returning `-EBADF` on negative or already-closed fds and failing closed on `.custom _`
    descriptors. -/
def execClose (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  match os.fs.lookupFd (args.a0.truncate 32) with
  | .errno err => SyscallResult.retVal mem os (-err)
  | .trap msg  => SyscallResult.trap mem os msg
  | .ok (fd, desc) =>
    match desc.kind with
    | .custom _ =>
      SyscallResult.trap mem os "unmodeled non-file fd"
    | .eventfd _ | .socket _ =>
      let fs1 := ((os.fs.setFd fd none).closeStdio fd).removeEpollTarget fd
      SyscallResult.retVal mem (os.setFs fs1) 0#64
    | _ =>
      let fs1 := (os.fs.setFd fd none).closeStdio fd
      SyscallResult.retVal mem (os.setFs fs1) 0#64

/-- `openat2(dfd, filename, how, size)` (`fs/open.c:1442` `SYSCALL_DEFINE4(openat2)` ->
    `copy_struct_from_user` -> `do_sys_openat2` -> `build_open_flags` -> `do_file_open`):
    - validates `24 ≤ size ≤ 4096` (`-EINVAL` / `-E2BIG`), checks `how + size ≤ abi.userVaLimit`
      (`-EFAULT`), and copies 24-byte `struct open_how` (`flags`, `mode`, `resolve`) with
      zero-checked trailing bytes `[24..size)` (`-EFAULT` / `-E2BIG`, checked before the base 24
      bytes matching Linux `copy_struct_from_user`, trapping on lazy-free memory);
    - validates `flags`, `mode`, and `resolve` per `build_open_flags` (`fs/open.c:1201`),
      returning `-EINVAL` on invalid flag/mode/resolve combinations, `-EAGAIN` on
      `RESOLVE_CACHED` with `O_CREAT`/`O_TRUNC`/`__O_TMPFILE`, and failing closed
      (`[INTENTIONAL_SCOPE]`) on valid-in-Linux unmodeled flags (`O_SYNC`/`O_DSYNC`, `FASYNC`,
      `O_DIRECT`, `O_NOATIME`, `__O_TMPFILE`, `O_EMPTYPATH`, `OPENAT2_REGULAR`, access mode `3`,
      or `RESOLVE_CACHED`);
    - delegates pathname resolution, DAC checks, creation/truncation, and fd allocation to the
      shared `openatPure` + `applyOpenVerdict` core. -/
def execOpenat2 (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let dfd    := args.a0.truncate 32
  let fname  := args.a1
  let howPtr := args.a2
  let size   := args.a3.toNat
  if size < 24 then SyscallResult.retVal mem os (-EINVAL)
  else if size > 4096 then SyscallResult.retVal mem os (-E2BIG)
  else
    let tailLen := size - 24
    let tailPtr := howPtr + 24#64
    if !decide (howPtr.toNat + size ≤ abi.userVaLimit.toNat) ||
        (tailLen > 0 && !mem.allPerm (·.r) tailPtr tailLen) then
      SyscallResult.retVal mem os (-EFAULT)
    else if tailLen > 0 && !mem.canRead tailPtr tailLen then
      SyscallResult.trap mem os "open_how in lazy-free memory"
    else if tailLen > 0 && (mem.readBytes tailPtr tailLen).any (· != 0#8) then
      SyscallResult.retVal mem os (-E2BIG)
    else if !mem.allPerm (·.r) howPtr 24 then
      SyscallResult.retVal mem os (-EFAULT)
    else if !mem.canRead howPtr 24 then
      SyscallResult.trap mem os "open_how in lazy-free memory"
    else
      let flags   := mem.read64 howPtr
      let mode    := mem.read64 (howPtr + 8#64)
      let resolve := mem.read64 (howPtr + 16#64)
      let oCreat    := O_CREAT_W32.zeroExtend 64
      let oTrunc    := O_TRUNC_W32.zeroExtend 64
      let oCloexec  := O_CLOEXEC_W32.zeroExtend 64
      let oPath     := O_PATH_W32.zeroExtend 64
      let oDir      := abi.oDirectory
      let oNofollow := abi.oNofollow
      let oSyncMask := 0x101000#64
      let oTmpfile  := 0x400000#64
      let oEmpty    := 0x4000000#64
      let oRegular  := 0x100000000#64
      let modeledFlags := (openatKnownMask abi).zeroExtend 64
      let validLinuxFlags :=
        modeledFlags ||| oSyncMask ||| 0x02000#64 ||| 0x3c000#64 ||| 0x40000#64 |||
        oTmpfile ||| oEmpty ||| oRegular
      let hasCreat   := (flags &&& oCreat) != 0#64
      let hasTrunc   := (flags &&& oTrunc) != 0#64
      let hasPath    := (flags &&& oPath) != 0#64
      let hasDir     := (flags &&& oDir) != 0#64
      let hasTmpfile := (flags &&& oTmpfile) != 0#64
      let hasCached  := (resolve &&& 0x20#64) != 0#64
      let oPathValid := oDir ||| oNofollow ||| oPath ||| oCloexec ||| oEmpty
      if (flags &&& ~~~validLinuxFlags) != 0#64 ||
          (resolve &&& ~~~0x3f#64) != 0#64 ||
          ((resolve &&& RESOLVE_BENEATH) != 0#64 && (resolve &&& RESOLVE_IN_ROOT) != 0#64) ||
          (if hasCreat || hasTmpfile then (mode &&& ~~~0o7777#64) != 0#64 else mode != 0#64) ||
          (hasCreat && hasDir) ||
          (hasTmpfile && (!hasDir || (flags &&& 3#64) == 0#64)) ||
          (hasDir && (flags &&& oRegular) != 0#64) ||
          (hasPath && (flags &&& ~~~oPathValid) != 0#64) then
        SyscallResult.retVal mem os (-EINVAL)
      else if hasCached && (hasTrunc || hasCreat || hasTmpfile) then
        SyscallResult.retVal mem os (-EAGAIN)
      else if (flags &&& ~~~modeledFlags) != 0#64 || (!hasPath && (flags &&& 3#64) == 3#64) then
        SyscallResult.trap mem os "unmodeled openat2 flags"
      else if hasCached then
        SyscallResult.trap mem os "unmodeled openat2 RESOLVE_CACHED"
      else
        match readCString mem fname with
        | .trap msg => SyscallResult.trap mem os msg
        | .errno err =>
          match os.fs.allocFdFrom 0 with
          | none => SyscallResult.retVal mem os (-EMFILE)
          | some _ => SyscallResult.retVal mem os (-err)
        | .ok rawPath =>
          applyOpenVerdict mem os
            (openatPure abi os.fs dfd rawPath (flags.truncate 32) (mode.truncate 32) resolve)

/-- `fchdir(fd)` (`fs/open.c:571` `SYSCALL_DEFINE1(fchdir, unsigned int, fd)`):
    Changes `os.fs.cwd` to the directory inode referenced by open `.localDir` or directory
    `.oPath` descriptor `fd` (including unlinked directories), checking owner `S_IXUSR`
    (`file_permission(..., MAY_EXEC | MAY_CHDIR)`) and returning `-EBADF` on negative/unmapped
    fds and `-ENOTDIR` on non-directory fds. -/
def execFchdir (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  match os.fs.lookupFd (args.a0.truncate 32) with
  | .errno err => SyscallResult.retVal mem os (-err)
  | .trap msg  => SyscallResult.trap mem os msg
  | .ok (_, desc) =>
    match desc.kind with
    | .localDir | .oPath =>
      match os.fs.tree.inodes desc.ino with
      | some inode =>
        if inode.content != .dir then SyscallResult.retVal mem os (-ENOTDIR)
        else
          match checkOwnerPerm inode S_IXUSR with
          | .errno err => SyscallResult.retVal mem os (-err)
          | .trap msg  => SyscallResult.trap mem os msg
          | .ok ()     => SyscallResult.retVal mem (os.setFs (os.fs.setCwd desc.ino)) 0#64
      | none => SyscallResult.retVal mem os (-ENOTDIR)
    | .localFile | .memfd | .stdio | .socket _ | .devUrandom | .eventfd _ | .epoll _ | .pipeEnd _ _ =>
      SyscallResult.retVal mem os (-ENOTDIR)
    | .custom _ => SyscallResult.trap mem os "unmodeled custom fd"

/-- Legacy `open(pathname, flags, mode)` (`fs/open.c:1425` `SYSCALL_DEFINE3(open)`) forwarded to
    `openat(AT_FDCWD, pathname, flags, mode)`. -/
def execOpen (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let openatArgs : SyscallArgs :=
    { a0 := AT_FDCWD_W32.signExtend 64
      a1 := args.a0
      a2 := args.a1
      a3 := args.a2
      a4 := 0#64
      a5 := 0#64
      sp := args.sp }
  execOpenat abi openatArgs mem os

end AsmCore
