/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Fs/Path.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Include_Abi

/-!
# Linux VFS Pathname Reading, DAC Checking, & Path Resolution (`AsmCore.Syscalls.Fs.Path`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `fs/namei.c:137` (`getname_flags`), `fs/namei.c:2360` (`link_path_walk`),
    `fs/namei.c:2505` (`path_lookupat`), `fs/namei.c:2589` (`path_init`),
    `fs/namei.c:410` (`generic_permission` / `inode_permission`)
  - `include/linux/namei.h:14` (`MAXSYMLINKS = 40`)
  - `include/uapi/linux/limits.h:12-13` (`NAME_MAX = 255`, `PATH_MAX = 4096`)
- **Purpose & Key Exports**: User-memory C-string and raw-byte readers (`decodeCBytes`,
  `readCBytesAux`, `readCBytes`, `readCStringAux`, `readCString`), trailing-slash helper
  (`stripTrailingSlashes`), owner DAC check (`checkOwnerPerm`), directory-fd resolution
  (`resolveDirFd`), and unified `*at`/`openat2` pathname resolution (`resolveAtPath`).
-/

@[expose] public section

namespace AsmCore

/-- Decode raw non-NUL pathname bytes into a single-byte-per-`Char` `String` (exact inverse of
    `AsmCore.Process.bytesOfString` on byte-valued strings). -/
def decodeCBytes (bs : List (BitVec 8)) : String :=
  String.ofList (bs.map fun b => Char.ofNat b.toNat)

/-- Read a NUL-terminated byte sequence of at most `fuel` bytes (including NUL) from user memory
    `m` starting at `ptr` (`fs/namei.c:137` `getname_flags`). Unmapped or unreadable bytes return
    `.errno EFAULT`; readable `lazyFree` bytes fail closed (`.trap`). -/
def readCBytesAux (m : Memory) (ptr : BitVec 64) : Nat → List (BitVec 8) → FsResolve (List (BitVec 8))
  | 0, _ => .errno ENAMETOOLONG
  | fuel + 1, acc =>
    if !(m.perm ptr).r then .errno EFAULT
    else if !m.canRead ptr 1 then .trap "c-string in lazy-free memory"
    else
      let b := m.read8 ptr
      if b == 0#8 then .ok acc.reverse
      else readCBytesAux m (ptr + 1#64) fuel (b :: acc)

/-- Read a NUL-terminated byte sequence of length `< PATH_MAX` from user memory `m` at `ptr`. -/
def readCBytes (m : Memory) (ptr : BitVec 64) : FsResolve (List (BitVec 8)) :=
  readCBytesAux m ptr PATH_MAX []

/-- Read a NUL-terminated string of at most `fuel` bytes from user memory `m` starting at `ptr`
    (`fs/namei.c:137` `getname_flags`). Unmapped/unreadable bytes (`!(m.perm ptr).r`) return
    `-EFAULT` (`14`); readable `lazyFree` bytes fail closed (`.trap`). -/
def readCStringAux (m : Memory) (ptr : BitVec 64) : Nat → List Char → FsResolve String
  | 0, _ => .errno ENAMETOOLONG
  | fuel + 1, acc =>
    if !(m.perm ptr).r then .errno EFAULT
    else if !m.canRead ptr 1 then .trap "openat path in lazy-free memory"
    else
      let b := m.read8 ptr
      if b == 0#8 then .ok (String.ofList acc.reverse)
      else readCStringAux m (ptr + 1#64) fuel (Char.ofNat b.toNat :: acc)

/-- Read a NUL-terminated string of length `< PATH_MAX` from user memory `m` at `ptr`. -/
def readCString (m : Memory) (ptr : BitVec 64) : FsResolve String :=
  readCStringAux m ptr PATH_MAX []

/-- Strip all trailing `'/'` characters from `rawPath` (for `mkdirat`-style leaf creation). -/
def stripTrailingSlashes (rawPath : String) : String :=
  String.ofList (rawPath.toList.reverse.dropWhile (· == '/')).reverse

/-- Check owner DAC permission bits (`reqBits`, subset of `S_IRUSR | S_IWUSR | S_IXUSR`) on
    `inode` under unprivileged single-owner DAC (`fs/namei.c:354-409` `generic_permission` /
    `inode_permission`): succeeds (`.ok ()`) when `inode.hasMode reqBits`, otherwise returns
    `.errno EACCES`. -/
def checkOwnerPerm (inode : FsInode) (reqBits : BitVec 16) : FsResolve Unit :=
  if inode.hasMode reqBits then .ok () else .errno EACCES

/-- Resolve directory file descriptor `rawDfd` (`AT_FDCWD` or an open `.localDir` / directory
    `.oPath` descriptor) to `(dirIno, dirPath?)`, where `dirPath? = none` iff `dirIno` has been
    unlinked from `fs.tree.names`. Returns `-EBADF` on negative/missing fds and `-ENOTDIR` on
    non-directory descriptors. -/
def resolveDirFd (fs : FsState) (rawDfd : BitVec 32) : FsResolve (InodeId × Option FsPath) :=
  if rawDfd == AT_FDCWD_W32 then
    match fs.tree.inodes fs.cwd with
    | some inode =>
      if inode.content == .dir then .ok (fs.cwd, fs.tree.pathOf fs.cwd)
      else .errno ENOTDIR
    | none => .errno ENOENT
  else
    match fs.lookupFd rawDfd with
    | .errno e => .errno e
    | .trap msg => .trap msg
    | .ok (_, desc) =>
      match desc.kind with
      | .localDir => .ok (desc.ino, fs.tree.pathOf desc.ino)
      | .oPath =>
        match fs.tree.inodes desc.ino with
        | some inode =>
          if inode.content == .dir then .ok (desc.ino, fs.tree.pathOf desc.ino)
          else .errno ENOTDIR
        | none => .errno ENOTDIR
      | .localFile | .memfd | .stdio | .socket _ | .devUrandom | .eventfd _ | .epoll _ | .pipeEnd _ _ => .errno ENOTDIR
      | .custom _ => .trap "unmodeled custom dirfd"

/-- Resolve `rawPath` relative to `rawDfd` against `fs` (`fs/namei.c` `path_lookupat` /
    `link_path_walk` / `openat2`):
    - `followLast`: follow a symlink at the final path component (`LOOKUP_FOLLOW`);
    - `beneath`: confine lookup beneath the starting directory (`RESOLVE_BENEATH`, `-EXDEV` on
      leading `'/'`, absolute symlinks, or `".."` escaping `rawDfd`);
    - `inRoot`: treat `rawDfd` as root for leading `'/'`, absolute symlinks, and `".."` clamping
      (`RESOLVE_IN_ROOT`);
    - otherwise (plain lookup), fails closed (`.trap`) on a leading `'/'`, an absolute symlink
      target, or `".."` above the modeled tree root: `FsTree` models only the initial
      working-directory subtree (`FsValid` paths are relative), not the real `/` or the real
      parent of the initial working directory;
    - `noSymlinks`: reject any traversed symlink with `-ELOOP` (`RESOLVE_NO_SYMLINKS`);
    - `noMagiclinks`: accepted for `openat2` `RESOLVE_NO_MAGICLINKS` (`[INTENTIONAL_SCOPE]`:
      single-filesystem `FsTree` has no procfs magiclinks, so this flag is vacuously satisfied);
    - `allowEmpty`: allow `rawPath == ""` (`AT_EMPTY_PATH` / `LOOKUP_EMPTY`), returning
      `(none, fs.tree.pathOf fdIno, some fdIno)` directly for any inode-backed `rawDfd`.
    Enforces owner `S_IXUSR` (`MAY_EXEC`) directory-search permission on every traversed directory,
    per-component `seg.length ≤ NAME_MAX`, `MAXSYMLINKS` (`40`) symlink depth, and Linux
    trailing-slash semantics (a trailing `'/'` forces symlink resolution on the final component and
    requires a `.dir` target, returning `-ENOTDIR` on non-directories and `-ENOENT` on missing or
    dangling targets).
    Returns `(parentPath?, targetPath?, targetIno?)`. -/
def resolveAtPath (fs : FsState) (rawDfd : BitVec 32) (rawPath : String)
    (followLast : Bool) (beneath inRoot noSymlinks noMagiclinks : Bool := false)
    (allowEmpty : Bool := false) :
    FsResolve (Option FsPath × Option FsPath × Option InodeId) :=
  let _ := noMagiclinks
  if rawPath.isEmpty then
    if !allowEmpty then .errno ENOENT
    else if rawDfd == AT_FDCWD_W32 then
      match fs.tree.inodes fs.cwd with
      | some _ => .ok (none, fs.tree.pathOf fs.cwd, some fs.cwd)
      | none => .errno ENOENT
    else
      match fs.lookupFd rawDfd with
      | .errno e => .errno e
      | .trap msg => .trap msg
      | .ok (_, desc) =>
        match desc.kind with
        | .localFile | .localDir | .oPath | .memfd =>
          .ok (none, fs.tree.pathOf desc.ino, some desc.ino)
        | _ => .trap "unmodeled AT_EMPTY_PATH on non-inode fd"
  else
    let isAbs := hasLeadingSlash rawPath
    let segs := (splitSlash rawPath).filter (!·.isEmpty)
    let initTrail := hasTrailingSlash rawPath
    let runWalk (startPath? : Option FsPath) (startIno : InodeId)
        (scopeRootPath? : Option FsPath) (scopeRootIno : InodeId) :
        FsResolve (Option FsPath × Option FsPath × Option InodeId) :=
      let rec walkStep
          (onSym : Option FsPath → InodeId → Bool → Option (List (BitVec 8)) → List String →
            FsResolve (Option FsPath × Option FsPath × Option InodeId))
          (curPath? : Option FsPath) (curIno : InodeId) (needDir : Bool) :
          List String → FsResolve (Option FsPath × Option FsPath × Option InodeId)
        | [] => .ok (none, curPath?, some curIno)
        | seg :: rest =>
          match fs.tree.inodes curIno with
          | none => .errno ENOENT
          | some curInode =>
            if curInode.content != .dir then .errno ENOTDIR
            else
              match checkOwnerPerm curInode S_IXUSR with
              | .errno e => .errno e
              | .trap msg => .trap msg
              | .ok () =>
                if seg.length > NAME_MAX then
                  .errno ENAMETOOLONG
                else if seg == "." then
                  walkStep onSym curPath? curIno needDir rest
                else if seg == ".." then
                  match curPath? with
                  | none =>
                    if curIno == scopeRootIno then
                      if beneath then .errno EXDEV
                      else if inRoot then walkStep onSym none curIno needDir rest
                      else .trap "unmodeled \"..\" above modeled root"
                    else .errno ENOENT
                  | some curPath =>
                    let atScope :=
                      curIno == scopeRootIno ||
                      match scopeRootPath? with
                      | some sr => curPath == sr || (beneath && !sr.isPrefixOf curPath)
                      | none => false
                    if atScope || curPath.isEmpty then
                      if beneath then .errno EXDEV
                      else if inRoot then walkStep onSym (some curPath) curIno needDir rest
                      else .trap "unmodeled \"..\" above modeled root"
                    else
                      let parentPath := curPath.dropLast
                      match fs.tree.lookupName parentPath with
                      | none => .errno ENOENT
                      | some pIno => walkStep onSym (some parentPath) pIno needDir rest
                else
                  match curPath? with
                  | none => .errno ENOENT
                  | some curPath =>
                    let nextPath := curPath ++ [seg]
                    match fs.tree.lookupName nextPath with
                    | none =>
                      if rest.isEmpty && !needDir then .ok (some curPath, some nextPath, none)
                      else .errno ENOENT
                    | some nextIno =>
                      match fs.tree.inodes nextIno with
                      | none => .errno ENOENT
                      | some inode =>
                        match inode.content with
                        | .dir =>
                          if rest.isEmpty then .ok (some curPath, some nextPath, some nextIno)
                          else walkStep onSym (some nextPath) nextIno needDir rest
                        | .symlink targetBs =>
                          if !rest.isEmpty || followLast || needDir then
                            if noSymlinks then .errno ELOOP
                            else onSym (some curPath) curIno needDir (some targetBs) rest
                          else
                            .ok (some curPath, some nextPath, some nextIno)
                        | .opaqueSymlink _ =>
                          if !rest.isEmpty || followLast || needDir then
                            if noSymlinks then .errno ELOOP
                            else onSym (some curPath) curIno needDir none rest
                          else
                            .ok (some curPath, some nextPath, some nextIno)
                        | .file _ | .opaqueFile _ =>
                          if !rest.isEmpty || needDir then .errno ENOTDIR
                          else .ok (some curPath, some nextPath, some nextIno)
      let rec walk : Nat → Option FsPath → InodeId → Bool → List String →
          FsResolve (Option FsPath × Option FsPath × Option InodeId)
        | 0 => walkStep (fun _ _ _ _ _ => .errno ELOOP)
        | n + 1 => walkStep (fun curPath? curIno needDir target? rest =>
            match target? with
            | none => .trap "unmodeled opaque symlink traversal"
            | some targetBs =>
              if targetBs.isEmpty then .errno ENOENT
              else
                let targetStr := decodeCBytes targetBs
                let targetSegs := (splitSlash targetStr).filter (!·.isEmpty)
                let needDir' :=
                  if rest.isEmpty then needDir || hasTrailingSlash targetStr else needDir
                if hasLeadingSlash targetStr then
                  if beneath then .errno EXDEV
                  else if inRoot then walk n scopeRootPath? scopeRootIno needDir' (targetSegs ++ rest)
                  else .trap "unmodeled absolute symlink"
                else
                  walk n curPath? curIno needDir' (targetSegs ++ rest))
      walk MAXSYMLINKS startPath? startIno initTrail segs
    if isAbs && !beneath && !inRoot then .trap "unmodeled absolute path"
    else
      match resolveDirFd fs rawDfd with
      | .errno e => .errno e
      | .trap msg => .trap msg
      | .ok (dfdIno, dfdPath?) =>
        if isAbs && beneath then .errno EXDEV
        else if beneath || inRoot then
          runWalk dfdPath? dfdIno dfdPath? dfdIno
        else
          runWalk dfdPath? dfdIno (fs.tree.pathOf rootInodeId) rootInodeId

end AsmCore
