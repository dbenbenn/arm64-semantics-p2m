/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Fs/Namei.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Path

/-!
# Linux VFS Namespace Mutation Syscalls (`AsmCore.Syscalls.Fs.Namei`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `fs/namei.c:2578-2903` (`link_path_walk` / `filename_parentat`)
  - `fs/namei.c:3678-3744` (`may_delete_dentry`, `may_create_dentry`)
  - `fs/namei.c:5061-5108` (`filename_create`)
  - `fs/namei.c:5460` (`SYSCALL_DEFINE3(mkdirat)` -> `filename_mkdirat` -> `vfs_mkdir`)
  - `fs/namei.c:5739` (`SYSCALL_DEFINE3(unlinkat)` -> `filename_unlinkat` / `filename_rmdir`)
  - `fs/namei.c:5833` (`SYSCALL_DEFINE3(symlinkat)` -> `filename_symlinkat` -> `vfs_symlink`)
  - `fs/namei.c:6074-6360` (`vfs_rename`, `filename_renameat2`, `SYSCALL_DEFINE5(renameat2)`,
    `SYSCALL_DEFINE4(renameat)`)
  - `include/uapi/linux/fcntl.h:181` (`AT_REMOVEDIR = 0x200`)
  - `include/uapi/linux/fs.h:59-61` (`RENAME_NOREPLACE = 1`, `RENAME_EXCHANGE = 2`, `RENAME_WHITEOUT = 4`)
-/

@[expose] public section

namespace AsmCore

/-- Linux `unlinkat(2)` flag requesting directory removal (`AT_REMOVEDIR = 0x200`,
    `include/uapi/linux/fcntl.h:181`). -/
def AT_REMOVEDIR_W32 : BitVec 32 := 0x200#32

/-- `renameat2(2)` flags (`include/uapi/linux/fs.h:59-61`). -/
def RENAME_NOREPLACE_W32 : BitVec 32 := 0x1#32
def RENAME_EXCHANGE_W32  : BitVec 32 := 0x2#32
def RENAME_WHITEOUT_W32  : BitVec 32 := 0x4#32

/-- `mkdirat(dfd, pathname, mode)` (`fs/namei.c:5460` `SYSCALL_DEFINE3(mkdirat)` ->
    `filename_mkdirat` -> `filename_create(..., LOOKUP_DIRECTORY)` -> `vfs_mkdir`):
    Strips trailing `'/'` characters before leaf lookup (allowing `mkdir("foo/")`), resolves
    without following a final symlink (`-EEXIST` if any entry or `.`/`..`/`/` already exists,
    `-ENOENT` on empty path or missing parent, `-ENOTDIR` on non-directory parent), enforces
    owner `S_IWUSR` on the parent directory (`may_create_dentry`), creates a `.dir` inode with
    mode `(mode & (S_IRWXUGO | S_ISVTX)) & ~umask` (`fs/namei.c:5396`) in `os.fs.tree`, and
    invalidates cached directory snapshots on the parent. -/
def execMkdirat (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let dfd  := args.a0.truncate 32
  let mode := args.a2.truncate 32
  match readCString mem args.a1 with
  | .trap msg => SyscallResult.trap mem os msg
  | .errno err => SyscallResult.retVal mem os (-err)
  | .ok rawPath =>
    if rawPath.isEmpty then SyscallResult.retVal mem os (-ENOENT)
    else
      let trimmed := stripTrailingSlashes rawPath
      if trimmed.isEmpty then SyscallResult.retVal mem os (-EEXIST)
      else
        match resolveAtPath os.fs dfd trimmed (followLast := false) with
        | .trap msg => SyscallResult.trap mem os msg
        | .errno err => SyscallResult.retVal mem os (-err)
        | .ok (_, _, some _) => SyscallResult.retVal mem os (-EEXIST)
        | .ok (some parentPath, some newPath, none) =>
          match os.fs.tree.lookupName parentPath with
          | none => SyscallResult.retVal mem os (-ENOENT)
          | some parentIno =>
            match os.fs.tree.inodes parentIno with
            | none => SyscallResult.retVal mem os (-ENOENT)
            | some parentInode =>
              match checkOwnerPerm parentInode S_IWUSR with
              | .errno err => SyscallResult.retVal mem os (-err)
              | .trap msg  => SyscallResult.trap mem os msg
              | .ok () =>
                let newMode := (mode.truncate 16 &&& 0o1777#16) &&& ~~~os.fs.umask
                let (t1, newIno) := os.fs.tree.allocInode { mode := newMode, content := .dir }
                let t2 := t1.setName newPath (some newIno)
                let fs' := (os.fs.setTree t2).invalidateDirSnapshots parentIno
                SyscallResult.retVal mem (os.setFs fs') 0#64
        | .ok (_, _, none) => SyscallResult.retVal mem os (-EEXIST)

/-- `unlinkat(dfd, pathname, flags)` (`fs/namei.c:5739` `SYSCALL_DEFINE3(unlinkat)` ->
    `filename_unlinkat` / `filename_rmdir` -> `filename_parentat`):
    - validates `(flags & ~AT_REMOVEDIR) == 0` (`-EINVAL`) before copying `pathname`;
    - resolves the parent via `filename_parentat` semantics (a trailing `'/'` does NOT follow a
      final symlink: `unlink("sym_to_dir/")` and `rmdir("sym_to_dir/")` return `-ENOTDIR`,
      `unlink("dir/")` returns `-EISDIR`, and `rmdir("dir/")` removes an empty directory);
    - rejects `"/"` / `"."` / `".."` (`-EBUSY`/`-EINVAL`/`-ENOTEMPTY` with `AT_REMOVEDIR`,
      `-EISDIR` without), checks owner `S_IWUSR` on the parent directory (`may_delete_dentry`),
      unlinks all entry types via `FsTree.unlinkPath` (preserving `inodes` for open descriptors),
      and invalidates parent directory snapshots. -/
def execUnlinkat (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let dfd   := args.a0.truncate 32
  let flags := args.a2.truncate 32
  if (flags &&& ~~~AT_REMOVEDIR_W32) != 0#32 then
    SyscallResult.retVal mem os (-EINVAL)
  else
    let isRemoveDir := (flags &&& AT_REMOVEDIR_W32) != 0#32
    match readCString mem args.a1 with
    | .trap msg => SyscallResult.trap mem os msg
    | .errno err => SyscallResult.retVal mem os (-err)
    | .ok rawPath =>
      if rawPath.isEmpty then SyscallResult.retVal mem os (-ENOENT)
      else
        let segs := (splitSlash rawPath).filter (!·.isEmpty)
        let hasTrail := hasTrailingSlash rawPath
        let trimmed := stripTrailingSlashes rawPath
        match segs.getLast? with
        | none =>
          SyscallResult.retVal mem os (if isRemoveDir then -EBUSY else -EISDIR)
        | some lastSeg =>
          match resolveAtPath os.fs dfd trimmed (followLast := false) with
          | .trap msg => SyscallResult.trap mem os msg
          | .errno err => SyscallResult.retVal mem os (-err)
          | .ok (parentPath?, targetPath?, targetIno?) =>
            if lastSeg == "." then
              SyscallResult.retVal mem os (if isRemoveDir then -EINVAL else -EISDIR)
            else if lastSeg == ".." then
              SyscallResult.retVal mem os (if isRemoveDir then -ENOTEMPTY else -EISDIR)
            else
              match parentPath?, targetPath?, targetIno? with
              | some parentPath, some targetPath, some targetIno =>
                match os.fs.tree.lookupName parentPath, os.fs.tree.inodes targetIno with
                | some parentIno, some inode =>
                  match os.fs.tree.inodes parentIno with
                  | none => SyscallResult.retVal mem os (-ENOENT)
                  | some parentInode =>
                    if isRemoveDir then
                      match checkOwnerPerm parentInode S_IWUSR with
                      | .errno err => SyscallResult.retVal mem os (-err)
                      | .trap msg  => SyscallResult.trap mem os msg
                      | .ok () =>
                        if inode.content != .dir then SyscallResult.retVal mem os (-ENOTDIR)
                        else if targetIno == rootInodeId || targetPath.isEmpty then
                          SyscallResult.retVal mem os (-EBUSY)
                        else if !(os.fs.tree.childNames targetPath).isEmpty then
                          SyscallResult.retVal mem os (-ENOTEMPTY)
                        else
                          let fs' := (os.fs.setTree (os.fs.tree.unlinkPath targetPath)).invalidateDirSnapshots parentIno
                          SyscallResult.retVal mem (os.setFs fs') 0#64
                    else if hasTrail then
                      SyscallResult.retVal mem os (if inode.content == .dir then -EISDIR else -ENOTDIR)
                    else
                      match checkOwnerPerm parentInode S_IWUSR with
                      | .errno err => SyscallResult.retVal mem os (-err)
                      | .trap msg  => SyscallResult.trap mem os msg
                      | .ok () =>
                        if inode.content == .dir then SyscallResult.retVal mem os (-EISDIR)
                        else
                          let fs' := (os.fs.setTree (os.fs.tree.unlinkPath targetPath)).invalidateDirSnapshots parentIno
                          let os1 := os.setFs fs'
                          let os' := match inode.content with
                            | .file _ => os1.appendTrace [.fileChanged targetPath.toPathString]
                            | _       => os1
                          SyscallResult.retVal mem os' 0#64
                | _, _ => SyscallResult.retVal mem os (-ENOENT)
              | _, _, _ => SyscallResult.retVal mem os (-ENOENT)

/-- `symlinkat(target, newdfd, linkpath)` (`fs/namei.c:5833` `SYSCALL_DEFINE3(symlinkat)` ->
    `filename_symlinkat` -> `filename_create(..., 0)` -> `vfs_symlink`):
    Reads raw target bytes (`-ENOENT` when empty per `getname_flags`), reads `linkpath`, resolves
    via `filename_parentat` / `lookup_one_qstr_excl` without following a final symlink (`-EEXIST`
    on any existing entry or `.`/`..`/`/` even with trailing `'/'`, `-ENOENT` on trailing `'/'` for
    a missing entry), checks owner `S_IWUSR` on the parent directory (`may_create_dentry`),
    allocates a `.symlink targetBytes` inode with mode `0o777` in `os.fs.tree`, and invalidates
    parent directory snapshots. -/
def execSymlinkat (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let newdfd := args.a1.truncate 32
  let targetRes := readCBytes mem args.a0
  let linkRes   := readCString mem args.a2
  match targetRes with
  | .trap msg => SyscallResult.trap mem os msg
  | _ =>
    match linkRes with
    | .trap msg => SyscallResult.trap mem os msg
    | _ =>
      match targetRes with
      | .errno err => SyscallResult.retVal mem os (-err)
      | .trap msg => SyscallResult.trap mem os msg
      | .ok targetBytes =>
        if targetBytes.isEmpty then SyscallResult.retVal mem os (-ENOENT)
        else
          match linkRes with
          | .errno err => SyscallResult.retVal mem os (-err)
          | .trap msg => SyscallResult.trap mem os msg
          | .ok rawLink =>
            if rawLink.isEmpty then SyscallResult.retVal mem os (-ENOENT)
            else
              let hasTrail := hasTrailingSlash rawLink
              let trimmed := stripTrailingSlashes rawLink
              if trimmed.isEmpty then SyscallResult.retVal mem os (-EEXIST)
              else
                match resolveAtPath os.fs newdfd trimmed (followLast := false) with
                | .trap msg => SyscallResult.trap mem os msg
                | .errno err => SyscallResult.retVal mem os (-err)
                | .ok (_, _, some _) => SyscallResult.retVal mem os (-EEXIST)
                | .ok (some parentPath, some newPath, none) =>
                  if hasTrail then SyscallResult.retVal mem os (-ENOENT)
                  else
                    match os.fs.tree.lookupName parentPath with
                    | none => SyscallResult.retVal mem os (-ENOENT)
                    | some parentIno =>
                      match os.fs.tree.inodes parentIno with
                      | none => SyscallResult.retVal mem os (-ENOENT)
                      | some parentInode =>
                        match checkOwnerPerm parentInode S_IWUSR with
                        | .errno err => SyscallResult.retVal mem os (-err)
                        | .trap msg  => SyscallResult.trap mem os msg
                        | .ok () =>
                          let (t1, newIno) := os.fs.tree.allocInode { mode := 0o777#16, content := .symlink targetBytes }
                          let t2 := t1.setName newPath (some newIno)
                          let fs' := (os.fs.setTree t2).invalidateDirSnapshots parentIno
                          SyscallResult.retVal mem (os.setFs fs') 0#64
                | .ok (_, _, none) => SyscallResult.retVal mem os (-EEXIST)

/-- Shared `renameat(olddfd, oldpath, newdfd, newpath)` (`flags = 0`, `fs/namei.c:6357`) and
    `renameat2(olddfd, oldpath, newdfd, newpath, flags)` (`fs/namei.c:6349`):
    - validates `flags` first (rejecting unknown bits outside `RENAME_NOREPLACE | RENAME_EXCHANGE |
      RENAME_WHITEOUT` and conflicting `RENAME_EXCHANGE` combinations with `-EINVAL`, and failing
      closed on unmodeled `RENAME_EXCHANGE`/`RENAME_WHITEOUT`);
    - resolves both endpoints via `filename_parentat` semantics without following final symlinks
      (so non-directory trailing `'/'` returns `-ENOTDIR` while directory rename to `"dst/"`
      succeeds);
    - enforces owner `S_IWUSR` on both parent directories (`may_delete_dentry` /
      `may_create_dentry`) and on a moved directory when changing parents (`vfs_rename:6120`);
    - preserves open-descriptor and `cwd` `InodeId`s, renames both regular files and
      directory subtrees via `FsTree.renamePath`, and invalidates directory snapshots on both
      parents. -/
def execRenameatCommon (flags : BitVec 32) (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory)
    (os : LinuxOsState) : SyscallResult :=
  let knownMask    := RENAME_NOREPLACE_W32 ||| RENAME_EXCHANGE_W32 ||| RENAME_WHITEOUT_W32
  let hasNoReplace := (flags &&& RENAME_NOREPLACE_W32) != 0#32
  let hasExchange  := (flags &&& RENAME_EXCHANGE_W32) != 0#32
  let hasWhiteout  := (flags &&& RENAME_WHITEOUT_W32) != 0#32
  if (flags &&& ~~~knownMask) != 0#32 || (hasExchange && (hasNoReplace || hasWhiteout)) then
    SyscallResult.retVal mem os (-EINVAL)
  else if hasExchange || hasWhiteout then
    SyscallResult.trap mem os "unmodeled renameat2 flags (RENAME_EXCHANGE/RENAME_WHITEOUT)"
  else
    let olddfd := args.a0.truncate 32
    let newdfd := args.a2.truncate 32
    match readCString mem args.a1 with
    | .trap msg => SyscallResult.trap mem os msg
    | .errno err => SyscallResult.retVal mem os (-err)
    | .ok oldRaw =>
      match readCString mem args.a3 with
      | .trap msg => SyscallResult.trap mem os msg
      | .errno err => SyscallResult.retVal mem os (-err)
      | .ok newRaw =>
        if oldRaw.isEmpty then SyscallResult.retVal mem os (-ENOENT)
        else
          let oldSegs := (splitSlash oldRaw).filter (!·.isEmpty)
          let oldTrail := hasTrailingSlash oldRaw
          let oldTrim := stripTrailingSlashes oldRaw
          let oldQuery := if oldTrim.isEmpty then "/" else oldTrim
          let oldIsNorm := match oldSegs.getLast? with
            | some s => s != "." && s != ".."
            | none => false
          match resolveAtPath os.fs olddfd oldQuery (followLast := false) with
          | .trap msg => SyscallResult.trap mem os msg
          | .errno err => SyscallResult.retVal mem os (-err)
          | .ok (oldParentPath?, oldPath?, oldTargetIno?) =>
            if newRaw.isEmpty then SyscallResult.retVal mem os (-ENOENT)
            else
              let newSegs := (splitSlash newRaw).filter (!·.isEmpty)
              let newTrail := hasTrailingSlash newRaw
              let newTrim := stripTrailingSlashes newRaw
              let newQuery := if newTrim.isEmpty then "/" else newTrim
              let newIsNorm := match newSegs.getLast? with
                | some s => s != "." && s != ".."
                | none => false
              match resolveAtPath os.fs newdfd newQuery (followLast := false) with
              | .trap msg => SyscallResult.trap mem os msg
              | .errno err => SyscallResult.retVal mem os (-err)
              | .ok (newParentPath?, newPath?, newTargetIno?) =>
                if !oldIsNorm then SyscallResult.retVal mem os (-EBUSY)
                else if !newIsNorm then
                  SyscallResult.retVal mem os (if hasNoReplace then -EEXIST else -EBUSY)
                else
                  match oldParentPath?, oldPath?, oldTargetIno?, newParentPath?, newPath? with
                  | some oldParentPath, some oldPath, some oldIno, some newParentPath, some newPath =>
                    match os.fs.tree.inodes oldIno,
                          os.fs.tree.lookupName oldParentPath,
                          os.fs.tree.lookupName newParentPath with
                    | some oldInode, some oldParentIno, some newParentIno =>
                      match os.fs.tree.inodes oldParentIno, os.fs.tree.inodes newParentIno with
                      | some oldParentInode, some newParentInode =>
                        let oldIsDir := oldInode.content == .dir
                        if hasNoReplace && newTargetIno?.isSome then
                          SyscallResult.retVal mem os (-EEXIST)
                        else if !oldIsDir && (oldTrail || newTrail) then
                          SyscallResult.retVal mem os (-ENOTDIR)
                        else if oldPath == newPath || newTargetIno? == some oldIno then
                          SyscallResult.retVal mem os 0#64
                        else if oldIsDir && oldPath.isPrefixOf newPath then
                          SyscallResult.retVal mem os (-EINVAL)
                        else if newPath.isPrefixOf oldPath then
                          SyscallResult.retVal mem os (-ENOTEMPTY)
                        else if oldIno == rootInodeId || oldPath.isEmpty ||
                            newTargetIno? == some rootInodeId || newPath.isEmpty then
                          SyscallResult.retVal mem os (-EBUSY)
                        else
                          match checkOwnerPerm oldParentInode S_IWUSR with
                          | .errno err => SyscallResult.retVal mem os (-err)
                          | .trap msg  => SyscallResult.trap mem os msg
                          | .ok () =>
                            match checkOwnerPerm newParentInode S_IWUSR with
                            | .errno err => SyscallResult.retVal mem os (-err)
                            | .trap msg  => SyscallResult.trap mem os msg
                            | .ok () =>
                              let overwriteErr? : Option (BitVec 64) :=
                                match newTargetIno? with
                                | none => none
                                | some newIno =>
                                  let newIsDir := match os.fs.tree.inodes newIno with
                                    | some i => i.content == .dir
                                    | none => false
                                  if oldIsDir && !newIsDir then some ENOTDIR
                                  else if !oldIsDir && newIsDir then some EISDIR
                                  else if oldIsDir && newIsDir &&
                                      !(os.fs.tree.childNames newPath).isEmpty then some ENOTEMPTY
                                  else none
                              match overwriteErr? with
                              | some err => SyscallResult.retVal mem os (-err)
                              | none =>
                                let srcDirPerm : FsResolve Unit :=
                                  if oldParentIno != newParentIno && oldIsDir then
                                    checkOwnerPerm oldInode S_IWUSR
                                  else .ok ()
                                match srcDirPerm with
                                | .errno err => SyscallResult.retVal mem os (-err)
                                | .trap msg  => SyscallResult.trap mem os msg
                                | .ok () =>
                                  let fs1 := os.fs.setTree (os.fs.tree.renamePath oldPath newPath)
                                  let fs2 :=
                                    (fs1.invalidateDirSnapshots oldParentIno).invalidateDirSnapshots newParentIno
                                  let fs' :=
                                    if oldIsDir && oldParentIno != newParentIno then
                                      fs2.invalidateDirSnapshots oldIno
                                    else fs2
                                  let os1 := os.setFs fs'
                                  let os' := match oldInode.content with
                                    | .file _ =>
                                      os1.appendTrace
                                        [.fileChanged oldPath.toPathString, .fileChanged newPath.toPathString]
                                    | _ => os1
                                  SyscallResult.retVal mem os' 0#64
                      | _, _ => SyscallResult.retVal mem os (-ENOENT)
                    | _, _, _ => SyscallResult.retVal mem os (-ENOENT)
                  | _, _, _, _, _ => SyscallResult.retVal mem os (-ENOENT)

/-- `renameat(olddfd, oldname, newdfd, newname)` (`fs/namei.c:6357` `SYSCALL_DEFINE4(renameat)`). -/
def execRenameat (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    SyscallResult :=
  execRenameatCommon 0#32 abi args mem os

/-- `renameat2(olddfd, oldname, newdfd, newname, flags)` (`fs/namei.c:6349`
    `SYSCALL_DEFINE5(renameat2)`). -/
def execRenameat2 (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    SyscallResult :=
  execRenameatCommon (args.a4.truncate 32) abi args mem os

end AsmCore
