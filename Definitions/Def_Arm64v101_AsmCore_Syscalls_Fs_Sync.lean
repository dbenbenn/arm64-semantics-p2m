/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Fs/Sync.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_ReadWrite

/-!
# Linux VFS `ftruncate` & `fsync` Syscalls (`AsmCore.Syscalls.Fs.Sync`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `fs/open.c:198-209` (`SYSCALL_DEFINE2(ftruncate, unsigned int, fd, off_t, length)` ->
    `ksys_ftruncate` -> `do_ftruncate`), `fs/attr.c:254-281` (`inode_newsize_ok`)
  - `fs/sync.c:178-218` (`SYSCALL_DEFINE1(fsync, unsigned int, fd)` -> `do_fsync` ->
    `vfs_fsync_range`)
-/

@[expose] public section

namespace AsmCore

/-- `ftruncate(fd, length)` (`fs/open.c:209` `SYSCALL_DEFINE2(ftruncate)` -> `ksys_ftruncate` ->
    `do_ftruncate`):
    - Checks `length < 0` (`-EINVAL`) before `fd` (`ksys_ftruncate:200`);
    - Returns `-EBADF` on negative, closed, or `O_PATH` descriptors, and `-EINVAL` on non-regular
      descriptors (`.localDir`, `.stdio`, `.socket _`) or read-only regular files
      (`!desc.accMode.canWrite`, `do_ftruncate:170-171`);
    - On growth (`newLen > oldLen`), enforces `RLIMIT_FSIZE` (`inode_newsize_ok` -> `SIGXFSZ` /
      `-EFBIG`) and `MAX_LFS_FILESIZE` (`-EFBIG`);
    - Updates regular files directly in `os.fs.tree` via `truncateFileBytes` (covering linked and
      unlinked `.localFile` descriptors, `.memfd`, and `.opaqueFile`);
    - `[INTENTIONAL_SCOPE]`: Fails closed with `.Exception` when `newLen > FS_SAFE_MAX_FILESIZE`,
      or on writable `.regFile` `.stdio` / `.custom _` / absent unclosed `fd < 3` descriptors. -/
def execFtruncate (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    SyscallResult :=
  let rawFd  := args.a0.truncate 32
  let rawLen := args.a1
  if rawLen.slt 0#64 then
    SyscallResult.retVal mem os (-EINVAL)
  else
    match os.fs.lookupFd rawFd with
    | .errno err => SyscallResult.retVal mem os (-err)
    | .trap msg  => SyscallResult.trap mem os msg
    | .ok (fd, desc) =>
      if desc.kind == .oPath then
        SyscallResult.retVal mem os (-EBADF)
      else if match desc.kind with | .custom _ => true | _ => false then
        SyscallResult.trap mem os "unmodeled non-file fd"
      else if desc.kind == .stdio then
        match os.fs.stdioKindOf fd desc with
        | .pipe | .tty => SyscallResult.retVal mem os (-EINVAL)
        | .regFile =>
          if !desc.accMode.canWrite then SyscallResult.retVal mem os (-EINVAL)
          else SyscallResult.trap mem os "unmodeled ftruncate on regFile stdio fd"
      else if !(desc.kind == .localFile || desc.kind == .memfd) || !desc.accMode.canWrite then
        SyscallResult.retVal mem os (-EINVAL)
      else
        let newLen := rawLen.toNat
        let inode? := os.fs.tree.inodes desc.ino
        let isNonReg := match inode? with
          | some { content := .file _, .. } | some { content := .opaqueFile _, .. } | none => false
          | some _ => true
        if isNonReg then
          SyscallResult.retVal mem os (-EINVAL)
        else if decide (newLen > MAX_LFS_FILESIZE) then
          SyscallResult.retVal mem os (-EFBIG)
        else
          let path? := if desc.kind == .localFile then os.fs.tree.pathOf desc.ino else none
          let oldLen := match inode? with | some inode => inode.content.size | none => 0
          let fsizeErr : Option SyscallResult :=
            if decide (oldLen < newLen) then
              match os.rlimits.rlimFsize with
              | some lim => if decide (newLen > lim) then some (fsizeExceededResult mem os) else none
              | none => none
            else none
          match fsizeErr with
          | some res => res
          | none =>
            if decide (newLen > FS_SAFE_MAX_FILESIZE) then
              SyscallResult.trap mem os "unmodeled ftruncate past FS_SAFE_MAX_FILESIZE"
            else
              match inode? with
              | some inode =>
                match inode.content with
                | .opaqueFile _ =>
                  let fs' := os.fs.setTree (os.fs.tree.setInode desc.ino (some { inode with content := .opaqueFile newLen }))
                  let os1 := os.setFs fs'
                  let os' := match path? with
                    | some path => os1.appendTrace [.fileChanged path.toPathString]
                    | none => os1
                  SyscallResult.retVal mem os' 0#64
                | .file bs =>
                  let fs' := os.fs.setTree (os.fs.tree.setInode desc.ino (some { inode with content := .file (truncateFileBytes bs newLen) }))
                  let os1 := os.setFs fs'
                  let os' := match path? with
                    | some path => os1.appendTrace [.fileChanged path.toPathString]
                    | none => os1
                  SyscallResult.retVal mem os' 0#64
                | _ =>
                  SyscallResult.retVal mem os 0#64
              | none =>
                let fs' := os.fs.setTree (os.fs.tree.setInode desc.ino (some (FsInode.ofFsEntry (.file (List.replicate newLen 0#8)))))
                let os1 := os.setFs fs'
                let os' := match path? with
                  | some path => os1.appendTrace [.fileChanged path.toPathString]
                  | none => os1
                SyscallResult.retVal mem os' 0#64

/-- `fsync(fd)` (`fs/sync.c:214` `SYSCALL_DEFINE1(fsync)` -> `do_fsync` -> `vfs_fsync_range`):
    - Returns `-EBADF` on negative, closed, or `O_PATH` `fd`;
    - Returns `-EINVAL` on non-syncable `.pipe`/`.tty` `.stdio` and `.socket _` descriptors
      (`vfs_fsync_range:182`);
    - Succeeds (`0`) as a state-preserving durability no-op on `.memfd`, redirected `.regFile`
      `.stdio`, `.localDir`, and `.localFile` descriptors;
    - Fails closed with `.Exception` on `.custom _` descriptors or absent unclosed `fd < 3`. -/
def execFsync (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    SyscallResult :=
  match os.fs.lookupFd (args.a0.truncate 32) with
  | .errno err => SyscallResult.retVal mem os (-err)
  | .trap msg  => SyscallResult.trap mem os msg
  | .ok (fd, desc) =>
    match desc.kind with
    | .oPath => SyscallResult.retVal mem os (-EBADF)
    | .socket _ | .devUrandom | .eventfd _ | .epoll _ | .pipeEnd _ _ => SyscallResult.retVal mem os (-EINVAL)
    | .memfd | .localDir | .localFile => SyscallResult.retVal mem os 0#64
    | .stdio =>
      match os.fs.stdioKindOf fd desc with
      | .pipe | .tty => SyscallResult.retVal mem os (-EINVAL)
      | .regFile => SyscallResult.retVal mem os 0#64
    | .custom _ =>
      SyscallResult.trap mem os "unmodeled non-file fd"

end AsmCore
