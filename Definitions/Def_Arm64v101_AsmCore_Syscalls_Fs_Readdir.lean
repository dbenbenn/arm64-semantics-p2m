/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Fs/Readdir.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common
public import Definitions.Def_Arm64v101_AsmCore_Pure_Align

/-!
# Linux `getdents64` Syscall (`AsmCore.Syscalls.Fs.Readdir`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `fs/readdir.c:87-124` (`iterate_dir`, `IS_DEADDIR` -> `-ENOENT`)
  - `fs/readdir.c:346-418` (`filldir64`, `SYSCALL_DEFINE3(getdents64)`)
  - `include/linux/dirent.h:5` (`struct linux_dirent64`)
  - `include/linux/fs_dirent.h:39-43` (`DT_UNKNOWN`, `DT_DIR`, `DT_REG`, `DT_LNK`)
- **Purpose & Key Exports**: `d_type` constants (`DT_UNKNOWN`, `DT_DIR`, `DT_REG`, `DT_LNK`),
  `struct linux_dirent64` serialization and packing (`LinuxDirent64.reclen`,
  `LinuxDirent64.toBytes`, `packLinuxDirents64`), directory-entry specification helper
  (`dirEntriesSpec`), and the relational `execGetdents64Rel` handler (quantifying over arbitrary
  filesystem iteration orders and `d_off` cookies).
-/

@[expose] public section

namespace AsmCore

/-- Linux `d_type` directory-entry file types (`include/linux/fs_dirent.h:39-43`). -/
def DT_UNKNOWN : BitVec 8 := 0#8
def DT_DIR     : BitVec 8 := 4#8
def DT_REG     : BitVec 8 := 8#8
def DT_LNK     : BitVec 8 := 10#8

namespace LinuxDirent64

/-- Aligned byte size (`d_reclen`) of a `struct linux_dirent64` record:
    `ALIGN(19 + nameBytes.length + 1, 8)` (`fs/readdir.c:352` `filldir64`). -/
def reclen (de : LinuxDirent64) : Nat :=
  Process.alignUp8 (19 + (Process.bytesOfString de.name).length + 1)

/-- Little-endian byte serialization of `struct linux_dirent64`, zero-padded to `de.reclen`. -/
def toBytes (de : LinuxDirent64) : List (BitVec 8) :=
  let nameBs := Process.bytesOfString de.name
  let rl := Process.alignUp8 (19 + nameBs.length + 1)
  let padLen := rl - (19 + nameBs.length + 1)
  leBytes64 de.ino ++ leBytes64 de.off ++ leBytes16 (BitVec.ofNat 16 rl) ++
    [de.dType] ++ nameBs ++ [0#8] ++ List.replicate padLen 0#8

end LinuxDirent64

/-- Pack the longest prefix of `dirents` whose combined `reclen` fits within `budget` bytes,
    returning `(packedBytes, entriesConsumed)`. -/
def packLinuxDirents64 (budget : Nat) : List LinuxDirent64 → List (BitVec 8) × Nat
  | [] => ([], 0)
  | de :: rest =>
    let rl := de.reclen
    if rl ≤ budget then
      let (tailBs, n) := packLinuxDirents64 (budget - rl) rest
      (de.toBytes ++ tailBs, n + 1)
    else
      ([], 0)

/-- Expected `(d_ino, d_type, d_name)` entries for linked directory `dirIno` at `dirPath`:
    `"."` (pointing to `dirIno`), `".."` (pointing to the parent directory inode, or `dirIno` at
    the tree root), and all direct children from `fs.tree.childNames dirPath`. -/
def dirEntriesSpec (fs : FsState) (dirIno : InodeId) (dirPath : FsPath) :
    List (BitVec 64 × BitVec 8 × String) :=
  let parentIno :=
    if dirIno == rootInodeId || dirPath.isEmpty then dirIno
    else (fs.tree.lookupName dirPath.dropLast).getD dirIno
  let dot    := (BitVec.ofNat 64 dirIno, DT_DIR, ".")
  let dotdot := (BitVec.ofNat 64 parentIno, DT_DIR, "..")
  let children := (fs.tree.childNames dirPath).map fun (name, cIno) =>
    let dt : BitVec 8 := match fs.tree.inodes cIno with
      | some inode => match inode.content.kind with
        | .dir     => DT_DIR
        | .regFile => DT_REG
        | .symlink => DT_LNK
      | none => DT_UNKNOWN
    (BitVec.ofNat 64 cIno, dt, name)
  dot :: dotdot :: children

/-- Relational `getdents64(fd, dirp, count)` (`fs/readdir.c:389` `SYSCALL_DEFINE3(getdents64)` ->
    `iterate_dir` -> `filldir64`):
    - returns `-EBADF` on negative/unmapped or `.oPath` descriptors, `-ENOTDIR` on open
      non-directory descriptors (`.localFile`, `.memfd`, `.stdio`, `.socket _`), and traps on
      `.custom _` or uninitialized stdio slots;
    - returns `-ENOENT` when the open directory inode has been unlinked (`IS_DEADDIR`,
      `fs/readdir.c:111-112`);
    - traps fail-closed when `desc.dirSnapshot == some .invalidated` (directory modified while an
      active iteration snapshot was in progress) or when `desc.offset` was moved via a non-zero
      `lseek` outside the snapshot cursor;
    - on a fresh read (`desc.dirSnapshot = none`), quantifies non-deterministically over all
      `entries : List LinuxDirent64` whose `(d_ino, d_type, d_name)` projection is a permutation
      (`List.Perm`) of `dirEntriesSpec os.fs desc.ino dirPath` with arbitrary `d_off : BitVec 64`
      (avoiding unsound overpinning of filesystem iteration order or `d_off` cookies);
    - packs the maximal prefix of `entries.drop pos` fitting in signed 32-bit `count`, returning
      `0` at EOF, `-EINVAL` when no entry fits, `-EFAULT` on out-of-VA/unwritable `dirp` (failing
      closed on partial-fault `copy_to_user`), and otherwise writing the packed bytes, advancing
      `offset` and `.active entries (pos + consumed)`, and returning the byte count written. -/
def execGetdents64Rel (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : SyscallResult → Prop) : Prop :=
  let dirp  := args.a1
  let count := args.a2.truncate 32
  match os.fs.lookupFd (args.a0.truncate 32) with
  | .errno err => post (SyscallResult.retVal mem os (-err))
  | .trap msg  => post (SyscallResult.trap mem os msg)
  | .ok (fd, desc) =>
    match desc.kind with
    | .oPath => post (SyscallResult.retVal mem os (-EBADF))
    | .custom _ => post (SyscallResult.trap mem os "unmodeled non-file fd")
    | .localFile | .memfd | .stdio | .socket _ | .devUrandom | .eventfd _ | .epoll _ | .pipeEnd _ _ =>
      post (SyscallResult.retVal mem os (-ENOTDIR))
    | .localDir =>
      match os.fs.tree.pathOf desc.ino with
      | none => post (SyscallResult.retVal mem os (-ENOENT))
      | some dirPath =>
        let serve (entries : List LinuxDirent64) (pos : Nat) : Prop :=
          let rem := entries.drop pos
          if rem.isEmpty then
            let fs' := os.fs.setFd fd (some { desc with dirSnapshot := some (.active entries pos) })
            post (SyscallResult.retVal mem (os.setFs fs') 0#64)
          else
            let budget := if count.slt 0#32 then 0 else count.toNat
            let (bytes, consumed) := packLinuxDirents64 budget rem
            if consumed == 0 then
              post (SyscallResult.retVal mem os (-EINVAL))
            else
              let vaLim := abi.userVaLimit.toNat
              if !decide (dirp.toNat + bytes.length ≤ vaLim) || !mem.canWrite dirp bytes.length then
                if !decide (dirp.toNat + bytes.length ≤ vaLim) || !mem.canWrite dirp 1 then
                  post (SyscallResult.retVal mem os EFAULT_RET)
                else
                  post (SyscallResult.trap mem os "unmodeled getdents64 partial-fault copy_to_user")
              else
                let nextPos := pos + consumed
                let fs' := os.fs.setFd fd
                  (some { desc with offset := nextPos, dirSnapshot := some (.active entries nextPos) })
                post (SyscallResult.retVal (mem.writeBytes dirp bytes) (os.setFs fs')
                  (BitVec.ofNat 64 bytes.length))
        match desc.dirSnapshot with
        | some .invalidated =>
          post (SyscallResult.trap mem os "getdents64 on mutated directory")
        | some (.active entries pos) =>
          if desc.offset != pos then
            post (SyscallResult.trap mem os "unmodeled getdents64 after non-zero lseek")
          else
            serve entries pos
        | none =>
          if desc.offset != 0 then
            post (SyscallResult.trap mem os "unmodeled getdents64 at non-zero offset without snapshot")
          else
            ∃ entries : List LinuxDirent64,
              (entries.map fun de => (de.ino, de.dType, de.name)).Perm
                (dirEntriesSpec os.fs desc.ino dirPath) ∧
              serve entries 0

end AsmCore
