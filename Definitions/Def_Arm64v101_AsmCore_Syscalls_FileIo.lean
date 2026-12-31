/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/FileIo.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_ReadWrite
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Open
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Sync
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Namei
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Stat
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Fcntl
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Ioctl
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Readdir
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Utimes
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Kernel_Sys

/-!
# ISA-Neutral `FileIo` Syscall Table (`AsmCore.Syscalls.FileIo`)

Per-family ISA-neutral dispatch table (`fileIoOnlyTable`) covering all 26 shared file-descriptor,
directory, path, and `umask` syscalls (`fcntl`, `ioctl`, `unlinkat`, `renameat`, `ftruncate`,
`fchdir`, `openat`, `close`, `lseek`, `pread64`, `pwrite64`, `newfstatat`, `fstat`, `fsync`,
`renameat2`, `mkdirat`, `symlinkat`, `fallocate`, `fchmod`, `fchmodat`, `getdents64`,
`readlinkat`, `utimensat`, `umask`, `statx`, `openat2`).
-/

@[expose] public section

namespace AsmCore.Syscall

/-- ISA-neutral dispatch table for file-descriptor and local filesystem syscalls (excluding
    `Stdio`). -/
def fileIoOnlyTable (nrs : FileIoNrs) : List (BitVec 64 × SyscallHandlerRel) :=
  [(nrs.fcntl,      SyscallHandlerRel.ofFn execFcntl),
   (nrs.ioctl,      SyscallHandlerRel.ofFn execIoctl),
   (nrs.unlinkat,   SyscallHandlerRel.ofFn execUnlinkat),
   (nrs.renameat,   SyscallHandlerRel.ofFn execRenameat),
   (nrs.ftruncate,  SyscallHandlerRel.ofFn execFtruncate),
   (nrs.fchdir,     SyscallHandlerRel.ofFn execFchdir),
   (nrs.openat,     SyscallHandlerRel.ofFn execOpenat),
   (nrs.close,      SyscallHandlerRel.ofFn execClose),
   (nrs.lseek,      SyscallHandlerRel.ofFn execLseek),
   (nrs.pread64,    execPread64Rel),
   (nrs.pwrite64,   SyscallHandlerRel.ofFn execPwrite64),
   (nrs.newfstatat, SyscallHandlerRel.ofFn execNewfstatat),
   (nrs.fstat,      SyscallHandlerRel.ofFn execFstat),
   (nrs.fsync,      SyscallHandlerRel.ofFn execFsync),
   (nrs.renameat2,  SyscallHandlerRel.ofFn execRenameat2),
   (nrs.mkdirat,    SyscallHandlerRel.ofFn execMkdirat),
   (nrs.symlinkat,  SyscallHandlerRel.ofFn execSymlinkat),
   (nrs.fallocate,  SyscallHandlerRel.ofFn execFallocate),
   (nrs.fchmod,     SyscallHandlerRel.ofFn execFchmod),
   (nrs.fchmodat,   SyscallHandlerRel.ofFn execFchmodat),
   (nrs.getdents64, execGetdents64Rel),
   (nrs.readlinkat, execReadlinkatRel),
   (nrs.utimensat,  SyscallHandlerRel.ofFn execUtimensat),
   (nrs.umask,      SyscallHandlerRel.ofFn execUmask),
   (nrs.statx,      SyscallHandlerRel.ofFn execStatx),
   (nrs.openat2,    SyscallHandlerRel.ofFn execOpenat2)]

end AsmCore.Syscall
