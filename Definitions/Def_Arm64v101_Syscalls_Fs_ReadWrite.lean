/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Fs/ReadWrite.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_ReadWrite
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi

/-!
# Linux VFS Read, Write, Seek, and Allocate Syscalls (`Arm64.Trusted.Syscalls.Fs.ReadWrite`)

Linux AArch64 syscall numbers (`SYS_FALLOCATE = 47`, `SYS_LSEEK = 62`,
`SYS_READ = 63`, `SYS_WRITE = 64`, `SYS_PREAD64 = 67`, `SYS_PWRITE64 = 68`) and `State`-level
adapters delegating to `AsmCore.Syscalls.Fs.ReadWrite`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_fallocate` (`47`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_FALLOCATE : BitVec 64 := 47#64

/-- Linux AArch64 `__NR_lseek` (`62`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_LSEEK : BitVec 64 := 62#64

/-- Linux AArch64 `__NR_read` (`63`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_READ : BitVec 64 := 63#64

/-- Linux AArch64 `__NR_write` (`64`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_WRITE : BitVec 64 := 64#64

/-- Linux AArch64 `__NR_pread64` (`67`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_PREAD64 : BitVec 64 := 67#64

/-- Linux AArch64 `__NR_pwrite64` (`68`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_PWRITE64 : BitVec 64 := 68#64

export AsmCore (SEEK_SET SEEK_CUR SEEK_END writeFileBytes truncateFileBytes FS_SAFE_MAX_FILESIZE)

namespace FsState
export AsmCore.FsState (fileBytes)
end FsState

/-- `read(fd, buf, count)` (`SYS_READ = 63`, deterministic subset for non-`/dev/urandom` fds). -/
def execRead (s : State) : State :=
  applySyscallResult s (AsmCore.execRead arm64Abi (arm64Args s) s.mem s.os)

/-- Relational `read(fd, buf, count)` (`SYS_READ = 63`), supporting non-deterministic reads from
    `/dev/urandom` descriptors and delegating all other descriptors to `execRead`. -/
def execReadRel (s s' : State) : Prop :=
  AsmCore.execReadRel arm64Abi (arm64Args s) s.mem s.os (fun r => s' = applySyscallResult s r)

/-- `write(fd, buf, count)` (`SYS_WRITE = 64`). -/
def execWrite (s : State) : State :=
  applySyscallResult s (AsmCore.execWrite arm64Abi (arm64Args s) s.mem s.os)

/-- `lseek(fd, offset, whence)` (`SYS_LSEEK = 62`). -/
def execLseek (s : State) : State :=
  applySyscallResult s (AsmCore.execLseek arm64Abi (arm64Args s) s.mem s.os)

/-- Relational `pread64(fd, buf, count, pos)` (`SYS_PREAD64 = 67`). -/
def execPread64Rel (s s' : State) : Prop :=
  AsmCore.execPread64Rel arm64Abi (arm64Args s) s.mem s.os (fun r => s' = applySyscallResult s r)

/-- `pwrite64(fd, buf, count, pos)` (`SYS_PWRITE64 = 68`). -/
def execPwrite64 (s : State) : State :=
  applySyscallResult s (AsmCore.execPwrite64 arm64Abi (arm64Args s) s.mem s.os)

/-- `fallocate(fd, mode, offset, len)` (`SYS_FALLOCATE = 47`). -/
def execFallocate (s : State) : State :=
  applySyscallResult s (AsmCore.execFallocate arm64Abi (arm64Args s) s.mem s.os)

end Arm64
