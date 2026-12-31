/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Fs/Namei.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Namei
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi

/-!
# Linux VFS Namespace Mutation Syscalls (`Arm64.Trusted.Syscalls.Fs.Namei`)

Linux AArch64 syscall numbers (`SYS_MKDIRAT = 34`, `SYS_UNLINKAT = 35`, `SYS_SYMLINKAT = 36`,
`SYS_RENAMEAT = 38`, `SYS_RENAMEAT2 = 276`), UAPI flag re-exports, and `State`-level adapters
delegating to `AsmCore.Syscalls.Fs.Namei`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_mkdirat` (`34`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_MKDIRAT : BitVec 64 := 34#64

/-- Linux AArch64 `__NR_unlinkat` (`35`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_UNLINKAT : BitVec 64 := 35#64

/-- Linux AArch64 `__NR_symlinkat` (`36`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_SYMLINKAT : BitVec 64 := 36#64

/-- Linux AArch64 `__NR_renameat` (`38`, `include/uapi/asm-generic/unistd.h`, enabled on arm64 via
    `arch/arm64/kernel/Makefile.syscalls:4`). -/
def SYS_RENAMEAT : BitVec 64 := 38#64

/-- Linux AArch64 `__NR_renameat2` (`276`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_RENAMEAT2 : BitVec 64 := 276#64

export AsmCore (AT_REMOVEDIR_W32 RENAME_NOREPLACE_W32 RENAME_EXCHANGE_W32 RENAME_WHITEOUT_W32)

/-- `mkdirat(dfd, pathname, mode)` (`SYS_MKDIRAT = 34`). -/
def execMkdirat (s : State) : State :=
  applySyscallResult s (AsmCore.execMkdirat arm64Abi (arm64Args s) s.mem s.os)

/-- `unlinkat(dfd, pathname, flags)` (`SYS_UNLINKAT = 35`). -/
def execUnlinkat (s : State) : State :=
  applySyscallResult s (AsmCore.execUnlinkat arm64Abi (arm64Args s) s.mem s.os)

/-- `symlinkat(target, newdfd, linkpath)` (`SYS_SYMLINKAT = 36`). -/
def execSymlinkat (s : State) : State :=
  applySyscallResult s (AsmCore.execSymlinkat arm64Abi (arm64Args s) s.mem s.os)

/-- `renameat(olddfd, oldname, newdfd, newname)` (`SYS_RENAMEAT = 38`). -/
def execRenameat (s : State) : State :=
  applySyscallResult s (AsmCore.execRenameat arm64Abi (arm64Args s) s.mem s.os)

/-- `renameat2(olddfd, oldname, newdfd, newname, flags)` (`SYS_RENAMEAT2 = 276`). -/
def execRenameat2 (s : State) : State :=
  applySyscallResult s (AsmCore.execRenameat2 arm64Abi (arm64Args s) s.mem s.os)

end Arm64
