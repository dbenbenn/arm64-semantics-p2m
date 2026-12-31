/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Fs/Readdir.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Readdir
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi

/-!
# Linux `getdents64` Syscall (`Arm64.Trusted.Syscalls.Fs.Readdir`)

Linux AArch64 syscall number (`SYS_GETDENTS64 = 61`), re-exports of `DT_*` constants,
`LinuxDirent64` serializers (`reclen`, `toBytes`, `packLinuxDirents64`), and `dirEntriesSpec`,
and the `State`-level relational adapter delegating to `AsmCore.Syscalls.Fs.Readdir`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_getdents64` (`61`, `include/uapi/asm-generic/unistd.h:168`). -/
def SYS_GETDENTS64 : BitVec 64 := 61#64

export AsmCore (DT_UNKNOWN DT_DIR DT_REG DT_LNK packLinuxDirents64 dirEntriesSpec)

namespace LinuxDirent64
export AsmCore.LinuxDirent64 (reclen toBytes)
end LinuxDirent64

/-- Relational `getdents64(fd, dirp, count)` (`SYS_GETDENTS64 = 61`). -/
def execGetdents64Rel (s s' : State) : Prop :=
  AsmCore.execGetdents64Rel arm64Abi (arm64Args s) s.mem s.os (fun r => s' = applySyscallResult s r)

end Arm64
