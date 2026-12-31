/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Fs/Sync.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Sync
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi

/-!
# Linux VFS `ftruncate` & `fsync` Syscalls (`Arm64.Trusted.Syscalls.Fs.Sync`)

Linux AArch64 syscall numbers (`SYS_FTRUNCATE = 46`, `SYS_FSYNC = 82`) and
`State`-level adapters delegating to `AsmCore.Syscalls.Fs.Sync`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_ftruncate` (`46`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_FTRUNCATE : BitVec 64 := 46#64

/-- Linux AArch64 `__NR_fsync` (`82`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_FSYNC : BitVec 64 := 82#64

/-- `ftruncate(fd, length)` (`SYS_FTRUNCATE = 46`). -/
def execFtruncate (s : State) : State :=
  applySyscallResult s (AsmCore.execFtruncate arm64Abi (arm64Args s) s.mem s.os)

/-- `fsync(fd)` (`SYS_FSYNC = 82`). -/
def execFsync (s : State) : State :=
  applySyscallResult s (AsmCore.execFsync arm64Abi (arm64Args s) s.mem s.os)

end Arm64
