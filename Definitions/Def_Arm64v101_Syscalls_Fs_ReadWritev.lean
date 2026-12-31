/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Fs/ReadWritev.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_ReadWritev
public import Definitions.Def_Arm64v101_Syscalls_Fs_ReadWrite

/-!
# Linux Vectored Read and Write Syscalls (`Arm64.Trusted.Syscalls.Fs.ReadWritev`)

Linux AArch64 syscall numbers (`SYS_READV = 65`, `SYS_WRITEV = 66`) and `State`-level adapters
delegating to `AsmCore.Syscalls.Fs.ReadWritev`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_readv` (`65`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_READV : BitVec 64 := 65#64

/-- Linux AArch64 `__NR_writev` (`66`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_WRITEV : BitVec 64 := 66#64

export AsmCore (UIO_MAXIOV readIovecs execIovLoop execRwvCommon)

/-- `readv(fd, vec, vlen)` (`SYS_READV = 65`). -/
def execReadv (s : State) : State :=
  applySyscallResult s (AsmCore.execReadv arm64Abi (arm64Args s) s.mem s.os)

/-- `writev(fd, vec, vlen)` (`SYS_WRITEV = 66`). -/
def execWritev (s : State) : State :=
  applySyscallResult s (AsmCore.execWritev arm64Abi (arm64Args s) s.mem s.os)

end Arm64
