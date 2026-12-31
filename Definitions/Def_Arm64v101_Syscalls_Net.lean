/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Net.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi
public import Definitions.Def_Arm64v101_Syscalls_Net_Socket

/-!
# Linux AArch64 Network & Socket Syscalls (`Arm64.Trusted.Syscalls.Net`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems).
- **Purpose & Key Exports**: Re-exports [`Arm64.Trusted.Syscalls.Net.Socket`](Net/Socket.lean)
  and bundles the modeled Linux AArch64 socket syscalls (`socket`, `connect`, `sendto`, `recvfrom`,
  `setsockopt`, `getsockopt`, `shutdown`) into `Syscall.netTable` and `Syscall.net`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 syscall numbers for the `Net` socket family. -/
def arm64NetNrs : AsmCore.NetNrs where
  socket     := SYS_SOCKET
  connect    := SYS_CONNECT
  sendto     := SYS_SENDTO
  recvfrom   := SYS_RECVFROM
  setsockopt := SYS_SETSOCKOPT
  getsockopt := SYS_GETSOCKOPT
  shutdown   := SYS_SHUTDOWN

namespace Syscall

/-- Dispatch table for network socket syscalls (`socket`, `connect`, `sendto`, `recvfrom`,
    `setsockopt`, `getsockopt`, `shutdown`). -/
def netTable : List (BitVec 64 × SyscallRel) :=
  liftTable (AsmCore.Syscall.netTable arm64NetNrs)

/-- Bundle permitting modeled Linux AArch64 socket syscalls (`7` syscalls). -/
def net : SyscallRel := dispatch netTable

end Syscall

end Arm64
