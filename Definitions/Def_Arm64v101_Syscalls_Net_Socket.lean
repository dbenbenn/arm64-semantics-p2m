/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Net/Socket.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Net_Socket
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi

/-!
# Linux AArch64 Socket Syscalls (`Arm64.Trusted.Syscalls.Net.Socket`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `include/uapi/asm-generic/unistd.h:522-547` (`__NR_socket = 198`, `__NR_connect = 203`,
    `__NR_sendto = 206`, `__NR_recvfrom = 207`, `__NR_setsockopt = 208`, `__NR_getsockopt = 209`,
    `__NR_shutdown = 210`)
- **Purpose & Key Exports**: Linux AArch64 socket syscall numbers (`SYS_SOCKET`, `SYS_CONNECT`,
  `SYS_SENDTO`, `SYS_RECVFROM`, `SYS_SETSOCKOPT`, `SYS_GETSOCKOPT`, `SYS_SHUTDOWN`), re-exports of
  socket UAPI constants and address encoders from `AsmCore.Syscalls.Net.Socket`, and `State`-level
  handler adapters (`execSocket`, `execConnectRel`, `execSendtoRel`, `execRecvfromRel`,
  `execSetsockopt`, `execGetsockoptRel`, `execShutdownRel`).
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_socket` (`198`, `include/uapi/asm-generic/unistd.h:522`). -/
def SYS_SOCKET : BitVec 64 := 198#64

/-- Linux AArch64 `__NR_connect` (`203`, `include/uapi/asm-generic/unistd.h:532`). -/
def SYS_CONNECT : BitVec 64 := 203#64

/-- Linux AArch64 `__NR_sendto` (`206`, `include/uapi/asm-generic/unistd.h:538`). -/
def SYS_SENDTO : BitVec 64 := 206#64

/-- Linux AArch64 `__NR_recvfrom` (`207`, `include/uapi/asm-generic/unistd.h:540`). -/
def SYS_RECVFROM : BitVec 64 := 207#64

/-- Linux AArch64 `__NR_setsockopt` (`208`, `include/uapi/asm-generic/unistd.h:542`). -/
def SYS_SETSOCKOPT : BitVec 64 := 208#64

/-- Linux AArch64 `__NR_getsockopt` (`209`, `include/uapi/asm-generic/unistd.h:544`). -/
def SYS_GETSOCKOPT : BitVec 64 := 209#64

/-- Linux AArch64 `__NR_shutdown` (`210`, `include/uapi/asm-generic/unistd.h:546`). -/
def SYS_SHUTDOWN : BitVec 64 := 210#64

export AsmCore (
  AF_UNIX AF_INET
  SOCK_STREAM SOCK_DGRAM SOCK_SEQPACKET
  SOL_SOCKET SO_ERROR SO_BROADCAST SO_SNDBUF SO_RCVBUF SO_LINGER
  SHUT_RD SHUT_WR SHUT_RDWR
  MSG_TRUNC MSG_DONTWAIT MSG_NOSIGNAL
  encodeSockaddrIn
)

/-- `socket(domain, type, protocol)` (`SYS_SOCKET = 198`). -/
def execSocket (s : State) : State :=
  applySyscallResult s (AsmCore.execSocket arm64Abi (arm64Args s) s.mem s.os)

/-- Relational `connect(fd, uservaddr, addrlen)` (`SYS_CONNECT = 203`). -/
def execConnectRel (s s' : State) : Prop :=
  AsmCore.execConnectRel arm64Abi (arm64Args s) s.mem s.os (fun r => s' = applySyscallResult s r)

/-- Relational `sendto(fd, buf, len, flags, destAddr, addrlen)` (`SYS_SENDTO = 206`). -/
def execSendtoRel (s s' : State) : Prop :=
  AsmCore.execSendtoRel arm64Abi (arm64Args s) s.mem s.os (fun r => s' = applySyscallResult s r)

/-- Relational `recvfrom(fd, buf, len, flags, srcAddr, addrlenPtr)` (`SYS_RECVFROM = 207`). -/
def execRecvfromRel (s s' : State) : Prop :=
  AsmCore.execRecvfromRel arm64Abi (arm64Args s) s.mem s.os (fun r => s' = applySyscallResult s r)

/-- `setsockopt(fd, level, optname, optval, optlen)` (`SYS_SETSOCKOPT = 208`). -/
def execSetsockopt (s : State) : State :=
  applySyscallResult s (AsmCore.execSetsockopt arm64Abi (arm64Args s) s.mem s.os)

/-- Relational `getsockopt(fd, level, optname, optval, optlenPtr)` (`SYS_GETSOCKOPT = 209`). -/
def execGetsockoptRel (s s' : State) : Prop :=
  AsmCore.execGetsockoptRel arm64Abi (arm64Args s) s.mem s.os (fun r => s' = applySyscallResult s r)

/-- Relational `shutdown(fd, how)` (`SYS_SHUTDOWN = 210`). -/
def execShutdownRel (s s' : State) : Prop :=
  AsmCore.execShutdownRel arm64Abi (arm64Args s) s.mem s.os (fun r => s' = applySyscallResult s r)

end Arm64
