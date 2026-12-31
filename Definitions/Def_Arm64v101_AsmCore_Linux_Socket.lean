/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Linux/Socket.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

/-!
# Linux Socket Descriptor & Address Types (`AsmCore.Linux.Socket`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `include/linux/net.h` (`SOCK_STREAM`, `SOCK_DGRAM`, `SOCK_SEQPACKET`)
  - `include/uapi/linux/in.h:260` (`struct sockaddr_in`)
- **Purpose & Key Exports**: Socket types and connection state (`SocketType`, `SockaddrIn`,
  `InetSocketState`, `SocketDesc`, `SocketDesc.isPollable`).
-/

@[expose] public section

namespace AsmCore

/-- Linux socket communication semantics (`SOCK_STREAM`, `SOCK_DGRAM`, `SOCK_SEQPACKET`). -/
inductive SocketType where
  | stream
  | dgram
  | seqpacket
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Decoded IPv4 endpoint (`sin_addr` and `sin_port`, both decoded from network byte order into
    host-order bitvectors). -/
structure SockaddrIn where
  addr : BitVec 32
  port : BitVec 16
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Connection lifecycle state of an `AF_INET` socket descriptor.
    - `unconnected`: freshly created socket before any `connect` attempt;
    - `connecting peer`: non-blocking (`EINPROGRESS`) or interrupted/transient (`EINTR`/`EAGAIN`)
      in-progress handshake — fails closed on subsequent operations until extended;
    - `connected peer`: established peer endpoint;
    - `connectFailed peer`: definite synchronous `connect` failure (`ECONNREFUSED`, etc.). -/
inductive InetSocketState where
  | unconnected
  | connecting (peer : SockaddrIn)
  | connected (peer : SockaddrIn)
  | connectFailed (peer : SockaddrIn)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Socket descriptor metadata for `AF_UNIX` and `AF_INET` descriptors in `FsState.fds`. -/
inductive SocketDesc where
  | unix (sockType : SocketType)
  | inet (sockType : SocketType) (state : InetSocketState)
  deriving DecidableEq, Repr, Inhabited, BEq

namespace SocketDesc

/-- True when a socket descriptor can be polled in the modeled poll subset (`AF_UNIX` sockets and
    connected `AF_INET` sockets). -/
def isPollable : SocketDesc → Bool
  | .unix _ => true
  | .inet _ (.connected _) => true
  | .inet _ _ => false

end SocketDesc

end AsmCore
