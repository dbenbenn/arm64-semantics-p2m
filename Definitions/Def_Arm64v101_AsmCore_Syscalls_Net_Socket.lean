/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Net/Socket.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common

/-!
# Linux Network & Socket Syscalls (`AsmCore.Syscalls.Net.Socket`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `include/linux/socket.h` (`AF_UNIX`, `AF_INET`, `AF_MAX = 46`, `MSG_TRUNC`, `MSG_DONTWAIT`,
    `MSG_NOSIGNAL`)
  - `include/linux/net.h` (`SOCK_STREAM`, `SOCK_DGRAM`, `SOCK_SEQPACKET`, `SOCK_MAX = 11`,
    `SOCK_TYPE_MASK = 0xf`, `SHUT_RD..SHUT_RDWR`)
  - `include/uapi/asm-generic/socket.h` (`SOL_SOCKET`, `SO_ERROR`, `SO_BROADCAST`, `SO_SNDBUF`,
    `SO_RCVBUF`, `SO_LINGER`)
  - `include/uapi/linux/in.h` (`IPPROTO_IP = 0`, `IPPROTO_TCP = 6`, `IPPROTO_UDP = 17`,
    `IPPROTO_MAX = 263`, `struct sockaddr_in`)
  - `include/uapi/linux/socket.h` (`_K_SS_MAXSIZE = 128`)
  - `lib/iov_iter.c:1445` (`import_ubuf`)
  - `net/socket.c:249,277,1605,1756,1813,2157,2170,2246,2306,2364,2408,2425,2466,2522,2548,2559`
  - `net/ipv4/af_inet.c:259,575,631,749,899`, `net/ipv4/tcp_ipv4.c:221`,
    `net/ipv4/datagram.c:19`, `net/ipv4/tcp.c:1116,2657`, `net/ipv4/udp.c:1255,2053`,
    `net/ipv4/ip_output.c:997`, `net/core/stream.c:60,189`, `net/core/sock.c:1195,1685,1732`
  - `net/unix/af_unix.c:932,1149,2384,2627,3204`
- **Purpose & Key Exports**: Shared socket UAPI constants (`AF_UNIX`, `AF_INET`, `SOCK_STREAM`,
  `SOCK_DGRAM`, `SOCK_SEQPACKET`, `SOL_SOCKET`, `SO_ERROR`, `SO_BROADCAST`, `SO_SNDBUF`,
  `SO_RCVBUF`, `SO_LINGER`, `SHUT_RD`, `SHUT_WR`, `SHUT_RDWR`, `MSG_TRUNC`, `MSG_DONTWAIT`,
  `MSG_NOSIGNAL`), address encoder (`encodeSockaddrIn`), and ISA-neutral handlers (`execSocket`,
  `execConnectRel`, `execSendtoRel`, `execRecvfromRel`, `execGetsockoptRel`, `execSetsockopt`,
  `execShutdownRel`).
-/

@[expose] public section

namespace AsmCore

/-- Linux address families (`include/linux/socket.h:205,207`). -/
def AF_UNIX : BitVec 32 := 1#32
def AF_INET : BitVec 32 := 2#32

/-- Linux socket types (`include/linux/net.h:108-112`). -/
def SOCK_STREAM    : BitVec 32 := 1#32
def SOCK_DGRAM     : BitVec 32 := 2#32
def SOCK_SEQPACKET : BitVec 32 := 5#32

/-- Linux socket option level and option names (`include/uapi/asm-generic/socket.h:9-25`). -/
def SOL_SOCKET   : BitVec 32 := 1#32
def SO_ERROR     : BitVec 32 := 4#32
def SO_BROADCAST : BitVec 32 := 6#32
def SO_SNDBUF    : BitVec 32 := 7#32
def SO_RCVBUF    : BitVec 32 := 8#32
def SO_LINGER    : BitVec 32 := 13#32

/-- Linux `shutdown(2)` `how` constants (`include/linux/net.h:136-140`). -/
def SHUT_RD   : BitVec 32 := 0#32
def SHUT_WR   : BitVec 32 := 1#32
def SHUT_RDWR : BitVec 32 := 2#32

/-- Linux socket message flags (`include/linux/socket.h:324,325,333`). -/
def MSG_TRUNC    : BitVec 32 := 0x20#32
def MSG_DONTWAIT : BitVec 32 := 0x40#32
def MSG_NOSIGNAL : BitVec 32 := 0x4000#32

/-- Encode a 16-byte Linux `struct sockaddr_in` (`include/uapi/linux/in.h:260`):
    little-endian `sin_family = AF_INET` (`2`), big-endian `sin_port`, big-endian
    `sin_addr.s_addr`, and 8 zero padding bytes. -/
def encodeSockaddrIn (sa : SockaddrIn) : List (BitVec 8) :=
  [2#8, 0#8,
   sa.port.extractLsb' 8 8, sa.port.extractLsb' 0 8,
   sa.addr.extractLsb' 24 8, sa.addr.extractLsb' 16 8,
   sa.addr.extractLsb' 8 8, sa.addr.extractLsb' 0 8,
   0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]

/-- `socket(domain, type, protocol)` (`net/socket.c:1830` `SYSCALL_DEFINE3(socket)` ->
    `__sys_socket` -> `__sys_socket_create` -> `__sock_create` -> `inet_create` / `unix_create` ->
    `sock_map_fd`):
    - validates `type & ~0xf` against `O_CLOEXEC_W32 | O_NONBLOCK_W32` (`-EINVAL`), then
      `0 ≤ domain < 46` (`-EAFNOSUPPORT`) and `baseType < 11` (`-EINVAL`);
    - models `AF_INET` (`SOCK_STREAM` with `protocol ∈ {0, 6}`, `SOCK_DGRAM` with
      `protocol ∈ {0, 17}`) and `AF_UNIX` (`SOCK_STREAM` / `SOCK_DGRAM` / `SOCK_SEQPACKET` with
      `protocol ∈ {0, AF_UNIX}`), allocating the lowest free descriptor via `os.fs.allocFdFrom 0`
      (`-EMFILE` when full);
    - `[INTENTIONAL_SCOPE]`: fails closed with `.Exception` on other valid address families
      (`3..45`), loadable/raw `AF_INET` socket types (`SOCK_RAW`, `SOCK_SEQPACKET`, `SOCK_DCCP`,
      `SOCK_PACKET`), loadable/ICMP `AF_INET` protocols (`1`, `115`, `132`, `136`, `256`, `262`),
      and `AF_UNIX` `SOCK_RAW`. -/
def execSocket (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    SyscallResult :=
  let domain   := args.a0.truncate 32
  let stype    := args.a1.truncate 32
  let proto    := args.a2.truncate 32
  let baseType := stype &&& 0xf#32
  let flags    := stype &&& ~~~0xf#32
  let allocSock (sockDesc : SocketDesc) : SyscallResult :=
    match os.fs.allocFdFrom 0 with
    | none => SyscallResult.retVal mem os (-EMFILE)
    | some fd =>
      let desc : FdEntry :=
        { ino      := 0
          accMode  := .rdwr
          cloexec  := (flags &&& O_CLOEXEC_W32) != 0#32
          nonblock := (flags &&& O_NONBLOCK_W32) != 0#32
          kind     := .socket sockDesc }
      SyscallResult.retVal mem (os.setFs (os.fs.setFd fd (some desc))) fd
  if (flags &&& ~~~(O_CLOEXEC_W32 ||| O_NONBLOCK_W32)) != 0#32 then
    SyscallResult.retVal mem os (-EINVAL)
  else if domain.slt 0#32 || decide (domain.toNat ≥ 46) then
    SyscallResult.retVal mem os (-EAFNOSUPPORT)
  else if decide (baseType.toNat ≥ 11) then
    SyscallResult.retVal mem os (-EINVAL)
  else if domain == 0#32 then
    SyscallResult.retVal mem os (-EAFNOSUPPORT)
  else if domain == AF_INET then
    if baseType == 10#32 then
      SyscallResult.trap mem os "unmodeled AF_INET SOCK_PACKET"
    else if proto.slt 0#32 || decide (proto.toNat ≥ 263) then
      SyscallResult.retVal mem os (-EINVAL)
    else if baseType == SOCK_STREAM then
      if proto == 0#32 || proto == 6#32 then
        allocSock (.inet .stream .unconnected)
      else if proto == 132#32 || proto == 256#32 || proto == 262#32 then
        SyscallResult.trap mem os "unmodeled AF_INET stream protocol"
      else
        SyscallResult.retVal mem os (-EPROTONOSUPPORT)
    else if baseType == SOCK_DGRAM then
      if proto == 0#32 || proto == 17#32 then
        allocSock (.inet .dgram .unconnected)
      else if proto == 1#32 || proto == 115#32 || proto == 136#32 then
        SyscallResult.trap mem os "unmodeled AF_INET dgram protocol"
      else
        SyscallResult.retVal mem os (-EPROTONOSUPPORT)
    else if baseType == 3#32 || baseType == 5#32 || baseType == 6#32 then
      SyscallResult.trap mem os "unmodeled AF_INET socket type"
    else
      SyscallResult.retVal mem os (-ESOCKTNOSUPPORT)
  else if domain == AF_UNIX then
    if proto != 0#32 && proto != AF_UNIX then
      SyscallResult.retVal mem os (-EPROTONOSUPPORT)
    else if baseType == SOCK_STREAM then
      allocSock (.unix .stream)
    else if baseType == SOCK_DGRAM then
      allocSock (.unix .dgram)
    else if baseType == SOCK_SEQPACKET then
      allocSock (.unix .seqpacket)
    else if baseType == 3#32 then
      SyscallResult.trap mem os "unmodeled AF_UNIX SOCK_RAW"
    else
      SyscallResult.retVal mem os (-ESOCKTNOSUPPORT)
  else
    SyscallResult.trap mem os "unmodeled socket domain"

/-- Relational `connect(fd, uservaddr, addrlen)` (`net/socket.c:2186` `SYSCALL_DEFINE3(connect)` ->
    `__sys_connect` -> `move_addr_to_kernel` -> `__sys_connect_file` -> `inet_stream_connect` /
    `inet_dgram_connect`):
    - checks `fd` lookup (`-EBADF`), then `move_addr_to_kernel` (`addrlen < 0` or `addrlen > 128`
      -> `-EINVAL`; readable `uservaddr` when `addrlen > 0` -> `-EFAULT` / lazy-free `.Exception`),
      then socket descriptor kind (`-ENOTSOCK`), matching `net/socket.c:2176-2183`;
    - on `.inet .stream (.connected _)`: checks `addrlen < 2` (`-EINVAL`) and `AF_UNSPEC` (trap),
      then returns `-EISCONN` (`net/ipv4/af_inet.c:663-665`);
    - on `.inet .stream .unconnected`, `.inet .dgram .unconnected`, and `.inet .dgram (.connected _)`:
      requires `addrlen ≥ 16` (`-EINVAL`) and `decodeSockaddrIn?` (`-EAFNOSUPPORT` on non-`AF_INET`
      families after trapping `AF_UNSPEC`);
    - `[INTENTIONAL_OVERAPPROX]`: non-deterministically connects synchronously (`0`, updating the
      descriptor to `.connected peer`), starts a non-blocking TCP handshake (`-EINPROGRESS` when
      `desc.nonblock && st == .stream`, updating to `.connecting peer`), or fails with any `e`
      satisfying `IsSocketErrno e` (updating unconnected sockets to `.connecting peer` on
      `EINTR`/`EAGAIN` and `.connectFailed peer` on definite errors, while leaving already-connected
      UDP sockets unchanged per `net/ipv4/datagram.c:52-66`);
    - `[INTENTIONAL_SCOPE]`: fails closed with `.Exception` on `AF_UNSPEC` disconnect, `.unix _`
      sockets, `.connecting _` sockets, `.connectFailed _` retries, unmodeled stdio/custom fds, and
      lazy-free user memory. -/
def execConnectRel (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : SyscallResult → Prop) : Prop :=
  let rawFd     := args.a0.truncate 32
  let uservaddr := args.a1
  let addrlen   := args.a2.truncate 32
  let vaLim     := abi.userVaLimit.toNat
  match os.fs.lookupFd rawFd with
  | .errno e => post (SyscallResult.retVal mem os (-e))
  | .trap msg => post (SyscallResult.trap mem os msg)
  | .ok (fd, desc) =>
      if addrlen.slt 0#32 || decide (addrlen.toNat > 128) then
        post (SyscallResult.retVal mem os (-EINVAL))
      else
        let alen := addrlen.toNat
        if alen > 0 && (!decide (uservaddr.toNat + alen ≤ vaLim) || !mem.allPerm (·.r) uservaddr alen) then
          post (SyscallResult.retVal mem os EFAULT_RET)
        else if alen > 0 && !mem.canRead uservaddr alen then
          post (SyscallResult.trap mem os "connect sockaddr in lazy-free memory")
        else
          match desc.kind with
          | .custom _ => post (SyscallResult.trap mem os "unmodeled custom fd")
          | .socket sock =>
            match sock with
            | .unix _ => post (SyscallResult.trap mem os "unmodeled connect on AF_UNIX socket")
            | .inet st sockState =>
              if alen < 2 then
                post (SyscallResult.retVal mem os (-EINVAL))
              else if word16OfBytesLE (mem.readBytes uservaddr 2) 0 == 0#16 then
                post (SyscallResult.trap mem os "unmodeled connect AF_UNSPEC")
              else
                match st, sockState with
                | .stream, .connected _ =>
                  post (SyscallResult.retVal mem os (-EISCONN))
                | _, .connecting _ =>
                  post (SyscallResult.trap mem os "unmodeled in-progress connect")
                | _, .connectFailed _ =>
                  post (SyscallResult.trap mem os "unmodeled connect on failed socket")
                | .seqpacket, _ =>
                  post (SyscallResult.trap mem os "unmodeled connect on AF_INET seqpacket socket")
                | .stream, .unconnected
                | .dgram, .unconnected
                | .dgram, .connected _ =>
                  if alen < 16 then
                    post (SyscallResult.retVal mem os (-EINVAL))
                  else
                    match decodeSockaddrIn? (mem.readBytes uservaddr 16) with
                    | none => post (SyscallResult.retVal mem os (-EAFNOSUPPORT))
                    | some peer =>
                      let osConn := os.setFs (os.fs.setFd fd
                        (some { desc with kind := .socket (.inet st (.connected peer)) }))
                      let osConnecting := os.setFs (os.fs.setFd fd
                        (some { desc with kind := .socket (.inet st (.connecting peer)) }))
                      let osErr (e : BitVec 64) : LinuxOsState :=
                        match sockState with
                        | .connected _ => os
                        | _ =>
                          let nextState :=
                            if e == EINTR || e == EAGAIN then .connecting peer
                            else .connectFailed peer
                          os.setFs (os.fs.setFd fd
                            (some { desc with kind := .socket (.inet st nextState) }))
                      post (SyscallResult.retVal mem osConn 0#64) ∨
                      (desc.nonblock = true ∧ st = .stream ∧
                        post (SyscallResult.retVal mem osConnecting (-EINPROGRESS))) ∨
                      (∃ e : BitVec 64, IsSocketErrno e ∧
                        post (SyscallResult.retVal mem (osErr e) (-e)))
          | _ => post (SyscallResult.retVal mem os (-ENOTSOCK))

/-- Relational `sendto(fd, buf, len, flags, destAddr, addrlen)` (`net/socket.c:2284`
    `SYSCALL_DEFINE6(sendto)` -> `__sys_sendto` -> `import_ubuf` -> `move_addr_to_kernel` ->
    `__sock_sendmsg` -> `tcp_sendmsg` / `udp_sendmsg` / `unix_*_sendmsg`):
    - runs `import_ubuf` (`len' := min len MAX_RW_COUNT`, `access_ok` within `abi.userVaLimit` ->
      `-EFAULT`) before `fd` lookup (`-EBADF`) and socket-kind validation (`-ENOTSOCK`), matching
      `net/socket.c:2254-2263`;
    - copies `destAddr` via `move_addr_to_kernel` when non-null (`addrlen < 0 || addrlen > 128` ->
      `-EINVAL`, unreadable -> `-EFAULT`, lazy-free -> `.Exception`);
    - handles unconnected/failed `AF_INET` `SOCK_STREAM` via `sk_stream_wait_connect` /
      `sk_stream_error` (`-EPIPE`, delivering `SIGPIPE = 13` when `MSG_NOSIGNAL` is clear and
      `SIGPIPE` is `SIG_DFL`), unconnected `AF_INET` `SOCK_DGRAM` (`-EDESTADDRREQ = -89` when
      `destAddr == 0`, or validated 16-byte `AF_INET`/`AF_UNSPEC` destination with non-zero port),
      and UDP maximum payload checks (`len' > 65535` before `destAddr`, `len' > 65507` ->
      `-EMSGSIZE`);
    - `[INTENTIONAL_OVERAPPROX]`: on live `.unix _` and `.inet` sockets, non-deterministically
      returns either a byte count (`n = 0` for `len' = 0` or `1 ≤ n ≤ len'` for `.stream`; `len'`
      for `.dgram`/`.seqpacket`) or an error `e` with `IsSocketErrno e ∨ e = ENOTCONN ∨
      e = EMSGSIZE` (applying `SIGPIPE` semantics on `.stream` `-EPIPE` without `MSG_NOSIGNAL`);
      an unreadable user `buf` (within `abi.userVaLimit`) allows either `-EFAULT` or any protocol
      error since Linux may report `EPIPE`/`EAGAIN`/`ENOTCONN` before `copy_from_iter`;
    - `[INTENTIONAL_SCOPE]`: fails closed with `.Exception` on `.connecting _` sockets, `flags`
      outside `MSG_DONTWAIT | MSG_NOSIGNAL`, non-empty `destAddr` on `AF_UNIX`, partial-fault
      stream `buf`, lazy-free `buf`/`destAddr`, blocked or caught `SIGPIPE`, and unmodeled
      stdio/custom fds. -/
def execSendtoRel (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : SyscallResult → Prop) : Prop :=
  let rawFd    := args.a0.truncate 32
  let buf      := args.a1
  let len      := args.a2
  let flags    := args.a3.truncate 32
  let destAddr := args.a4
  let addrlen  := args.a5.truncate 32
  let vaLim    := abi.userVaLimit.toNat
  let len'     := min len.toNat MAX_RW_COUNT
  let epipeRes : SyscallResult :=
    if (flags &&& MSG_NOSIGNAL) != 0#32 then
      SyscallResult.retVal mem os (-EPIPE)
    else
      let blocked := (os.sigMask &&& (1#64 <<< 12)) != 0#64
      let act := os.getSigAction 13#32
      if !blocked && act.handler == 1#64 then
        SyscallResult.retVal mem os (-EPIPE)
      else if !blocked && act.handler == 0#64 then
        SyscallResult.halt mem os (.Signaled 13#7)
      else
        SyscallResult.trap mem os "unmodeled blocked or caught SIGPIPE"
  let doSend (st : SocketType) : Prop :=
    let sendErr : Prop :=
      ∃ e : BitVec 64, (IsSocketErrno e ∨ e = ENOTCONN ∨ e = EMSGSIZE) ∧
        post (if st == .stream && e == EPIPE then epipeRes else SyscallResult.retVal mem os (-e))
    if len' > 0 && !mem.allPerm (·.r) buf len' then
      if !mem.allPerm (·.r) buf 1 || st != .stream then
        post (SyscallResult.retVal mem os EFAULT_RET) ∨ sendErr
      else
        post (SyscallResult.trap mem os "unmodeled sendto partial-fault short send")
    else if len' > 0 && !mem.canRead buf len' then
      post (SyscallResult.trap mem os "sendto buf in lazy-free memory")
    else
      ((if st == .stream then
          ∃ n : Nat, (if len' == 0 then n = 0 else 1 ≤ n ∧ n ≤ len') ∧
            post (SyscallResult.retVal mem os (BitVec.ofNat 64 n))
        else
          post (SyscallResult.retVal mem os (BitVec.ofNat 64 len'))) ∨
       sendErr)
  if !decide (buf.toNat + len' ≤ vaLim) then
    post (SyscallResult.retVal mem os EFAULT_RET)
  else
    match os.fs.lookupFd rawFd with
    | .errno e => post (SyscallResult.retVal mem os (-e))
    | .trap msg => post (SyscallResult.trap mem os msg)
    | .ok (_, desc) =>
      match desc.kind with
      | .custom _ => post (SyscallResult.trap mem os "unmodeled custom fd")
      | .socket sock =>
        let alen := addrlen.toNat
        if destAddr != 0#64 && (addrlen.slt 0#32 || decide (alen > 128)) then
          post (SyscallResult.retVal mem os (-EINVAL))
        else if destAddr != 0#64 && alen > 0 &&
            (!decide (destAddr.toNat + alen ≤ vaLim) || !mem.allPerm (·.r) destAddr alen) then
          post (SyscallResult.retVal mem os EFAULT_RET)
        else if destAddr != 0#64 && alen > 0 && !mem.canRead destAddr alen then
          post (SyscallResult.trap mem os "sendto destAddr in lazy-free memory")
        else if (flags &&& ~~~(MSG_DONTWAIT ||| MSG_NOSIGNAL)) != 0#32 then
          post (SyscallResult.trap mem os "unmodeled sendto flags")
        else
          match sock with
          | .unix st =>
            if destAddr != 0#64 && alen > 0 then
              post (SyscallResult.trap mem os "unmodeled sendto destAddr on AF_UNIX socket")
            else
              doSend st
          | .inet _ (.connecting _) =>
            post (SyscallResult.trap mem os "unmodeled in-progress connect")
          | .inet .stream .unconnected
          | .inet .stream (.connectFailed _) =>
            post epipeRes
          | .inet .stream (.connected _) =>
            doSend .stream
          | .inet .dgram sockState =>
            if len' > 65535 then
              post (SyscallResult.retVal mem os (-EMSGSIZE))
            else if destAddr != 0#64 then
              if alen < 16 then
                post (SyscallResult.retVal mem os (-EINVAL))
              else
                match decodeSockaddrInOrUnspec? (mem.readBytes destAddr 16) with
                | none =>
                  post (SyscallResult.retVal mem os (-EAFNOSUPPORT))
                | some peer =>
                  if peer.port == 0#16 then
                    post (SyscallResult.retVal mem os (-EINVAL))
                  else if len' > 65507 then
                    -- `udp_sendmsg` checks `ip_route_output_flow` / `RTCF_BROADCAST` (`-EACCES`,
                    -- `-ENETUNREACH`, ...) before `ip_make_skb` (`len > 65507 -> -EMSGSIZE`).
                    ∃ e : BitVec 64, (IsSocketErrno e ∨ e = ENOTCONN) ∧
                      post (SyscallResult.retVal mem os (-e))
                  else
                    doSend .dgram
            else
              match sockState with
              | .connecting _ =>
                post (SyscallResult.trap mem os "unmodeled in-progress connect")
              | .unconnected | .connectFailed _ =>
                post (SyscallResult.retVal mem os (-EDESTADDRREQ))
              | .connected _ =>
                if len' > 65507 then
                  ∃ e : BitVec 64, (IsSocketErrno e ∨ e = ENOTCONN) ∧
                    post (SyscallResult.retVal mem os (-e))
                else
                  doSend .dgram
          | .inet .seqpacket _ =>
            post (SyscallResult.trap mem os "unmodeled sendto on AF_INET seqpacket socket")
      | _ => post (SyscallResult.retVal mem os (-ENOTSOCK))

/-- Relational `recvfrom(fd, buf, len, flags, srcAddr, addrlenPtr)` (`net/socket.c:2342`
    `SYSCALL_DEFINE6(recvfrom)` -> `__sys_recvfrom` -> `import_ubuf` -> `sock_recvmsg` ->
    `move_addr_to_user`):
    - runs `import_ubuf` (`len' := min len MAX_RW_COUNT`, `access_ok` within `abi.userVaLimit` ->
      `-EFAULT`) before `fd` lookup (`-EBADF`) and socket-kind validation (`-ENOTSOCK`), matching
      `net/socket.c:2317-2327`;
    - returns `-ENOTCONN` on unconnected or connect-failed `AF_INET` `SOCK_STREAM` sockets
      (`net/ipv4/tcp.c:2772-2777`);
    - `[INTENTIONAL_OVERAPPROX]`: on live `.unix _` and connected `.inet` sockets,
      non-deterministically returns either received bytes (`origLen ≤ INT_MAX`, writing
      `min len' origLen` bytes and returning `origLen` under `MSG_TRUNC` on `.dgram`/`.seqpacket`;
      otherwise `origLen ≤ len'` and writing `origLen` bytes, including `0` for EOF, and writing
      `struct sockaddr_in` / `16` for `.inet .dgram` or `0` to `*addrlenPtr` for `.inet .stream`
      when `srcAddr != 0`) or an error `e` with `IsSocketErrno e ∨ e = ENOTCONN` (plus `e = EINVAL`
      on `.unix .stream`, which Linux returns when an `AF_UNIX` stream socket is unconnected);
      an unwritable user `buf` (within `abi.userVaLimit`) or invalid/unwritable `addrlenPtr` /
      `srcAddr` allows either `-EFAULT` / `-EINVAL` (with optional received payload written to `buf`
      when `buf` is writable) or a protocol error / 0-byte EOF, matching `__sys_recvfrom`;
    - `[INTENTIONAL_SCOPE]`: fails closed with `.Exception` on `.connecting _` sockets, `flags`
      outside `MSG_TRUNC | MSG_DONTWAIT | MSG_NOSIGNAL`, `MSG_TRUNC` on `SOCK_STREAM` (which
      discards data without writing `buf` in `net/ipv4/tcp.c:2836`), non-null `srcAddr` on
      `AF_UNIX`, unconnected `AF_INET` `SOCK_DGRAM`, partial-fault user output buffers, lazy-free
      `addrlenPtr`, and unmodeled stdio/custom fds. -/
def execRecvfromRel (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : SyscallResult → Prop) : Prop :=
  let rawFd      := args.a0.truncate 32
  let buf        := args.a1
  let len        := args.a2
  let flags      := args.a3.truncate 32
  let srcAddr    := args.a4
  let addrlenPtr := args.a5
  let vaLim      := abi.userVaLimit.toNat
  let len'       := min len.toNat MAX_RW_COUNT
  let hasTrunc   := (flags &&& MSG_TRUNC) != 0#32
  let doRecv (st : SocketType) (peer? : Option SockaddrIn) : Prop :=
    let recvErr : Prop :=
      ∃ e : BitVec 64,
        (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
        post (SyscallResult.retVal mem os (-e))
    let checkSrcAddr (bufWritable : Bool) : Prop :=
      if srcAddr == 0#64 then
        if bufWritable then
          (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
            (if hasTrunc && (st == .dgram || st == .seqpacket) then
              origLen ≤ INT_MAX ∧ outBytes.length = min len' origLen
             else
              origLen ≤ len' ∧ outBytes.length = origLen) ∧
            post (SyscallResult.retVal (mem.writeBytes buf outBytes) os (BitVec.ofNat 64 origLen))) ∨
          recvErr
        else
          post (SyscallResult.retVal mem os EFAULT_RET) ∨
          recvErr ∨
          post (SyscallResult.retVal mem os 0#64)
      else
        match peer? with
        | none =>
          post (SyscallResult.trap mem os "unmodeled recvfrom srcAddr on AF_UNIX socket")
        | some peer =>
          let failSrc (mBase : Memory) (errRet : BitVec 64) : Prop :=
            if bufWritable then
              (∃ outBytes : List (BitVec 8), outBytes.length ≤ len' ∧
                post (SyscallResult.retVal (mBase.writeBytes buf outBytes) os errRet)) ∨
              recvErr
            else
              post (SyscallResult.retVal mBase os EFAULT_RET) ∨
              post (SyscallResult.retVal mBase os errRet) ∨
              recvErr
          if !decide (addrlenPtr.toNat + 4 ≤ vaLim) || !mem.allPerm (·.r) addrlenPtr 4 then
            failSrc mem EFAULT_RET
          else if !mem.canRead addrlenPtr 4 then
            post (SyscallResult.trap mem os "recvfrom addrlen in lazy-free memory")
          else
            let userLen := mem.read32 addrlenPtr
            if userLen.slt 0#32 then
              failSrc mem (-EINVAL)
            else
              let klen : Nat := if st == .dgram then 16 else 0
              let copyLen := min userLen.toNat klen
              if !mem.canWrite addrlenPtr 4 then
                if !mem.canWrite addrlenPtr 1 then
                  failSrc mem EFAULT_RET
                else
                  post (SyscallResult.trap mem os "unmodeled recvfrom partial-fault addrlen")
              else
                -- `move_addr_to_user` (`net/socket.c:294`) writes `klen` to `*addrlenPtr` before
                -- copying `srcAddr`, so a subsequent `copy_to_user(srcAddr, ...)` fault preserves
                -- the updated `*addrlenPtr`.
                let mLen := mem.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                if copyLen > 0 && (!decide (srcAddr.toNat + copyLen ≤ vaLim) ||
                    !mem.canWrite srcAddr copyLen) then
                  if !decide (srcAddr.toNat + copyLen ≤ vaLim) || !mem.canWrite srcAddr 1 then
                    failSrc mLen EFAULT_RET
                  else
                    post (SyscallResult.trap mem os "unmodeled recvfrom partial-fault srcAddr")
                else
                  let sinBytes := encodeSockaddrIn peer
                  let applySrc (m : Memory) : Memory :=
                    let m1 := m.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                    if copyLen > 0 then m1.writeBytes srcAddr (sinBytes.take copyLen) else m1
                  if bufWritable then
                    (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
                      (if hasTrunc && (st == .dgram || st == .seqpacket) then
                        origLen ≤ INT_MAX ∧ outBytes.length = min len' origLen
                       else
                        origLen ≤ len' ∧ outBytes.length = origLen) ∧
                      post (SyscallResult.retVal
                        (applySrc (mem.writeBytes buf outBytes)) os (BitVec.ofNat 64 origLen))) ∨
                    recvErr
                  else
                    post (SyscallResult.retVal mem os EFAULT_RET) ∨
                    recvErr ∨
                    post (SyscallResult.retVal (applySrc mem) os 0#64)
    if len' > 0 && !mem.canWrite buf len' then
      if !mem.canWrite buf 1 then
        checkSrcAddr false
      else
        post (SyscallResult.trap mem os "unmodeled recvfrom partial-fault buf")
    else
      checkSrcAddr true
  if !decide (buf.toNat + len' ≤ vaLim) then
    post (SyscallResult.retVal mem os EFAULT_RET)
  else
    match os.fs.lookupFd rawFd with
    | .errno e => post (SyscallResult.retVal mem os (-e))
    | .trap msg => post (SyscallResult.trap mem os msg)
    | .ok (fd, desc) =>
      match desc.kind with
      | .custom _ => post (SyscallResult.trap mem os "unmodeled custom fd")
      | .socket sock =>
        if (flags &&& ~~~(MSG_TRUNC ||| MSG_DONTWAIT ||| MSG_NOSIGNAL)) != 0#32 then
          post (SyscallResult.trap mem os "unmodeled recvfrom flags")
        else
          match sock with
          | .unix st =>
            if hasTrunc && st == .stream then
              post (SyscallResult.trap mem os "unmodeled recvfrom MSG_TRUNC on stream socket")
            else
              doRecv st none
          | .inet _ (.connecting _) =>
            post (SyscallResult.trap mem os "unmodeled in-progress connect")
          | .inet .stream .unconnected =>
            if hasTrunc then
              post (SyscallResult.trap mem os "unmodeled recvfrom MSG_TRUNC on stream socket")
            else if desc.sockRcvShutdown then
              -- `tcp_recvmsg_locked` (`net/ipv4/tcp.c:2769-2777`) checks `RCV_SHUTDOWN` (`0`)
              -- before `TCP_CLOSE` (`-ENOTCONN`).
              post (SyscallResult.retVal mem os 0#64)
            else
              post (SyscallResult.retVal mem os (-ENOTCONN))
          | .inet .stream (.connectFailed _) =>
            if hasTrunc then
              post (SyscallResult.trap mem os "unmodeled recvfrom MSG_TRUNC on stream socket")
            else if !desc.sockErrCleared then
              -- Pending `sk_err` on a failed `connect` may be reported once (`sock_error(sk)`)
              -- before subsequent `recvfrom` calls see `0` (`RCV_SHUTDOWN`) or `-ENOTCONN`.
              let osCleared := os.setFs (os.fs.setFd fd (some { desc with sockErrCleared := true }))
              (∃ e : BitVec 64, IsSocketErrno e ∧ post (SyscallResult.retVal mem osCleared (-e))) ∨
              post (SyscallResult.retVal mem osCleared (if desc.sockRcvShutdown then 0#64 else -ENOTCONN))
            else if desc.sockRcvShutdown then
              post (SyscallResult.retVal mem os 0#64)
            else
              post (SyscallResult.retVal mem os (-ENOTCONN))
          | .inet .stream (.connected peer) =>
            if hasTrunc then
              post (SyscallResult.trap mem os "unmodeled recvfrom MSG_TRUNC on stream socket")
            else
              doRecv .stream (some peer)
          | .inet .dgram (.connected peer) =>
            doRecv .dgram (some peer)
          | .inet .dgram .unconnected
          | .inet .dgram (.connectFailed _) =>
            post (SyscallResult.trap mem os "unmodeled recvfrom on unconnected AF_INET dgram socket")
          | .inet .seqpacket _ =>
            post (SyscallResult.trap mem os "unmodeled recvfrom on AF_INET seqpacket socket")
      | _ => post (SyscallResult.retVal mem os (-ENOTSOCK))

/-- Relational `getsockopt(fd, level, optname, optval, optlenPtr)` (`net/socket.c:2538`
    `SYSCALL_DEFINE5(getsockopt)` -> `__sys_getsockopt` -> `do_sock_getsockopt` ->
    `sk_getsockopt` in `net/core/sock.c:1732`):
    - checks `fd` lookup (`-EBADF`), socket descriptor kind (`-ENOTSOCK`), and restricts to
      `level == SOL_SOCKET && optname == SO_ERROR`;
    - reads 4-byte little-endian signed `optlen` from `optlenPtr` (`-EFAULT` / lazy-free
      `.Exception`), rejects `optlen < 0` (`-EINVAL`), clamps `n := min optlen 4`, and checks
      writability of `optval` (`n` bytes) and `optlenPtr` (`4` bytes);
    - `[INTENTIONAL_OVERAPPROX]`: non-deterministically selects `soErr : BitVec 32` equal to `0`
      or satisfying `IsSocketErrno (soErr.zeroExtend 64)`, writes `(leBytes32 soErr).take n` to
      `optval`, writes `leBytes32 (BitVec.ofNat 32 n)` to `optlenPtr`, and returns `0`;
    - `[INTENTIONAL_SCOPE]`: fails closed with `.Exception` on any `(level, optname)` other than
      `(SOL_SOCKET, SO_ERROR)`, partial-fault output pointers, lazy-free `optlenPtr`, and
      unmodeled stdio/custom fds. -/
def execGetsockoptRel (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : SyscallResult → Prop) : Prop :=
  let rawFd     := args.a0.truncate 32
  let level     := args.a1.truncate 32
  let optname   := args.a2.truncate 32
  let optval    := args.a3
  let optlenPtr := args.a4
  let vaLim     := abi.userVaLimit.toNat
  match os.fs.lookupFd rawFd with
  | .errno e => post (SyscallResult.retVal mem os (-e))
  | .trap msg => post (SyscallResult.trap mem os msg)
  | .ok (_, desc) =>
      match desc.kind with
      | .custom _ => post (SyscallResult.trap mem os "unmodeled custom fd")
      | .socket (.inet _ (.connecting _)) =>
        post (SyscallResult.trap mem os "unmodeled in-progress connect")
      | .socket _ =>
        if level != SOL_SOCKET || optname != SO_ERROR then
          post (SyscallResult.trap mem os "unmodeled getsockopt level/optname")
        else if !decide (optlenPtr.toNat + 4 ≤ vaLim) || !mem.allPerm (·.r) optlenPtr 4 then
          post (SyscallResult.retVal mem os EFAULT_RET)
        else if !mem.canRead optlenPtr 4 then
          post (SyscallResult.trap mem os "getsockopt optlen in lazy-free memory")
        else
          let rawLen := mem.read32 optlenPtr
          if rawLen.slt 0#32 then
            post (SyscallResult.retVal mem os (-EINVAL))
          else
            let n := min rawLen.toNat 4
            if !decide (optval.toNat + n ≤ vaLim) || !mem.canWrite optval n ||
                !mem.canWrite optlenPtr 4 then
              if !decide (optval.toNat + n ≤ vaLim) ||
                  (n > 0 && !mem.canWrite optval 1) ||
                  (n == 0 && !mem.canWrite optlenPtr 1) then
                post (SyscallResult.retVal mem os EFAULT_RET)
              else
                post (SyscallResult.trap mem os "unmodeled getsockopt partial-fault write")
            else
              ∃ soErr : BitVec 32,
                (soErr = 0#32 ∨ IsSocketErrno (soErr.zeroExtend 64)) ∧
                let mem1 := mem.writeBytes optval ((leBytes32 soErr).take n)
                let mem2 := mem1.writeBytes optlenPtr (leBytes32 (BitVec.ofNat 32 n))
                post (SyscallResult.retVal mem2 os 0#64)
      | _ => post (SyscallResult.retVal mem os (-ENOTSOCK))

/-- `setsockopt(fd, level, optname, optval, optlen)` (`net/socket.c:2425`
    `SYSCALL_DEFINE5(setsockopt)` -> `__sys_setsockopt` -> `do_sock_setsockopt` ->
    `sock_setsockopt` -> `sk_setsockopt` in `net/core/sock.c:1195`):
    - validates `fd` via `os.fs.lookupFd` (`-EBADF`, `.custom _` trap, non-socket `-ENOTSOCK`),
      then rejects `optlen < 0` with `-EINVAL` (`do_sock_setsockopt:2371`);
    - for `level == SOL_SOCKET` and `optname ∈ {SO_BROADCAST, SO_SNDBUF, SO_RCVBUF, SO_LINGER}`:
      validates `optlen ≥ 4` (`-EINVAL`) and 4-byte readability of `optval` (`-EFAULT` if out of
      `abi.userVaLimit` or unreadable; `.trap` if lazy-free) per `sk_setsockopt:1213-1217`;
      for `SO_LINGER`, additionally validates `optlen ≥ 8` (`-EINVAL`) and 8-byte readability of
      `struct linger` at `optval` (`-EFAULT` / lazy-free `.trap`) per `sk_setsockopt:1405-1412`;
      and returns `0` leaving `os` unchanged;
    - `[INTENTIONAL_SCOPE]`: `SO_BROADCAST`, `SO_SNDBUF`, `SO_RCVBUF`, and `SO_LINGER` do not
      affect modeled socket state (Linux treats buffer sizes as hints and does not error on
      out-of-range values). Any other `(level, optname)` fails closed with `.Exception`. -/
def execSetsockopt (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    SyscallResult :=
  let rawFd   := args.a0.truncate 32
  let level   := args.a1.truncate 32
  let optname := args.a2.truncate 32
  let optval  := args.a3
  let optlen  := args.a4.truncate 32
  let vaLim   := abi.userVaLimit.toNat
  match os.fs.lookupFd rawFd with
  | .errno e => SyscallResult.retVal mem os (-e)
  | .trap msg => SyscallResult.trap mem os msg
  | .ok (_, desc) =>
    match desc.kind with
    | .custom _ => SyscallResult.trap mem os "unmodeled custom fd"
    | .socket sock =>
      if optlen.slt 0#32 then
        SyscallResult.retVal mem os (-EINVAL)
      else match sock with
      | .inet _ (.connecting _) =>
        SyscallResult.trap mem os "unmodeled in-progress connect"
      | _ =>
      if level == SOL_SOCKET &&
          (optname == SO_BROADCAST || optname == SO_SNDBUF ||
           optname == SO_RCVBUF || optname == SO_LINGER) then
        if optlen.toNat < 4 then
          SyscallResult.retVal mem os (-EINVAL)
        else if !decide (optval.toNat + 4 ≤ vaLim) || !mem.allPerm (·.r) optval 4 then
          SyscallResult.retVal mem os EFAULT_RET
        else if !mem.canRead optval 4 then
          SyscallResult.trap mem os "setsockopt optval in lazy-free memory"
        else if optname == SO_LINGER then
          if optlen.toNat < 8 then
            SyscallResult.retVal mem os (-EINVAL)
          else if !decide (optval.toNat + 8 ≤ vaLim) || !mem.allPerm (·.r) optval 8 then
            SyscallResult.retVal mem os EFAULT_RET
          else if !mem.canRead optval 8 then
            SyscallResult.trap mem os "setsockopt optval in lazy-free memory"
          else
            SyscallResult.retVal mem os 0#64
        else
          SyscallResult.retVal mem os 0#64
      else
        SyscallResult.trap mem os "unmodeled setsockopt option"
    | _ => SyscallResult.retVal mem os (-ENOTSOCK)

/-- Relational `shutdown(fd, how)` (`net/socket.c:2573` `SYSCALL_DEFINE2(shutdown)` ->
    `__sys_shutdown` -> `inet_shutdown` / `unix_shutdown`):
    - checks `fd` lookup (`-EBADF`), socket descriptor kind (`-ENOTSOCK`), and `how ∈ {SHUT_RD,
      SHUT_WR, SHUT_RDWR}` (`-EINVAL` otherwise);
    - returns `0` deterministically on `.unix _` (`net/unix/af_unix.c:3204-3250`, which never
      returns `-ENOTCONN`);
    - returns `-ENOTCONN` deterministically on `.inet _ .unconnected` and
      `.inet _ (.connectFailed _)` (`net/ipv4/af_inet.c:922-924`);
    - `[INTENTIONAL_OVERAPPROX]`: on `.inet _ (.connected _)`, non-deterministically returns `0`
      or `-ENOTCONN` (when the peer has already closed/reset the connection). -/
def execShutdownRel (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : SyscallResult → Prop) : Prop :=
  let rawFd := args.a0.truncate 32
  let how   := args.a1.truncate 32
  match os.fs.lookupFd rawFd with
  | .errno e => post (SyscallResult.retVal mem os (-e))
  | .trap msg => post (SyscallResult.trap mem os msg)
  | .ok (fd, desc) =>
      match desc.kind with
      | .custom _ => post (SyscallResult.trap mem os "unmodeled custom fd")
      | .socket sock =>
        if how != SHUT_RD && how != SHUT_WR && how != SHUT_RDWR then
          post (SyscallResult.retVal mem os (-EINVAL))
        else
          let setsRcv := how == SHUT_RD || how == SHUT_RDWR
          let osShut :=
            if setsRcv && !desc.sockRcvShutdown then
              os.setFs (os.fs.setFd fd (some { desc with sockRcvShutdown := true }))
            else os
          match sock with
          | .unix _ =>
            post (SyscallResult.retVal mem os 0#64)
          | .inet _ (.connecting _) =>
            post (SyscallResult.trap mem os "unmodeled in-progress connect")
          | .inet .stream .unconnected
          | .inet .stream (.connectFailed _) =>
            -- `inet_shutdown` (`net/ipv4/af_inet.c:922-929`) returns `-ENOTCONN` on `TCP_CLOSE`
            -- while falling through to `sk->sk_shutdown |= how`.
            post (SyscallResult.retVal mem osShut (-ENOTCONN))
          | .inet _ .unconnected
          | .inet _ (.connectFailed _) =>
            post (SyscallResult.retVal mem os (-ENOTCONN))
          | .inet _ (.connected _) =>
            post (SyscallResult.retVal mem osShut 0#64) ∨
            post (SyscallResult.retVal mem osShut (-ENOTCONN))
      | _ => post (SyscallResult.retVal mem os (-ENOTSOCK))

namespace Syscall

/-- ISA-neutral dispatch table for the `Net` socket family (`socket`, `connect`, `sendto`,
    `recvfrom`, `setsockopt`, `getsockopt`, `shutdown`). -/
def netTable (nrs : NetNrs) : List (BitVec 64 × SyscallHandlerRel) :=
  [(nrs.socket,     SyscallHandlerRel.ofFn execSocket),
   (nrs.connect,    execConnectRel),
   (nrs.sendto,     execSendtoRel),
   (nrs.recvfrom,   execRecvfromRel),
   (nrs.setsockopt, SyscallHandlerRel.ofFn execSetsockopt),
   (nrs.getsockopt, execGetsockoptRel),
   (nrs.shutdown,   execShutdownRel)]

end Syscall

end AsmCore
