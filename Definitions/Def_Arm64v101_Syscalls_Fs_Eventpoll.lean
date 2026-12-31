/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Fs/Eventpoll.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Eventpoll
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi

/-!
# Linux AArch64 `eventfd2` & `epoll` Syscalls (`Arm64.Trusted.Syscalls.Fs.Eventpoll`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `include/uapi/asm-generic/unistd.h:75-82` (`__NR_eventfd2 = 19`, `__NR_epoll_create1 = 20`,
    `__NR_epoll_ctl = 21`, `__NR_epoll_pwait = 22`)
- **Purpose & Key Exports**: Linux AArch64 syscall numbers (`SYS_EVENTFD2`, `SYS_EPOLL_CREATE1`,
  `SYS_EPOLL_CTL`, `SYS_EPOLL_PWAIT`), re-exports of `EFD_*` / `EPOLL*` constants and readiness
  predicates from `AsmCore.Syscalls.Fs.Eventpoll`, `State`-level handler adapters
  (`execEventfd2`, `execEpollCreate1`, `execEpollCtl`, `execEpollPwaitRel`), and the family
  dispatch table (`Syscall.eventpollTable`, `Syscall.eventpoll`).
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_eventfd2` (`19`, `include/uapi/asm-generic/unistd.h:75`). -/
def SYS_EVENTFD2 : BitVec 64 := 19#64

/-- Linux AArch64 `__NR_epoll_create1` (`20`, `include/uapi/asm-generic/unistd.h:77`). -/
def SYS_EPOLL_CREATE1 : BitVec 64 := 20#64

/-- Linux AArch64 `__NR_epoll_ctl` (`21`, `include/uapi/asm-generic/unistd.h:79`). -/
def SYS_EPOLL_CTL : BitVec 64 := 21#64

/-- Linux AArch64 `__NR_epoll_pwait` (`22`, `include/uapi/asm-generic/unistd.h:81`). -/
def SYS_EPOLL_PWAIT : BitVec 64 := 22#64

export AsmCore (
  EFD_SEMAPHORE EFD_NONBLOCK EFD_CLOEXEC EFD_FLAGS_SET
  EPOLL_CLOEXEC EPOLL_CTL_ADD EPOLL_CTL_DEL EPOLL_CTL_MOD
  EPOLLIN EPOLLPRI EPOLLOUT EPOLLERR EPOLLHUP EPOLLNVAL
  EPOLLRDNORM EPOLLRDBAND EPOLLWRNORM EPOLLWRBAND EPOLLMSG EPOLLRDHUP
  EPOLLEXCLUSIVE EPOLLWAKEUP EPOLLONESHOT EPOLLET EPOLLEXCLUSIVE_OK_BITS
  epollEventSize epollEventDataOff readEpollEvent writeEpollEvent writeEpollEvents
  allEpollEventsWritable eventfdReadyEvents epollInterestSupported epollAllLevelEventfd
  epollReadyEventfdEvents ValidEpollEntryEvent ValidEpollPairs ValidEpollBatch ValidEpollDelivery
)

/-- `eventfd2(count, flags)` (`SYS_EVENTFD2 = 19`). -/
def execEventfd2 (s : State) : State :=
  applySyscallResult s (AsmCore.execEventfd2 arm64Abi (arm64Args s) s.mem s.os)

/-- `epoll_create1(flags)` (`SYS_EPOLL_CREATE1 = 20`). -/
def execEpollCreate1 (s : State) : State :=
  applySyscallResult s (AsmCore.execEpollCreate1 arm64Abi (arm64Args s) s.mem s.os)

/-- `epoll_ctl(epfd, op, fd, event)` (`SYS_EPOLL_CTL = 21`). -/
def execEpollCtl (s : State) : State :=
  applySyscallResult s (AsmCore.execEpollCtl arm64Abi (arm64Args s) s.mem s.os)

/-- Relational `epoll_pwait(epfd, events, maxevents, timeout, sigmask, sigsetsize)`
    (`SYS_EPOLL_PWAIT = 22`). -/
def execEpollPwaitRel (s s' : State) : Prop :=
  AsmCore.execEpollPwaitRel arm64Abi (arm64Args s) s.mem s.os (fun r => s' = applySyscallResult s r)

/-- Linux AArch64 syscall numbers for the `Eventpoll` family. -/
def arm64EventpollNrs : AsmCore.EventpollNrs where
  eventfd2     := SYS_EVENTFD2
  epollCreate1 := SYS_EPOLL_CREATE1
  epollCtl     := SYS_EPOLL_CTL
  epollPwait   := SYS_EPOLL_PWAIT

namespace Syscall

/-- Dispatch table for Linux `eventfd2` (`19`), `epoll_create1` (`20`), `epoll_ctl` (`21`),
    and `epoll_pwait` (`22`). -/
def eventpollTable : List (BitVec 64 × SyscallRel) :=
  liftTable (AsmCore.Syscall.eventpollTable arm64EventpollNrs)

/-- Bundle permitting Linux `eventfd2` and `epoll` syscalls (`4` syscalls). -/
def eventpoll : SyscallRel := dispatch eventpollTable

end Syscall

end Arm64
