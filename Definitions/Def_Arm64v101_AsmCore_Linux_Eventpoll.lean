/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Linux/Eventpoll.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

/-!
# Linux Eventfd & Epoll Descriptor Types (`AsmCore.Linux.Eventpoll`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `include/uapi/linux/eventpoll.h:83-86` (`struct epoll_event`)
  - `fs/eventfd.c:30-44` (`struct eventfd_ctx`: `count`, `flags` / `EFD_SEMAPHORE`)
  - `fs/eventpoll.c` (`struct eventpoll` interest set)
- **Purpose & Key Exports**: Eventfd counter state (`EventfdDesc`), user-space `struct epoll_event`
  payload (`EpollEvent`), and epoll interest-set state (`EpollDesc` with `find?`, `add`, `remove`,
  `modify`).
-/

@[expose] public section

namespace AsmCore

/-- Linux `struct epoll_event` payload (`include/uapi/linux/eventpoll.h:83-86`):
    32-bit event bitmask (`events`) and opaque 64-bit user data (`data`). -/
structure EpollEvent where
  events : BitVec 32 := 0#32
  data   : BitVec 64 := 0#64
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Linux `eventfd` descriptor state (`fs/eventfd.c:30-44` `struct eventfd_ctx`):
    64-bit unsigned event counter (`count`, maintained `< ULLONG_MAX` by userspace `write`)
    and `EFD_SEMAPHORE` read-decrement mode (`semaphore`). -/
structure EventfdDesc where
  count     : BitVec 64 := 0#64
  semaphore : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Linux `epoll` instance interest set (`fs/eventpoll.c` `struct eventpoll`), recording each
    registered target descriptor `fd` with its stored `EpollEvent` mask and opaque user cookie. -/
structure EpollDesc where
  interest : List (BitVec 64 × EpollEvent) := []
  deriving DecidableEq, Repr, Inhabited, BEq

namespace EpollDesc

/-- Look up the registered `EpollEvent` for target descriptor `fd` in `ep.interest`. -/
def find? (ep : EpollDesc) (fd : BitVec 64) : Option EpollEvent :=
  (ep.interest.find? fun kv => kv.1 == fd).map Prod.snd

/-- Insert a new `(fd, ev)` registration into `ep.interest`. -/
def add (ep : EpollDesc) (fd : BitVec 64) (ev : EpollEvent) : EpollDesc :=
  { interest := (fd, ev) :: ep.interest }

/-- Remove any registration for target descriptor `fd` from `ep.interest`. -/
def remove (ep : EpollDesc) (fd : BitVec 64) : EpollDesc :=
  { interest := ep.interest.filter fun kv => kv.1 != fd }

/-- Replace the registered `EpollEvent` for target descriptor `fd` in place. -/
def modify (ep : EpollDesc) (fd : BitVec 64) (ev : EpollEvent) : EpollDesc :=
  { interest := ep.interest.map fun kv => if kv.1 == fd then (fd, ev) else kv }

end EpollDesc

end AsmCore
