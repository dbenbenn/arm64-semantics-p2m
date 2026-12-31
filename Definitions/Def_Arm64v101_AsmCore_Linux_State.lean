/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Linux/State.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Memory
public import Definitions.Def_Arm64v101_AsmCore_Linux_Fs
public import Definitions.Def_Arm64v101_AsmCore_Linux_Socket
public import Definitions.Def_Arm64v101_AsmCore_Linux_Eventpoll

/-!
# Linux User-Space OS State & VM Metadata (`AsmCore.Linux.State`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Purpose & Key Exports**: Linux-specific per-byte VM metadata (`LinuxVmMeta`: `lazyFree`, `anon`;
  `Memory := Mem LinuxVmMeta`; `isLazyFree`, `isAnon`, `allNoLazyFree`, `allAnon`), Linux kernel
  process/syscall state types (`OutputStream`, `TraceEvent`, `Timespec`,
  `FsEntry`, `FdAccessMode`, `FdKind`, `FsPath`, `FdEntry`,
  `FsState`, `SigAction`, `SigAltStack`, `LinuxOsState`), and `LinuxOsState` mutators/accessors.
-/

@[expose] public section

namespace AsmCore

/-! ## Linux Per-Byte VM Metadata (`LinuxVmMeta`, `Memory`) -/

/-- Linux per-byte virtual-memory metadata layered on top of architectural 3-bit `Perm`:
    - `lazyFree`: whether the byte is marked `lazyfree` via `madvise(..., MADV_FREE)` (Linux `7.3`,
      asynchronously zeroable until dirtied by a store).
    - `anon`: whether the byte belongs to an anonymous mapping (`vma_is_anonymous` on Linux `7.3`,
      `false` on file-backed `PT_LOAD` pages). -/
structure LinuxVmMeta where
  lazyFree : Bool := false
  anon     : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Linux VM metadata policy for `Mem`: `MADV_FREE` (`lazyFree`) bytes fail closed on reads and
    are dirtied (`lazyFree := false`) on stores while preserving `anon`. -/
instance : VmMeta LinuxVmMeta where
  defaultMeta := {}
  readable v := !v.lazyFree
  onWrite v := { v with lazyFree := false }
  anon v := v.anon

/-- Linux 64-bit user-space virtual memory (`Mem LinuxVmMeta`). -/
abbrev Memory := Mem LinuxVmMeta

namespace Mem

/-- Whether the byte at `addr` is mapped and marked `lazyfree` via `MADV_FREE`
    (so its contents may be asynchronously reclaimed to zero by Linux `7.3` until overwritten). -/
def isLazyFree (m : Memory) (addr : BitVec 64) : Bool :=
  match m.cells addr with
  | some (some (_, v), _) => v.lazyFree
  | _ => false

/-- Whether the byte at `addr` is mapped as anonymous memory (`vma_is_anonymous` on Linux `7.3`;
    `false` on unmapped bytes and file-backed `PT_LOAD` pages). -/
def isAnon (m : Memory) (addr : BitVec 64) : Bool :=
  match m.cells addr with
  | some (some (_, v), _) => v.anon
  | _ => false

/-- Every byte of `[addr, addr + n)` (wrapping modulo `2^64`) has `isLazyFree = false`. -/
def allNoLazyFree (m : Memory) (addr : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 => !m.isLazyFree addr && m.allNoLazyFree (addr + 1#64) n

/-- Every byte of `[addr, addr + n)` (wrapping modulo `2^64`) is mapped anonymous (`isAnon = true`). -/
def allAnon (m : Memory) (addr : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 => m.isAnon addr && m.allAnon (addr + 1#64) n

/-- Count bytes in `[addr, addr + n)` satisfying `(m.perm a).w && !isStack a`
    (writable non-stack data bytes counted in Linux `mm->data_vm`, `mm/vma.h:621` `vm_is_data`). -/
def countDataRw (m : Memory) (isStack : BitVec 64 → Bool) (addr : BitVec 64) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    (if (match m.perm addr with | some p => p.w | none => false) && !isStack addr then 1 else 0) +
      m.countDataRw isStack (addr + 1#64) n

/-- Count bytes in `[addr, addr + n)` satisfying `(m.perm a).mapped && !isStack a`
    (mapped non-stack bytes that contribute to Linux `mm->data_vm` when made writable). -/
def countDataMapped (m : Memory) (isStack : BitVec 64 → Bool) (addr : BitVec 64) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    (if (m.perm addr).mapped && !isStack addr then 1 else 0) +
      m.countDataMapped isStack (addr + 1#64) n

end Mem

/-! ## Linux Process, Trace, File-System, & Signal State -/

/-- Output stream destination for byte-granular write events (`stdout` = fd 1, `stderr` = fd 2,
    or an arbitrary file descriptor `fd`). -/
inductive OutputStream where
  | stdout
  | stderr
  | fd (num : BitVec 64)
  deriving DecidableEq, Repr, Inhabited, BEq

namespace OutputStream

/-- Map a Linux file descriptor (`1` = `stdout`, `2` = `stderr`) to its `OutputStream`. -/
def ofFd (fd : BitVec 64) : OutputStream :=
  if fd == 1#64 then .stdout
  else if fd == 2#64 then .stderr
  else .fd fd

end OutputStream

/-- Observable event in the execution trace. -/
inductive TraceEvent where
  /-- A byte written by the `write` system call (byte granularity). -/
  | writeByte (stream : OutputStream) (byte : BitVec 8)
  /-- `openat` changed the contents of regular file `path` without writing bytes: it created the
      missing file (`O_CREAT`) or truncated an existing one (`O_TRUNC`, also when it was already
      empty). Not output (`traceStreamBytes` drops it). With the `writeByte (.fd _)` events of
      `write`, it is an event of every system call that changes `FsState.files`, so a trace
      segment without either event tells that the system calls left the files alone. -/
  | fileChanged (path : String)
  /-- A byte read from standard input (`fd = 0` / `.stdio` read) at byte granularity. Ignored by
      `traceStreamBytes` / `stdoutBytes` / `stderrBytes`. -/
  | readStdinByte (byte : BitVec 8)
  deriving DecidableEq, Repr, Inhabited, BEq

namespace TraceEvent

/-- Single-byte read event from `stdin` (`fd = 0`). -/
def stdin (byte : BitVec 8) : TraceEvent := .readStdinByte byte

/-- Single-byte write event to `stdout` (`fd = 1`). -/
def stdout (byte : BitVec 8) : TraceEvent := .writeByte .stdout byte

/-- Single-byte write event to `stderr` (`fd = 2`). -/
def stderr (byte : BitVec 8) : TraceEvent := .writeByte .stderr byte

/-- Convert a sequence of bytes written to `stream` into byte-granular `TraceEvent`s. -/
def ofBytes (stream : OutputStream) (bytes : List (BitVec 8)) : List TraceEvent :=
  bytes.map (.writeByte stream)

/-- Convert a sequence of bytes read from `stdin` into byte-granular `TraceEvent`s. -/
def ofStdinBytes (bytes : List (BitVec 8)) : List TraceEvent :=
  bytes.map .readStdinByte

end TraceEvent

/-- Nanoseconds per second (`1_000_000_000`, `include/linux/time64.h`). -/
abbrev NSEC_PER_SEC : Nat := 1000000000

/-- Byte size of 64-bit Linux `struct __kernel_timespec` (`16`, `include/uapi/linux/time_types.h`). -/
abbrev TIMESPEC_SIZE : Nat := 16

/-- Per-call result of a Linux `clock_gettime` syscall (`struct __kernel_timespec` in
    `include/uapi/linux/time_types.h`, written by `put_timespec64` in `kernel/time/time.c`).

    **Per-call invariants guaranteed by the Linux kernel across all modeled clock IDs `0..7`**
    (`CLOCK_REALTIME = 0`, `CLOCK_MONOTONIC = 1`, `CLOCK_PROCESS_CPUTIME_ID = 2`,
    `CLOCK_THREAD_CPUTIME_ID = 3`, `CLOCK_MONOTONIC_RAW = 4`, `CLOCK_REALTIME_COARSE = 5`,
    `CLOCK_MONOTONIC_COARSE = 6`, `CLOCK_BOOTTIME = 7` in `kernel/time/posix-timers.c` and
    `lib/vdso/gettimeofday.c`):
    - **Normalized nanoseconds (`0 ≤ tv_nsec < 1_000_000_000`, enforced by `Fin NSEC_PER_SEC`)**;
    - **Seconds (`sec : BitVec 64`, unconstrained)** (capturing `CONFIG_TIME_NS` negative
      normalization and backward `CLOCK_REALTIME` adjustments). -/
structure Timespec where
  sec  : BitVec 64 := 0#64
  nsec : Fin NSEC_PER_SEC := ⟨0, Nat.zero_lt_succ _⟩
  deriving DecidableEq, Repr, Inhabited, BEq

/-- File-descriptor access mode (`O_RDONLY`, `O_WRONLY`, `O_RDWR`). -/
inductive FdAccessMode where
  | rdonly
  | wronly
  | rdwr
  deriving DecidableEq, Repr, Inhabited, BEq

namespace FdAccessMode

/-- True when the open file description permits reading (`O_RDONLY` or `O_RDWR`). -/
def canRead : FdAccessMode → Bool
  | .rdonly | .rdwr => true
  | .wronly => false

/-- True when the open file description permits writing (`O_WRONLY` or `O_RDWR`). -/
def canWrite : FdAccessMode → Bool
  | .wronly | .rdwr => true
  | .rdonly => false

end FdAccessMode

/-- Descriptor backend tag for entries in `FsState.fds`:
    - `localFile`: regular file backed by an inode in `FsState.tree.inodes`.
    - `localDir`: read-only directory descriptor backed by a directory inode in `FsState.tree.inodes`.
    - `stdio`: standard stream (`stdin` / `stdout` / `stderr`), stored out of band from the
      working-directory file namespace (`FsState.entries`) in `FsState.stdin` / `LinuxOsState.trace`.
    - `memfd`: anonymous in-memory file descriptor backed by an unlinked inode in `FsState.tree.inodes`.
    - `oPath`: `O_PATH` file-location descriptor pointing to an inode in `FsState.tree.inodes`.
    - `socket (sock : SocketDesc)`: `AF_UNIX` or `AF_INET` socket descriptor.
    - `devUrandom`: read-only `/dev/urandom` character device (`drivers/char/random.c`, major 1,
      minor 9), modeling an unlimited non-deterministic byte stream.
    - `eventfd (efd : EventfdDesc)`: anonymous `eventfd(2)` 64-bit counter descriptor.
    - `epoll (ep : EpollDesc)`: anonymous `epoll(7)` event-polling interest-set descriptor.
    - `pipeEnd (pipe : PipeId) (end_ : PipeEnd)`: anonymous `pipe2(2)` FIFO endpoint backed by
      `KernelFsState.pipes pipe`.
    - `custom (tag : Nat)`: extension slot for custom descriptor backends sharing `FsState`. -/
abbrev OfdId := Nat

/-- Kernel-global identifier for an anonymous pipe (`struct pipe_inode_info`). -/
abbrev PipeId := Nat

/-- Which endpoint of an anonymous pipe an open file description references. -/
inductive PipeEnd where
  | read
  | write
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Default Linux pipe buffer capacity (`PIPE_DEF_BUFFERS * PAGE_SIZE = 16 * 4096 = 65536` bytes,
    `include/linux/pipe_fs_i.h`). -/
def DEFAULT_PIPE_CAPACITY : Nat := 65536

/-- Kernel-global anonymous pipe byte FIFO buffer. Live reader/writer presence in multi-process
    systems is derived directly from live processes' descriptor tables (`SysState.hasLivePipeEnd`)
    rather than manual refcounts to prevent reference-count drift in the TCB. -/
structure PipeBuf where
  buf      : List (BitVec 8) := []
  capacity : Nat := DEFAULT_PIPE_CAPACITY
  deriving DecidableEq, Repr, Inhabited, BEq

inductive FdKind where
  | localFile
  | localDir
  | stdio
  | memfd
  | oPath
  | socket (sock : SocketDesc)
  | devUrandom
  | eventfd (efd : EventfdDesc)
  | epoll (ep : EpollDesc)
  | pipeEnd (pipe : PipeId) (end_ : PipeEnd)
  | custom (tag : Nat)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Linux 64-bit `MAX_LFS_FILESIZE` (`include/linux/fs.h`, `LLONG_MAX = 2 ^ 63 - 1`): maximum
    file size and byte offset (`loff_t`) representable in a signed 64-bit file offset. -/
def MAX_LFS_FILESIZE : Nat := 2 ^ 63 - 1

/-- Standard-stream backend kind for `FdKind.stdio` descriptors (`fd ∈ {0, 1, 2}` and duplicates):
    - `pipe`: non-seekable FIFO/pipe (`S_IFIFO | 0600`, `lseek` returns `-ESPIPE`, tty ioctls return `-ENOTTY`);
    - `tty`: interactive character terminal (`S_IFCHR | 0620`, `lseek` returns `-ESPIPE`, `TIOCGWINSZ`/`TCGETS` succeed);
    - `regFile`: redirected seekable regular file (`S_IFREG | 0644`, `lseek` succeeds). -/
inductive StdioKind where
  | pipe
  | tty
  | regFile
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Linux kernel `struct winsize` (`include/uapi/asm-generic/termios.h`, 8 bytes little-endian).
    Defaults to a standard 24×80 terminal (`ws_row = 24`, `ws_col = 80`, `0` pixel dimensions). -/
structure TtyWinsize where
  row    : BitVec 16 := 24#16
  col    : BitVec 16 := 80#16
  xpixel : BitVec 16 := 0#16
  ypixel : BitVec 16 := 0#16
  deriving DecidableEq, Repr, Inhabited, BEq

namespace TtyWinsize

/-- Little-endian 8-byte serialization of `struct winsize`. -/
def toBytes (w : TtyWinsize) : List (BitVec 8) :=
  [ w.row.extractLsb' 0 8,    w.row.extractLsb' 8 8
  , w.col.extractLsb' 0 8,    w.col.extractLsb' 8 8
  , w.xpixel.extractLsb' 0 8, w.xpixel.extractLsb' 8 8
  , w.ypixel.extractLsb' 0 8, w.ypixel.extractLsb' 8 8 ]

end TtyWinsize

/-- Default 19-byte Linux `INIT_C_CC` control-character array (`include/asm-generic/termios.h`). -/
def defaultTermiosCc : Vector (BitVec 8) 19 :=
  #v[0x03#8, 0x1c#8, 0x7f#8, 0x15#8, 0x04#8, 0x00#8, 0x01#8, 0x00#8,
     0x11#8, 0x13#8, 0x1a#8, 0x00#8, 0x12#8, 0x0f#8, 0x17#8, 0x16#8,
     0x00#8, 0x00#8, 0x00#8]

/-- Linux `asm-generic` kernel `struct termios` (`include/uapi/asm-generic/termbits.h`, 36 bytes:
    4×4B flags + 1B `c_line` + 19B `c_cc`). Defaults to Linux PTY `tty_std_termios`
    (`ICRNL|IXON`, `OPOST|ONLCR`, `B38400|CS8|CREAD`,
    `ISIG|ICANON|ECHO|ECHOE|ECHOK|ECHOCTL|ECHOKE|IEXTEN`, `N_TTY`, `INIT_C_CC`). -/
structure TtyTermios where
  iflag : BitVec 32 := 0x00000500#32
  oflag : BitVec 32 := 0x00000005#32
  cflag : BitVec 32 := 0x000000bf#32
  lflag : BitVec 32 := 0x00008a3b#32
  line  : BitVec 8  := 0x00#8
  cc    : Vector (BitVec 8) 19 := defaultTermiosCc
  deriving DecidableEq, Repr, Inhabited, BEq

namespace TtyTermios

/-- Little-endian 36-byte serialization of Linux `asm-generic` `struct termios`. -/
def toBytes (t : TtyTermios) : List (BitVec 8) :=
  [ t.iflag.extractLsb' 0 8,  t.iflag.extractLsb' 8 8,
    t.iflag.extractLsb' 16 8, t.iflag.extractLsb' 24 8,
    t.oflag.extractLsb' 0 8,  t.oflag.extractLsb' 8 8,
    t.oflag.extractLsb' 16 8, t.oflag.extractLsb' 24 8,
    t.cflag.extractLsb' 0 8,  t.cflag.extractLsb' 8 8,
    t.cflag.extractLsb' 16 8, t.cflag.extractLsb' 24 8,
    t.lflag.extractLsb' 0 8,  t.lflag.extractLsb' 8 8,
    t.lflag.extractLsb' 16 8, t.lflag.extractLsb' 24 8,
    t.line ] ++ t.cc.toList

end TtyTermios

/-- Kernel open file description (`struct file`, `include/linux/fs.h`), shared across `dup`,
    `dup3`, `fcntl(F_DUPFD)`, and `fork` (`clone`). Holds open-file status flags (`accMode`,
    `append`, `nonblock`), shared file `offset`, and underlying backing object (`ino`, `kind`,
    `dirSnapshot`). Per-descriptor `FD_CLOEXEC` is intentionally stored in Layer 1 (`FdSlot`),
    not here. -/
structure OpenFileDesc where
  ino         : InodeId := 0
  accMode     : FdAccessMode
  append      : Bool := false
  nonblock    : Bool := false
  offset      : Nat  := 0
  kind            : FdKind := .localFile
  dirSnapshot     : Option DirSnapshot := none
  sockRcvShutdown : Bool := false
  sockErrCleared  : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Per-FD table slot (`struct files_struct` entry, `include/linux/fdtable.h`): maps a process
    descriptor number to a kernel `OfdId` together with the per-descriptor `FD_CLOEXEC` flag
    (copied on `fork`, cleared on `dup`, NOT shared across dup'd descriptors). -/
structure FdSlot where
  ofd     : OfdId
  cloexec : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Resolved single-FD view pairing a per-process `FdSlot`'s `cloexec` flag with its target
    kernel `OpenFileDesc` fields. -/
structure FdEntry where
  ino         : InodeId := 0
  accMode     : FdAccessMode
  append      : Bool := false
  cloexec     : Bool := false
  nonblock    : Bool := false
  offset          : Nat  := 0
  kind            : FdKind := .localFile
  dirSnapshot     : Option DirSnapshot := none
  /-- True after `shutdown(SHUT_RD | SHUT_RDWR)` on an `AF_INET` stream socket (Linux
      `inet_shutdown` sets `sk->sk_shutdown |= how` even when returning `-ENOTCONN` on `TCP_CLOSE`,
      causing subsequent `recvfrom` to return `0` via `RCV_SHUTDOWN` before checking `TCP_CLOSE`). -/
  sockRcvShutdown : Bool := false
  /-- True once a stream socket in `.connectFailed _` has consumed any pending `sk_err` on its
      first `recvfrom` (Linux `sock_error(sk)` returns the pending error at most once before
      subsequent `recvfrom` calls see `0` / `-ENOTCONN`). -/
  sockErrCleared  : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

namespace FdEntry

/-- Combine a Layer-1 `FdSlot` with its Layer-2 `OpenFileDesc` into a resolved `FdEntry`. -/
def ofSlotOfd (slot : FdSlot) (ofd : OpenFileDesc) : FdEntry where
  ino             := ofd.ino
  accMode         := ofd.accMode
  append          := ofd.append
  cloexec         := slot.cloexec
  nonblock        := ofd.nonblock
  offset          := ofd.offset
  kind            := ofd.kind
  dirSnapshot     := ofd.dirSnapshot
  sockRcvShutdown := ofd.sockRcvShutdown
  sockErrCleared  := ofd.sockErrCleared

/-- Project a resolved `FdEntry` to its Layer-2 `OpenFileDesc` (dropping per-FD `cloexec`). -/
def toOfd (d : FdEntry) : OpenFileDesc where
  ino             := d.ino
  accMode         := d.accMode
  append          := d.append
  nonblock        := d.nonblock
  offset          := d.offset
  kind            := d.kind
  dirSnapshot     := d.dirSnapshot
  sockRcvShutdown := d.sockRcvShutdown
  sockErrCleared  := d.sockErrCleared

end FdEntry

/-- Per-process filesystem and descriptor table (`struct fs_struct` + `struct files_struct`):
    - `umask`: file-creation mode mask (`0o022` default);
    - `cwd`: current working directory inode (`rootInodeId` default);
    - `stdioClosed`: 3-bit mask tracking whether `fd ∈ {0, 1, 2}` has been explicitly closed;
    - `fds`: per-process descriptor table mapping `fd ∈ [0, 1024)` to Layer-1 `FdSlot`. -/
structure ProcFsState where
  umask       : BitVec 16 := 0o022#16
  cwd         : InodeId := rootInodeId
  stdioClosed : BitVec 3 := 0#3
  fds         : BitVec 64 → Option FdSlot := fun _ => none
  deriving Inhabited

namespace ProcFsState

/-- Maximum open file descriptor number + 1 (`RLIMIT_NOFILE = 1024`). -/
def maxOpenFds : Nat := 1024

/-- Standard initial per-process descriptor table mapping `0 ↦ ofd 0 (stdin)`,
    `1 ↦ ofd 1 (stdout)`, and `2 ↦ ofd 2 (stderr)` with `cloexec = false`. -/
def initStdio : ProcFsState where
  umask       := 0o022#16
  cwd         := rootInodeId
  stdioClosed := 0#3
  fds         := fun fd =>
    if fd == 0#64 then some { ofd := 0, cloexec := false }
    else if fd == 1#64 then some { ofd := 1, cloexec := false }
    else if fd == 2#64 then some { ofd := 2, cloexec := false }
    else none

/-- Update or clear slot `fd` in `pfs.fds`. -/
def setSlot (pfs : ProcFsState) (fd : BitVec 64) (slot : Option FdSlot) : ProcFsState :=
  { pfs with fds := fun k => if k == fd then slot else pfs.fds k }

/-- True when standard descriptor `fd ∈ {0, 1, 2}` has been explicitly closed via `close(2)`. -/
def isStdioClosed (pfs : ProcFsState) (fd : BitVec 64) : Bool :=
  decide (fd.toNat < 3) && ((pfs.stdioClosed.toNat >>> fd.toNat) &&& 1 == 1)

/-- Record standard descriptor `fd ∈ {0, 1, 2}` as closed in `pfs.stdioClosed`. -/
def closeStdio (pfs : ProcFsState) (fd : BitVec 64) : ProcFsState :=
  if fd.toNat < 3 then { pfs with stdioClosed := pfs.stdioClosed ||| (1#3 <<< fd.toNat) }
  else pfs

/-- Allocate the lowest unused file descriptor `fd ∈ [minFd, maxOpenFds)`. Slots `0..2` with
    `pfs.fds fd = none` are treated as free only when explicitly closed (`pfs.isStdioClosed fd`),
    preventing bare default `FsState` values from overwriting implicit stdio slots. -/
def allocFdFrom (pfs : ProcFsState) (minFd : Nat) : Option (BitVec 64) :=
  if minFd ≥ maxOpenFds then none
  else
    ((List.range (maxOpenFds - minFd)).find? fun i =>
      let fd := BitVec.ofNat 64 (i + minFd)
      pfs.fds fd == none && (decide (i + minFd ≥ 3) || pfs.isStdioClosed fd)).map fun i =>
        BitVec.ofNat 64 (i + minFd)

/-- Close all descriptors with `cloexec = true` on `execve(2)` (`fs/file.c:do_close_on_exec`),
    marking any closed `fd < 3` slot in `stdioClosed`. -/
def closeOnExec (pfs : ProcFsState) : ProcFsState :=
  let closedMask : BitVec 3 :=
    (match pfs.fds 0#64 with | some s => if s.cloexec then 1#3 else 0#3 | none => 0#3) |||
    (match pfs.fds 1#64 with | some s => if s.cloexec then 2#3 else 0#3 | none => 0#3) |||
    (match pfs.fds 2#64 with | some s => if s.cloexec then 4#3 else 0#3 | none => 0#3)
  { pfs with
    stdioClosed := pfs.stdioClosed ||| closedMask
    fds := fun fd =>
      match pfs.fds fd with
      | some slot => if slot.cloexec then none else some slot
      | none      => none }

/-- Release all open descriptors when a process exits and becomes a zombie (`fs/file.c:put_files_struct`). -/
def closeAll (pfs : ProcFsState) : ProcFsState :=
  { pfs with stdioClosed := 7#3, fds := fun _ => none }

end ProcFsState

/-- Kernel-global open-file-description table (`ofds`), anonymous pipe table (`pipes`),
    inode-backed VFS tree (`tree`), and standard-stream metadata shared across all processes. -/
structure KernelFsState where
  tree        : FsTree := {}
  ofds        : OfdId → Option OpenFileDesc := fun _ => none
  nextOfd     : OfdId := 3
  pipes       : PipeId → Option PipeBuf := fun _ => none
  nextPipe    : PipeId := 0
  stdin       : List (BitVec 8) := []
  stdinQueue  : List (List (BitVec 8)) := []
  stdinPos    : Nat := 0
  stdinKind   : StdioKind := .pipe
  stdoutKind  : StdioKind := .pipe
  stderrKind  : StdioKind := .pipe
  ttyWinsize  : TtyWinsize := {}
  ttyTermios  : TtyTermios := {}
  stdinFlags  : Option (BitVec 31) := none
  stdoutFlags : Option (BitVec 31) := none
  stderrFlags : Option (BitVec 31) := none
  deriving Inhabited

namespace KernelFsState

/-- Allocate a fresh kernel `OpenFileDesc`, returning `(kfs', ofdId)`. -/
def allocOfd (kfs : KernelFsState) (desc : OpenFileDesc) : KernelFsState × OfdId :=
  let id := kfs.nextOfd
  ({ kfs with
      ofds    := fun k => if k == id then some desc else kfs.ofds k
      nextOfd := id + 1 }, id)

/-- Update kernel `OpenFileDesc` `id` in place if present. -/
def updateOfd (kfs : KernelFsState) (id : OfdId) (f : OpenFileDesc → OpenFileDesc) : KernelFsState :=
  { kfs with ofds := fun k => if k == id then (kfs.ofds id).map f else kfs.ofds k }

/-- Overwrite kernel `OpenFileDesc` `id`. -/
def setOfd (kfs : KernelFsState) (id : OfdId) (desc : Option OpenFileDesc) : KernelFsState :=
  { kfs with ofds := fun k => if k == id then desc else kfs.ofds k }

/-- Allocate a fresh empty kernel anonymous pipe (`pipe2(2)`), returning `(kfs', pipeId)`. -/
def allocPipe (kfs : KernelFsState) (cap : Nat := DEFAULT_PIPE_CAPACITY) : KernelFsState × PipeId :=
  let id := kfs.nextPipe
  ({ kfs with
      pipes    := fun k => if k == id then some { buf := [], capacity := cap } else kfs.pipes k
      nextPipe := id + 1 }, id)

/-- Update kernel pipe `id` in place if present. -/
def updatePipe (kfs : KernelFsState) (id : PipeId) (f : PipeBuf → PipeBuf) : KernelFsState :=
  { kfs with pipes := fun k => if k == id then (kfs.pipes id).map f else kfs.pipes k }

/-- Overwrite kernel pipe `id`. -/
def setPipe (kfs : KernelFsState) (id : PipeId) (p : Option PipeBuf) : KernelFsState :=
  { kfs with pipes := fun k => if k == id then p else kfs.pipes k }

/-- Allocate a fresh empty anonymous pipe together with its read-end and write-end kernel open file
    descriptions (`fs/pipe.c:do_pipe2`), returning `(pipeId, rOfd, wOfd, kfs')`. -/
def allocPipePair (kfs : KernelFsState) (nonblock : Bool)
    (cap : Nat := DEFAULT_PIPE_CAPACITY) : PipeId × OfdId × OfdId × KernelFsState :=
  let (k1, pipeId) := kfs.allocPipe cap
  let (k2, rOfd) := k1.allocOfd { accMode := .rdonly, nonblock := nonblock, kind := .pipeEnd pipeId .read }
  let (k3, wOfd) := k2.allocOfd { accMode := .wronly, nonblock := nonblock, kind := .pipeEnd pipeId .write }
  (pipeId, rOfd, wOfd, k3)

end KernelFsState

/-- Unified Linux three-layer file-system state pairing the current process's descriptor table
    and `fs_struct` (`proc : ProcFsState`) with kernel-global open file descriptions, pipes,
    VFS tree, and standard streams (`kernel : KernelFsState`). -/
structure FsState where
  proc   : ProcFsState := {}
  kernel : KernelFsState := {}
  deriving Inhabited

namespace FsState

/-- Maximum open file descriptor number + 1 (`RLIMIT_NOFILE = 1024`). -/
def maxOpenFds : Nat := 1024

/-- Construct a default `FsState` with VFS tree `t`. -/
def ofTree (t : FsTree) : FsState :=
  { kernel := { tree := t } }

/-- Kernel VFS tree projection (`fs.kernel.tree`). -/
def tree (fs : FsState) : FsTree := fs.kernel.tree

/-- Update kernel VFS tree (`fs.kernel.tree`). -/
def setTree (fs : FsState) (t : FsTree) : FsState :=
  { fs with kernel := { fs.kernel with tree := t } }

/-- Kernel open-file-description table (`fs.kernel.ofds`). -/
def ofds (fs : FsState) : OfdId → Option OpenFileDesc := fs.kernel.ofds

/-- Next fresh kernel open-file-description ID (`fs.kernel.nextOfd`). -/
def nextOfd (fs : FsState) : OfdId := fs.kernel.nextOfd

/-- Kernel anonymous pipe table (`fs.kernel.pipes`). -/
def pipes (fs : FsState) : PipeId → Option PipeBuf := fs.kernel.pipes

/-- Next fresh kernel pipe ID (`fs.kernel.nextPipe`). -/
def nextPipe (fs : FsState) : PipeId := fs.kernel.nextPipe

/-- Per-process file-creation mask (`fs.proc.umask`). -/
def umask (fs : FsState) : BitVec 16 := fs.proc.umask

/-- Update per-process `umask`. -/
def setUmask (fs : FsState) (m : BitVec 16) : FsState :=
  { fs with proc := { fs.proc with umask := m } }

/-- Per-process current working directory inode (`fs.proc.cwd`). -/
def cwd (fs : FsState) : InodeId := fs.proc.cwd

/-- Update per-process `cwd`. -/
def setCwd (fs : FsState) (ino : InodeId) : FsState :=
  { fs with proc := { fs.proc with cwd := ino } }

/-- Per-process closed-stdio bitmask (`fs.proc.stdioClosed`). -/
def stdioClosed (fs : FsState) : BitVec 3 := fs.proc.stdioClosed

/-- Update per-process `stdioClosed` bitmask. -/
def setStdioClosed (fs : FsState) (m : BitVec 3) : FsState :=
  { fs with proc := { fs.proc with stdioClosed := m } }

/-- Delivered `stdin` prefix (`fs.kernel.stdin`). -/
def stdin (fs : FsState) : List (BitVec 8) := fs.kernel.stdin

/-- Remaining queued interactive `stdin` chunks (`fs.kernel.stdinQueue`). -/
def stdinQueue (fs : FsState) : List (List (BitVec 8)) := fs.kernel.stdinQueue

/-- Shared `stdin` byte offset (`fs.kernel.stdinPos`). -/
def stdinPos (fs : FsState) : Nat := fs.kernel.stdinPos

/-- Standard-stream backend kinds and terminal settings (`fs.kernel.*`). -/
def stdinKind (fs : FsState) : StdioKind := fs.kernel.stdinKind
def stdoutKind (fs : FsState) : StdioKind := fs.kernel.stdoutKind
def stderrKind (fs : FsState) : StdioKind := fs.kernel.stderrKind
def ttyWinsize (fs : FsState) : TtyWinsize := fs.kernel.ttyWinsize
def ttyTermios (fs : FsState) : TtyTermios := fs.kernel.ttyTermios
def stdinFlags (fs : FsState) : Option (BitVec 31) := fs.kernel.stdinFlags
def stdoutFlags (fs : FsState) : Option (BitVec 31) := fs.kernel.stdoutFlags
def stderrFlags (fs : FsState) : Option (BitVec 31) := fs.kernel.stderrFlags

/-- Update `stdin`, `stdinQueue`, and `stdinPos` in `fs.kernel`. -/
def setStdinState (fs : FsState) (stdin : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (pos : Nat) : FsState :=
  { fs with kernel := { fs.kernel with stdin := stdin, stdinQueue := queue, stdinPos := pos } }

/-- Update `stdinPos` in `fs.kernel`. -/
def setStdinPos (fs : FsState) (pos : Nat) : FsState :=
  { fs with kernel := { fs.kernel with stdinPos := pos } }

/-- Update `stdinQueue` in `fs.kernel`. -/
def setStdinQueue (fs : FsState) (q : List (List (BitVec 8))) : FsState :=
  { fs with kernel := { fs.kernel with stdinQueue := q } }

/-- Update `stdin` in `fs.kernel`. -/
def setStdin (fs : FsState) (bs : List (BitVec 8)) : FsState :=
  { fs with kernel := { fs.kernel with stdin := bs } }

/-- Update `stdinKind`, `stdoutKind`, `stderrKind`, `stdinFlags`, `stdoutFlags`, `stderrFlags`,
    `ttyWinsize`, `ttyTermios` in `fs.kernel`. -/
def setStdinKind (fs : FsState) (k : StdioKind) : FsState :=
  { fs with kernel := { fs.kernel with stdinKind := k } }
def setStdoutKind (fs : FsState) (k : StdioKind) : FsState :=
  { fs with kernel := { fs.kernel with stdoutKind := k } }
def setStderrKind (fs : FsState) (k : StdioKind) : FsState :=
  { fs with kernel := { fs.kernel with stderrKind := k } }
def setStdinFlags (fs : FsState) (fl : Option (BitVec 31)) : FsState :=
  { fs with kernel := { fs.kernel with stdinFlags := fl } }
def setStdoutFlags (fs : FsState) (fl : Option (BitVec 31)) : FsState :=
  { fs with kernel := { fs.kernel with stdoutFlags := fl } }
def setStderrFlags (fs : FsState) (fl : Option (BitVec 31)) : FsState :=
  { fs with kernel := { fs.kernel with stderrFlags := fl } }
def setTtyWinsize (fs : FsState) (w : TtyWinsize) : FsState :=
  { fs with kernel := { fs.kernel with ttyWinsize := w } }
def setTtyTermios (fs : FsState) (t : TtyTermios) : FsState :=
  { fs with kernel := { fs.kernel with ttyTermios := t } }

/-- Resolved descriptor-table view mapping `fd` through Layer 1 (`fs.proc.fds`) and Layer 2
    (`fs.kernel.ofds`) to `Option FdEntry`. -/
def fds (fs : FsState) (fd : BitVec 64) : Option FdEntry :=
  (fs.proc.fds fd).bind fun slot => (fs.kernel.ofds slot.ofd).map (FdEntry.ofSlotOfd slot)

/-- Derived path-to-entry lookup view over the inode-backed namespace (`fs.tree.entries p`). -/
def entries (fs : FsState) (p : FsPath) : Option FsEntry :=
  fs.kernel.tree.entries p

/-- Look up canonical relative path `p` in `fs`, treating root (`[]`) as always `.dir`. -/
def getEntry (fs : FsState) (p : FsPath) : Option FsEntry :=
  fs.kernel.tree.getEntry p

/-- Update canonical relative path `p` in `fs`. -/
def setEntry (fs : FsState) (p : FsPath) (e : Option FsEntry) : FsState :=
  fs.setTree (fs.kernel.tree.setEntry p e)

/-- Look up `path` in `fs` under its canonical `normalizePath` key. -/
def files (fs : FsState) (path : String) : Option FsEntry :=
  fs.getEntry (normalizePath path)

/-- Update `path` in `fs` under its canonical `normalizePath` key. -/
def setFile (fs : FsState) (path : String) (e : Option FsEntry) : FsState :=
  fs.setEntry (normalizePath path) e

/-- Mark any active cached `dirSnapshot` on open `.localDir` kernel open file descriptions
    referring to `dirIno` as `.invalidated` so non-rewound `getdents64` calls after concurrent
    directory mutation fail closed across all dup'd descriptors and processes. -/
def invalidateDirSnapshots (fs : FsState) (dirIno : InodeId) : FsState :=
  { fs with kernel := { fs.kernel with ofds := (fun id =>
      match fs.kernel.ofds id with
      | some ofd =>
        if ofd.kind == .localDir && ofd.ino == dirIno && ofd.dirSnapshot.isSome then
          some { ofd with dirSnapshot := some .invalidated }
        else
          some ofd
      | none => none) } }

/-- Byte sequence backing an open `.localFile`, `.memfd`, or `.stdio` descriptor (`fs.stdin` for
    `.stdio`, `fs.tree.inodes desc.ino` regular-file bytes for `.localFile`/`.memfd`, `[]`
    otherwise). -/
def fdBytes (fs : FsState) (desc : FdEntry) : List (BitVec 8) :=
  match desc.kind with
  | .stdio => fs.kernel.stdin
  | .localFile | .memfd =>
    match fs.kernel.tree.inodes desc.ino with
    | some inode => match inode.content with | .file bs => bs | _ => []
    | none => []
  | .localDir | .oPath | .socket _ | .devUrandom | .eventfd _ | .epoll _
  | .pipeEnd _ _ | .custom _ => []

/-- Effective starting byte offset for `write` on `desc` in `fs` (`(fs.fdBytes desc).length`
    when `O_APPEND` is set, otherwise `desc.offset`; `fs/read_write.c:1735` `generic_write_checks`). -/
def writePos (fs : FsState) (desc : FdEntry) : Nat :=
  if desc.append then (fs.fdBytes desc).length else desc.offset

/-- Allocate a fresh Layer-2 `OpenFileDesc` and bind `fd` to it in Layer 1 (`fs.proc.fds`). -/
def openNewFd (fs : FsState) (fd : BitVec 64) (cloexec : Bool) (ofd : OpenFileDesc) : FsState :=
  let (k1, id) := fs.kernel.allocOfd ofd
  { proc := fs.proc.setSlot fd (some { ofd := id, cloexec := cloexec }), kernel := k1 }

/-- Duplicate an existing Layer-2 `ofdId` onto `newFd` with per-FD `cloexec` (sharing the kernel
    `OpenFileDesc` across `dup`, `dup3`, `F_DUPFD`, and `F_DUPFD_CLOEXEC`). -/
def dupSlot (fs : FsState) (newFd : BitVec 64) (ofdId : OfdId) (cloexec : Bool) : FsState :=
  { fs with proc := fs.proc.setSlot newFd (some { ofd := ofdId, cloexec := cloexec }) }

/-- Remove `fd` from Layer 1 (`fs.proc.fds`), leaving its Layer-2 `OpenFileDesc` intact for any
    other dup'd descriptors or peer processes. -/
def closeFd (fs : FsState) (fd : BitVec 64) : FsState :=
  { fs with proc := fs.proc.setSlot fd none }

/-- Update only the per-descriptor `FD_CLOEXEC` flag in Layer 1 (`fs.proc.fds fd`), leaving
    Layer-2 `OpenFileDesc` (and any dup'd descriptors) untouched. -/
def setFdCloexec (fs : FsState) (fd : BitVec 64) (cloexec : Bool) : FsState :=
  match fs.proc.fds fd with
  | some slot => { fs with proc := fs.proc.setSlot fd (some { slot with cloexec := cloexec }) }
  | none      => fs

/-- Update Layer-2 `OpenFileDesc` `id` in place (`fs.kernel.ofds`), visible to all descriptors
    and processes sharing `id`. -/
def updateOfd (fs : FsState) (id : OfdId) (f : OpenFileDesc → OpenFileDesc) : FsState :=
  { fs with kernel := fs.kernel.updateOfd id f }

/-- Update or allocate descriptor `fd` through the 3-layer table:
    - `none`: removes `fd` from `fs.proc.fds` (`closeFd`);
    - `some d` when `fd` is already bound to `slot`: updates `slot.cloexec := d.cloexec` in
      `fs.proc.fds` and updates `fs.kernel.ofds slot.ofd := some d.toOfd` in place (so all
      dup'd descriptors and forked processes sharing `slot.ofd` observe the Layer-2 update);
    - `some d` when `fd` is unbound: allocates a fresh kernel `OfdId` via `openNewFd`. -/
def setFd (fs : FsState) (fd : BitVec 64) (e : Option FdEntry) : FsState :=
  match e with
  | none => fs.closeFd fd
  | some d =>
    match fs.proc.fds fd with
    | some slot =>
      { proc   := fs.proc.setSlot fd (some { slot with cloexec := d.cloexec })
        kernel := fs.kernel.setOfd slot.ofd (some d.toOfd) }
    | none => fs.openNewFd fd d.cloexec d.toOfd

/-- Remove closed target descriptor `targetFd` from every open `.epoll` interest set in
    `fs.kernel.ofds` (`include/linux/eventpoll.h:38` `eventpoll_release` -> `eventpoll_release_file`). -/
def removeEpollTarget (fs : FsState) (targetFd : BitVec 64) : FsState :=
  { fs with kernel := { fs.kernel with ofds := (fun id =>
      match fs.kernel.ofds id with
      | some d =>
        match d.kind with
        | .epoll ep => some { d with kind := .epoll (ep.remove targetFd) }
        | _ => some d
      | none => none) } }

/-- True when standard descriptor `fd ∈ {0, 1, 2}` has been explicitly closed via `close(2)`. -/
def isStdioClosed (fs : FsState) (fd : BitVec 64) : Bool :=
  fs.proc.isStdioClosed fd

/-- Record standard descriptor `fd ∈ {0, 1, 2}` as closed in `fs.proc.stdioClosed`. -/
def closeStdio (fs : FsState) (fd : BitVec 64) : FsState :=
  { fs with proc := fs.proc.closeStdio fd }

/-- True when some standard descriptor `fd ∈ {0, 1, 2}` has been explicitly closed via `close(2)`
    and its slot is currently free (`fs.proc.fds fd == none`), so Linux `get_unused_fd_flags`
    would allocate `fd < 3` rather than `fs.allocFd` (`≥ 3`). -/
def hasClosedFreeStdioSlot (fs : FsState) : Bool :=
  (fs.proc.isStdioClosed 0#64 && fs.proc.fds 0#64 == none) ||
  (fs.proc.isStdioClosed 1#64 && fs.proc.fds 1#64 == none) ||
  (fs.proc.isStdioClosed 2#64 && fs.proc.fds 2#64 == none)

/-- Allocate the lowest unused file descriptor `fd ∈ [minFd, maxOpenFds)`. -/
def allocFdFrom (fs : FsState) (minFd : Nat) : Option (BitVec 64) :=
  fs.proc.allocFdFrom minFd

/-- Allocate the lowest unused file descriptor `fd ∈ [3, maxOpenFds)`. -/
def allocFd (fs : FsState) : Option (BitVec 64) :=
  fs.proc.allocFdFrom 3

/-- Three-layer lookup resolving `rawFd` through Layer 1 (`fs.proc.fds`) and Layer 2
    (`fs.kernel.ofds`):
    - negative `rawFd` returns `.errno EBADF` (`9`);
    - absent `fd < 3` with `!fs.isStdioClosed fd` fails closed (`.trap "unmodeled stdio fd"`);
    - other absent fds (or dangling `OfdId`) return `.errno EBADF` (`9`);
    - open fds return `.ok (fd, slot, ofd)`. -/
def lookupFdSlot (fs : FsState) (rawFd : BitVec 32) : FsResolve (BitVec 64 × FdSlot × OpenFileDesc) :=
  if rawFd.slt 0#32 then .errno 9#64
  else
    let fd := rawFd.zeroExtend 64
    match fs.proc.fds fd with
    | none =>
      if fd < 3#64 && !fs.proc.isStdioClosed fd then .trap "unmodeled stdio fd"
      else .errno 9#64
    | some slot =>
      match fs.kernel.ofds slot.ofd with
      | none     => .trap "dangling open file description id"
      | some ofd => .ok (fd, slot, ofd)

/-- Resolve the observable `OutputStream` for a writable `.stdio` descriptor `(fd, slot)`:
    - Layer-2 reserved stdio OFDs `1` / `2` route to `.stdout` / `.stderr` even after `dup` / `dup3` /
      `F_DUPFD` onto another descriptor number (or after closing and re-duping onto `1` / `2`);
    - fallback for manually constructed `.stdio` descriptors on `fd ∈ {1, 2}` with `!isStdioClosed fd`
      preserves legacy single-process unit-test ergonomics. -/
def stdioOutputStream? (fs : FsState) (fd : BitVec 64) (slot : FdSlot) : Option OutputStream :=
  if slot.ofd == 1 then some .stdout
  else if slot.ofd == 2 then some .stderr
  else if (fd == 1#64 || fd == 2#64) && !fs.isStdioClosed fd then some (OutputStream.ofFd fd)
  else none

/-- Configured `StdioKind` for a `.stdio` descriptor resolved via `(fd, slot, ofd)`, routing
    duplicated `stdout`/`stderr` OFDs (`slot.ofd ∈ {1, 2}`) to their backing stream kind. -/
def stdioKindOfSlot (fs : FsState) (fd : BitVec 64) (slot : FdSlot) (ofd : OpenFileDesc) : StdioKind :=
  if ofd.accMode.canRead then fs.kernel.stdinKind
  else if slot.ofd == 2 || (slot.ofd != 1 && fd == 2#64) then fs.kernel.stderrKind
  else fs.kernel.stdoutKind

/-- Resolved lookup returning `(fd, FdEntry.ofSlotOfd slot ofd)`. -/
def lookupFd (fs : FsState) (rawFd : BitVec 32) : FsResolve (BitVec 64 × FdEntry) :=
  match fs.lookupFdSlot rawFd with
  | .errno err         => .errno err
  | .trap msg          => .trap msg
  | .ok (fd, slot, ofd) => .ok (fd, FdEntry.ofSlotOfd slot ofd)

/-- All bytes of `stdin` across the delivered prefix `fs.stdin` and remaining queued interactive
    arrival chunks `fs.stdinQueue`. -/
def allStdin (fs : FsState) : List (BitVec 8) :=
  fs.kernel.stdin ++ fs.kernel.stdinQueue.flatten

/-- Standard-stream backend kind for an open `FdKind.stdio` descriptor `desc` at slot `fd`:
    readable stdio descriptors (`fd 0` and any `F_DUPFD` duplicate of `stdin`) use `fs.stdinKind`,
    `fd 2` uses `fs.stderrKind`, and other writable stdio descriptors use `fs.stdoutKind`. -/
def stdioKindOf (fs : FsState) (fd : BitVec 64) (desc : FdEntry) : StdioKind :=
  if desc.accMode.canRead then fs.kernel.stdinKind
  else if fd == 2#64 then fs.kernel.stderrKind
  else fs.kernel.stdoutKind

/-- Exact unread bytes remaining on `stdin` (tracked by the sole shared `fs.stdinPos` offset
    across `fd 0`, any `F_DUPFD` duplicates of `stdin`, `lseek`, and `close(0)`). -/
def unreadStdin (fs : FsState) : List (BitVec 8) :=
  fs.allStdin.drop fs.kernel.stdinPos

end FsState

/-- Per-signal 32-byte kernel disposition entry (`struct k_sigaction` on 64-bit Linux,
    `include/linux/signal_types.h`): `handler` (`0` = `SIG_DFL`, `1` = `SIG_IGN`, or a recorded
    user-space handler address for synchronous fault signals `SIGSEGV` / `SIGBUS`), `flags`,
    `restorer`, and 64-bit `mask`. -/
structure SigAction where
  handler  : BitVec 64 := 0#64
  flags    : BitVec 64 := 0#64
  restorer : BitVec 64 := 0#64
  mask     : BitVec 64 := 0#64
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Per-thread alternate signal stack configuration (`current->sas_ss_sp`, `current->sas_ss_size`,
    `current->sas_ss_flags` in `include/linux/sched.h`, `include/linux/sched/signal.h:571-615`, and
    `kernel/signal.c:4458`): `sp` (`0` when disabled), `size` (`0` when disabled, reporting
    `SS_DISABLE = 2`), and the raw stored `ssFlags` word (`sas_ss_flags`). -/
@[ext]
structure SigAltStack where
  sp      : BitVec 64 := 0#64
  size    : BitVec 64 := 0#64
  ssFlags : BitVec 32 := 0#32
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Per-process Linux soft resource limits (`struct rlimit.rlim_cur`,
    `include/asm-generic/resource.h` `INIT_RLIMITS`).
    `none` denotes `RLIM_INFINITY` (the Linux boot-time default for `RLIMIT_AS`, `RLIMIT_DATA`,
    and `RLIMIT_FSIZE`); `some n` denotes a finite soft ceiling of `n` bytes. -/
structure ResourceLimits where
  /-- `RLIMIT_AS` (`9`): maximum total virtual address space in bytes (`mm/mmap.c:1351`
      `may_expand_vm` checks `mm->total_vm + npages > rlimit(RLIMIT_AS) >> PAGE_SHIFT`).
      `none` = `RLIM_INFINITY`. -/
  rlimAs    : Option Nat := none
  /-- `RLIMIT_DATA` (`2`): maximum private writable non-stack data space in bytes
      (`mm/mmap.c:151` `check_data_rlimit` in `brk` and `mm/mmap.c:1355` `may_expand_vm`).
      `none` = `RLIM_INFINITY`.
      - `[INTENTIONAL_SCOPE]`: Models soft limits with `rlim_cur = rlim_max`; Linux's
        Valgrind-specific `may_expand_vm` exception (`rlim_cur == 0 && rlim_max > 0`) is not
        modeled (when `rlimData = some 0`, `may_expand_vm` rejects positive data growth). -/
  rlimData  : Option Nat := none
  /-- `RLIMIT_FSIZE` (`1`): maximum regular-file size in bytes (`fs/read_write.c:1714`
      `generic_write_check_limits`). `none` = `RLIM_INFINITY`. -/
  rlimFsize : Option Nat := none
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Linux user-space process OS state carried alongside ISA CPU state for Linux syscalls and
    process specifications (`brkStart`, `brk`, `fs`, `trace`, `sigActions`,
    `sigAltStack`, `sigMask`, `sigPending`, `physMemAvail`, `rlimits`, `totalVm`, `dataVm`,
    `dataSegBytes`). -/
@[ext]
structure LinuxOsState where
  /-- Initial program break (`mm->start_brk`), fixed at load or snapshot time. -/
  brkStart     : BitVec 64 := 0#64
  /-- Current program break (`mm->brk`). -/
  brk          : BitVec 64 := 0#64
  /-- Cooperative local-disk file system and open file-descriptor table. -/
  fs           : FsState := {}
  /-- Byte-level observable execution trace. -/
  trace        : List TraceEvent := []
  /-- Per-signal recorded kernel `k_sigaction` table (`1..64`), initialized to `SIG_DFL`. -/
  sigActions   : BitVec 32 → SigAction := fun _ => {}
  /-- Per-thread alternate signal stack configuration. -/
  sigAltStack  : SigAltStack := {}
  /-- Per-thread blocked signal mask (`current->blocked`, bit `sig - 1` for `1 ≤ sig ≤ 64`). -/
  sigMask      : BitVec 64 := 0#64
  /-- Per-thread pending signal bitset (`bit sig - 1` for `1 ≤ sig ≤ 64`). -/
  sigPending   : BitVec 64 := 0#64
  /-- Remaining dynamic physical `Perm.rw` byte budget (`mm/mmap.c` `accountable_mapping`). -/
  physMemAvail : Nat := 0
  /-- Per-process soft resource limits (`RLIMIT_AS`, `RLIMIT_DATA`, `RLIMIT_FSIZE`). -/
  rlimits      : ResourceLimits := {}
  /-- Currently mapped virtual address space in bytes (`mm->total_vm << PAGE_SHIFT`), charged
      against `rlimits.rlimAs` by `may_expand_vm` (`mm/mmap.c:1351`). At `execve(2)` time,
      initialized to `PT_LOAD` segments plus the actually mapped initial stack VMA
      (`fs/exec.c:703-719`), not the full `RLIMIT_STACK` window. -/
  totalVm      : Nat := 0
  /-- Currently mapped private writable non-stack virtual bytes (`mm->data_vm << PAGE_SHIFT`),
      charged against `rlimits.rlimData` by `may_expand_vm` (`mm/mmap.c:1355`). -/
  dataVm       : Nat := 0
  /-- Initial writable data-segment byte span (`mm->end_data - mm->start_data`), charged
      against `rlimits.rlimData` by `check_data_rlimit` in `brk` (`mm/mmap.c:151`).
      - `[INTENTIONAL_SCOPE]`: Initialized to page-rounded writable `PT_LOAD` `p_memsz` (a
        conservative upper bound on Linux's unaligned `end_data - start_data`). -/
  dataSegBytes : Nat := 0
  /-- Per-byte `VM_STACK` (`VM_GROWSDOWN`) membership predicate for `mm->data_vm` accounting
      (`mm/vma.h:621` `vm_is_data` excludes `VM_STACK` pages from `RLIMIT_DATA` / `mm->data_vm`). -/
  isStackByte    : BitVec 64 → Bool := fun _ => false
  /-- Lower virtual-address floor (`stackTop - initStackMapped`) of the initially mapped stack VMA
      (`fs/exec.c:703-721`). When `rlimits.rlimAs = none`, `loadState` eagerly zero-maps
      `[stackTop - stackSize, stackTop)` so normal stack accesses succeed without page-fault
      expansion; bytes with `isStackByte a = true ∧ a.toNat < initStackFloor` belong to that
      unfaulted eager stack region, and `mprotect` / `madvise` fail closed on ranges intersecting
      them. Defaults to `0` (no unfaulted eager stack). -/
  initStackFloor : Nat := 0
  deriving Inhabited

namespace LinuxOsState

/-- Update the program break (`brk`). -/
def setBrk (os : LinuxOsState) (newBrk : BitVec 64) : LinuxOsState :=
  { os with brk := newBrk }

/-- Update the remaining dynamic physical `Perm.rw` byte budget (`physMemAvail`). -/
def setPhysMemAvail (os : LinuxOsState) (n : Nat) : LinuxOsState :=
  { os with physMemAvail := n }

/-- Update virtual-memory accounting counters (`totalVm`, `dataVm`). -/
def setVmAccounting (os : LinuxOsState) (totalVm dataVm : Nat) : LinuxOsState :=
  { os with totalVm := totalVm, dataVm := dataVm }

/-- Clear `isStackByte` across `[base, base + len)` when unmapping or replacing pages with
    non-stack mappings (`munmap`, `mmap(..., MAP_FIXED)`, `brk` shrink). -/
def clearStackRange (os : LinuxOsState) (base : BitVec 64) (len : Nat) : LinuxOsState :=
  { os with isStackByte := fun a =>
      if decide (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len) then false
      else os.isStackByte a }

/-- Transport `isStackByte` across an `mremap` from `[oldBase, oldBase + oldSize)` to
    `[newBase, newBase + newSize)`, tagging newly grown bytes with `isStackGrow`. -/
def remapStackRange (os : LinuxOsState) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (newSize : Nat) (isStackGrow : Bool) : LinuxOsState :=
  { os with isStackByte := fun a =>
      if decide (newBase.toNat ≤ a.toNat ∧ a.toNat < newBase.toNat + newSize) then
        let off := a.toNat - newBase.toNat
        if off < oldSize then os.isStackByte (oldBase + BitVec.ofNat 64 off)
        else isStackGrow
      else if decide (oldBase.toNat ≤ a.toNat ∧ a.toNat < oldBase.toNat + oldSize) then
        false
      else
        os.isStackByte a }

/-- True when `[base, base + len)` intersects any eagerly mapped unfaulted stack page
    (`os.isStackByte a = true ∧ a.toNat < os.initStackFloor ∧ m.perm a == some Perm.rw`).
    Checks in `4096`-byte page steps because `isStackByte` and eager stack mappings are
    initialized, cleared, and remapped on page-aligned ranges. -/
def touchesUnfaultedStack (os : LinuxOsState) (m : Memory) (base : BitVec 64) (len : Nat) : Bool :=
  if base.toNat ≥ os.initStackFloor || len == 0 then false
  else
    let hi := min (base.toNat + len) os.initStackFloor
    let pages := (hi - base.toNat + 4095) / 4096
    (List.range pages).any fun k =>
      let a := base + BitVec.ofNat 64 (k * 4096)
      os.isStackByte a && m.perm a == some Perm.rw

/-- True when expanding virtual memory by `addBytes` exceeds `rlimits.rlimAs`
    (`mm/mmap.c:1351`: `mm->total_vm + npages > rlimit(RLIMIT_AS) >> PAGE_SHIFT` with 4 KiB
    pages). Always `false` when `rlimAs = none` (`RLIM_INFINITY`). -/
def rlimitAsExceeded (os : LinuxOsState) (addBytes : Nat) : Bool :=
  match os.rlimits.rlimAs with
  | none => false
  | some lim => decide (os.totalVm + addBytes > (lim / 4096) * 4096)

/-- True when expanding private writable non-stack data memory by `addBytes` exceeds
    `rlimits.rlimData` (`mm/mmap.c:1355`: `mm->data_vm + npages > rlimit(RLIMIT_DATA) >> PAGE_SHIFT`
    with 4 KiB pages). Always `false` when `rlimData = none` (`RLIM_INFINITY`). -/
def rlimitDataExceeded (os : LinuxOsState) (addBytes : Nat) : Bool :=
  match os.rlimits.rlimData with
  | none => false
  | some lim => decide (os.dataVm + addBytes > (lim / 4096) * 4096)

/-- True when setting the program break to `newBrk` (`newBrk ≥ os.brkStart`) exceeds
    `rlimits.rlimData` (`include/linux/mm.h:4221` `check_data_rlimit`, called from
    `mm/mmap.c:151` `SYSCALL_DEFINE1(brk)`). Always `false` when `rlimData = none`. -/
def checkBrkDataRlimit (os : LinuxOsState) (newBrk : BitVec 64) : Bool :=
  match os.rlimits.rlimData with
  | none => false
  | some lim => decide ((newBrk.toNat - os.brkStart.toNat) + os.dataSegBytes > lim)

/-- Update the local file system and file-descriptor state (`fs`). -/
def setFs (os : LinuxOsState) (newFs : FsState) : LinuxOsState :=
  { os with fs := newFs }

/-- Read the recorded kernel signal disposition for signal `sig`. -/
def getSigAction (os : LinuxOsState) (sig : BitVec 32) : SigAction :=
  os.sigActions sig

/-- Update the recorded kernel signal disposition for signal `sig`. -/
def setSigAction (os : LinuxOsState) (sig : BitVec 32) (act : SigAction) : LinuxOsState :=
  { os with sigActions := fun k => if k == sig then act else os.sigActions k }

/-- Update the recorded alternate signal stack (`sigAltStack`). -/
def setSigAltStack (os : LinuxOsState) (sas : SigAltStack) : LinuxOsState :=
  { os with sigAltStack := sas }

/-- Update the blocked signal mask (`sigMask`). -/
def setSigMask (os : LinuxOsState) (mask : BitVec 64) : LinuxOsState :=
  { os with sigMask := mask }

/-- Update the pending signal bitset (`sigPending`). -/
def setSigPending (os : LinuxOsState) (pending : BitVec 64) : LinuxOsState :=
  { os with sigPending := pending }

/-- Append byte-level events to the observable execution trace (`os.trace ++ evs`). -/
def appendTrace (os : LinuxOsState) (evs : List TraceEvent) : LinuxOsState :=
  { os with trace := os.trace ++ evs }

/-- Extract all bytes written to `stdout` (`fd = 1`) from `os.trace`, in order. -/
def stdoutBytes (os : LinuxOsState) : List (BitVec 8) :=
  os.trace.filterMap fun
    | .writeByte .stdout b => some b
    | _ => none

/-- Extract all bytes written to `stderr` (`fd = 2`) from `os.trace`, in order. -/
def stderrBytes (os : LinuxOsState) : List (BitVec 8) :=
  os.trace.filterMap fun
    | .writeByte .stderr b => some b
    | _ => none

end LinuxOsState

end AsmCore
