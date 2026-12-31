/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Linux/State.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Linux_State
public import Definitions.Def_Arm64v101_ISA_Memory
public import Definitions.Def_Arm64v101_ISA_State

/-!
# Linux AArch64 User-Space OS State & VM Metadata (`Arm64.Trusted.Linux.State`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems).
- **Purpose & Key Exports**: Re-exports Linux VM metadata (`LinuxVmMeta`, `Memory`), trace,
  VFS, signal, and `LinuxOsState` definitions from `AsmCore.Linux.State` under `Arm64`, and defines
  the Linux AArch64 machine state abbreviation `State := CpuState LinuxOsState LinuxVmMeta` with
  forwarding accessors and mutators on `CpuState`.
-/

@[expose] public section

namespace Arm64

export AsmCore (
  LinuxVmMeta Memory
  OutputStream TraceEvent NSEC_PER_SEC TIMESPEC_SIZE Timespec
  InodeId rootInodeId FsEntry FsEntryKind S_IRUSR S_IWUSR S_IXUSR S_IRWXUGO S_IALLUGO
  FsInode FsResolve LinuxDirent64 DirSnapshot FsTree
  SocketType SockaddrIn InetSocketState SocketDesc
  EpollEvent EventfdDesc EpollDesc
  FdAccessMode OfdId PipeId PipeEnd DEFAULT_PIPE_CAPACITY PipeBuf
  FdKind MAX_LFS_FILESIZE FsPath
  splitSlash hasLeadingSlash hasTrailingSlash hasDotDot normalizePath joinSlashChars
  OpenFileDesc FdSlot FdEntry ProcFsState KernelFsState FsState
  SigAction SigAltStack ResourceLimits LinuxOsState
)

namespace Mem
export AsmCore.Mem (isLazyFree isAnon allNoLazyFree allAnon)
end Mem

namespace OutputStream
export AsmCore.OutputStream (stdout stderr fd ofFd)
end OutputStream

namespace TraceEvent
export AsmCore.TraceEvent (writeByte fileChanged readStdinByte stdin stdout stderr ofBytes ofStdinBytes)
end TraceEvent

namespace FsEntry
export AsmCore.FsEntry (file dir opaqueFile symlink opaqueSymlink kind size)
end FsEntry

namespace FsEntryKind
export AsmCore.FsEntryKind (regFile dir symlink ifmt)
end FsEntryKind

namespace FsInode
export AsmCore.FsInode (ofFsEntry stMode hasMode)
end FsInode

namespace FsResolve
export AsmCore.FsResolve (ok errno trap)
end FsResolve

namespace DirSnapshot
export AsmCore.DirSnapshot (active invalidated)
end DirSnapshot

namespace FsTree
export AsmCore.FsTree (
  lookupName pathOf setInode updateInode setName allocInode
  entries getEntry setEntry unlinkPath renamePath linkCount childNames
)
end FsTree

namespace SocketType
export AsmCore.SocketType (stream dgram seqpacket)
end SocketType

namespace InetSocketState
export AsmCore.InetSocketState (unconnected connecting connected connectFailed)
end InetSocketState

namespace SocketDesc
export AsmCore.SocketDesc (unix inet isPollable)
end SocketDesc

namespace EpollDesc
export AsmCore.EpollDesc (find? add remove modify)
end EpollDesc

namespace FdAccessMode
export AsmCore.FdAccessMode (rdonly wronly rdwr canRead canWrite)
end FdAccessMode

namespace FdKind
export AsmCore.FdKind (localFile localDir stdio memfd oPath socket devUrandom eventfd epoll pipeEnd custom)
end FdKind

namespace FsPath
export AsmCore.FsPath (renamePrefix nonEmptyPrefixes toPathString)
end FsPath

namespace FsState
export AsmCore.FsState (
  maxOpenFds ofTree tree setTree ofds nextOfd pipes nextPipe
  umask setUmask cwd setCwd stdioClosed setStdioClosed
  stdin stdinQueue stdinPos stdinKind stdoutKind stderrKind
  ttyWinsize ttyTermios stdinFlags stdoutFlags stderrFlags
  setStdinState setStdinPos setStdinQueue setStdin
  setStdinKind setStdoutKind setStderrKind
  setStdinFlags setStdoutFlags setStderrFlags setTtyWinsize setTtyTermios
  fds entries getEntry setEntry files setFile invalidateDirSnapshots
  fdBytes writePos openNewFd dupSlot closeFd setFdCloexec updateOfd setFd
  removeEpollTarget allocFdFrom allocFd lookupFdSlot lookupFd
  stdioOutputStream? stdioKindOfSlot
  isStdioClosed closeStdio hasClosedFreeStdioSlot allStdin stdioKindOf unreadStdin
)
end FsState

namespace LinuxOsState
export AsmCore.LinuxOsState (
  ext ext_iff
  setBrk setPhysMemAvail setVmAccounting rlimitAsExceeded rlimitDataExceeded checkBrkDataRlimit
  setFs getSigAction setSigAction setSigAltStack
  setSigMask setSigPending appendTrace stdoutBytes stderrBytes
)
end LinuxOsState

namespace SigAltStack
export AsmCore.SigAltStack (ext ext_iff)
end SigAltStack

/-- Complete Linux AArch64 user-space process state (`CpuState LinuxOsState LinuxVmMeta`). -/
abbrev State := CpuState LinuxOsState LinuxVmMeta

namespace CpuState

/-- Initial program break (`mm->start_brk`). -/
@[inline] def brkStart (s : State) : BitVec 64 := s.os.brkStart

/-- Current program break (`mm->brk`). -/
@[inline] def brk (s : State) : BitVec 64 := s.os.brk

/-- Cooperative local-disk file system and open file-descriptor table. -/
@[inline] def fs (s : State) : FsState := s.os.fs

/-- Observable execution trace. -/
@[inline] def trace (s : State) : List TraceEvent := s.os.trace

/-- Per-signal recorded kernel `k_sigaction` table. -/
@[inline] def sigActions (s : State) : BitVec 32 → SigAction := s.os.sigActions

/-- Per-thread alternate signal stack configuration. -/
@[inline] def sigAltStack (s : State) : SigAltStack := s.os.sigAltStack

/-- Per-thread blocked signal mask. -/
@[inline] def sigMask (s : State) : BitVec 64 := s.os.sigMask

/-- Per-thread pending signal bitset. -/
@[inline] def sigPending (s : State) : BitVec 64 := s.os.sigPending

/-- Remaining dynamic physical `Perm.rw` byte budget. -/
@[inline] def physMemAvail (s : State) : Nat := s.os.physMemAvail

/-- Update the program break (`brk`). -/
def setBrk (s : State) (newBrk : BitVec 64) : State :=
  { s with os := { s.os with brk := newBrk } }

/-- Update the remaining dynamic physical `Perm.rw` byte budget (`physMemAvail`). -/
def setPhysMemAvail (s : State) (n : Nat) : State :=
  { s with os := { s.os with physMemAvail := n } }

/-- Update the local file system and file-descriptor state (`fs`). -/
def setFs (s : State) (newFs : FsState) : State :=
  { s with os := { s.os with fs := newFs } }

/-- Read the recorded kernel signal disposition for signal `sig`. -/
def getSigAction (s : State) (sig : BitVec 32) : SigAction :=
  s.os.sigActions sig

/-- Update the recorded kernel signal disposition for signal `sig`. -/
def setSigAction (s : State) (sig : BitVec 32) (act : SigAction) : State :=
  { s with os := { s.os with sigActions := fun k => if k == sig then act else s.os.sigActions k } }

/-- Update the recorded alternate signal stack (`sigAltStack`). -/
def setSigAltStack (s : State) (sas : SigAltStack) : State :=
  { s with os := { s.os with sigAltStack := sas } }

/-- Update the blocked signal mask (`sigMask`). -/
def setSigMask (s : State) (mask : BitVec 64) : State :=
  { s with os := { s.os with sigMask := mask } }

/-- Update the pending signal bitset (`sigPending`). -/
def setSigPending (s : State) (pending : BitVec 64) : State :=
  { s with os := { s.os with sigPending := pending } }

/-- Append byte-level events to the observable execution trace (`s.trace ++ evs`). -/
def appendTrace (s : State) (evs : List TraceEvent) : State :=
  { s with os := { s.os with trace := s.os.trace ++ evs } }

/-- Extract all bytes written to `stdout` (`fd = 1`) from `s.trace`, in order. -/
def stdoutBytes (s : State) : List (BitVec 8) :=
  s.os.trace.filterMap fun
    | .writeByte .stdout b => some b
    | _ => none

/-- Extract all bytes written to `stderr` (`fd = 2`) from `s.trace`, in order. -/
def stderrBytes (s : State) : List (BitVec 8) :=
  s.os.trace.filterMap fun
    | .writeByte .stderr b => some b
    | _ => none

end CpuState

end Arm64
