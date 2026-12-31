/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Linux/Fs.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

/-!
# Linux Inode-Backed File-System Tree & Dirent Types (`AsmCore.Linux.Fs`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `include/uapi/linux/stat.h` (`S_IFREG`, `S_IFDIR`, `S_IFLNK`, `S_IRUSR`, `S_IWUSR`, `S_IXUSR`)
  - `include/linux/stat.h` (`S_IRWXUGO`, `S_IALLUGO`)
  - `include/linux/dirent.h` (`struct linux_dirent64`)
- **Purpose & Key Exports**: Canonical path helpers (`FsPath`, `FsPath.renamePrefix`,
  `splitSlash`, `hasLeadingSlash`, `hasTrailingSlash`, `hasDotDot`, `normalizePath`,
  `FsPath.nonEmptyPrefixes`, `joinSlashChars`, `FsPath.toPathString`), inode and entry types
  (`InodeId`, `rootInodeId`, `FsEntry`, `FsEntryKind`, `S_IRUSR`, `S_IWUSR`, `S_IXUSR`,
  `S_IRWXUGO`, `S_IALLUGO`, `FsInode`, `FsResolve`), minimal directory-iteration snapshot types
  (`LinuxDirent64`, `DirSnapshot`), and the pure inode-backed namespace tree (`FsTree`).
-/

@[expose] public section

namespace AsmCore

/-! ## Canonical Paths (`FsPath`) -/

/-- Canonical relative path in the working-directory file-system model (`[]` = `"."`). -/
abbrev FsPath := List String

/-- Rewrite path `p` by replacing leading prefix `oldPrefix` with `newPrefix` when `oldPrefix` is
    a prefix of `p`, leaving `p` unchanged otherwise. -/
def FsPath.renamePrefix (oldPrefix newPrefix p : FsPath) : FsPath :=
  if oldPrefix.isPrefixOf p then newPrefix ++ p.drop oldPrefix.length else p

/-- Split `s` on `'/'` into raw path segments using pure `List Char` recursion so path
    normalization reduces directly in the Lean kernel (`rfl` / `decide +kernel`) across `module`
    boundaries. -/
def splitSlash (s : String) : List String :=
  let rec go (cur : List Char) : List Char → List String
    | [] => [String.ofList cur.reverse]
    | '/' :: cs => String.ofList cur.reverse :: go [] cs
    | c :: cs => go (c :: cur) cs
  go [] s.toList

/-- True when `path` begins with `'/'`. -/
def hasLeadingSlash (path : String) : Bool :=
  path.toList.head? == some '/'

/-- True when `path` ends with `'/'`. -/
def hasTrailingSlash (path : String) : Bool :=
  path.toList.reverse.head? == some '/'

/-- True when `path` contains a `".."` path segment. -/
def hasDotDot (path : String) : Bool :=
  (splitSlash path).contains ".."

/-- Normalize a relative POSIX pathname into its canonical non-empty, non-`"."` path segments
    (`normalizePath "./foo" = ["foo"]`, `normalizePath ".//a/./b/" = ["a", "b"]`,
    `normalizePath "." = []`, `normalizePath "./" = []`). -/
def normalizePath (path : String) : FsPath :=
  (splitSlash path).filter fun seg => !seg.isEmpty && seg != "."

/-- Non-empty path prefixes of `segs` in top-down order
    (`FsPath.nonEmptyPrefixes ["a", "b", "c"] = [["a"], ["a", "b"], ["a", "b", "c"]]`). -/
def FsPath.nonEmptyPrefixes : FsPath → List FsPath
  | [] => []
  | s :: rest => [s] :: (nonEmptyPrefixes rest).map (s :: ·)

/-- Join `List (List Char)` segments with `'/'` using pure `List Char` recursion. -/
def joinSlashChars : List (List Char) → List Char
  | [] => []
  | [s] => s
  | s :: rest => s ++ ('/' :: joinSlashChars rest)

/-- Canonical `String` form of `p : FsPath` (`[] ↦ "."`, `["a", "b"] ↦ "a/b"`). -/
def FsPath.toPathString : FsPath → String
  | [] => "."
  | segs => String.ofList (joinSlashChars (segs.map String.toList))

/-! ## Inodes, Mode Bits, & Entries -/

/-- Inode identifier within a modeled file-system tree (`1` = root directory, `0` = non-inode). -/
abbrev InodeId := Nat

/-- Inode number of the root directory `[]`. -/
def rootInodeId : InodeId := 1

/-- Inode payload in the local file system (regular file, directory, opaque file of known size,
    symbolic link, or opaque symbolic link of known target length). -/
inductive FsEntry where
  | file (bytes : List (BitVec 8))
  | dir
  | opaqueFile (size : Nat)
  | symlink (target : List (BitVec 8))
  | opaqueSymlink (targetLen : Nat)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Coarse POSIX file type corresponding to `S_IFMT` bits of `st_mode`. -/
inductive FsEntryKind where
  | regFile
  | dir
  | symlink
  deriving DecidableEq, Repr, Inhabited, BEq

namespace FsEntryKind

/-- Linux `S_IFMT` type bits (`S_IFREG = 0o100000`, `S_IFDIR = 0o040000`, `S_IFLNK = 0o120000`,
    `include/uapi/linux/stat.h:11-14`). -/
def ifmt : FsEntryKind → BitVec 16
  | .regFile => 0o100000#16
  | .dir     => 0o040000#16
  | .symlink => 0o120000#16

end FsEntryKind

namespace FsEntry

/-- Coarse POSIX file type of an `FsEntry`. -/
def kind : FsEntry → FsEntryKind
  | .file _ | .opaqueFile _ => .regFile
  | .dir => .dir
  | .symlink _ | .opaqueSymlink _ => .symlink

/-- Reported byte size (`st_size`) of an `FsEntry`. -/
def size : FsEntry → Nat
  | .file bs => bs.length
  | .dir => 0
  | .opaqueFile n => n
  | .symlink bs => bs.length
  | .opaqueSymlink n => n

end FsEntry

/-- Linux `st_mode` owner permission bits and masks (`include/uapi/linux/stat.h`,
    `include/linux/stat.h`). -/
def S_IRUSR   : BitVec 16 := 0o0400#16
def S_IWUSR   : BitVec 16 := 0o0200#16
def S_IXUSR   : BitVec 16 := 0o0100#16
def S_IRWXUGO : BitVec 16 := 0o0777#16
def S_IALLUGO : BitVec 16 := 0o7777#16

/-- File-system inode combining permission/special mode bits (`mode`, lower 12 bits) with its
    payload (`content`). -/
structure FsInode where
  mode    : BitVec 16 := 0o644#16
  content : FsEntry
  deriving DecidableEq, Repr, Inhabited, BEq

namespace FsInode

/-- Construct an `FsInode` from an `FsEntry` with default POSIX mode (`0755` for directories,
    `0777` for symlinks, `0644` for regular files). -/
def ofFsEntry : FsEntry → FsInode
  | .dir             => { mode := 0o755#16, content := .dir }
  | .symlink bs      => { mode := 0o777#16, content := .symlink bs }
  | .opaqueSymlink n => { mode := 0o777#16, content := .opaqueSymlink n }
  | .file bs         => { mode := 0o644#16, content := .file bs }
  | .opaqueFile n    => { mode := 0o644#16, content := .opaqueFile n }

/-- Full 16-bit POSIX `st_mode` combining `inode.content.kind.ifmt` with `inode.mode & S_IALLUGO`. -/
def stMode (inode : FsInode) : BitVec 16 :=
  inode.content.kind.ifmt ||| (inode.mode &&& S_IALLUGO)

/-- True when all requested permission bits in `bits` are set in `inode.mode`. -/
def hasMode (inode : FsInode) (bits : BitVec 16) : Bool :=
  (inode.mode &&& bits) == bits

end FsInode

/-- Outcome of reading user syscall arguments or resolving an fd/path against `FsState`. -/
inductive FsResolve (α : Type) where
  | ok (val : α)
  | errno (err : BitVec 64)
  | trap (msg : String)
  deriving DecidableEq, Repr, BEq

/-! ## Directory Entry Snapshot Types (`LinuxDirent64`, `DirSnapshot`) -/

/-- One entry of Linux `struct linux_dirent64` (`include/linux/dirent.h:5`). -/
structure LinuxDirent64 where
  ino   : BitVec 64
  off   : BitVec 64
  dType : BitVec 8
  name  : String
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Cached directory iteration snapshot on an open `.localDir` descriptor:
    - `active entries pos`: snapshot captured on the first `getdents64` read with current entry
      index `pos`;
    - `invalidated`: invalidated by a concurrent mutation of the open directory, causing subsequent
      non-rewound reads to fail closed. -/
inductive DirSnapshot where
  | active (entries : List LinuxDirent64) (pos : Nat)
  | invalidated
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## Inode-Backed File-System Tree (`FsTree`) -/

/-- Pure inode-backed VFS tree mapping canonical `FsPath` names to `InodeId`s and `InodeId`s to
    `FsInode`s, with monotonic allocator `nextIno`. -/
structure FsTree where
  names   : List (FsPath × InodeId) := [([], rootInodeId)]
  inodes  : InodeId → Option FsInode :=
    fun i => if i == rootInodeId then some { mode := 0o755#16, content := .dir } else none
  nextIno : InodeId := 2
  deriving Inhabited

namespace FsTree

/-- Look up the `InodeId` currently bound to canonical path `p`. -/
def lookupName (t : FsTree) (p : FsPath) : Option InodeId :=
  (t.names.find? fun kv => kv.1 == p).map Prod.snd

/-- Return the first canonical path currently linked to `ino`, or `none` if unlinked. -/
def pathOf (t : FsTree) (ino : InodeId) : Option FsPath :=
  (t.names.find? fun kv => kv.2 == ino).map Prod.fst

/-- Store or clear inode `ino` in `t.inodes`. -/
def setInode (t : FsTree) (ino : InodeId) (inode : Option FsInode) : FsTree :=
  { t with inodes := fun k => if k == ino then inode else t.inodes k }

/-- Apply `f` in place to inode `ino` if present in `t.inodes`. -/
def updateInode (t : FsTree) (ino : InodeId) (f : FsInode → FsInode) : FsTree :=
  match t.inodes ino with
  | some inode => t.setInode ino (some (f inode))
  | none       => t

/-- Bind or unbind canonical path `p` in `t.names`, removing any prior binding for `p` so keys
    remain unique. -/
def setName (t : FsTree) (p : FsPath) (ino : Option InodeId) : FsTree :=
  let filtered := t.names.filter fun kv => kv.1 != p
  match ino with
  | some i => { t with names := (p, i) :: filtered }
  | none   => { t with names := filtered }

/-- Allocate a fresh inode at `t.nextIno`, incrementing `nextIno` by `1`. -/
def allocInode (t : FsTree) (inode : FsInode) : FsTree × InodeId :=
  let ino := t.nextIno
  ({ t with
      inodes  := fun k => if k == ino then some inode else t.inodes k
      nextIno := ino + 1 }, ino)

/-- Look up the `FsEntry` payload at canonical path `p` via `t.names` and `t.inodes`. -/
def entries (t : FsTree) (p : FsPath) : Option FsEntry :=
  (t.lookupName p).bind fun ino => (t.inodes ino).map FsInode.content

/-- Look up canonical path `p` in `t`, treating root `[]` as always `.dir`. -/
def getEntry (t : FsTree) (p : FsPath) : Option FsEntry :=
  if p.isEmpty then some .dir else t.entries p

/-- Update canonical path `p` in `t`:
    - `none`: unbinds `p` in `t.names` (leaving `t.inodes` intact);
    - `some .dir` when `p` is already bound to a `.dir` inode: no-op (preserves `nextIno` and mode);
    - `some e` when `p` is bound to an inode of the same `FsEntryKind`: updates its payload in
      place preserving `ino` and `mode`;
    - otherwise: allocates a fresh inode at `t.nextIno` with `FsInode.ofFsEntry e` and binds `p`. -/
def setEntry (t : FsTree) (p : FsPath) (oe : Option FsEntry) : FsTree :=
  match oe with
  | none => t.setName p none
  | some e =>
    match t.lookupName p with
    | some ino =>
      match t.inodes ino with
      | some existing =>
        if existing.content == .dir && e == .dir then t
        else if existing.content.kind == e.kind then
          t.setInode ino (some { existing with content := e })
        else
          let (t', newIno) := t.allocInode (FsInode.ofFsEntry e)
          t'.setName p (some newIno)
      | none =>
        let (t', newIno) := t.allocInode (FsInode.ofFsEntry e)
        t'.setName p (some newIno)
    | none =>
      let (t', newIno) := t.allocInode (FsInode.ofFsEntry e)
      t'.setName p (some newIno)

/-- Remove the binding for canonical path `p` from `t.names`, leaving `t.inodes` intact for open
    file descriptors. -/
def unlinkPath (t : FsTree) (p : FsPath) : FsTree :=
  t.setName p none

/-- Rename `src` (and any descendants under `src`) to `dst` in `t.names`, dropping any
    overwritten `dst` binding and leaving `t.inodes` intact. -/
def renamePath (t : FsTree) (src dst : FsPath) : FsTree :=
  if src == dst then t
  else
    let withoutDst := t.names.filter fun kv => kv.1 != dst
    let renamed := withoutDst.map fun (p, ino) => (FsPath.renamePrefix src dst p, ino)
    { t with names := renamed }

/-- Link count (`st_nlink`) of inode `ino`: `0` when absent or unlinked, `2` for a linked
    directory, and the number of bindings in `t.names` otherwise.
    - `[INTENTIONAL_SCOPE]`: Linked directories report `st_nlink = 2` regardless of child
      subdirectory count. -/
def linkCount (t : FsTree) (ino : InodeId) : Nat :=
  match t.inodes ino with
  | none => 0
  | some inode =>
    match inode.content with
    | .dir => if t.names.any (fun kv => kv.2 == ino) then 2 else 0
    | _    => t.names.countP (fun kv => kv.2 == ino)

/-- Unique direct child `(name, ino)` entries of directory `dir` in `t.names` order (first binding
    wins, matching `lookupName`). -/
def childNames (t : FsTree) (dir : FsPath) : List (String × InodeId) :=
  let rec go (seen : List String) : List (FsPath × InodeId) → List (String × InodeId)
    | [] => []
    | (p, ino) :: rest =>
      if dir.isPrefixOf p then
        match p.drop dir.length with
        | [name] =>
          if seen.contains name then go seen rest
          else (name, ino) :: go (name :: seen) rest
        | _ => go seen rest
      else go seen rest
  go [] t.names

end FsTree

end AsmCore
