import Definitions.Def_Arm64_Object_Placed

/-!
# Link sanity for placed AArch64 libraries

`Obj.PlacedLib.Placeable` and `Obj.MultiPlacedLib.Placeable` (bundle `Arm64_Object_Placed`) ask that
every relocation of the code fits, but not that the external functions and the data objects are
laid out consistently with each other. In the semantics, a branch to the address of an external
function runs the hook of the first extern listed at that address, while a contract assumes a hook
for each extern by name. `LinkOk` asks for the consistency a real link gives:

- two external functions at one address have the same hook (they are one function, for example
  through a symbol alias);
- no external function lies inside a code block or a data object;
- data objects do not overlap each other or a code block.

An extern of a code block that names a data object of the library (a reference to the data) is not
an external function; neither is, in a multi-block library, one that names a symbol of another block.
-/

namespace Link

open Arm64 Arm64.Obj

/-- The address `a` lies in the half-open range of `n` bytes from `b` (as natural numbers). -/
def InRange (a b : BitVec 64) (n : Nat) : Prop :=
  b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n

/-- The number of bytes data object `d` occupies: its initial bytes and its zero tail. -/
def dataSize (d : SymDataInfo) : Nat :=
  d.bytes.length + d.zeroTail

/-- Externs placed at one address by `ρ` have the same hook in `externs`. -/
def HooksAgree (fns : List String) (ρ : String → BitVec 64)
    (externs : String → Option (State → State)) : Prop :=
  ∀ e₁ ∈ fns, ∀ e₂ ∈ fns, ρ e₁ = ρ e₂ → externs e₁ = externs e₂

/-- The data objects `ds`, at the addresses `ρ` gives their symbols, pairwise do not overlap. -/
def DataDisjoint (ds : List SymDataInfo) (ρ : String → BitVec 64) : Prop :=
  ds.Pairwise fun d₁ d₂ =>
    RangesDisjoint (ρ d₁.sym).toNat (dataSize d₁) (ρ d₂.sym).toNat (dataSize d₂)

/-! ## Single-block libraries -/

/-- The external functions of `lib`: the externs of its code block that are not data objects of
`lib`. -/
def PlacedLib.externFns (lib : PlacedLib) : List String :=
  lib.text.externs.filter fun e => (lib.data.map (·.sym)).all (· ≠ e)

/-- `lib` placed by `pl`, with the hooks `externs`, is laid out as a real link lays it out:
`HooksAgree` for its external functions; no external function in the code block or a data object;
data objects disjoint from each other and from the code block. -/
def PlacedLib.LinkOk (lib : PlacedLib) (pl : Placement)
    (externs : String → Option (State → State)) : Prop :=
  HooksAgree (PlacedLib.externFns lib) pl.ρ externs ∧
  (∀ e ∈ (PlacedLib.externFns lib), ¬ InRange (pl.ρ e) pl.base lib.text.code.length) ∧
  (∀ e ∈ (PlacedLib.externFns lib), ∀ d ∈ lib.data, ¬ InRange (pl.ρ e) (pl.ρ d.sym) (dataSize d)) ∧
  DataDisjoint lib.data pl.ρ ∧
  (∀ d ∈ lib.data,
    RangesDisjoint pl.base.toNat lib.text.code.length (pl.ρ d.sym).toNat (dataSize d))

/-! ## Multi-block libraries -/

/-- The external functions of `lib`: the externs of its code blocks that are neither symbols of a
block nor data objects of `lib`. -/
def MultiPlacedLib.externFns (lib : MultiPlacedLib) : List String :=
  (lib.blocks.flatMap (·.externs)).filter fun e =>
    (lookupBlockSym e lib.blocks).isNone && (lib.data.map (·.sym)).all (· ≠ e)

/-- `lib` placed by `mpl`, with the hooks `externs`, is laid out as a real link lays it out:
`HooksAgree` for its external functions; no external function in a code block or a data object;
data objects disjoint from each other and from every code block. -/
def MultiPlacedLib.LinkOk (lib : MultiPlacedLib) (mpl : MultiPlacement)
    (externs : String → Option (State → State)) : Prop :=
  HooksAgree (MultiPlacedLib.externFns lib) mpl.ρ externs ∧
  (∀ e ∈ (MultiPlacedLib.externFns lib), ∀ (i : Nat) (hi : i < lib.blocks.length),
    ¬ InRange (mpl.ρ e) (mpl.base i) lib.blocks[i].code.length) ∧
  (∀ e ∈ (MultiPlacedLib.externFns lib), ∀ d ∈ lib.data, ¬ InRange (mpl.ρ e) (mpl.ρ d.sym) (dataSize d)) ∧
  DataDisjoint lib.data mpl.ρ ∧
  (∀ d ∈ lib.data, ∀ (i : Nat) (hi : i < lib.blocks.length),
    RangesDisjoint (mpl.base i).toNat lib.blocks[i].code.length (mpl.ρ d.sym).toNat (dataSize d))

end Link
