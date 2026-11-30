/-
New for prove2.me (semantics v2); not part of upstream google-deepmind/code-verification.
Licensed under the Apache License, Version 2.0, like the rest of this repository.
-/

module

public import Definitions.Def_Arm64V2_SimdScalar
public import Definitions.Def_Arm64V2_SimdElem
public import Definitions.Def_Arm64V2_SimdLane
public import Definitions.Def_Arm64V2_CryptoSm
public import Definitions.Def_Arm64V2_Hoare

/-!
# `Arm64.V2.isa`: the v2 instruction set

The four groups agreed on 2026-11-30, each an `Ext` that decodes only words v1's `Arm64.decode`
rejects, and whose encoding classes are disjoint from each other:

- `simdScalar`: Advanced SIMD scalar shift by immediate, three same, three different,
  two-register miscellaneous, pairwise (`Def_Arm64V2_SimdScalar`);
- `simdElem`: Advanced SIMD vector and scalar x indexed element (`Def_Arm64V2_SimdElem`);
- `simdLane`: Advanced SIMD load/store single structure (`Def_Arm64V2_SimdLane`);
- `cryptoSm`: SM3 and SM4 (`Def_Arm64V2_CryptoSm`).

Statements on v2 use `Arm64.V2.subroutine_ok isa cpu ...` and the other judgments of
`Def_Arm64V2_Hoare` with `E := isa`.
-/

@[expose] public section

namespace Arm64.V2

/-- The v2 instruction set extension. -/
def isa : Ext :=
  (simdScalar.append simdElem).append (simdLane.append cryptoSm)

end Arm64.V2
