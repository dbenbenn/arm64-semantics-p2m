/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/ISA/SveEval.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_ISA_SveEvalMem
public import Definitions.Def_Arm64v101_ISA_SveEvalArith
public import Definitions.Def_Arm64v101_ISA_SveEvalFp

/-!
# ARMv9 SVE / SVE2 Top-Level Instruction Evaluator (`Arm64.Trusted.ISA.SveEval`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems).
- **Purpose & Key Exports**: Dispatches `Arm64.execSveInst` across `Arm64.Sve.execMemOrCtrl?`
  (Groups A–B: VL, predicate/FFR control, and memory), `Arm64.Sve.execArith?` (Groups C–E: SVE &
  SVE2 integer ALU, bitwise, shifts, compares, moves, permutes, reductions, widening/narrowing/DSP),
  and `Arm64.Sve.execFp?` (Group F: SVE floating-point).
-/

@[expose] public section

namespace Arm64

namespace Sve

/-- True iff an `FFR` predicate mask `op` (already zeroed above `PL` bits) is monotonic per ARM
    ASL `wrffr_f_p`: all ones appear contiguously at the least-significant bits (`op = 0` or
    `op = 2^k - 1`), equivalently `op &&& (op + 1#256) == 0#256`. -/
@[inline] def isMonotonicPred (op : BitVec 256) : Bool :=
  (op &&& (op + 1#256)) == 0#256

/-- True iff a pending `MOVPRFX` accepts an unpredicated destructive instruction targeting `zd`. -/
@[inline] def movprfxAllowsUnpred (mp : PendingMovprfx) (zd : BitVec 5) : Bool :=
  mp.pred.isNone && zd == mp.zd

/-- True iff a pending `MOVPRFX` accepts a predicated instruction with governing predicate
    `pg : BitVec 3`, max element size `es`, and destination `zd`. -/
@[inline] def movprfxAllowsPred3 (mp : PendingMovprfx) (es : SveElemSize) (pg : BitVec 3)
    (zd : BitVec 5) : Bool :=
  zd == mp.zd &&
  match mp.pred with
  | none => true
  | some (es0, pg0) => es == es0 && pg == pg0

/-- True iff a pending `MOVPRFX` accepts a predicated instruction with 4-bit governing predicate
    `pg : BitVec 4` (`CPY`/`FCPY` merging immediate), element size `es`, and destination `zd`. -/
@[inline] def movprfxAllowsPred4 (mp : PendingMovprfx) (es : SveElemSize) (pg : BitVec 4)
    (zd : BitVec 5) : Bool :=
  zd == mp.zd &&
  match mp.pred with
  | none => true
  | some (es0, pg0) => es == es0 && pg == pg0.zeroExtend 4

/-- Architectural ARMv9 SVE `MOVPRFX` pairing validator (`movprfx_z_z` / `movprfx_z_p_z`).
    Returns `true` iff `inst` is a legal immediately-following target at `PC + 4` for `mp`:
    - Must be an SVE destructive binary/ternary instruction or a merging predicated unary
      instruction (excluding `MOVPRFX`, memory ops, compares, reductions, and constructive ops).
    - Destination register must equal `mp.zd`, and `mp.zd` must not alias any other source operand
      register (including `V`/`Z` register aliases).
    - For predicated `MOVPRFX (es0, pg0)`, the target must be predicated with the same governing
      predicate `pg0` and matching maximum element size `es0` (ignoring fixed 64-bit wide-vector
      operands). -/
def isValidMovprfxTarget (mp : PendingMovprfx) (inst : Instr) : Bool :=
  match inst with
  | .sve op =>
    match op with
    -- Group A: destructive vector inc/dec (unpredicated MOVPRFX only)
    | .incDecVec _ _ _ zdn _ _ => movprfxAllowsUnpred mp zdn
    | .incDecPVec _ _ _ _ zdn => movprfxAllowsUnpred mp zdn
    -- Group C: destructive integer ALU / bitwise / shifts / MLA / dot
    | .intBinImm _ _ zdn _ _ => movprfxAllowsUnpred mp zdn
    | .bitBinImm _ zdn _ _ => movprfxAllowsUnpred mp zdn
    | .intBinPred es _ pg zm zdn =>
      movprfxAllowsPred3 mp es pg zdn && zm != mp.zd
    | .intUnaryPred es _ zeroing pg zn zd =>
      !zeroing && movprfxAllowsPred3 mp es pg zd && zn != mp.zd
    | .intMlaPred es _ pg zn zm zda =>
      movprfxAllowsPred3 mp es pg zda && zn != mp.zd && zm != mp.zd
    | .intDotVec _ _ zn zm zda | .intDotIdx _ _ zn zm zda _ =>
      movprfxAllowsUnpred mp zda && zn != mp.zd && zm != mp.zd
    | .shiftImmPred es _ pg zdn _ =>
      movprfxAllowsPred3 mp es pg zdn
    | .shiftVecPred es _ pg zm zdn =>
      movprfxAllowsPred3 mp es pg zdn && zm != mp.zd
    | .shiftWide es _ (some pg) _ zm zd =>
      movprfxAllowsPred3 mp es pg zd && zm != mp.zd
    | .sraImm _ sraOp zn zd _ =>
      match sraOp with
      | .ssra | .usra | .srsra | .ursra =>
        movprfxAllowsUnpred mp zd && zn != mp.zd
      | _ => false
    -- Group D: merging moves and destructive permutes/inserts
    | .cpyImm es zeroing pg zd _ _ =>
      !zeroing && movprfxAllowsPred4 mp es pg zd
    | .cpyGpr es pg _ zd =>
      movprfxAllowsPred3 mp es pg zd
    | .cpySimd es pg vn zd =>
      movprfxAllowsPred3 mp es pg zd && vn != mp.zd
    | .extDes zdn zm _ =>
      movprfxAllowsUnpred mp zdn && zm != mp.zd
    | .splice _ false _ _ zm zd =>
      movprfxAllowsUnpred mp zd && zm != mp.zd
    | .insrGpr _ _ zdn =>
      movprfxAllowsUnpred mp zdn
    | .insrSimd _ vm zdn =>
      movprfxAllowsUnpred mp zdn && vm != mp.zd
    | .clastVec _ _ _ zm zdn =>
      movprfxAllowsUnpred mp zdn && zm != mp.zd
    -- Group E: SVE2 destructive MLA / pairwise / indexed / ternary / XAR
    | .sve2WideMla _ _ zn zm zda =>
      movprfxAllowsUnpred mp zda && zn != mp.zd && zm != mp.zd
    | .sve2Adalp es _ pg zn zda =>
      movprfxAllowsPred3 mp es pg zda && zn != mp.zd
    | .sve2Indexed _ idxOp zn zm zd _ =>
      match idxOp with
      | .mla | .mls
      | .smlalb | .smlalt | .umlalb | .umlalt
      | .smlslb | .smlslt | .umlslb | .umlslt
      | .sqdmlalb | .sqdmlalt | .sqdmlslb | .sqdmlslt
      | .sqrdmlah | .sqrdmlsh =>
        movprfxAllowsUnpred mp zd && zn != mp.zd && zm != mp.zd
      | _ => false
    | .sve2BitTernary _ zn zm zda =>
      movprfxAllowsUnpred mp zda && zn != mp.zd && zm != mp.zd
    | .sve2Xar _ zm zdn _ =>
      movprfxAllowsUnpred mp zdn && zm != mp.zd
    -- Group F: SVE destructive / merging floating-point
    | .fpBinPred es _ pg zm zdn =>
      movprfxAllowsPred3 mp es pg zdn && zm != mp.zd
    | .fpBinImmPred es _ pg zdn _ =>
      movprfxAllowsPred3 mp es pg zdn
    | .fpUnaryPred es fpOp pg zn zd =>
      let maxEs :=
        match fpOp with
        | .fcvt srcSz dstSz => maxElemSize srcSz dstSz
        | .intToFp _ intSz fpSz => maxElemSize intSz fpSz
        | .fpToInt _ fpSz intSz => maxElemSize fpSz intSz
        | .fabs | .fneg | .fsqrt => es
      movprfxAllowsPred3 mp maxEs pg zd && zn != mp.zd
    | .fpMlaPred es _ pg zn zm zda =>
      movprfxAllowsPred3 mp es pg zda && zn != mp.zd && zm != mp.zd
    | .fpMlaIdx _ idxOp zn zm zd _ =>
      match idxOp with
      | .fmla | .fmls => movprfxAllowsUnpred mp zd && zn != mp.zd && zm != mp.zd
      | .fmul => false
    | .fpCpyImm es pg zd _ =>
      movprfxAllowsPred4 mp es pg zd
    -- All other SVE ops (incl. MOVPRFX, memory ops, compares, reductions, constructive ops)
    | _ => false
  | _ => false

end Sve

/-- Execute one decoded ARMv9 SVE/SVE2 instruction (`SveInstr`) over architectural `CpuState`,
    gating baseline SVE instructions on `s.cpu.sve` (`FEAT_SVE`) and SVE2 instructions on
    `s.cpu.sve2Enabled` (`FEAT_SVE2`). -/
def execSveInst {OsExt VmExt : Type} [VmMeta VmExt] (op : SveInstr)
    (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  if !s.cpu.sve then
    s.setStatus (.Exception "unimplemented ISA feature: FEAT_SVE")
  else if op.isSve2 && !s.cpu.sve2 then
    s.setStatus (.Exception "unimplemented ISA feature: FEAT_SVE2")
  else
    match Sve.execMemOrCtrl? op s with
    | some s' => s'
    | none =>
      match Sve.execArith? op s with
      | some s' => s'
      | none =>
        match Sve.execFp? op s with
        | some s' => s'
        | none => s.setStatus (.Exception "unimplemented SVE instruction")

end Arm64
