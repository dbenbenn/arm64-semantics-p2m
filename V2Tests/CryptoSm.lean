/-
Tests for `Arm64.V2.cryptoSm` (`Definitions/Def_Arm64V2_CryptoSm.lean`).
Run from the repository root: `lake env lean V2Tests/CryptoSm.lean`. Every `#guard` must pass.

(a) Every word of `coverage/work/undecodable.hex` that LLVM 21's `llvm-objdump --mattr=+all`
    disassembles as an SM3/SM4 instruction (270 words) decodes, to the same mnemonic, and v1 rejects it.
(b) Known answers, run instruction word by instruction word through v2's `decode`/`execDecoded`
    on `Cpu.full` (the non-SM instructions go through v1's evaluator):
    - SM4 (GB/T 32907 appendix A, example 1): key schedule with 8 `SM4EKEY`, 32 rounds with 8 `SM4E`.
    - SM3 (GB/T 32905 appendix A, example 1): one compression of the padded "abc", with the
      instruction sequence of Linux's `arch/arm64/crypto/sm3-ce-core.S` (`sm3_ce_transform`).
(c) Decoder boundaries and capability gating.
-/
import Definitions.Def_Arm64V2_CryptoSm
import Definitions.Def_Arm64V2_Semantics

open Arm64 Arm64.V2

namespace CryptoSmTest

/-- Mnemonic of a decoded instruction, in LLVM's spelling. -/
def mnemonic : CryptoSm.Instr → String
  | .sm3partw1 .. => "sm3partw1"
  | .sm3partw2 .. => "sm3partw2"
  | .sm3ss1 .. => "sm3ss1"
  | .sm3tt op .. =>
    if op == 0#2 then "sm3tt1a" else if op == 1#2 then "sm3tt1b"
    else if op == 2#2 then "sm3tt2a" else "sm3tt2b"
  | .sm4e .. => "sm4e"
  | .sm4ekey .. => "sm4ekey"

/-! ## (a) Corpus words -/

/-- The SM3/SM4 words of `coverage/work/undecodable.hex`, with `llvm-objdump`'s mnemonic. -/
def corpus : List (BitVec 32 × String) :=
[
  (0xce78c800#32, "sm4ekey"), (0xce79c801#32, "sm4ekey"), (0xce7ac822#32, "sm4ekey"), (0xce7bc843#32, "sm4ekey"),
  (0xce7cc864#32, "sm4ekey"), (0xce7dc885#32, "sm4ekey"), (0xce7ec8a6#32, "sm4ekey"), (0xce7fc8c7#32, "sm4ekey"),
  (0xcec08700#32, "sm4e"), (0xcec08701#32, "sm4e"), (0xcec08702#32, "sm4e"), (0xcec08703#32, "sm4e"),
  (0xcec08720#32, "sm4e"), (0xcec08721#32, "sm4e"), (0xcec08722#32, "sm4e"), (0xcec08723#32, "sm4e"),
  (0xcec08740#32, "sm4e"), (0xcec08741#32, "sm4e"), (0xcec08742#32, "sm4e"), (0xcec08743#32, "sm4e"),
  (0xcec08760#32, "sm4e"), (0xcec08761#32, "sm4e"), (0xcec08762#32, "sm4e"), (0xcec08763#32, "sm4e"),
  (0xcec08780#32, "sm4e"), (0xcec08781#32, "sm4e"), (0xcec08782#32, "sm4e"), (0xcec08783#32, "sm4e"),
  (0xcec087a0#32, "sm4e"), (0xcec087a1#32, "sm4e"), (0xcec087a2#32, "sm4e"), (0xcec087a3#32, "sm4e"),
  (0xcec087c0#32, "sm4e"), (0xcec087c1#32, "sm4e"), (0xcec087c2#32, "sm4e"), (0xcec087c3#32, "sm4e"),
  (0xcec087e0#32, "sm4e"), (0xcec087e1#32, "sm4e"), (0xcec087e2#32, "sm4e"), (0xcec087e3#32, "sm4e"),
  (0xcec08704#32, "sm4e"), (0xcec08705#32, "sm4e"), (0xcec08706#32, "sm4e"), (0xcec08707#32, "sm4e"),
  (0xcec08724#32, "sm4e"), (0xcec08725#32, "sm4e"), (0xcec08726#32, "sm4e"), (0xcec08727#32, "sm4e"),
  (0xcec08744#32, "sm4e"), (0xcec08745#32, "sm4e"), (0xcec08746#32, "sm4e"), (0xcec08747#32, "sm4e"),
  (0xcec08764#32, "sm4e"), (0xcec08765#32, "sm4e"), (0xcec08766#32, "sm4e"), (0xcec08767#32, "sm4e"),
  (0xcec08784#32, "sm4e"), (0xcec08785#32, "sm4e"), (0xcec08786#32, "sm4e"), (0xcec08787#32, "sm4e"),
  (0xcec087a4#32, "sm4e"), (0xcec087a5#32, "sm4e"), (0xcec087a6#32, "sm4e"), (0xcec087a7#32, "sm4e"),
  (0xcec087c4#32, "sm4e"), (0xcec087c5#32, "sm4e"), (0xcec087c6#32, "sm4e"), (0xcec087c7#32, "sm4e"),
  (0xcec087e4#32, "sm4e"), (0xcec087e5#32, "sm4e"), (0xcec087e6#32, "sm4e"), (0xcec087e7#32, "sm4e"),
  (0xce515212#32, "sm3ss1"), (0xce538250#32, "sm3tt1a"), (0xce408a51#32, "sm3tt2a"), (0xce515612#32, "sm3ss1"),
  (0xce539250#32, "sm3tt1a"), (0xce409a51#32, "sm3tt2a"), (0xce515a12#32, "sm3ss1"), (0xce63c004#32, "sm3partw1"),
  (0xce53a250#32, "sm3tt1a"), (0xce40aa51#32, "sm3tt2a"), (0xce515e12#32, "sm3ss1"), (0xce78c724#32, "sm3partw2"),
  (0xce53b250#32, "sm3tt1a"), (0xce40ba51#32, "sm3tt2a"), (0xce418a51#32, "sm3tt2a"), (0xce419a51#32, "sm3tt2a"),
  (0xce64c020#32, "sm3partw1"), (0xce41aa51#32, "sm3tt2a"), (0xce78c720#32, "sm3partw2"), (0xce41ba51#32, "sm3tt2a"),
  (0xce428a51#32, "sm3tt2a"), (0xce429a51#32, "sm3tt2a"), (0xce60c041#32, "sm3partw1"), (0xce42aa51#32, "sm3tt2a"),
  (0xce78c721#32, "sm3partw2"), (0xce42ba51#32, "sm3tt2a"), (0xce438a51#32, "sm3tt2a"), (0xce439a51#32, "sm3tt2a"),
  (0xce61c062#32, "sm3partw1"), (0xce43aa51#32, "sm3tt2a"), (0xce78c722#32, "sm3partw2"), (0xce43ba51#32, "sm3tt2a"),
  (0xce538650#32, "sm3tt1b"), (0xce448e51#32, "sm3tt2b"), (0xce539650#32, "sm3tt1b"), (0xce449e51#32, "sm3tt2b"),
  (0xce62c083#32, "sm3partw1"), (0xce53a650#32, "sm3tt1b"), (0xce44ae51#32, "sm3tt2b"), (0xce78c723#32, "sm3partw2"),
  (0xce53b650#32, "sm3tt1b"), (0xce44be51#32, "sm3tt2b"), (0xce408e51#32, "sm3tt2b"), (0xce409e51#32, "sm3tt2b"),
  (0xce40ae51#32, "sm3tt2b"), (0xce40be51#32, "sm3tt2b"), (0xce418e51#32, "sm3tt2b"), (0xce419e51#32, "sm3tt2b"),
  (0xce41ae51#32, "sm3tt2b"), (0xce41be51#32, "sm3tt2b"), (0xce428e51#32, "sm3tt2b"), (0xce429e51#32, "sm3tt2b"),
  (0xce42ae51#32, "sm3tt2b"), (0xce42be51#32, "sm3tt2b"), (0xce438e51#32, "sm3tt2b"), (0xce439e51#32, "sm3tt2b"),
  (0xce43ae51#32, "sm3tt2b"), (0xce43be51#32, "sm3tt2b"), (0xcec08400#32, "sm4e"), (0xce76c6e4#32, "sm3partw2"),
  (0xce5418b7#32, "sm3ss1"), (0xce5682e5#32, "sm3tt1a"), (0xce408ae6#32, "sm3tt2a"), (0xce5518b7#32, "sm3ss1"),
  (0xce5692e5#32, "sm3tt1a"), (0xce409ae6#32, "sm3tt2a"), (0xce56a2e5#32, "sm3tt1a"), (0xce40aae6#32, "sm3tt2a"),
  (0xce56b2e5#32, "sm3tt1a"), (0xce40bae6#32, "sm3tt2a"), (0xce76c6e0#32, "sm3partw2"), (0xce418ae6#32, "sm3tt2a"),
  (0xce419ae6#32, "sm3tt2a"), (0xce41aae6#32, "sm3tt2a"), (0xce41bae6#32, "sm3tt2a"), (0xce76c6e1#32, "sm3partw2"),
  (0xce428ae6#32, "sm3tt2a"), (0xce429ae6#32, "sm3tt2a"), (0xce42aae6#32, "sm3tt2a"), (0xce42bae6#32, "sm3tt2a"),
  (0xce76c6e2#32, "sm3partw2"), (0xce438ae6#32, "sm3tt2a"), (0xce439ae6#32, "sm3tt2a"), (0xce43aae6#32, "sm3tt2a"),
  (0xce43bae6#32, "sm3tt2a"), (0xce76c6e3#32, "sm3partw2"), (0xce5686e5#32, "sm3tt1b"), (0xce448ee6#32, "sm3tt2b"),
  (0xce5696e5#32, "sm3tt1b"), (0xce449ee6#32, "sm3tt2b"), (0xce56a6e5#32, "sm3tt1b"), (0xce44aee6#32, "sm3tt2b"),
  (0xce56b6e5#32, "sm3tt1b"), (0xce44bee6#32, "sm3tt2b"), (0xce408ee6#32, "sm3tt2b"), (0xce409ee6#32, "sm3tt2b"),
  (0xce40aee6#32, "sm3tt2b"), (0xce40bee6#32, "sm3tt2b"), (0xce418ee6#32, "sm3tt2b"), (0xce419ee6#32, "sm3tt2b"),
  (0xce41aee6#32, "sm3tt2b"), (0xce41bee6#32, "sm3tt2b"), (0xce428ee6#32, "sm3tt2b"), (0xce429ee6#32, "sm3tt2b"),
  (0xce42aee6#32, "sm3tt2b"), (0xce42bee6#32, "sm3tt2b"), (0xce438ee6#32, "sm3tt2b"), (0xce439ee6#32, "sm3tt2b"),
  (0xce43aee6#32, "sm3tt2b"), (0xce43bee6#32, "sm3tt2b"), (0xce70c800#32, "sm4ekey"), (0xce71c801#32, "sm4ekey"),
  (0xce72c822#32, "sm4ekey"), (0xce73c843#32, "sm4ekey"), (0xce74c864#32, "sm4ekey"), (0xce75c885#32, "sm4ekey"),
  (0xce76c8a6#32, "sm4ekey"), (0xce77c8c7#32, "sm4ekey"), (0xce70c8e7#32, "sm4ekey"), (0xce71c8e6#32, "sm4ekey"),
  (0xce72c8c5#32, "sm4ekey"), (0xce73c8a4#32, "sm4ekey"), (0xce74c883#32, "sm4ekey"), (0xce75c862#32, "sm4ekey"),
  (0xce76c841#32, "sm4ekey"), (0xce77c820#32, "sm4ekey"), (0xcec08410#32, "sm4e"), (0xcec08430#32, "sm4e"),
  (0xcec08450#32, "sm4e"), (0xcec08470#32, "sm4e"), (0xcec08490#32, "sm4e"), (0xcec084b0#32, "sm4e"),
  (0xcec084d0#32, "sm4e"), (0xcec084f0#32, "sm4e"), (0xcec08411#32, "sm4e"), (0xcec08412#32, "sm4e"),
  (0xcec08413#32, "sm4e"), (0xcec08431#32, "sm4e"), (0xcec08432#32, "sm4e"), (0xcec08433#32, "sm4e"),
  (0xcec08451#32, "sm4e"), (0xcec08452#32, "sm4e"), (0xcec08453#32, "sm4e"), (0xcec08471#32, "sm4e"),
  (0xcec08472#32, "sm4e"), (0xcec08473#32, "sm4e"), (0xcec08491#32, "sm4e"), (0xcec08492#32, "sm4e"),
  (0xcec08493#32, "sm4e"), (0xcec084b1#32, "sm4e"), (0xcec084b2#32, "sm4e"), (0xcec084b3#32, "sm4e"),
  (0xcec084d1#32, "sm4e"), (0xcec084d2#32, "sm4e"), (0xcec084d3#32, "sm4e"), (0xcec084f1#32, "sm4e"),
  (0xcec084f2#32, "sm4e"), (0xcec084f3#32, "sm4e"), (0xcec08414#32, "sm4e"), (0xcec08415#32, "sm4e"),
  (0xcec08416#32, "sm4e"), (0xcec08417#32, "sm4e"), (0xcec08434#32, "sm4e"), (0xcec08435#32, "sm4e"),
  (0xcec08436#32, "sm4e"), (0xcec08437#32, "sm4e"), (0xcec08454#32, "sm4e"), (0xcec08455#32, "sm4e"),
  (0xcec08456#32, "sm4e"), (0xcec08457#32, "sm4e"), (0xcec08474#32, "sm4e"), (0xcec08475#32, "sm4e"),
  (0xcec08476#32, "sm4e"), (0xcec08477#32, "sm4e"), (0xcec08494#32, "sm4e"), (0xcec08495#32, "sm4e"),
  (0xcec08496#32, "sm4e"), (0xcec08497#32, "sm4e"), (0xcec084b4#32, "sm4e"), (0xcec084b5#32, "sm4e"),
  (0xcec084b6#32, "sm4e"), (0xcec084b7#32, "sm4e"), (0xcec084d4#32, "sm4e"), (0xcec084d5#32, "sm4e"),
  (0xcec084d6#32, "sm4e"), (0xcec084d7#32, "sm4e"), (0xcec084f4#32, "sm4e"), (0xcec084f5#32, "sm4e"),
  (0xcec084f6#32, "sm4e"), (0xcec084f7#32, "sm4e"), (0xcec08408#32, "sm4e"), (0xcec08428#32, "sm4e"),
  (0xcec08448#32, "sm4e"), (0xcec08468#32, "sm4e"), (0xcec08488#32, "sm4e"), (0xcec084a8#32, "sm4e"),
  (0xcec084c8#32, "sm4e"), (0xcec084e8#32, "sm4e")]
#guard corpus.length == 270
-- v1 rejects every one of them.
#guard corpus.all fun (w, _) => (Arm64.decode w).isNone
-- The extension decodes each to LLVM's mnemonic.
#guard corpus.all fun (w, m) => (CryptoSm.decode w).map mnemonic == some m
-- v2 with this extension decodes each.
#guard corpus.all fun (w, _) => (Arm64.V2.decode cryptoSm w).isSome

/-! ## Running instruction words -/

/-- Run instruction words in sequence through v2 decoding and execution on `cpu`; `none` if a word
does not decode. -/
def runWords (cpu : Cpu) (ws : List (BitVec 32)) (s : State) : Option State :=
  ws.foldlM (fun s w => (Arm64.V2.decode cryptoSm w).map fun d => execDecoded cpu {} d s) s

/-- A state with the given vector registers set. -/
def withV (vs : List (VReg × BitVec 128)) : State :=
  vs.foldl (fun s (r, v) => s.writeVReg128 r v) {}

def ofLanes := CryptoSm.ofLanes
def lane := CryptoSm.lane

/-! ## (b1) SM4, GB/T 32907 example 1 -/

def sm4Key : List (BitVec 32) := [0x01234567, 0x89abcdef, 0xfedcba98, 0x76543210]
def sm4Plain : List (BitVec 32) := [0x01234567, 0x89abcdef, 0xfedcba98, 0x76543210]
def sm4Cipher : List (BitVec 32) := [0x681edf34, 0xd206965e, 0x86b3e94f, 0x536e4246]
def sm4FK : List (BitVec 32) := [0xa3b1bac6, 0x56aa3350, 0x677d9197, 0xb27022dc]
/-- `CK_i`: byte `j` (most significant first) is `(4i + j) * 7 mod 256`. -/
def sm4CK (i : Nat) : BitVec 32 :=
  (List.range 4).foldl (fun acc j => (acc <<< 8) ||| BitVec.ofNat 32 (((4 * i + j) * 7) % 256)) 0

/-- Words `w0..w3` as a vector with `w0` in lane 0 (the layout after `ld1` + `rev32`). -/
def vec4 (ws : List (BitVec 32)) : BitVec 128 :=
  ofLanes (ws.getD 3 0) (ws.getD 2 0) (ws.getD 1 0) (ws.getD 0 0)

/-- `sm4ekey v(i+1).4s, v(i).4s, v(16+i).4s` for `i = 0..7`, then `sm4e v9.4s, v(i+1).4s` for
`i = 0..7` (assembled with LLVM 21 `llvm-mc`). -/
def sm4Prog : List (BitVec 32) :=
[
  0xce70c801#32, 0xce71c822#32, 0xce72c843#32, 0xce73c864#32, 0xce74c885#32, 0xce75c8a6#32, 0xce76c8c7#32, 0xce77c8e8#32,
  0xcec08429#32, 0xcec08449#32, 0xcec08469#32, 0xcec08489#32, 0xcec084a9#32, 0xcec084c9#32, 0xcec084e9#32, 0xcec08509#32]
def sm4Start : State :=
  withV ((0#5, vec4 (List.zipWith (· ^^^ ·) sm4Key sm4FK)) :: (9#5, vec4 sm4Plain) ::
    (List.range 8).map fun i =>
      (BitVec.ofNat 5 (16 + i), vec4 ((List.range 4).map fun j => sm4CK (4 * i + j))))

def sm4End : Option State := runWords (Cpu.full) sm4Prog sm4Start

-- Round keys rk0 = f12186f9 and rk31 = 9124a012 (GB/T 32907 appendix A).
#guard (sm4End.map fun s => lane (s.readVReg128 1#5) 0) == some 0xf12186f9#32
#guard (sm4End.map fun s => lane (s.readVReg128 8#5) 3) == some 0x9124a012#32
-- Ciphertext (X35, X34, X33, X32): lanes 3, 2, 1, 0 of v9.
#guard (sm4End.map fun s => (List.range 4).map fun i => lane (s.readVReg128 9#5) (3 - i))
  == some sm4Cipher
-- First round output X4 = 27fad345 (GB/T 32907 appendix A). `SM4E` puts it in lane 3 after its
-- first round, and the three later rounds shift it to lane 0, whatever their keys.
#guard lane (CryptoSm.sm4e (vec4 sm4Plain) (vec4 [0xf12186f9, 0, 0, 0])) 0 == 0x27fad345#32

/-! ## (b2) SM3, GB/T 32905 example 1: "abc" -/

/-- The padded one-block message "abc": `W0..W15`. -/
def sm3Msg : List (BitVec 32) :=
  [0x61626380, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x00000018]

def sm3IV : List (BitVec 32) :=
  [0x7380166f, 0x4914b2b9, 0x172442d7, 0xda8a0600, 0xa96f30bc, 0x163138aa, 0xe38dee4d, 0xb0fb0e4e]

def sm3Digest : List (BitVec 32) :=
  [0x66c7f0f4, 0x62eeedd9, 0xd1f2d46b, 0xdc10e4e2, 0x4167c487, 0x5cf2f7a2, 0x297da02b, 0x8f4ba8e0]

/-- One SM3 compression as in `sm3_ce_transform` (Linux `arch/arm64/crypto/sm3-ce-core.S`), from
after the state and message loads to the final `eor`s: `v8 = (D, C, B, A)`, `v9 = (H, G, F, E)`
(lane 0 first, as `ld1` + `rev64` + `ext #8` leave them), `v0..v3 = W0..W15`, `s13 = T0 = 79cc4519`,
`s14 = T16 <<< 16 = 9d8a7a87`. 407 instructions assembled with LLVM 21 `llvm-mc`: the `qround`
macro (`ext`, `sm3partw1`, `eor`, four `round`s of `sm3ss1`, `shl`/`sri` (`T <<< 1`), `sm3tt1a/b`,
`sm3tt2a/b`, then `sm3partw2`), 4 `qround a` and 12 `qround b`. -/
def sm3Prog : List (BitVec 32) :=
[
  0x4ea81d0f#32, 0x4ea91d30#32, 0x6e0d21ab#32, 0x6e026024#32, 0x6e016006#32, 0x6e034047#32, 0xce63c004#32, 0x6e211c0a#32,
  0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4a80a8#32, 0xce4088a9#32, 0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32,
  0xce4a90a8#32, 0xce4098a9#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4aa0a8#32, 0xce40a8a9#32, 0xce4c2505#32,
  0x4f21558b#32, 0x6f21458b#32, 0xce4ab0a8#32, 0xce40b8a9#32, 0xce66c4e4#32, 0x6e036040#32, 0x6e026026#32, 0x6e044067#32,
  0xce64c020#32, 0x6e221c2a#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4a80a8#32, 0xce4188a9#32, 0xce4c2505#32,
  0x4f21558b#32, 0x6f21458b#32, 0xce4a90a8#32, 0xce4198a9#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4aa0a8#32,
  0xce41a8a9#32, 0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4ab0a8#32, 0xce41b8a9#32, 0xce66c4e0#32, 0x6e046061#32,
  0x6e036046#32, 0x6e004087#32, 0xce60c041#32, 0x6e231c4a#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4a80a8#32,
  0xce4288a9#32, 0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4a90a8#32, 0xce4298a9#32, 0xce4b2505#32, 0x4f21556c#32,
  0x6f21456c#32, 0xce4aa0a8#32, 0xce42a8a9#32, 0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4ab0a8#32, 0xce42b8a9#32,
  0xce66c4e1#32, 0x6e006082#32, 0x6e046066#32, 0x6e014007#32, 0xce61c062#32, 0x6e241c6a#32, 0xce4b2505#32, 0x4f21556c#32,
  0x6f21456c#32, 0xce4a80a8#32, 0xce4388a9#32, 0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4a90a8#32, 0xce4398a9#32,
  0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4aa0a8#32, 0xce43a8a9#32, 0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32,
  0xce4ab0a8#32, 0xce43b8a9#32, 0xce66c4e2#32, 0x6e0e21cb#32, 0x6e016003#32, 0x6e006086#32, 0x6e024027#32, 0xce62c083#32,
  0x6e201c8a#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4a84a8#32, 0xce448ca9#32, 0xce4c2505#32, 0x4f21558b#32,
  0x6f21458b#32, 0xce4a94a8#32, 0xce449ca9#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4aa4a8#32, 0xce44aca9#32,
  0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4ab4a8#32, 0xce44bca9#32, 0xce66c4e3#32, 0x6e026024#32, 0x6e016006#32,
  0x6e034047#32, 0xce63c004#32, 0x6e211c0a#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4a84a8#32, 0xce408ca9#32,
  0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4a94a8#32, 0xce409ca9#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32,
  0xce4aa4a8#32, 0xce40aca9#32, 0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4ab4a8#32, 0xce40bca9#32, 0xce66c4e4#32,
  0x6e036040#32, 0x6e026026#32, 0x6e044067#32, 0xce64c020#32, 0x6e221c2a#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32,
  0xce4a84a8#32, 0xce418ca9#32, 0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4a94a8#32, 0xce419ca9#32, 0xce4b2505#32,
  0x4f21556c#32, 0x6f21456c#32, 0xce4aa4a8#32, 0xce41aca9#32, 0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4ab4a8#32,
  0xce41bca9#32, 0xce66c4e0#32, 0x6e046061#32, 0x6e036046#32, 0x6e004087#32, 0xce60c041#32, 0x6e231c4a#32, 0xce4b2505#32,
  0x4f21556c#32, 0x6f21456c#32, 0xce4a84a8#32, 0xce428ca9#32, 0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4a94a8#32,
  0xce429ca9#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4aa4a8#32, 0xce42aca9#32, 0xce4c2505#32, 0x4f21558b#32,
  0x6f21458b#32, 0xce4ab4a8#32, 0xce42bca9#32, 0xce66c4e1#32, 0x6e006082#32, 0x6e046066#32, 0x6e014007#32, 0xce61c062#32,
  0x6e241c6a#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4a84a8#32, 0xce438ca9#32, 0xce4c2505#32, 0x4f21558b#32,
  0x6f21458b#32, 0xce4a94a8#32, 0xce439ca9#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4aa4a8#32, 0xce43aca9#32,
  0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4ab4a8#32, 0xce43bca9#32, 0xce66c4e2#32, 0x6e016003#32, 0x6e006086#32,
  0x6e024027#32, 0xce62c083#32, 0x6e201c8a#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4a84a8#32, 0xce448ca9#32,
  0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4a94a8#32, 0xce449ca9#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32,
  0xce4aa4a8#32, 0xce44aca9#32, 0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4ab4a8#32, 0xce44bca9#32, 0xce66c4e3#32,
  0x6e026024#32, 0x6e016006#32, 0x6e034047#32, 0xce63c004#32, 0x6e211c0a#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32,
  0xce4a84a8#32, 0xce408ca9#32, 0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4a94a8#32, 0xce409ca9#32, 0xce4b2505#32,
  0x4f21556c#32, 0x6f21456c#32, 0xce4aa4a8#32, 0xce40aca9#32, 0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4ab4a8#32,
  0xce40bca9#32, 0xce66c4e4#32, 0x6e036040#32, 0x6e026026#32, 0x6e044067#32, 0xce64c020#32, 0x6e221c2a#32, 0xce4b2505#32,
  0x4f21556c#32, 0x6f21456c#32, 0xce4a84a8#32, 0xce418ca9#32, 0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4a94a8#32,
  0xce419ca9#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4aa4a8#32, 0xce41aca9#32, 0xce4c2505#32, 0x4f21558b#32,
  0x6f21458b#32, 0xce4ab4a8#32, 0xce41bca9#32, 0xce66c4e0#32, 0x6e046061#32, 0x6e036046#32, 0x6e004087#32, 0xce60c041#32,
  0x6e231c4a#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4a84a8#32, 0xce428ca9#32, 0xce4c2505#32, 0x4f21558b#32,
  0x6f21458b#32, 0xce4a94a8#32, 0xce429ca9#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4aa4a8#32, 0xce42aca9#32,
  0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4ab4a8#32, 0xce42bca9#32, 0xce66c4e1#32, 0x6e241c6a#32, 0xce4b2505#32,
  0x4f21556c#32, 0x6f21456c#32, 0xce4a84a8#32, 0xce438ca9#32, 0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4a94a8#32,
  0xce439ca9#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4aa4a8#32, 0xce43aca9#32, 0xce4c2505#32, 0x4f21558b#32,
  0x6f21458b#32, 0xce4ab4a8#32, 0xce43bca9#32, 0x6e201c8a#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4a84a8#32,
  0xce448ca9#32, 0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4a94a8#32, 0xce449ca9#32, 0xce4b2505#32, 0x4f21556c#32,
  0x6f21456c#32, 0xce4aa4a8#32, 0xce44aca9#32, 0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4ab4a8#32, 0xce44bca9#32,
  0x6e211c0a#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4a84a8#32, 0xce408ca9#32, 0xce4c2505#32, 0x4f21558b#32,
  0x6f21458b#32, 0xce4a94a8#32, 0xce409ca9#32, 0xce4b2505#32, 0x4f21556c#32, 0x6f21456c#32, 0xce4aa4a8#32, 0xce40aca9#32,
  0xce4c2505#32, 0x4f21558b#32, 0x6f21458b#32, 0xce4ab4a8#32, 0xce40bca9#32, 0x6e2f1d08#32, 0x6e301d29#32]
def sm3Start : State :=
  withV [(0#5, vec4 (sm3Msg.extract 0 4)), (1#5, vec4 (sm3Msg.extract 4 8)),
    (2#5, vec4 (sm3Msg.extract 8 12)), (3#5, vec4 (sm3Msg.extract 12 16)),
    (8#5, ofLanes (sm3IV.getD 0 0) (sm3IV.getD 1 0) (sm3IV.getD 2 0) (sm3IV.getD 3 0)),
    (9#5, ofLanes (sm3IV.getD 4 0) (sm3IV.getD 5 0) (sm3IV.getD 6 0) (sm3IV.getD 7 0)),
    (13#5, BitVec.setWidth 128 (0x79cc4519#32)), (14#5, BitVec.setWidth 128 (0x9d8a7a87#32))]

def sm3End : Option State := runWords (Cpu.full) sm3Prog sm3Start

#guard sm3Prog.length == 407
-- Digest A..H: lanes 3..0 of v8, then lanes 3..0 of v9.
#guard (sm3End.map fun s =>
    ((List.range 4).map fun i => lane (s.readVReg128 8#5) (3 - i)) ++
    ((List.range 4).map fun i => lane (s.readVReg128 9#5) (3 - i))) == some sm3Digest
-- The run went through every instruction: pc advanced 4 bytes per word, still running.
#guard (sm3End.map fun s => (s.pc, s.status == .Running)) == some (4 * 407, true)
#guard (sm4End.map fun s => (s.pc, s.status == .Running)) == some (4 * 16, true)

/-! ## (c) Decoder boundaries and gating -/

/-- v1's words in the same four classes (`SHA512H`, `SHA512H2`, `SHA512SU1`, `RAX1`, `EOR3`, `BCAX`,
`SHA512SU0`; `XAR` for good measure): v1 decodes them, the extension does not. -/
def v1Words : List (BitVec 32) :=
  [0xce628020#32, 0xce628420#32, 0xce628820#32, 0xce628c20#32, 0xce020c20#32, 0xce220c20#32,
   0xcec08020#32, 0xce820c20#32]
#guard v1Words.all fun w => (Arm64.decode w).isSome && (CryptoSm.decode w).isNone

/-- Unallocated encodings of the four classes: three-register SHA 512 with `O = 1, opcode = 11`;
four-register with `Op0 = 11`; two-register SHA 512 with opcode `10`, `11`. -/
def unallocated : List (BitVec 32) :=
  [0xce62cc20#32, 0xce620c20#32, 0xce624c20#32, 0xcec08820#32, 0xcec08c20#32]
#guard unallocated.all fun w => (Arm64.decode w).isNone && (CryptoSm.decode w).isNone

/-- Bits 23:22 = 01 of `11001110 xx ...` with `Rd = Rn = 0` and every value of bits 21..10: the
four-register class with `Op0 = 10, 11`, the three-register imm2 class (and bit 14 = 1 next to
it) and the three-register SHA 512 class. -/
def classA : List (BitVec 32) :=
  (List.range 4096).map fun k => 0xce400000#32 ||| (BitVec.ofNat 32 k <<< 10)
/-- `11001110 11000000 bits15..10 Rn Rd` with `Rd = Rn = 0`: the two-register SHA 512 class. -/
def classB : List (BitVec 32) :=
  (List.range 64).map fun k => 0xcec00000#32 ||| (BitVec.ofNat 32 k <<< 10)
def count (ws : List (BitVec 32)) (v1 ext : Bool) : Nat :=
  (ws.filter fun w => (Arm64.decode w).isSome == v1 && (CryptoSm.decode w).isSome == ext).length
-- No word is decoded by both.
#guard count classA true true == 0 && count classB true true == 0
-- Extension: SM3SS1 1024 (Rm x Ra), SM3TT* 512 (Rm x imm2 x opcode), SM3PARTW1/2 + SM4EKEY 96.
#guard count classA false true == 1024 + 512 + 96
-- v1: SHA512H/H2/SU1, RAX1, 4 x 32.
#guard count classA true false == 128
-- Neither: bit 14 = 1 next to the imm2 class (512), four-register Op0 = 11 (1024), SHA 512
-- three-register O = 1 opcode = 11 (32) and bits 13:12 != 00 (768).
#guard count classA false false == 512 + 1024 + 32 + 768
-- Two-register SHA 512: SHA512SU0 (v1), SM4E (here), 62 others neither.
#guard count classB true false == 1 && count classB false true == 1 && count classB false false == 62

-- Without `HWCAP_SM4` (bit 19) the SM4 program raises SIGILL at its first instruction;
-- without `HWCAP_SM3` (bit 18) the SM4 program still runs, and the SM3 one faults (its first SM3
-- instruction, `sm3partw1`, is the seventh word).
def noSm4 : Cpu := { Cpu.full with hwcap := BitVec.allOnes 64 &&& ~~~(1#64 <<< 19) }
def noSm3 : Cpu := { Cpu.full with hwcap := BitVec.allOnes 64 &&& ~~~(1#64 <<< 18) }
#guard ((runWords noSm4 (sm4Prog.take 1) sm4Start).map fun s => s.status == .Running) == some false
#guard ((runWords noSm3 sm4Prog sm4Start).map fun s => s.status == .Running) == some true
#guard ((runWords noSm3 (sm3Prog.take 7) sm3Start).map fun s => s.status == .Running) == some false

end CryptoSmTest
