/-
Audit helper (not a definition bundle): for each hex instruction word on stdin, print
`word <TAB> D|N <TAB> reqs <TAB> exec-status <TAB> repr(decode w) <TAB> proposed-reqs`, where `reqs` are the Linux
capability bits `Arm64.V2.baseReqs` assigns, `proposed-reqs` those of
`v2-work/BaseReqs.proposed.lean` (via its generated copy `V2Tests/BaseReqsProposedCopy.lean`) and `exec-status` is v1's `execInstWithSvc` result on
the default state (`ok`, or the exception message). Used by `v2-work/BaseReqs.proposed.lean`'s audit.
-/
import Definitions.Def_Arm64V2_BaseReqs
import V2Tests.BaseReqsProposedCopy

open Arm64 Arm64.V2

def hwcapNames : List (String × HwcapBit) := [
  ("FP", Hwcap.FP), ("ASIMD", Hwcap.ASIMD), ("AES", Hwcap.AES), ("PMULL", Hwcap.PMULL),
  ("SHA1", Hwcap.SHA1), ("SHA2", Hwcap.SHA2), ("CRC32", Hwcap.CRC32), ("ATOMICS", Hwcap.ATOMICS),
  ("FPHP", Hwcap.FPHP), ("ASIMDHP", Hwcap.ASIMDHP), ("CPUID", Hwcap.CPUID),
  ("ASIMDRDM", Hwcap.ASIMDRDM), ("JSCVT", Hwcap.JSCVT), ("FCMA", Hwcap.FCMA),
  ("LRCPC", Hwcap.LRCPC), ("DCPOP", Hwcap.DCPOP), ("SHA3", Hwcap.SHA3), ("SM3", Hwcap.SM3),
  ("SM4", Hwcap.SM4), ("ASIMDDP", Hwcap.ASIMDDP), ("SHA512", Hwcap.SHA512), ("SVE", Hwcap.SVE),
  ("ASIMDFHM", Hwcap.ASIMDFHM), ("DIT", Hwcap.DIT), ("ILRCPC", Hwcap.ILRCPC),
  ("FLAGM", Hwcap.FLAGM), ("SSBS", Hwcap.SSBS), ("SB", Hwcap.SB), ("DCPODP", Hwcap.DCPODP),
  ("SVE2", Hwcap.SVE2), ("FLAGM2", Hwcap.FLAGM2), ("FRINT", Hwcap.FRINT), ("I8MM", Hwcap.I8MM),
  ("BF16", Hwcap.BF16), ("RNG", Hwcap.RNG), ("MTE", Hwcap.MTE), ("SME", Hwcap.SME),
  ("CSSC", Hwcap.CSSC), ("MOPS", Hwcap.MOPS), ("HBC", Hwcap.HBC)]

def bitName (b : HwcapBit) : String :=
  match hwcapNames.find? (fun p => p.2 == b) with
  | some p => p.1
  | none =>
    if b == Arm64.V2.Proposed.hwcapFPRCVT then "FPRCVT"
    else if b == Arm64.V2.Proposed.hwcap2FAMINMAX then "FAMINMAX"
    else if b == Arm64.V2.Proposed.hwcap2F8CVT then "F8CVT"
    else toString "?" ++ toString b.bit.val

def parseHex (s : String) : Option Nat :=
  s.trimAscii.toString.foldl (fun acc c => acc.bind fun a =>
    if '0' ≤ c && c ≤ '9' then some (a * 16 + (c.toNat - '0'.toNat))
    else if 'a' ≤ c && c ≤ 'f' then some (a * 16 + (c.toNat - 'a'.toNat + 10))
    else if 'A' ≤ c && c ≤ 'F' then some (a * 16 + (c.toNat - 'A'.toNat + 10))
    else none) (some 0)

def statusStr (s : State) : String :=
  match s.status with
  | .Running => "ok"
  | .Exception m => toString "EXC:" ++ m
  | _ => "other"

def processLine (out : IO.FS.Stream) (line : String) : IO Unit := do
  let t := line.trimAscii.toString
  if t.isEmpty then return
  match parseHex t with
  | none => out.putStrLn (t ++ "\tBADHEX")
  | some n =>
    let w : BitVec 32 := BitVec.ofNat 32 n
    match Arm64.decode w with
    | none => out.putStrLn (t ++ "\tN")
    | some i =>
      let reqs := (baseReqs i).map bitName
      let reqStr := if reqs.isEmpty then "-" else ",".intercalate reqs
      let preqs := (Arm64.V2.Proposed.baseReqs i).map bitName
      let preqStr := if preqs.isEmpty then "-" else ",".intercalate preqs
      let st := statusStr (execInstWithSvc noSyscalls i default)
      let r := (reprStr i).replace "\n" " "
      out.putStrLn (t ++ "\tD\t" ++ reqStr ++ "\t" ++ st ++ "\t" ++ r ++ "\t" ++ preqStr)

partial def loop (inp out : IO.FS.Stream) : IO Unit := do
  let line ← inp.getLine
  if line.isEmpty then return
  processLine out line
  loop inp out

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
