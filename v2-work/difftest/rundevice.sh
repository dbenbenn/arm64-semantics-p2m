#!/bin/sh
# The whole suite natively on a real device over adb (ADB_SERIAL set): the four groups, the combined
# isa, the v1 classes, and the targeted runs of runfocus.sh. Reports results/device-*.txt.
cd "$(dirname "$0")"
NAME=${NAME:-device}   # results/$NAME-*.txt; the Pixel 11 runs of 2026-12-01 used the default
N=${N:-20000}
S=~/.claude/skills/monitor/section.py
i=0
run() { out=$1; shift; i=$((i+1)); python3 $S set $NAME-difftest --title "v2 suite on real hardware: $NAME" --state running --phase "Runs=$((i-1))/13:running:$out" >/dev/null
  python3 difftest.py run -n $N --backends device --out results/$NAME-$out.txt "$@" > /dev/null 2> results/$NAME-$out.log
  python3 $S set $NAME-difftest --note "last: $out: $(grep -m1 '^## device' results/$NAME-$out.txt)" >/dev/null; }
for g in simdScalar simdElem simdLane cryptoSm; do run $g --ext $g --space simd --seed 1; done
run isa --ext isa --space simd --seed 1
run v1 --ext empty --spec v1 --base-only --seed 2
run focus-frecpe-frsqrte --ext simdScalar --space simd --seed 3 --vmode fp --mnemonics frecpe,frsqrte,frecpx
run focus-frecps-frsqrts --ext simdScalar --space simd --seed 3 --vmode fp --mnemonics frecps,frsqrts
run focus-fcvtxn-fabd-fmulx --ext simdScalar --space simd --seed 3 --vmode fp --mnemonics fcvtxn,fabd,fmulx,fcvtzs,fcvtzu,scvtf,ucvtf
run focus-scalar-fp-all --ext simdScalar --space simd --seed 3 --vmode fp
run focus-elem-fp --ext simdElem --space simd --seed 3 --vmode fp --mnemonics fmul,fmulx,fmla,fmls
run focus-sm4 --ext cryptoSm --space simd --seed 3 --mnemonics sm4e,sm4ekey
run focus-sm3 --ext cryptoSm --space simd --seed 3 --mnemonics sm3ss1,sm3tt1a,sm3tt1b,sm3tt2a,sm3tt2b,sm3partw1,sm3partw2
python3 $S set $NAME-difftest --title "v2 suite on real hardware: $NAME" --state done --phase "Runs=13/13:done" >/dev/null
