#!/bin/sh
# All Sail-oracle runs of RESULTS.md (Lean v2 vs Sail-ARM v9.4 under Isla, qemu as the third side).
# Each run: results/<name>.txt (report) and .json (counts); stderr in results/<name>.log.
cd "$(dirname "$0")"
MON=~/.claude/skills/monitor/section.py
run() { out=$1; shift; python3 difftest.py run --backends sail,qemu --reduce 6 --out results/$out.txt "$@" > /dev/null 2> results/$out.log; }
mon() { python3 $MON set arm-spec-check --phase "Groups compared=$1/6:running:$2" > /dev/null 2>&1; }
mon 0 'v1 sample'
run v1-validation --ext empty --spec v1 --base-only -n ${N_V1:-6000} --seed 21
mon 1 simdScalar
run simdScalar --ext simdScalar --space simd -n ${N:-10000} --seed 22
mon 2 simdElem
run simdElem --ext simdElem --space simd -n ${N:-10000} --seed 23
mon 3 simdLane
run simdLane --ext simdLane --space simd -n ${N_LANE:-4000} --seed 24
mon 4 cryptoSm
run cryptoSm --ext cryptoSm --space simd -n ${N:-10000} --seed 25
python3 sm4_sbox.py > results/sm4-sbox.txt 2> results/sm4-sbox.log
mon 5 'targeted FP'
F=${N_FOCUS:-5000}
run focus-frecpe-frsqrte --ext simdScalar --space simd --vmode fp --mnemonics frecpe,frsqrte,frecpx -n $F --seed 31
run focus-frecps-frsqrts --ext simdScalar --space simd --vmode fp --mnemonics frecps,frsqrts -n $F --seed 32
run focus-fcvtxn-fabd-fmulx --ext simdScalar --space simd --vmode fp --mnemonics fcvtxn,fabd,fmulx,fcvtzs,fcvtzu,scvtf,ucvtf -n $F --seed 33
run focus-scalar-fp-all --ext simdScalar --space simd --vmode fp -n $F --seed 34
run focus-elem-fp --ext simdElem --space simd --vmode fp --mnemonics fmul,fmulx,fmla,fmls -n $F --seed 35
run focus-sm4 --ext cryptoSm --space simd --mnemonics sm4e,sm4ekey -n $F --seed 36
run focus-sm3 --ext cryptoSm --space simd --mnemonics sm3ss1,sm3tt1a,sm3tt1b,sm3tt2a,sm3tt2b,sm3partw1,sm3partw2 -n $F --seed 37
run focus-sqrdml --ext simdElem --space simd --mnemonics sqrdmlah,sqrdmlsh,sqrdmulh,sqdmulh -n $F --seed 38

run simdLane-2 --ext simdLane --space simd -n ${N_LANE:-4000} --seed 41
run isa --ext isa --space simd -n ${N_ISA:-8000} --seed 42
python3 $MON set arm-spec-check --phase "Groups compared=6/6:done:all runs finished" > /dev/null 2>&1
