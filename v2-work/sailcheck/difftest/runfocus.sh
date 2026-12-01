#!/bin/sh
# Targeted runs on the areas the group authors wrote from memory of the ASL (2026-11-30 list).
cd "$(dirname "$0")"
N=${N:-20000}
run() { out=$1; shift; python3 difftest.py run --space simd -n $N --seed ${SEED:-3} --out results/focus-$out.txt "$@" > /dev/null 2> results/focus-$out.log; }
run frecpe-frsqrte --ext simdScalar --vmode fp --mnemonics frecpe,frsqrte,frecpx
run frecps-frsqrts --ext simdScalar --vmode fp --mnemonics frecps,frsqrts
run fcvtxn-fabd-fmulx --ext simdScalar --vmode fp --mnemonics fcvtxn,fabd,fmulx,fcvtzs,fcvtzu,scvtf,ucvtf
run scalar-fp-all --ext simdScalar --vmode fp
run elem-fp --ext simdElem --vmode fp --mnemonics fmul,fmulx,fmla,fmls
run sm4 --ext cryptoSm --mnemonics sm4e,sm4ekey
run sm3 --ext cryptoSm --mnemonics sm3ss1,sm3tt1a,sm3tt1b,sm3tt2a,sm3tt2b,sm3partw1,sm3partw2
