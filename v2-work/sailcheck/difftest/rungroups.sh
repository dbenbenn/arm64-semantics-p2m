#!/bin/sh
# Broad run of every v2 group: sample the AdvSIMD/FP/crypto/ld-st spaces, keep the words the group
# decodes (v1 rejects), stratify over instruction forms.
cd "$(dirname "$0")"
N=${N:-20000}
for g in ${DT_GROUPS:-simdScalar simdElem simdLane cryptoSm}; do
  python3 difftest.py run --ext $g --space simd -n $N --seed ${SEED:-1} --out results/$g.txt > /dev/null 2> results/$g.log
done
