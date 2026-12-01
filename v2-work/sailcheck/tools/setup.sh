#!/bin/sh
# Rebuild the Sail-ARM oracle from scratch (downloads into dl/, which git ignores).
#   isla            rems-project/isla        e9b5d94 (2026-09-23) + patches/isla-real-bigint.patch + patches/real.rs
#   isla-snapshots  rems-project/isla-snapshots, armv9p4.ir.gz of 9591cbb (2024-12-09; sail-arm 111345b)
#   sail-arm        rems-project/sail-arm 111345b (source of that snapshot; for reading only)
set -e
cd "$(dirname "$0")/.."
mkdir -p dl/src dl/ir
cd dl/src
[ -d isla ] || git clone https://github.com/rems-project/isla
(cd isla && git checkout -q e9b5d94 && git apply ../../../patches/isla-real-bigint.patch && cp ../../../patches/real.rs isla-lib/src/primop/real.rs)
[ -d isla-snapshots ] || git clone https://github.com/rems-project/isla-snapshots
[ -d sail-arm ] || (git clone --filter=blob:none --no-checkout https://github.com/rems-project/sail-arm && cd sail-arm && git checkout -q 111345b)
[ -d ../x ] || { curl -sL -o ../ISA_A64_xml_A_profile-2026-09.tar.gz https://developer.arm.com/-/cdn-downloads/permalink/Exploration-Tools-A64-ISA/ISA_A64/ISA_A64_xml_A_profile-2026-09.tar.gz && mkdir -p ../x && tar -xzf ../ISA_A64_xml_A_profile-2026-09.tar.gz -C ../x; }   # Arm's ASL, for tools/asl.py and asl-compare/
cd ../..
gunzip -c dl/src/isla-snapshots/armv9p4.ir.gz > dl/ir/armv9p4.ir
python3 tools/patch_ir.py dl/ir/armv9p4.ir dl/ir/armv9p4-v128.ir
cd runner && nix-shell -p cargo rustc z3 pkg-config gmp clang llvmPackages.libclang --run 'cargo build --release'
