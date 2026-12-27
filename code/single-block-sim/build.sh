#!/usr/bin/env bash
# Build the single-block RM(1,7)^nu calibration simulator against the official
# HQC specification version 5.1 reference C implementation.
#
# Usage:
#   HQC_REF_SRC=/path/to/hqc-v5.1/src ./build.sh
set -euo pipefail

if [[ -z "${HQC_REF_SRC:-}" ]]; then
  echo "Error: set HQC_REF_SRC to the src/ directory of the HQC v5.1 reference package." >&2
  echo "Example: HQC_REF_SRC=/path/to/hqc/src ./build.sh" >&2
  exit 1
fi

CC="${CC:-cc}"
CXX="${CXX:-c++}"

for lv in 1 3 5; do
  INC=(-I"$HQC_REF_SRC/ref" -I"$HQC_REF_SRC/common" -I"$HQC_REF_SRC/ref/hqc-$lv" -I"$HQC_REF_SRC/common/hqc-$lv")
  mkdir -p "obj$lv"
  for f in code reed_muller reed_solomon gf crypto_memset; do
    src="$HQC_REF_SRC/common/$f.c"
    [[ -f "$src" ]] || src="$HQC_REF_SRC/ref/$f.c"
    "$CC" -O2 -c "$src" "${INC[@]}" -o "obj$lv/$f.o"
  done
  "$CXX" -O2 -std=c++17 -pthread calibgen.cpp "obj$lv"/*.o "${INC[@]}" -o "calibgen$lv"
  echo "Built calibgen$lv"
done
