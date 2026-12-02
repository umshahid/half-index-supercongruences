#!/bin/bash
# Rebuilds HalfIndex.lean and Axioms.lean from src/parts, compiles them, and refreshes
# axioms.log. Run from anywhere:
#   bash src/build.sh
# Needs elan (https://lean-lang.org/install/) and, once, `lake exe cache get`.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
export PATH="$HOME/.elan/bin:$PATH"

for p in 00_header 10_core_a 11_core_b 12_core_c 13_helpers 20_general_tower \
    30_general_gamma 40_general_integrality 50_main 60_instances; do
  cat "src/parts/$p.lean"
done > HalfIndex.lean
{ echo "import HalfIndex"; cat src/parts/70_axioms.lean; } > Axioms.lean

lake build
lake env lean Axioms.lean > axioms.log
echo "lines=$(wc -l < HalfIndex.lean) theorems=$(wc -l < axioms.log)" \
  "nonstandard=$(grep -c -v -F '[propext, Classical.choice, Quot.sound]' axioms.log || true)"
