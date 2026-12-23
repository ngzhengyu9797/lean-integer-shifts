#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
for module in Boxes Reciprocal Places Sparse Critical Positive Tail Threshold; do
  echo "Checking $module.lean"
  lean -DwarningAsError=true -o "$build/$module.olean" "$module.lean" | tee "$build/$module.log"
done
for theorem in recip_diverges finite_limit critical places_le_prime above universal_density_threshold; do
  grep -Fqx "'ShiftDensity.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/Threshold.log"
done
echo 'Passed all six axiom checks.'
