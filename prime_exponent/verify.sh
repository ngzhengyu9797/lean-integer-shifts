#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
for module in Sampling Mass Concentration Curves Gap Events Low Blocks Balance Window Expected PrimeDelay Paths Streams Hitting CubeRoot Grid Coupons Increment MomentStep Moments Bridge Scale Witness Sharpness FloorCost FloorSum EarlyDelay PrimeUpper ClosePair PrimeTests TiltStep TiltBounds BandLower Detect Geometry GapTail Budget Focus Isolate PrimePeak PrimeCriterion LogLower BandGrowth LogWeight LogDelay Exponent Arithmetic; do
  echo "Checking $module.lean"
  lean -DwarningAsError=true -o "$build/$module.olean" "$module.lean" | tee "$build/$module.log"
done
for theorem in deviation mu_gap middle_sum cube_root_delay prime_admissible delay_identity expected_integral finite_and_limit cube_root_theorem prime_cube_root_theorem; do
  grep -Fqx "'Delay.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/CubeRoot.log"
done
for theorem in grid_admissible grid_cube_root_theorem; do
  grep -Fqx "'Delay.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/Grid.log"
done
for theorem in av_crt inc_stats second_lo fourth_hi delay_from_excess scaled_excess scale_witness pair_summable pair_lower pair_bounds no_smaller_power sharp_delay; do
  grep -Fqx "'Delay.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/Sharpness.log"
done
for theorem in middle_floor early_sum early_delay refined_upper prime_refined_upper subcritical close_excess prime_lower prime_integral_bounds prime_obstruction; do
  grep -Fqx "'Delay.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/PrimeTests.log"
done
for theorem in exp_floor exp_ceiling band_excess detect_raw geometry test_budget compete_cost isolated_delay second_spec band_peak peak_band prime_delay_iff; do
  grep -Fqx "'Delay.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/PrimeCriterion.log"
done
for theorem in gap_tail peak_qualified moderate_excess lower_log band_polynomial trial_log qualified_cost reward_lower reward_split exponent_ceiling exponent_criterion primePenalty_eq optimal_exponent_iff no_power_saving_iff; do
  grep -Fqx "'Delay.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/Arithmetic.log"
done
echo 'Passed all 60 axiom checks.'
