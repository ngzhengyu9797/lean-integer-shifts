#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
for module in Sampling Mass Concentration Curves Gap Events Low Blocks Balance Window Expected PrimeDelay Paths Streams Hitting CubeRoot Grid Coupons Increment MomentStep Moments Bridge Scale Witness Sharpness FloorCost FloorSum EarlyDelay PrimeUpper ClosePair PrimeTests TiltStep TiltBounds BandLower Detect Geometry GapTail Budget Focus Isolate PrimePeak PrimeCriterion LogLower BandGrowth LogWeight LogDelay Exponent Arithmetic Barrier FastLag Vanishing PrimeScale SummableTail ExpBlocks Separation LagExp ExpUpper Collision ExpLower PrimeDecay DecayRate IntervalCost JointCov JointHit JointTilt JointMoment ClassOrder AlternatingGap RelativeGap PairGeometry OneTilt OneRate SingleCompetitor CompetitorSum DelayEnvelope CloseUpper CloseLog Observation CrossingLimit ThresholdGap CenteredThresholds MomentInputs ScaledMoment MomentLimits TiltBox BoxLower ExactRates IntervalRigidity LengthUpper NecessaryLength LengthMoments OptimalLengths OffsetProfile OffsetTilt OffsetUpper OffsetLower OffsetRates RatioCell RatioUpper RatioMoments RatioLower RatioLaw RatioRates LongProfile LongBounds LongMoments LongRate LongUniform BoundaryWitness BoundarySmall BoundaryTilt BoundaryRate BoundaryPair BoundaryTransition BoundaryJump EndpointSwap EndpointVisits EndpointPairs EndpointEvent EndpointBounds EndpointLog EndpointScale EndpointRate TransitionSwap TransitionCount TransitionMoment TransitionLocal TransitionWitness TransitionScale TransitionLimits TransitionRate RootSelect RootUniform RootBinomial RootEdges RootMoment RootUpper RootCost RootTilt RootActive RootQuota RootFill RootLower RootFinite RootCompare RootLogs RootWindow RootBounded RootOffset RootNear RootPairs RootRatios RootGlobal RootRate PrefVisits PrefFinite PrefCompare PrefLimit PrefSwap PrefSum PrefRecurrence PrefRoot PrefError PrefStep PrefPotential PrefScale PrefAvoid PrefRate SecondSaddle SecondLength SecondBounds SecondCore SecondRate SecondCriterion; do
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
for theorem in floor_large tiny_deviation tiny_middle fast_lag fast_delay prime_fast first_prime_vanishing step_lower ratio_cube necessary_scale saving_from_scale fiori_barrier fiori_vanishing; do
  grep -Fqx "'Delay.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/PrimeScale.log"
done
for theorem in six_hits mix_tail many_tail coarse_exp small_exp full_exp after_bound lag_exp scaled_late decay_upper finish_distinct second_collision birthday_lower decay_lower grid_floor barrier_deep prime_decay sharp_log_decay first_decay log_decay_rate fiori_decay; do
  grep -Fqx "'Delay.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/DecayRate.log"
done
for theorem in tilt_floor tilt_two tilt_limit cost_lower cost_two optimum_bounds optimum_limit; do
  grep -Fqx "'Delay.Profile.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/IntervalCost.log"
done
grep -Fqx "'Delay.Joint.covariance' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/JointMoment.log"
for theorem in D_lip R_error tilted_error log_error pair_formula centered_step centered_error logMGF_eq joint_mgf; do
  grep -Fqx "'Delay.Joint.Model.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/JointMoment.log"
done
for theorem in law_order mean_eq err_order tail_start tail_step alternating_gap alternating_series moment_bound first_bound relative_gap corrected_gap; do
  grep -Fqx "'Delay.Relative.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/RelativeGap.log"
done
for theorem in pair_diff meanScore_eq relative_mean_gap; do
  grep -Fqx "'Delay.Joint.Model.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/RelativeGap.log"
done
for theorem in collision_anti diagonal collision_profile interval_gain multiple_gain markov_step pair_log_bound moment_step gap_error logZ_bound rate_limit exponent_bound rate_arithmetic uniform_bound single_competitor single_multiple eventual_single; do
  grep -Fqx "'Delay.Joint.Model.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/SingleCompetitor.log"
done
for theorem in speed_eq count_bound near_sum lag_cover lag_bound time_sum all_times coprime_near local_of_single scale_eq local_rate delay_envelope separated_far prime_envelope distant_dominates absorb_cube quota_ratio close_scale eventually_deep eventually_absorb coefficient_limit eventually_rate eventual_envelope close_upper product_lower log_control liminf_from_upper close_liminf; do
  grep -Fqx "'Delay.SharpSum.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/CloseLog.log"
done
for theorem in increment loss_bound exists_crossing crossing_spec delta_pos width_pos tick_spec Regime.delta_zero Regime.fits_short Regime.sparse Regime.scale_grows Regime.width_grows Regime.tick_limit Regime.overshoot_limit short_factor product_factor pair_identity squeeze_gap Regime.pair_limit Regime.gap_limit threshold_eq centered_limits short_thresholds product_thresholds box_waiting box_delay two_lengths; do
  grep -Fqx "'Delay.Observation.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/CenteredThresholds.log"
done
for theorem in quad_err Regime.quad_limit Regime.lin_limit short_collisions product_collisions logRate_exact scaled_error error_zero moment_limit short_limit product_limit joint_limits pointwise_box tilted_box side_small box_lower choose_box delay_lower sandwiches rate_squeeze exact_rates; do
  grep -Fqx "'Delay.Observation.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/ExactRates.log"
done
for theorem in Profile.early_tilt Profile.late_tilt Profile.rigidity SharpSum.profile_local Observation.profile_upper Observation.tight_tilt Observation.optimal_shape Observation.early_collisions Observation.Shape.limits Observation.shape_optimal Observation.overrun_eq Observation.optimal_lengths Observation.minus_quota Observation.plus_constant Observation.sum_fails; do
  grep -Fqx "'Delay.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/OptimalLengths.log"
done
for theorem in Observation.clipped_gap Observation.mass_difference Joint.Model.free_log Joint.Model.free_exponent Joint.Model.free_bound Observation.Band.gain Observation.Band.local_bound Observation.beta_limit Observation.coeff_limit Observation.offset_upper Observation.Band.collisions Observation.offset_moments Observation.scaled_box Observation.offset_lower Observation.band_rate Observation.profile_cases Observation.offset_rate Observation.floor_offset Observation.fixed_displacement Observation.sum_rate; do
  grep -Fqx "'Delay.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/OffsetRates.log"
done
for theorem in Cell.bounds mass_cell corner Window.diff Limits.windows Limits.mass_lim Window.gain Window.local_bound Limits.exponent_id Limits.net_lim Limits.far Limits.upper Window.collisions Limits.inputs Limits.thresholds Limits.moments Limits.box_bound Limits.lower Limits.rate tracking all_ratios interior integer_offset convergence_iff interior_formula integer_formula rounded_offset integer_floor; do
  grep -Fqx "'Delay.Observation.Ratio.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/RatioRates.log"
done
for theorem in Profile.mass_gap_upper Profile.floor_pair Profile.contrast_bounds Profile.tilt_contrast Observation.mass_sandwich Observation.both_bound Observation.Long.fits Observation.Long.mass_lim Observation.Long.contrast_lim Observation.Long.tilt_lim Observation.long_collisions Observation.Long.both_lim Observation.Long.inputs Observation.Long.moments Observation.Long.upper Observation.Long.lower Observation.Long.sandwich Observation.Long.rate Observation.unbounded_interval Observation.range_regime Observation.uniform_of_long Observation.uniform_long Observation.all_long_lengths Observation.long_interval_rate; do
  grep -Fqx "'Delay.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/LongUniform.log"
done
for theorem in three_power quota_three pool_path witness lag_small small_total log_margin small_upper linear_scale gain_bounds base_limit base_le local_estimate far uniform_upper witness_range boundary_bounds boundary_rate fill pair_path pair_lower log_scale fraction_limit pair_log sublinear sublinear_iff next_length one_letter_jump; do
  grep -Fqx "'Delay.Observation.Boundary.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/BoundaryJump.log"
done
for theorem in swap_draw comparison count_hits lower_hit upper_hit level_step local_eq occupation visits Room.rates two_hits remove_pair survival event_prob event_lag at_level small_cost lag_upper finite_upper finite_lower no_pair_log cost_lower cost_upper squeeze_cost split width_formula low_eq high_eq factors room height_limit small_scale normalized endpoint_rate endpoint_explicit; do
  grep -Fqx "'Delay.Observation.Endpoint.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/EndpointRate.log"
done
for theorem in back keep mass_nn exchange count supported lower upper step no_new keep_old no_new_right residue_count nonneg band moved negative_pair positive_pair increment negative_step positive_step negative_bound joint_bound contest local_bound extra_event shifted finite_shift gap_pos len_eq lo_eq hi_eq cost_id Near.length Near.coefficients Near.fits Near.gains log_cost log_upper Near.bound_limit Near.above Near.far Near.below near_rate subgap_explicit fixed_rate tilt_identity best_tilt profile_scale; do
  grep -Fqx "'Delay.Observation.Transition.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/TransitionRate.log"
done
for theorem in mono plus scale insert_avg const combine fresh both eq_point decompose level_mass point_bound draw_lower level_avg bin_step mode point_mode bin_floor increasing added single marginal untouched two_new mg_nn force neg_exact pos_step sandwich mg_upper range_cover subset_upper contest_upper log_floor lower_mg base_eq base_gt cost_eq effect moved_lower tilt_split win parts active_cover res_active active_step active_mgf centered cut stable pass fill linked join cutoff trim quota_lower center lower_delay energy_bounds upper_delay logs choose_loss Window.density Window.fraction Window.room Window.control Window.grows Window.negligible Window.estimates Window.bounded offset_id tiny shape_bound Window.comp transition; do
  grep -Fqx "'Delay.Observation.RootLaw.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/RootNear.log"
done
for theorem in short_pairs short_id pairs_mass pair_id normalized_id transfer long_rate cell_rate limit_rate global_rate pair_count_law square_root_law offset_limit; do
  grep -Fqx "'Delay.Observation.RootLaw.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/RootRate.log"
done
grep -Fqx "'Delay.Observation.Prefactor.fresh' depends on axioms: [propext, Quot.sound]" "$build/PrefRate.log"
for theorem in share_nn uniform eventually_beyond level_limit share_limit necessary at_time finite endpoint_bounds compare coefficients negligible ratio_bounds endpoint_prefactor exchange total in_band sum_band band_card band_sum sub unused_iff contained unused_card recurrence root_spec contract one_error ratio_step step log_mix phi_alt tangent initial stay_bounds cost_step iterate avoidance small_terms clear_limit positive certified saddle_prefactor; do
  grep -Fqx "'Delay.Observation.Prefactor.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/PrefRate.log"
done
for theorem in saddle_log log_remainder square_error rounding inverse_square length_bounds root_shift saddle_error expansion gap_id scale_width remainder_bounds scaled_core density_pos density_cost residual_limit decomposition second_order leading_ratio twoTerm_pos log_ratio small_remainder_iff relative_iff overestimate; do
  grep -Fqx "'Delay.Observation.SecondOrder.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/SecondCriterion.log"
done
echo 'Passed all 574 axiom checks.'
