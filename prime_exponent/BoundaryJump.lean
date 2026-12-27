import BoundaryTransition
open Real Filter Topology
noncomputable section
namespace Delay.Observation.Boundary
variable {a : ℕ → ℕ}

lemma next_length (r : Regime a) :
    Tendsto (fun i => lengthRatio (a i) (secondPrime (a i)+1)) atTop (𝓝 1) := by
  have hi : Tendsto (fun i => 1/(leastPrime (a i):ℝ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r.inv_quota
    · exact Eventually.of_forall fun _ => by positivity
    filter_upwards with i
    have hq := split_big (least_spec (a i))
    exact one_div_le_one_div_of_le (by unfold quota; positivity)
      (by unfold quota; exact_mod_cast (by omega : 2^(a i) ≤ leastPrime (a i)))
  have h := r.ratio.add hi
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with i
  simp only [lengthRatio,Nat.cast_add,Nat.cast_one,add_div]

/-- Adding the single letter p to [0,p) increases the expected delay by
at least an exponential factor on the quota scale. -/
theorem one_letter_jump (r : Regime a) :
    ∀ᶠ i in atTop, 0 < primeMean (a i) (secondPrime (a i)) ∧
      exp ((quota (a i):ℝ)/(6*10^10))*primeMean (a i) (secondPrime (a i)) <
        primeMean (a i) (secondPrime (a i)+1) := by
  have hp : Tendsto (fun i => lengthRatio (a i) (secondPrime (a i))) atTop (𝓝 1) := r.ratio
  have hs := sublinear r (L:=fun i => secondPrime (a i)+1) (next_length r)
    (Eventually.of_forall fun _ => Nat.lt_succ_self _)
  filter_upwards [witness_range r hp,
    boundary_bounds r (L:=fun i => secondPrime (a i)+1) (next_length r) (le_refl 0),
    hs.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/(6*10^10)))] with i hi hb ht
  obtain ⟨hk,hn,hh,hq⟩ := hi
  have hl := linear_scale hk hn hh le_rfl hq
  have h0 : 0 < primeMean (a i) (secondPrime (a i)) :=
    lt_of_lt_of_le (by positivity) hl.1
  have h1 : 0 < primeMean (a i) (secondPrime (a i)+1) :=
    lt_of_lt_of_le (by positivity) hb.1
  have hn0 : 0 < (quota (a i):ℝ) := by unfold quota; positivity
  have he : perDraw (a i) (secondPrime (a i)+1) < 1/(6*10^10) := ht
  rw [perDraw,div_lt_iff₀ hn0] at he
  refine ⟨h0,(log_lt_log_iff (by positivity) h1).mp ?_⟩
  rw [log_mul (exp_pos _).ne' h0.ne',log_exp]
  unfold quota at he ⊢
  linarith only [he,hl.2.1]

end Delay.Observation.Boundary

#print axioms Delay.Observation.Boundary.three_power
#print axioms Delay.Observation.Boundary.quota_three
#print axioms Delay.Observation.Boundary.pool_path
#print axioms Delay.Observation.Boundary.witness
#print axioms Delay.Observation.Boundary.lag_small
#print axioms Delay.Observation.Boundary.small_total
#print axioms Delay.Observation.Boundary.log_margin
#print axioms Delay.Observation.Boundary.small_upper
#print axioms Delay.Observation.Boundary.linear_scale
#print axioms Delay.Observation.Boundary.gain_bounds
#print axioms Delay.Observation.Boundary.base_limit
#print axioms Delay.Observation.Boundary.base_le
#print axioms Delay.Observation.Boundary.local_estimate
#print axioms Delay.Observation.Boundary.far
#print axioms Delay.Observation.Boundary.uniform_upper
#print axioms Delay.Observation.Boundary.witness_range
#print axioms Delay.Observation.Boundary.boundary_bounds
#print axioms Delay.Observation.Boundary.boundary_rate
#print axioms Delay.Observation.Boundary.fill
#print axioms Delay.Observation.Boundary.pair_path
#print axioms Delay.Observation.Boundary.pair_lower
#print axioms Delay.Observation.Boundary.log_scale
#print axioms Delay.Observation.Boundary.fraction_limit
#print axioms Delay.Observation.Boundary.pair_log
#print axioms Delay.Observation.Boundary.sublinear
#print axioms Delay.Observation.Boundary.sublinear_iff
#print axioms Delay.Observation.Boundary.next_length
#print axioms Delay.Observation.Boundary.one_letter_jump
