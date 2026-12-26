import LengthMoments
open Real Filter Topology
noncomputable section
namespace Delay.Observation
variable {a H : ℕ → ℕ}

lemma overrun_eq (k L : ℕ) :
    overrun k L = max ((L:ℝ)-2*leastPrime k) 0 / ((secondPrime k:ℝ)-leastPrime k) := by
  have hq := (least_spec k).1.pos
  have hq0 : (0:ℝ) < leastPrime k := by positivity
  have h1 : lengthRatio k L-2 = ((L:ℝ)-2*leastPrime k)/leastPrime k := by
    unfold lengthRatio
    field_simp
  have h2 : primeRatio k-1 = ((secondPrime k:ℝ)-leastPrime k)/leastPrime k := by
    unfold primeRatio
    field_simp
  rw [overrun,Profile.excess,h1,h2]
  have hm : max (((L:ℝ)-2*leastPrime k)/leastPrime k) 0 =
      max ((L:ℝ)-2*leastPrime k) 0 / leastPrime k := by
    rcases le_total ((L:ℝ)-2*leastPrime k) 0 with h|h
    · rw [max_eq_right h,max_eq_right (div_nonpos_of_nonpos_of_nonneg h hq0.le),zero_div]
    rw [max_eq_left h,max_eq_left (div_nonneg h hq0.le)]
  rw [hm,div_div_div_cancel_right₀ hq0.ne']

/-- An integer interval has the worst-case leading exponential rate exactly
when it is 2q+o(q) and its positive excess is o(p-q). -/
theorem optimal_lengths (r : Regime a) (hh : ∀ᶠ i in atTop, 2^(a i) ≤ H (a i)) :
    Tendsto (fun i => -log (primeMean (a i) (H (a i))) / decayScale (a i))
      atTop (𝓝 (1/16)) ↔
    Tendsto (fun i => (H (a i):ℝ)/leastPrime (a i)) atTop (𝓝 2) ∧
    Tendsto (fun i => max ((H (a i):ℝ)-2*leastPrime (a i)) 0 /
      ((secondPrime (a i):ℝ)-leastPrime (a i))) atTop (𝓝 0) := by
  simpa only [Optimal,Shape,lengthRatio,overrun_eq] using optimal_iff r hh

/-- An unbounded displacement below 2q can still be optimal. -/
theorem minus_quota (r : Regime a) : Optimal a (fun k => 2*leastPrime k - 2^k) := by
  apply shape_optimal r
  constructor
  · have ht := (tendsto_const_nhds (x:=(2:ℝ))).sub r.sparse
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards with i
    have h := split_big (least_spec (a i))
    have hq := (least_spec (a i)).1.pos
    unfold lengthRatio quota
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
  apply tendsto_const_nhds.congr'
  filter_upwards with i
  have h := split_big (least_spec (a i))
  rw [overrun_eq,Nat.cast_sub (by omega)]
  push_cast
  rw [max_eq_right (by linarith [show (0:ℝ) ≤ 2^(a i) by positivity] :
    (2:ℝ)*leastPrime (a i)-2^(a i)-2*leastPrime (a i) ≤ 0),zero_div]

/-- Every fixed nonnegative offset above 2q works. -/
theorem plus_constant (r : Regime a) (C : ℕ) :
    Optimal a (fun k => 2*leastPrime k + C) := by
  have ht := r.inv_quota.const_mul (C:ℝ)
  rw [mul_zero] at ht
  have hg (k : ℕ) : (quota k:ℝ) ≤ (secondPrime k:ℝ)-leastPrime k := by
    have h := step_lower k
    unfold gapSteps at h
    rw [one_le_div (by positivity)] at h
    unfold quota
    linarith [Nat.cast_nonneg (α:=ℝ) (2^k)]
  apply shape_optimal r
  constructor
  · have h : Tendsto (fun i => (C:ℝ)/leastPrime (a i)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      · exact Eventually.of_forall fun _ => by positivity
      filter_upwards with i
      rw [← mul_div_assoc,mul_one]
      have := split_big (least_spec (a i))
      exact div_le_div_of_nonneg_left (by positivity) (by unfold quota; positivity)
        (by unfold quota; exact_mod_cast (by omega : 2^(a i) ≤ leastPrime (a i)))
    have hu := h.const_add 2
    rw [add_zero] at hu
    apply hu.congr'
    filter_upwards with i
    have hq := (least_spec (a i)).1.pos
    unfold lengthRatio
    push_cast
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => Profile.excess_nn (ratio_gt _) _
  filter_upwards with i
  rw [overrun_eq]
  push_cast
  rw [add_sub_cancel_left,max_eq_left (Nat.cast_nonneg _),← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by simpa [quota] using hg (a i))

/-- Here H/q tends to 2 but the positive excess is exactly one gap. -/
theorem sum_fails (r : Regime a) :
    Tendsto (fun i => lengthRatio (a i) (leastPrime (a i)+secondPrime (a i))) atTop (𝓝 2) ∧
    ¬ Optimal a (fun k => leastPrime k+secondPrime k) := by
  constructor
  · have h := r.ratio.const_add 1
    rw [show (1:ℝ)+1=2 by norm_num] at h
    apply h.congr'
    filter_upwards with i
    have hq := (least_spec (a i)).1.pos
    unfold lengthRatio
    push_cast
    field_simp
  intro h
  have hs := optimal_shape r (Eventually.of_forall fun i => by
    have := split_big (least_spec (a i)); omega) h
  have ht : Tendsto (fun i => overrun (a i) (leastPrime (a i)+secondPrime (a i)))
      atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards with i
    have hp : (0:ℝ) < (secondPrime (a i):ℝ)-leastPrime (a i) :=
      sub_pos.mpr (by exact_mod_cast (second_spec (a i)).2.1)
    rw [overrun_eq,Nat.cast_add,show (leastPrime (a i):ℝ)+secondPrime (a i)-2*leastPrime (a i)
      = (secondPrime (a i):ℝ)-leastPrime (a i) by ring,max_eq_left hp.le,div_self hp.ne']
  exact one_ne_zero (tendsto_nhds_unique ht hs.2)

end Delay.Observation

#print axioms Delay.Profile.early_tilt
#print axioms Delay.Profile.late_tilt
#print axioms Delay.Profile.rigidity
#print axioms Delay.SharpSum.profile_local
#print axioms Delay.Observation.profile_upper
#print axioms Delay.Observation.tight_tilt
#print axioms Delay.Observation.optimal_shape
#print axioms Delay.Observation.early_collisions
#print axioms Delay.Observation.Shape.limits
#print axioms Delay.Observation.shape_optimal
#print axioms Delay.Observation.overrun_eq
#print axioms Delay.Observation.optimal_lengths
#print axioms Delay.Observation.minus_quota
#print axioms Delay.Observation.plus_constant
#print axioms Delay.Observation.sum_fails
