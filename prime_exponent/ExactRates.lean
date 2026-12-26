import BoxLower
open Real Filter Topology
noncomputable section
namespace Delay.Observation
open SharpSum
variable {a : ℕ → ℕ} {ε b : ℝ}

/-- Matching exponential bounds, including the comparison with the supremum. -/
theorem sandwiches (r : Regime a) (he : 0 < ε) :
    ∀ᶠ i in atTop,
      exp (-(1/16+ε)*decayScale (a i)) ≤ primeMean (a i) (shortLength (a i)) ∧
      primeMean (a i) (shortLength (a i)) ≤ worstMean (a i) ∧
      worstMean (a i) ≤ exp (-(1/16-ε)*decayScale (a i)) ∧
      exp (-(1/8+ε)*decayScale (a i)) ≤ primeMean (a i) (productLength (a i)) ∧
      primeMean (a i) (productLength (a i)) ≤ exp (-(1/8-ε)*decayScale (a i)) := by
  have hs := delay_lower r r.fits_short (short_limit r)
    (by rw [show (1:ℝ)/4/2=1/8 by norm_num]; exact short_thresholds r) (by norm_num) he
  have hp := delay_lower r (fits_product a) (product_limit r)
    (by rw [show (1:ℝ)/2/2=1/4 by norm_num]; exact product_thresholds r) (by norm_num) he
  rw [show (1:ℝ)/4/4=1/16 by norm_num] at hs
  rw [show (1:ℝ)/2/4=1/8 by norm_num] at hp
  filter_upwards [r.grow.eventually eventually_large,hs,hp,
    close_upper r.grow r.ratio r.scale he] with i hi h1 h2 h3
  have hL : 2^(a i) ≤ shortLength (a i) := by
    unfold shortLength
    have := split_big (least_spec (a i))
    omega
  exact ⟨h1,le_csSup (s:=meanValues (a i)) ⟨_,values_bound hi.1 hi.2⟩ ⟨_,hL,rfl⟩,
    h3.1,h2,h3.2 _ (product_long _) (dvd_mul_left _ _) (dvd_mul_right _ _)⟩

lemma rate_squeeze {f G : ℕ → ℝ} (hG : ∀ i, 0 < G i)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      exp (-(b+ε)*G i) ≤ f i ∧ f i ≤ exp (-(b-ε)*G i)) :
    Tendsto (fun i => -log (f i) / G i) atTop (𝓝 b) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h _ (half_pos he)] with i hi
  have h0 : 0 < f i := (exp_pos _).trans_le hi.1
  have hlo := log_of_upper (hG i) h0 hi.2
  have hu := log_le_log (exp_pos _) hi.1
  rw [log_exp] at hu
  have hup : -log (f i)/G i ≤ b+ε/2 := (div_le_iff₀ (hG i)).mpr (by linarith)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

/-- Conditional exact logarithmic rates for the supremum over all lengths,
the witness length 2q, and the common multiple pq, respectively. -/
theorem exact_rates (ha : Tendsto a atTop atTop)
    (hr : Tendsto (fun i => (secondPrime (a i):ℝ) / leastPrime (a i)) atTop (𝓝 1))
    (hg : Tendsto (fun i => height (a i) / decayScale (a i)) atTop (𝓝 0)) :
    Tendsto (fun i => -log (worstMean (a i)) / decayScale (a i)) atTop (𝓝 (1/16)) ∧
    Tendsto (fun i => -log (primeMean (a i) (shortLength (a i))) / decayScale (a i))
      atTop (𝓝 (1/16)) ∧
    Tendsto (fun i => -log (primeMean (a i) (productLength (a i))) / decayScale (a i))
      atTop (𝓝 (1/8)) := by
  have r : Regime a := ⟨ha,hr,hg⟩
  have hG : ∀ i, 0 < decayScale (a i) := fun _ => SharpSum.scale_pos _
  refine ⟨rate_squeeze hG ?_,rate_squeeze hG ?_,rate_squeeze hG ?_⟩
  · intro ε he
    filter_upwards [sandwiches r he] with i h
    exact ⟨h.1.trans h.2.1,h.2.2.1⟩
  · intro ε he
    filter_upwards [sandwiches r he] with i h
    exact ⟨h.1,h.2.1.trans h.2.2.1⟩
  · intro ε he
    filter_upwards [sandwiches r he] with i h
    exact h.2.2.2

end Delay.Observation

#print axioms Delay.Observation.quad_err
#print axioms Delay.Observation.Regime.quad_limit
#print axioms Delay.Observation.Regime.lin_limit
#print axioms Delay.Observation.short_collisions
#print axioms Delay.Observation.product_collisions
#print axioms Delay.Observation.logRate_exact
#print axioms Delay.Observation.scaled_error
#print axioms Delay.Observation.error_zero
#print axioms Delay.Observation.moment_limit
#print axioms Delay.Observation.short_limit
#print axioms Delay.Observation.product_limit
#print axioms Delay.Observation.joint_limits
#print axioms Delay.Observation.pointwise_box
#print axioms Delay.Observation.tilted_box
#print axioms Delay.Observation.side_small
#print axioms Delay.Observation.box_lower
#print axioms Delay.Observation.choose_box
#print axioms Delay.Observation.delay_lower
#print axioms Delay.Observation.sandwiches
#print axioms Delay.Observation.rate_squeeze
#print axioms Delay.Observation.exact_rates
