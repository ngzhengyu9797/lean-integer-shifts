import TransitionLimits
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Transition

/- Offsets smaller than the prime gap in the limit, and the algebra of the square-root profile. -/
open Endpoint SharpSum
variable {H N p q t d j x y r m k : ℕ} {S F : State} {a L : ℕ → ℕ} {b : ℝ}


/-- The endpoint coefficient persists for arbitrary positive offsets o(p-q). -/
theorem near_rate (h : Near a L) :
    Tendsto (fun i => rate (a i) (L i)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    obtain ⟨v,hv,he⟩ := ((eventually_le_atBot (0:ℝ)).and
      (Real.tendsto_exp_atBot.eventually (Iio_mem_nhds (sub_pos.mpr hz)))).exists
    have hb : z < 1-exp (-(-v)) := by
      rw [neg_neg]
      exact lt_sub_comm.mp (show exp v < 1-z from he)
    have hl := (h.gains (-v)).sub ((Endpoint.height_limit h.toRegime).const_mul 4)
    rw [mul_zero,sub_zero] at hl
    filter_upwards [hl.eventually (Ioi_mem_nhds hb),h.below (neg_nonneg.mpr hv)] with i hi' ht
    exact lt_of_lt_of_le hi' ht
  intro z hz
  filter_upwards [h.bound_limit.eventually (Iio_mem_nhds hz),h.above] with i hi' ht
  exact lt_of_le_of_lt ht.2 hi'

theorem subgap_explicit (h : Regime a) (hr : ∀ᶠ i in atTop, 0 < L i)
    (hl : Tendsto (fun i => (L i:ℝ)/((secondPrime (a i):ℝ)-leastPrime (a i))) atTop (𝓝 0)) :
    Tendsto (fun i =>
      -log (primeMean (a i) (secondPrime (a i)+L i)) /
        (((quota (a i):ℝ)^2 * ((secondPrime (a i):ℝ)-leastPrime (a i))) /
          (leastPrime (a i):ℝ)^2)) atTop (𝓝 1) := by
  have hn : Near a L := by
    refine ⟨h,hr,hl.congr' ?_⟩
    filter_upwards with i
    rw [relative,gap,Nat.cast_sub (second_spec _).2.1.le]
  apply (near_rate hn).congr'
  filter_upwards with i
  rw [rate,len,width_formula,gap,Nat.cast_sub (second_spec _).2.1.le,div_pow]
  ring

theorem fixed_rate (h : Regime a) (hr : 0 < r) :
    Tendsto (fun i => -log (primeMean (a i) (secondPrime (a i)+r))/width (a i))
      atTop (𝓝 1) := by
  apply near_rate (L:=fun _ => r)
  refine ⟨h,Eventually.of_forall (fun _ => hr),?_⟩
  have ht := h.inv_quota.const_mul (r:ℝ)
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => by unfold relative; positivity
  filter_upwards with i
  have he : (quota (a i):ℝ) ≤ gap (a i) := by
    rw [gap,Nat.cast_sub (second_spec _).2.1.le]
    exact gap_ge_quota _
  rw [relative,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (by positivity) (by unfold quota; positivity) he

/-- Value of the optimal exponential bound for two matchings of sizes A,B. -/
def profile (A B : ℝ) := (√A-√B)^2

lemma tilt_identity {A B z : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : 0 < z) :
    profile A B - (A*(1-1/z)-B*(z-1)) = (√A-z*√B)^2/z := by
  unfold profile
  field_simp
  ring_nf
  rw [Real.sq_sqrt ha,Real.sq_sqrt hb]
  ring

theorem best_tilt {A B : ℝ} (hb : 0 < B) (ha : B < A) :
    IsGreatest {x : ℝ | ∃ z : ℝ, 1 < z ∧ x = A*(1-1/z)-B*(z-1)} (profile A B) := by
  have hu := hb.trans ha
  have hp := sqrt_pos.mpr hb
  constructor
  · refine ⟨√A/√B,(one_lt_div hp).mpr (sqrt_lt_sqrt hb.le ha),?_⟩
    have ht := tilt_identity hu.le hb.le (by positivity : 0 < √A/√B)
    rw [div_mul_cancel₀ _ hp.ne',sub_self,zero_pow (by decide : 2 ≠ 0),zero_div] at ht
    exact sub_eq_zero.mp ht
  rintro x ⟨z,hz,rfl⟩
  have hp' := zero_lt_one.trans hz
  exact sub_nonneg.mp ((tilt_identity hu.le hb.le hp').symm ▸
    (show 0 ≤ (√A-z*√B)^2/z by positivity) : 0 ≤ profile A B - _)

lemma profile_scale {A B : ℝ} (ha : 0 < A) (hb : 0 ≤ B) :
    profile A B = (A-B)^2/(√A+√B)^2 := by
  have he : A-B = (√A-√B)*(√A+√B) := by
    rw [mul_comm,← sq_sub_sq,Real.sq_sqrt ha.le,Real.sq_sqrt hb]
  rw [he,mul_pow,mul_div_cancel_right₀ _ (by positivity : (√A+√B)^2 ≠ 0)]
  rfl

end Delay.Observation.Transition

#print axioms Delay.Observation.Transition.back
#print axioms Delay.Observation.Transition.keep
#print axioms Delay.Observation.Transition.mass_nn
#print axioms Delay.Observation.Transition.exchange
#print axioms Delay.Observation.Transition.count
#print axioms Delay.Observation.Transition.supported
#print axioms Delay.Observation.Transition.lower
#print axioms Delay.Observation.Transition.upper
#print axioms Delay.Observation.Transition.step
#print axioms Delay.Observation.Transition.no_new
#print axioms Delay.Observation.Transition.keep_old
#print axioms Delay.Observation.Transition.no_new_right
#print axioms Delay.Observation.Transition.residue_count
#print axioms Delay.Observation.Transition.nonneg
#print axioms Delay.Observation.Transition.band
#print axioms Delay.Observation.Transition.moved
#print axioms Delay.Observation.Transition.negative_pair
#print axioms Delay.Observation.Transition.positive_pair
#print axioms Delay.Observation.Transition.increment
#print axioms Delay.Observation.Transition.negative_step
#print axioms Delay.Observation.Transition.positive_step
#print axioms Delay.Observation.Transition.negative_bound
#print axioms Delay.Observation.Transition.joint_bound
#print axioms Delay.Observation.Transition.contest
#print axioms Delay.Observation.Transition.local_bound
#print axioms Delay.Observation.Transition.extra_event
#print axioms Delay.Observation.Transition.shifted
#print axioms Delay.Observation.Transition.finite_shift
#print axioms Delay.Observation.Transition.gap_pos
#print axioms Delay.Observation.Transition.len_eq
#print axioms Delay.Observation.Transition.lo_eq
#print axioms Delay.Observation.Transition.hi_eq
#print axioms Delay.Observation.Transition.cost_id
#print axioms Delay.Observation.Transition.Near.length
#print axioms Delay.Observation.Transition.Near.coefficients
#print axioms Delay.Observation.Transition.Near.fits
#print axioms Delay.Observation.Transition.Near.gains
#print axioms Delay.Observation.Transition.log_cost
#print axioms Delay.Observation.Transition.log_upper
#print axioms Delay.Observation.Transition.Near.bound_limit
#print axioms Delay.Observation.Transition.Near.above
#print axioms Delay.Observation.Transition.Near.far
#print axioms Delay.Observation.Transition.Near.below
#print axioms Delay.Observation.Transition.near_rate
#print axioms Delay.Observation.Transition.subgap_explicit
#print axioms Delay.Observation.Transition.fixed_rate
#print axioms Delay.Observation.Transition.tilt_identity
#print axioms Delay.Observation.Transition.best_tilt
#print axioms Delay.Observation.Transition.profile_scale
