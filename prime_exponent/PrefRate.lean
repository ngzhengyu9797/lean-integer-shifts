import PrefAvoid
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Prefactor
open Endpoint SharpSum
variable {H N p q t m n d j k : ℕ} {S : State} {a : ℕ → ℕ} {A : State → Prop}
variable {x y z : ℕ} {F U : State} {b u v w : ℝ}


lemma positive (k : ℕ) : 0 < approximation k := by
  have hq := (least_spec k).1.pos
  unfold approximation density quota core saddle
  positivity

/-- Explicit finite bounds for the all-prime mean. The only additive error
is the separate small-quota bound. -/
theorem certified (hk : 0 < k) (hn : 10^25 ≤ quota k)
    (h : Room (size k) (quota k) (leastPrime k) (gap k)) :
    let e := slack (size k) (count k)
    let b := stay (size k) (quota k) (count k)
    lowCoeff k * exp (-e) * approximation k ≤ primeMean k (size k) ∧
    primeMean k (size k) ≤ tailCap (quota k) +
      highCoeff k * (exp e / b) * approximation k := by
  obtain ⟨hl,hu⟩ := finite hk hn h
  obtain ⟨h1,h2⟩ := compare hn h
  have hj : count k < gap k := by have := h.gap; unfold count; omega
  obtain ⟨ha,hb⟩ := avoidance h hn hj
  have hc : 0 < core k := exp_pos _
  have hh : 0 < hold (size k) (quota k) := by
    have he := h.size
    have hs := h.space
    have hH : 0 < size k := by omega
    exact one_div_pos.mpr (sub_pos.mpr ((div_lt_one (by positivity)).mpr
      (by exact_mod_cast (by omega : quota k < size k))))
  have ht : 0 ≤ 1-2*high k := by unfold high; linarith [h.rates.2.2.2]
  have h3 : 0 ≤ lowCoeff k*density k^2 := by unfold lowCoeff; positivity
  have h4 : 0 ≤ highCoeff k*density k^2 := by unfold highCoeff; positivity
  have ha' : exp (-slack (size k) (count k))*core k ≤ probClear k :=
    (le_div_iff₀ hc).mp ha
  have hb' : probClear k ≤ exp (slack (size k) (count k))/
      stay (size k) (quota k) (count k)*core k := (div_le_iff₀ hc).mp hb
  dsimp only
  constructor
  · apply le_trans _ (h1.trans hl)
    unfold approximation mainTerm
    linarith only [mul_le_mul_of_nonneg_left ha' h3]
  apply hu.trans
  apply add_le_add le_rfl
  apply h2.trans
  unfold approximation mainTerm
  linarith only [mul_le_mul_of_nonneg_left hb' h4]

/-- A relative asymptotic for the delay, including the leading multiplier.
No finite subset counts or limiting integrals occur in the approximation. -/
theorem saddle_prefactor (r : Regime a) :
    Tendsto (fun i => primeMean (a i) (secondPrime (a i)+1)/approximation (a i))
      atTop (𝓝 1) := by
  have ht := (endpoint_prefactor r).mul (clear_limit r)
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [ratio_bounds r] with i hi
  have hp := hi.1
  have hc : probClear (a i) ≠ 0 := by
    intro he
    unfold mainTerm at hp
    rw [he,mul_zero] at hp
    exact lt_irrefl _ hp
  change primeMean (a i) (size (a i))/mainTerm (a i) * (probClear (a i)/core (a i)) = _
  rw [mainTerm,approximation,size]
  field_simp


end Delay.Observation.Prefactor

#print axioms Delay.Observation.Prefactor.share_nn
#print axioms Delay.Observation.Prefactor.uniform
#print axioms Delay.Observation.Prefactor.eventually_beyond
#print axioms Delay.Observation.Prefactor.level_limit
#print axioms Delay.Observation.Prefactor.share_limit
#print axioms Delay.Observation.Prefactor.necessary
#print axioms Delay.Observation.Prefactor.at_time
#print axioms Delay.Observation.Prefactor.finite
#print axioms Delay.Observation.Prefactor.endpoint_bounds
#print axioms Delay.Observation.Prefactor.compare
#print axioms Delay.Observation.Prefactor.coefficients
#print axioms Delay.Observation.Prefactor.negligible
#print axioms Delay.Observation.Prefactor.ratio_bounds
#print axioms Delay.Observation.Prefactor.endpoint_prefactor
#print axioms Delay.Observation.Prefactor.exchange
#print axioms Delay.Observation.Prefactor.total
#print axioms Delay.Observation.Prefactor.in_band
#print axioms Delay.Observation.Prefactor.sum_band
#print axioms Delay.Observation.Prefactor.band_card
#print axioms Delay.Observation.Prefactor.band_sum
#print axioms Delay.Observation.Prefactor.fresh
#print axioms Delay.Observation.Prefactor.sub
#print axioms Delay.Observation.Prefactor.unused_iff
#print axioms Delay.Observation.Prefactor.contained
#print axioms Delay.Observation.Prefactor.unused_card
#print axioms Delay.Observation.Prefactor.recurrence
#print axioms Delay.Observation.Prefactor.root_spec
#print axioms Delay.Observation.Prefactor.contract
#print axioms Delay.Observation.Prefactor.one_error
#print axioms Delay.Observation.Prefactor.ratio_step
#print axioms Delay.Observation.Prefactor.step
#print axioms Delay.Observation.Prefactor.log_mix
#print axioms Delay.Observation.Prefactor.phi_alt
#print axioms Delay.Observation.Prefactor.tangent
#print axioms Delay.Observation.Prefactor.initial
#print axioms Delay.Observation.Prefactor.stay_bounds
#print axioms Delay.Observation.Prefactor.cost_step
#print axioms Delay.Observation.Prefactor.iterate
#print axioms Delay.Observation.Prefactor.avoidance
#print axioms Delay.Observation.Prefactor.small_terms
#print axioms Delay.Observation.Prefactor.clear_limit
#print axioms Delay.Observation.Prefactor.positive
#print axioms Delay.Observation.Prefactor.certified
#print axioms Delay.Observation.Prefactor.saddle_prefactor
