import EndpointScale
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Endpoint

/- Squeeze the normalized logarithm between two expressions tending to one. -/
variable {H N p q t d j x y : ℕ} {S : State} {A : State → Prop}

open SharpSum
variable {a : ℕ → ℕ}

lemma normalized (r : Regime a) :
    ∀ᶠ i in atTop,
      let k := a i
      0 < primeMean k (size k) ∧
      factor k ^ 2 - (1+log 3)/width k ≤ -log (primeMean k (size k))/width k ∧
      -log (primeMean k (size k))/width k ≤
        7*(height k/width k) + other k ^ 2/(1-high k ^ 2) := by
  filter_upwards [r.grow.eventually eventually_large,eventually_deep r.scale,room r,small_scale r]
    with i hk hd hr hs
  let k := a i
  obtain ⟨hp,hl,hu⟩ := squeeze_cost hk.1 hk.2 hd hr (split _) hs
  change (gap k:ℝ)*low k^2-(1+log 3) ≤ -log (primeMean k (size k)) at hl
  change -log (primeMean k (size k)) ≤ 7*height k+(gap k:ℝ)*high k^2/(1-high k^2) at hu
  have h1 : (gap k:ℝ)*low k^2 = factor k^2*width k := by
    rw [low_eq,width_formula]; ring
  have h2 : (gap k:ℝ)*high k^2 = other k^2*width k := by
    rw [high_eq,width_formula]; ring
  have hw := width_pos k
  rw [h1] at hl
  rw [h2] at hu
  refine ⟨hp,(le_div_iff₀ hw).mpr ?_,(div_le_iff₀ hw).mpr ?_⟩
  · rw [sub_mul,div_mul_cancel₀ _ hw.ne']
    exact hl
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hw.ne',div_mul_eq_mul_div]
  exact hu

/-- Leading logarithmic cost of adding the first available p-collision. -/
theorem endpoint_rate (r : Regime a) :
    Tendsto (fun i => -log (primeMean (a i) (secondPrime (a i)+1)) / width (a i))
      atTop (𝓝 1) := by
  obtain ⟨hf,ho⟩ := factors r
  have hu : Tendsto (fun i => high (a i)) atTop (𝓝 0) := by
    simp only [high_eq]
    simpa only [one_mul] using ho.mul r.sparse
  have hc : Tendsto (fun i => (1+log 3)/width (a i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop r.width_grows
  have hl := (hf.pow 2).sub hc
  have hh := ((height_limit r).const_mul 7).add
    ((ho.pow 2).div ((hu.pow 2).const_sub 1) (by norm_num))
  norm_num only [one_pow,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,
    sub_zero,mul_zero,zero_add,div_one] at hl hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
    ((normalized r).mono fun _ h => h.2.1) ((normalized r).mono fun _ h => h.2.2)

/-- The same limit with the scale written directly in terms of the primes and quota. -/
theorem endpoint_explicit (r : Regime a) :
    Tendsto (fun i =>
      -log (primeMean (a i) (secondPrime (a i)+1)) /
        (((quota (a i):ℝ)^2 * ((secondPrime (a i):ℝ)-leastPrime (a i))) /
          (leastPrime (a i):ℝ)^2)) atTop (𝓝 1) := by
  apply (endpoint_rate r).congr'
  filter_upwards with i
  rw [width_formula,gap,Nat.cast_sub (second_spec _).2.1.le,div_pow]
  ring

end Delay.Observation.Endpoint

#print axioms Delay.Observation.Endpoint.swap_draw
#print axioms Delay.Observation.Endpoint.comparison
#print axioms Delay.Observation.Endpoint.count_hits
#print axioms Delay.Observation.Endpoint.lower_hit
#print axioms Delay.Observation.Endpoint.upper_hit
#print axioms Delay.Observation.Endpoint.level_step
#print axioms Delay.Observation.Endpoint.local_eq
#print axioms Delay.Observation.Endpoint.occupation
#print axioms Delay.Observation.Endpoint.visits
#print axioms Delay.Observation.Endpoint.Room.rates
#print axioms Delay.Observation.Endpoint.two_hits
#print axioms Delay.Observation.Endpoint.remove_pair
#print axioms Delay.Observation.Endpoint.survival
#print axioms Delay.Observation.Endpoint.event_prob
#print axioms Delay.Observation.Endpoint.event_lag
#print axioms Delay.Observation.Endpoint.at_level
#print axioms Delay.Observation.Endpoint.small_cost
#print axioms Delay.Observation.Endpoint.lag_upper
#print axioms Delay.Observation.Endpoint.finite_upper
#print axioms Delay.Observation.Endpoint.finite_lower
#print axioms Delay.Observation.Endpoint.no_pair_log
#print axioms Delay.Observation.Endpoint.cost_lower
#print axioms Delay.Observation.Endpoint.cost_upper
#print axioms Delay.Observation.Endpoint.squeeze_cost
#print axioms Delay.Observation.Endpoint.split
#print axioms Delay.Observation.Endpoint.width_formula
#print axioms Delay.Observation.Endpoint.low_eq
#print axioms Delay.Observation.Endpoint.high_eq
#print axioms Delay.Observation.Endpoint.factors
#print axioms Delay.Observation.Endpoint.room
#print axioms Delay.Observation.Endpoint.height_limit
#print axioms Delay.Observation.Endpoint.small_scale
#print axioms Delay.Observation.Endpoint.normalized
#print axioms Delay.Observation.Endpoint.endpoint_rate
#print axioms Delay.Observation.Endpoint.endpoint_explicit
