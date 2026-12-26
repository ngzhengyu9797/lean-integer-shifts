import DelayEnvelope
open Real Filter Topology
noncomputable section
namespace Delay.SharpSum
variable {a : ℕ → ℕ} {ε β : ℝ}

def primeGap (k : ℕ) := relGap (leastPrime k) (secondPrime k)

lemma quota_ratio (k : ℕ) :
    ((2^k:ℕ):ℝ)/leastPrime k ≤ primeGap k := by
  have hq := (least_spec k).1.pos
  have he := step_lower k
  unfold gapSteps at he
  rw [one_le_div (by positivity)] at he
  unfold primeGap relGap
  rw [le_sub_iff_add_le,div_add_one (by positivity : (leastPrime k:ℝ) ≠ 0)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [he,show (0:ℝ) ≤ ((2^k:ℕ):ℝ) by positivity]

lemma close_scale {k : ℕ} (hd : primeGap k ≤ 1) :
    decayScale k = gapCost (2^k) (leastPrime k) (secondPrime k) := by
  have hq := (least_spec k).1.pos
  unfold primeGap relGap at hd
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < leastPrime k)).mp
    (show (secondPrime k:ℝ) / leastPrime k ≤ 2 by linarith)
  unfold decayScale
  rw [min_eq_left (show secondPrime k ≤ 2*leastPrime k by exact_mod_cast hh)]

lemma eventually_deep
    (hg : Tendsto (fun i => height (a i) / decayScale (a i)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Deep (a i) := by
  filter_upwards [hg.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/(8*10^10)))]
    with i h
  have hx : height (a i)/decayScale (a i) < 1/(8*10^10) := h
  rw [div_lt_div_iff₀ (scale_pos _) (by norm_num)] at hx
  unfold height at hx
  unfold Deep
  linarith only [hx]

lemma eventually_absorb (he : 0 < ε)
    (hg : Tendsto (fun i => height (a i) / decayScale (a i)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, 4*height (a i) ≤ ε/2*decayScale (a i) := by
  filter_upwards [hg.eventually (Iio_mem_nhds (show 0 < ε/8 by positivity))] with i h
  have hx : height (a i)/decayScale (a i) < ε/8 := h
  rw [div_lt_iff₀ (scale_pos _)] at hx
  linarith only [hx]

lemma coefficient_limit (ha : Tendsto a atTop atTop)
    (hd : Tendsto (fun i => primeGap (a i)) atTop (𝓝 0)) (β : ℝ) :
    Tendsto (fun i => Joint.Model.rate β (primeGap (a i))
      (1/((2^(a i):ℕ):ℝ)) (((2^(a i):ℕ):ℝ)/leastPrime (a i))) atTop (𝓝 β) := by
  have hn := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide)).comp ha
  apply Joint.Model.rate_limit β hd
  · exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun _ => quota_ratio _)

/-- On the close-prime scale the exponent for the entire distant tail
is eventually at least G. The near exponent retains the limiting coefficient. -/
lemma eventually_rate (ha : Tendsto a atTop atTop)
    (hd : Tendsto (fun i => primeGap (a i)) atTop (𝓝 0)) (he : 0 < ε) (hb : β ≤ 1) :
    ∀ᶠ i in atTop, (β-ε/2)*decayScale (a i) ≤
      totalRate (2^(a i)) (leastPrime (a i)) (secondPrime (a i)) β := by
  have hsq : Tendsto (fun i => primeGap (a i)^2) atTop (𝓝 0) := by simpa using hd.pow 2
  filter_upwards [hd.eventually (Iio_mem_nhds zero_lt_one),
    hsq.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/(2*10^10))),
    (coefficient_limit ha hd β).eventually (Ioi_mem_nhds (show β-ε/2 < β by linarith))]
    with i hi hsq' hc
  have hs := close_scale (show primeGap (a i) < 1 from hi).le
  unfold totalRate
  apply le_min
  · unfold nearRate
    rw [← hs]
    exact mul_le_mul_of_nonneg_right (le_of_lt hc) (scale_pos _).le
  · apply le_trans (mul_le_of_le_one_left (scale_pos _).le (by linarith : β-ε/2 ≤ 1))
    rw [hs]
    exact distant_dominates _ (least_spec _).1.pos (le_of_lt hsq')

theorem eventual_envelope (ha : Tendsto a atTop atTop)
    (hd : Tendsto (fun i => primeGap (a i)) atTop (𝓝 0))
    (hg : Tendsto (fun i => height (a i) / decayScale (a i)) atTop (𝓝 0))
    (he : 0 < ε) (hb : β ≤ 1) :
    ∀ᶠ i in atTop, ∀ H, 2^(a i) ≤ H →
      valid H (leastPrime (a i)) (secondPrime (a i)) β →
      primeMean (a i) H ≤ exp (-(β-ε)*decayScale (a i)) := by
  filter_upwards [ha.eventually eventually_large, eventually_deep hg,
    eventually_absorb he hg, eventually_rate ha hd he hb] with i hi h1 h2 h3
  intro H hh hv
  exact (prime_envelope hi.1 hi.2 h1 hh hv).trans (absorb_cube hi.2 _ h2 h3)

/-- Conditional upper bounds for the full expected delay over all tests
and times. The index sequence a selects exponents k, with N = 2^k. -/
theorem close_upper (ha : Tendsto a atTop atTop)
    (hr : Tendsto (fun i => (secondPrime (a i):ℝ) / leastPrime (a i)) atTop (𝓝 1))
    (hg : Tendsto (fun i => height (a i) / decayScale (a i)) atTop (𝓝 0))
    (he : 0 < ε) :
    ∀ᶠ i in atTop,
      worstMean (a i) ≤ exp (-(1/16-ε)*decayScale (a i)) ∧
      ∀ H, 2^(a i) ≤ H → leastPrime (a i) ∣ H → secondPrime (a i) ∣ H →
        primeMean (a i) H ≤ exp (-(1/8-ε)*decayScale (a i)) := by
  have hd : Tendsto (fun i => primeGap (a i)) atTop (𝓝 0) := by
    simpa [primeGap,relGap] using hr.sub_const 1
  filter_upwards [eventual_envelope ha hd hg he (by norm_num : (1:ℝ)/16 ≤ 1),
    eventual_envelope ha hd hg he (by norm_num : (1:ℝ)/8 ≤ 1)] with i h16 h8
  exact ⟨mean_le fun H hh => h16 H hh (Or.inl rfl),
    fun H hh hq hp => h8 H hh (Or.inr ⟨rfl,hq,hp⟩)⟩

end Delay.SharpSum
