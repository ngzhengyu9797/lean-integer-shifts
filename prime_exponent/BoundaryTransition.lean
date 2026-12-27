import BoundaryPair
open Real Filter Topology
noncomputable section
namespace Delay.Observation.Boundary
open SharpSum
variable {a L : ℕ → ℕ} {k H : ℕ}

def perDraw (k H : ℕ) := -log (primeMean k H) / quota k

lemma log_scale (r : Regime a) :
    Tendsto (fun i => height (a i)/(quota (a i):ℝ)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r.scale
  · filter_upwards [r.grow.eventually height_pos] with i hi
    exact div_nonneg hi.le (by positivity)
  filter_upwards [r.grow.eventually height_pos,
    r.delta_zero.eventually (Iio_mem_nhds zero_lt_one)] with i hi hd
  apply div_le_div_of_nonneg_left hi.le (SharpSum.scale_pos _)
  have hg : primeGap (a i) ≤ 1 := le_of_lt hd
  rw [Observation.scale_eq hg]
  apply le_trans (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (delta_pos _).le hg (n:=2)))
  rw [div_le_iff₀ (by exact_mod_cast (least_spec (a i)).1.pos),sq]
  have := split_big (least_spec (a i))
  exact mul_le_mul_of_nonneg_left (by unfold quota; exact_mod_cast
    (show 2^(a i) ≤ leastPrime (a i) by omega)) (by positivity)

lemma fraction_limit (r : Regime a)
    (hu : Tendsto (fun i => lengthRatio (a i) (L i)) atTop (𝓝 1)) :
    Tendsto (fun i => fraction (L i) (quota (a i)) (leastPrime (a i))) atTop (𝓝 1) := by
  have h := (r.sparse.const_sub 1).div hu (by norm_num)
  rw [sub_zero,div_one] at h
  apply h.congr'
  filter_upwards with i
  have hq := (least_spec (a i)).1.pos
  unfold fraction lengthRatio
  simp only [Pi.div_apply]
  rw [show (1:ℝ) - (quota (a i):ℝ)/leastPrime (a i) =
      ((leastPrime (a i):ℝ)-quota (a i))/leastPrime (a i) by field_simp,
    div_div_div_cancel_right₀ (by positivity : (leastPrime (a i):ℝ) ≠ 0)]

lemma pair_log (hk : 0 < k) (hn : 10^25 ≤ 2^k) (hd : Deep k)
    (hp : secondPrime k < H) (hh : H ≤ 2*leastPrime k) :
    perDraw k H ≤ 6*(height k/(quota k:ℝ)) - log (fraction H (quota k) (leastPrime k)) := by
  have hl := (second_spec k).2.1
  have hN : 2^k < leastPrime k := by have := split_big (least_spec k); omega
  have hH : 0 < H := by omega
  have hf := fraction_pos (show leastPrime k ≤ H by omega) hN
  have hN' : (2:ℝ) ≤ quota k := by unfold quota; exact_mod_cast (show 2 ≤ 2^k by omega)
  have hN0 : (0:ℝ) < quota k := by linarith
  have hq : (leastPrime k:ℝ) ≤ (quota k:ℝ)^2 := count_bound (separated_far hn hd)
  have hb : (H:ℝ) ≤ (quota k:ℝ)^3 := by
    have he : (H:ℝ) ≤ 2*leastPrime k := by exact_mod_cast hh
    rw [pow_succ]
    linarith only [he,hq,mul_le_mul_of_nonneg_left hN' (sq_nonneg (quota k:ℝ))]
  have hlog := log_le_log (by positivity) hb
  rw [log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hf' : 0 < fraction H (quota k) (leastPrime k) := hf
  have ht := log_le_log (by positivity) (pair_lower hk hn hp)
  rw [log_mul (by positivity) (by positivity),log_pow,log_div (by norm_num) (by positivity),
    log_one,log_pow] at ht
  norm_num only [Nat.cast_ofNat] at ht
  rw [perDraw,div_le_iff₀ hN0,sub_mul,mul_assoc,div_mul_cancel₀ _ hN0.ne']
  change _ ≤ 6*log (quota k:ℝ) - _
  linarith only [ht,hlog]

theorem sublinear (r : Regime a)
    (hu : Tendsto (fun i => lengthRatio (a i) (L i)) atTop (𝓝 1))
    (hp : ∀ᶠ i in atTop, secondPrime (a i) < L i) :
    Tendsto (fun i => perDraw (a i) (L i)) atTop (𝓝 0) := by
  have ht := ((log_scale r).const_mul 6).sub ((fraction_limit r hu).log (by norm_num))
  rw [mul_zero,log_one,sub_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [boundary_bounds r hu (le_refl 0)] with i hi
    have hpos := lt_of_lt_of_le (by positivity) hi.1
    have hle := hi.2
    rw [neg_zero,zero_mul,exp_zero] at hle
    exact div_nonneg (neg_nonneg.mpr (log_nonpos hpos.le hle)) (by positivity)
  filter_upwards [witness_range r hu,hp,eventually_deep r.scale] with i hi hpi hd
  exact pair_log (by have := hi.1; omega) hi.2.1 hd hpi hi.2.2.2

/-- Within H/q → 1, the exponent is sublinear in N precisely when H
eventually exceeds p. At or below p it is bounded below by a positive
constant times N. -/
theorem sublinear_iff (r : Regime a)
    (hu : Tendsto (fun i => lengthRatio (a i) (L i)) atTop (𝓝 1)) :
    Tendsto (fun i => perDraw (a i) (L i)) atTop (𝓝 0) ↔
      ∀ᶠ i in atTop, secondPrime (a i) < L i := by
  refine ⟨fun h => ?_,sublinear r hu⟩
  filter_upwards [witness_range r hu,h.eventually (Iio_mem_nhds
    (by norm_num : (0:ℝ) < 1/(3*10^10)))] with i hi hs
  by_contra! hp
  obtain ⟨hk,hn,hh,hq⟩ := hi
  have hl := (linear_scale hk hn hh hp hq).2.1
  have hx : perDraw (a i) (L i) < 1/(3*10^10) := hs
  rw [perDraw,div_lt_iff₀ (by unfold quota; positivity)] at hx
  unfold quota at hx
  linarith only [hl,hx]

end Delay.Observation.Boundary
