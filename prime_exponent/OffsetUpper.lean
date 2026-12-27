import OffsetTilt
open Real Filter Topology
noncomputable section
namespace Delay.Observation
open SharpSum Profile
variable {a H : ℕ → ℕ} {k L : ℕ} {z ε : ℝ}

def adjusted (k L : ℕ) := primeGap k * slope k L
def beta (k L : ℕ) := baseGain (lengthRatio k L)
def coeff (k L : ℕ) := Joint.Model.rate (beta k L) (adjusted k L)
  (1/quota k) (quota k/leastPrime k)

lemma adjusted_pos (k L : ℕ) : 0 < adjusted k L := mul_pos (delta_pos _) (slope_pos _ _)

lemma Band.gain (h : Band k L) (c : Joint.Model) (hH : c.H = L)
    (he : c.q = leastPrime k) (hd : secondPrime k ≤ c.d) :
    2*((adjusted k L)^2/c.q)*beta k L ≤ c.tiltedGain (adjusted k L) := by
  have hq := c.hq
  have hp := (second_spec k).1.1.pos
  have hm := c.collision_anti hp hd c.hh
  have ht := mul_le_mul_of_nonneg_left (sub_le_sub_left hm (c.collision c.q))
    (show 0 ≤ adjusted k L/2 by exact (half_pos (adjusted_pos _ _)).le)
  unfold Joint.Model.tiltedGain
  apply le_trans _ (sub_le_sub ht le_rfl)
  rw [c.collision_profile hq (c.hd.trans c.hh),c.collision_profile hp (hd.trans c.hh),
    div_self (by positivity : (c.q:ℝ) ≠ 0),he,hH]
  have hg : mass (lengthRatio k L) (primeRatio k) =
      mass (lengthRatio k L) 1 - adjusted k L/(lengthRatio k L)^2 := by
    unfold adjusted
    linarith only [h.diff]
  unfold lengthRatio primeRatio at hg
  rw [hg]
  unfold beta baseGain lengthRatio
  exact le_of_eq (by ring)

lemma Band.local_bound (h : Band k L) (hq : 4*quota k ≤ leastPrime k)
    (hb : 0 ≤ beta k L) (hb' : beta k L ≤ 1/8) (hc : 0 ≤ coeff k L)
    (hg : primeGap k ≤ 1) :
    localBound L (quota k) (leastPrime k) (secondPrime k)
      (coeff k L * slope k L ^ 2 * decayScale k) := by
  apply local_of_single (least_spec k).1 (second_spec k).2.1
  intro c t hH he hd hcop ht ht'
  have hh := c.free_bound (adjusted_pos k L) hcop
    (show 0 < quota k by unfold quota; positivity) ht ht' (by rwa [he])
    hb hb' (h.gain c hH he hd) (by rw [he]; exact hc)
  apply hh.trans_eq
  rw [he,Observation.scale_eq hg]
  unfold coeff adjusted
  congr 1
  ring

lemma mass_limit (r : Regime a)
    (hu : Tendsto (fun i => lengthRatio (a i) (H (a i))) atTop (𝓝 2)) :
    Tendsto (fun i => mass (lengthRatio (a i) (H (a i))) 1) atTop (𝓝 (1/4)) := by
  have hf := ((hu.sub_const 1).add ((hu.sub_const 2).max
    (tendsto_const_nhds (x:=(0:ℝ))))).div (hu.pow 2) (by norm_num)
  rw [show ((2:ℝ)-1+max (2-2) 0)/2^2 = 1/4 by norm_num] at hf
  apply hf.congr'
  filter_upwards [eventually_band r hu] with i h
  exact (first_mass ((ratio_gt _).le.trans h.ratio) h.small).symm

lemma beta_limit (r : Regime a)
    (hu : Tendsto (fun i => lengthRatio (a i) (H (a i))) atTop (𝓝 2)) :
    Tendsto (fun i => beta (a i) (H (a i))) atTop (𝓝 (1/16)) := by
  have hf := ((tendsto_const_nhds (x:=(1:ℝ))).div ((hu.pow 2).const_mul 2)
    (by norm_num)).sub ((mass_limit r hu).div_const 4)
  rw [show (1:ℝ)/(2*2^2)-(1/4)/4 = 1/16 by norm_num] at hf
  exact hf

lemma coeff_limit (r : Regime a)
    (hu : Tendsto (fun i => lengthRatio (a i) (H (a i))) atTop (𝓝 2))
    (hz : Tendsto (fun i => slope (a i) (H (a i))) atTop (𝓝 z)) :
    Tendsto (fun i => coeff (a i) (H (a i))) atTop (𝓝 (1/16)) := by
  have hd := r.delta_zero.mul hz
  have hb := beta_limit r hu
  have he := (Real.continuous_exp.tendsto _).comp (hd.const_mul 3)
  have hf := hb.sub (((hd.div_const 2).add (hb.mul r.inv_quota)).add
    (((he.const_mul 256).const_add 2).mul r.sparse))
  rw [zero_mul,zero_div,mul_zero,add_zero,mul_zero,add_zero,sub_zero] at hf
  exact hf

lemma slope_range (hz : Tendsto (fun i => slope (a i) (H (a i))) atTop (𝓝 z)) :
    1 ≤ z ∧ z ≤ 3 :=
  ⟨ge_of_tendsto hz (Eventually.of_forall fun _ => (stretch_range _).1),
   le_of_tendsto hz (Eventually.of_forall fun _ => (stretch_range _).2)⟩

/-- The local bound can be weakened to any smaller exponent. -/
lemma local_weaken {N q p : ℕ} {x y : ℝ} (hb : localBound L N q p y) (he : x ≤ y) :
    localBound L N q p x := by
  intro t ht ht' d hd
  exact (hb t ht ht' d hd).trans (exp_le_exp.mpr (neg_le_neg he))

theorem offset_upper (r : Regime a)
    (hu : Tendsto (fun i => lengthRatio (a i) (H (a i))) atTop (𝓝 2))
    (hz : Tendsto (fun i => slope (a i) (H (a i))) atTop (𝓝 z)) (he : 0 < ε) :
    ∀ᶠ i in atTop, primeMean (a i) (H (a i)) ≤ exp (-(z^2/16-ε)*decayScale (a i)) := by
  have hβ := beta_limit r hu
  have hc := coeff_limit r hu hz
  have hcost := hc.mul (hz.pow 2)
  have hsq : Tendsto (fun i => primeGap (a i)^2) atTop (𝓝 0) := by simpa using r.delta_zero.pow 2
  have hlim : z^2/16-ε/2 < 1/16*z^2 := by linarith
  have hz' := slope_range hz
  have hsmall : z^2/16-ε/2 ≤ 1 := by
    nlinarith only [he,hz'.1,hz'.2]
  filter_upwards [r.grow.eventually eventually_large,eventually_deep r.scale,
    eventually_absorb he r.scale,eventually_band r hu,
    hβ.eventually (Ioo_mem_nhds (by norm_num : (0:ℝ) < 1/16) (by norm_num : (1:ℝ)/16 < 1/8)),
    hc.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1/16)),
    hcost.eventually (Ioi_mem_nhds hlim),
    r.sparse.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    r.delta_zero.eventually (Iio_mem_nhds zero_lt_one),
    hsq.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/(2*10^10)))]
    with i hi hdeep ha hband hb hc' hcost' hn hd hs
  have hq := (least_spec (a i)).1.pos
  have h4 : 4*quota (a i) ≤ leastPrime (a i) := by
    have ht : (quota (a i):ℝ)/leastPrime (a i) < 1/4 := hn
    rw [div_lt_iff₀ (by positivity)] at ht
    exact_mod_cast (by linarith : 4*(quota (a i):ℝ) ≤ leastPrime (a i))
  have hlocal := hband.local_bound h4 hb.1.le hb.2.le (le_of_lt hc') (le_of_lt hd)
  have hg := (SharpSum.scale_pos (a i)).le
  have hbnd := local_weaken hlocal (mul_le_mul_of_nonneg_right (le_of_lt hcost') hg)
  have hfar := (mul_le_of_le_one_left hg hsmall).trans
    ((close_scale (le_of_lt hd)).le.trans (distant_dominates _ hq (le_of_lt hs)))
  obtain ⟨_,hp,hp'⟩ := second_spec (a i)
  have hh : 2^(a i) ≤ H (a i) := by
    have := hband.fits
    unfold quota at h4
    omega
  have hen := all_times (separated_far hi.2 hdeep) (prime_admissible hi.1)
    (fun d h1 h2 => hp' d (quota_split hi.1 h2) h1) hh hbnd hfar
  exact hen.trans (absorb_cube hi.2 _ ha le_rfl)

end Delay.Observation
