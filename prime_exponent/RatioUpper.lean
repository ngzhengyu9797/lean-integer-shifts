import RatioCell
open Real Filter Topology
noncomputable section
namespace Delay.Observation.Ratio
open SharpSum Profile
variable {a H : ℕ → ℕ} {n k L : ℕ} {u z t ε : ℝ}

def mult (n : ℕ) (u z : ℝ) := z/(u^2*volume n u)
def gainCoeff (n k L : ℕ) (t : ℝ) :=
  weightAt n k L / (2*t*(lengthRatio k L)^2) - mass (lengthRatio k L) 1 / 4
def net (n k L : ℕ) (t : ℝ) := Joint.Model.rate (gainCoeff n k L t) (primeGap k*t)
  (1/quota k) (quota k/leastPrime k)

lemma Window.gain (h : Window n k L) (ht : 0 < t) (c : Joint.Model) (hH : c.H = L)
    (he : c.q = leastPrime k) (hd : secondPrime k ≤ c.d) :
    2*((primeGap k*t)^2/c.q)*gainCoeff n k L t ≤ c.tiltedGain (primeGap k*t) := by
  have hq := c.hq
  have hp := (second_spec k).1.1.pos
  have hm := c.collision_anti hp hd c.hh
  have hδ := delta_pos k
  have hcmp := mul_le_mul_of_nonneg_left (sub_le_sub_left hm (c.collision c.q))
    (show 0 ≤ primeGap k*t/2 by positivity)
  unfold Joint.Model.tiltedGain
  apply le_trans _ (sub_le_sub hcmp le_rfl)
  rw [c.collision_profile hq (c.hd.trans c.hh),c.collision_profile hp (hd.trans c.hh),
    div_self (by positivity : (c.q:ℝ) ≠ 0),he,hH]
  have hg : mass (lengthRatio k L) (primeRatio k) =
      mass (lengthRatio k L) 1 - primeGap k*weightAt n k L/(lengthRatio k L)^2 := by
    linarith only [h.diff]
  unfold lengthRatio primeRatio at hg
  rw [hg]
  have hq' := (least_spec k).1.pos
  have hL := hp.trans_le h.fits
  unfold gainCoeff lengthRatio
  apply le_of_eq
  field_simp
  ring

lemma Window.local_bound (h : Window n k L) (ht : 0 < t)
    (hq : 4*quota k ≤ leastPrime k)
    (hb : 0 ≤ gainCoeff n k L t) (hb' : gainCoeff n k L t ≤ 1/8)
    (hc : 0 ≤ net n k L t) (hg : primeGap k ≤ 1) :
    localBound L (quota k) (leastPrime k) (secondPrime k)
      (net n k L t * t ^ 2 * decayScale k) := by
  apply local_of_single (least_spec k).1 (second_spec k).2.1
  intro c j hH he hd hcop hj hj'
  have hh := c.free_bound (mul_pos (delta_pos k) ht) hcop
    (show 0 < quota k by unfold quota; positivity) hj hj' (by rwa [he])
    hb hb' (h.gain ht c hH he hd) (by rw [he]; exact hc)
  apply hh.trans_eq
  rw [he,Observation.scale_eq hg]
  unfold net
  congr 1
  ring

namespace Limits
variable (h : Limits a H n u z)
include h

lemma mult_pos : 0 < mult n u z :=
  div_pos h.zpos (mul_pos (sq_pos_of_pos h.upos) h.cell.bounds.1)

lemma split_id : volume n u * mult n u z = z/u^2 := by
  have := h.cell.bounds.1
  have := h.upos
  unfold mult
  field_simp

lemma exponent_id : exponent n u z = volume n u / 4 * (mult n u z)^2 := by
  have hv := h.cell.bounds.1
  have hu := h.upos
  have he : (n:ℝ)*u-tri n = volume n u*u^2 := by
    rw [volume,div_mul_cancel₀ _ (sq_pos_of_pos hu).ne']
  rw [exponent,he,mult]
  field_simp

lemma gain_lim :
    Tendsto (fun i => gainCoeff n (a i) (H (a i)) (mult n u z))
      atTop (𝓝 (volume n u/4)) := by
  have ht := h.mult_pos
  have hu := h.upos
  have hf := (h.weight.div ((h.length.pow 2).const_mul (2*mult n u z))
    (by positivity)).sub (h.mass_lim.div_const 4)
  have hv := h.cell.bounds.1
  rw [show z/(2*mult n u z*u^2)-volume n u/4 = volume n u/4 by
    unfold mult
    have := h.zpos
    field_simp
    ring] at hf
  exact hf

lemma net_lim :
    Tendsto (fun i => net n (a i) (H (a i)) (mult n u z))
      atTop (𝓝 (volume n u/4)) := by
  have hd := h.regime.delta_zero.mul_const (mult n u z)
  have hb := h.gain_lim
  have he := (Real.continuous_exp.tendsto _).comp (hd.const_mul 3)
  have hf := hb.sub (((hd.div_const 2).add (hb.mul h.regime.inv_quota)).add
    (((he.const_mul 256).const_add 2).mul h.regime.sparse))
  rw [zero_mul,zero_div,mul_zero,add_zero,mul_zero,add_zero,sub_zero] at hf
  exact hf

/-- Any fixed multiple of the decay scale fits inside the distant tail
eventually, even when the target coefficient exceeds one. -/
lemma far (B : ℝ) : ∀ᶠ i in atTop, B*decayScale (a i) ≤
    farRate (2^(a i)) (leastPrime (a i)) := by
  have hsq := (h.regime.delta_zero.pow 2).const_mul B
  rw [show B*(0:ℝ)^2=0 by ring] at hsq
  filter_upwards [hsq.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 2/(3*10^10))),
    h.regime.delta_zero.eventually (Iio_mem_nhds zero_lt_one)] with i hs hd
  rw [Observation.scale_eq (le_of_lt hd),farRate,speed_eq _ (least_spec _).1.pos]
  have he : B*primeGap (a i)^2 < 2/(3*10^10) := hs
  unfold quota
  linarith only [mul_le_mul_of_nonneg_right he.le
    (show (0:ℝ) ≤ ((2^(a i):ℕ):ℝ)^2/leastPrime (a i) by positivity)]

theorem upper (he : 0 < ε) :
    ∀ᶠ i in atTop, primeMean (a i) (H (a i)) ≤
      exp (-(exponent n u z-ε)*decayScale (a i)) := by
  have r := h.regime
  have hcost := h.net_lim.mul_const ((mult n u z)^2)
  have hlim : exponent n u z-ε/2 < volume n u/4*(mult n u z)^2 := by
    rw [h.exponent_id]
    linarith
  have hv : 0 < volume n u/4 := by linarith [h.cell.bounds.1]
  have hv' : volume n u/4 < 1/8 := by linarith [h.cell.bounds.2]
  filter_upwards [r.grow.eventually eventually_large,eventually_deep r.scale,
    eventually_absorb he r.scale,h.windows,h.gain_lim.eventually (Ioo_mem_nhds hv hv'),
    h.net_lim.eventually (Ioi_mem_nhds hv),hcost.eventually (Ioi_mem_nhds hlim),
    r.sparse.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    r.delta_zero.eventually (Iio_mem_nhds zero_lt_one),h.far (exponent n u z-ε/2)]
    with i hi hdeep ha hw hb hc hcost' hn hd hfar
  have hq := (least_spec (a i)).1.pos
  have h4 : 4*quota (a i) ≤ leastPrime (a i) := by
    have ht : (quota (a i):ℝ)/leastPrime (a i) < 1/4 := hn
    rw [div_lt_iff₀ (by positivity)] at ht
    exact_mod_cast (by linarith : 4*(quota (a i):ℝ) ≤ leastPrime (a i))
  have hlocal := hw.local_bound h.mult_pos h4 hb.1.le hb.2.le (le_of_lt hc) (le_of_lt hd)
  have hg := (SharpSum.scale_pos (a i)).le
  have hbnd := local_weaken hlocal (mul_le_mul_of_nonneg_right (le_of_lt hcost') hg)
  obtain ⟨_,hp,hp'⟩ := second_spec (a i)
  have hh : 2^(a i) ≤ H (a i) := by
    have := hw.fits
    unfold quota at h4
    omega
  have hen := all_times (separated_far hi.2 hdeep) (prime_admissible hi.1)
    (fun d h1 h2 => hp' d (quota_split hi.1 h2) h1) hh hbnd hfar
  exact hen.trans (absorb_cube hi.2 _ ha le_rfl)

end Limits
end Delay.Observation.Ratio
