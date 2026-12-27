import BoundaryTilt
open Real Filter Topology
noncomputable section
namespace Delay.Observation.Boundary
open SharpSum
variable {a L : ℕ → ℕ} {B : ℝ}

lemma far (r : Regime a) (C : ℝ) : ∀ᶠ i in atTop, C*decayScale (a i) ≤
    farRate (2^(a i)) (leastPrime (a i)) := by
  have hsq := (r.delta_zero.pow 2).const_mul C
  rw [show C*(0:ℝ)^2=0 by ring] at hsq
  filter_upwards [hsq.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 2/(3*10^10))),
    r.delta_zero.eventually (Iio_mem_nhds zero_lt_one)] with i hs hd
  rw [Observation.scale_eq (le_of_lt hd),farRate,speed_eq _ (least_spec _).1.pos]
  have he : C*primeGap (a i)^2 < 2/(3*10^10) := hs
  unfold quota
  linarith only [mul_le_mul_of_nonneg_right he.le
    (show (0:ℝ) ≤ ((2^(a i):ℕ):ℝ)^2/leastPrime (a i) by positivity)]

/-- For any prescribed coefficient B, all admissible intervals up to
(1+1/(32(B+1)))q eventually satisfy the corresponding upper bound. -/
theorem uniform_upper (r : Regime a) (hB : 0 ≤ B) :
    ∀ᶠ i in atTop, ∀ H, 2^(a i) ≤ H →
      lengthRatio (a i) H ≤ 1+1/(32*(B+1)) →
      primeMean (a i) H ≤ exp (-B*decayScale (a i)) := by
  let t := 32*(B+1)
  have ht : 4 ≤ t := by unfold t; linarith
  have ht0 : 0 < t := by linarith
  have hc := base_limit r t
  have hcost := hc.mul_const (t^2)
  have hlim : B+1/2 < 1/(16*t)*t^2 := by
    rw [show 1/(16*t)*t^2 = t/16 by field_simp]
    unfold t
    linarith
  filter_upwards [r.grow.eventually eventually_large,eventually_deep r.scale,
    eventually_absorb zero_lt_one r.scale,far r (B+1/2),
    hc.eventually (Ioi_mem_nhds (by positivity : (0:ℝ) < 1/(16*t))),
    hcost.eventually (Ioi_mem_nhds hlim),
    r.sparse.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    r.delta_zero.eventually (Iio_mem_nhds zero_lt_one)]
    with i hi hdeep ha hfar hc' hcost' hn hd
  intro H hh hu
  have hq := (least_spec (a i)).1.pos
  have h4 : 4*quota (a i) ≤ leastPrime (a i) := by
    have ht' : (quota (a i):ℝ)/leastPrime (a i) < 1/4 := hn
    rw [div_lt_iff₀ (by positivity)] at ht'
    exact_mod_cast (by linarith : 4*(quota (a i):ℝ) ≤ leastPrime (a i))
  have hlocal := local_estimate ht hu h4 (le_of_lt hd) (le_of_lt hc')
  have hg := (SharpSum.scale_pos (a i)).le
  have hbnd := local_weaken hlocal (mul_le_mul_of_nonneg_right (le_of_lt hcost') hg)
  obtain ⟨_,_,hp'⟩ := second_spec (a i)
  have hen := all_times (separated_far hi.2 hdeep) (prime_admissible hi.1)
    (fun d h1 h2 => hp' d (quota_split hi.1 h2) h1) hh hbnd hfar
  have he := absorb_cube hi.2 _ (β:=B+1) ha (show (B+1-1/2)*decayScale (a i) ≤
      (B+1/2)*decayScale (a i) by apply le_of_eq; ring)
  rw [add_sub_cancel_right] at he
  exact hen.trans he

lemma witness_range (r : Regime a)
    (hu : Tendsto (fun i => lengthRatio (a i) (L i)) atTop (𝓝 1)) :
    ∀ᶠ i in atTop, 2 ≤ a i ∧ 10^25 ≤ 2^(a i) ∧
      16*2^(a i) ≤ L i ∧ L i ≤ 2*leastPrime (a i) := by
  filter_upwards [r.grow.eventually eventually_large,r.grow.eventually (eventually_ge_atTop 2),
    r.sparse.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/32)),
    hu.eventually (Ioo_mem_nhds (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ) < 2))]
    with i hi h2 hn hL
  have hq := (least_spec (a i)).1.pos
  have h1 : ((2^(a i):ℕ):ℝ)/leastPrime (a i) < 1/32 := hn
  have h3 : (1:ℝ)/2 < (L i:ℝ)/leastPrime (a i) := hL.1
  have h4 : (L i:ℝ)/leastPrime (a i) < 2 := hL.2
  rw [div_lt_iff₀ (by positivity)] at h1 h4
  rw [lt_div_iff₀ (by positivity)] at h3
  exact ⟨h2,hi.2,by exact_mod_cast (by linarith : 16*((2^(a i):ℕ):ℝ) ≤ L i),
    by exact_mod_cast h4.le⟩

theorem boundary_bounds (r : Regime a)
    (hu : Tendsto (fun i => lengthRatio (a i) (L i)) atTop (𝓝 1)) (hB : 0 ≤ B) :
    ∀ᶠ i in atTop, (1/16:ℝ)^(2^(a i):ℕ) ≤ primeMean (a i) (L i) ∧
      primeMean (a i) (L i) ≤ exp (-B*decayScale (a i)) := by
  filter_upwards [witness_range r hu,uniform_upper r hB,
    hu.eventually (Iio_mem_nhds (show (1:ℝ) < 1+1/(32*(B+1)) from
      lt_add_of_pos_right _ (by positivity)))] with i hw he hL
  obtain ⟨hk,hn,hh,hq⟩ := hw
  exact ⟨witness hk hn hh hq,he _ (by omega) (le_of_lt hL)⟩

/-- Includes approaches to q from either side and all crossings of p. -/
theorem boundary_rate (r : Regime a)
    (hu : Tendsto (fun i => (L i:ℝ)/leastPrime (a i)) atTop (𝓝 1)) :
    Tendsto (fun i => -log (primeMean (a i) (L i)) / decayScale (a i)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [boundary_bounds r (L:=L) hu (le_max_right b 0)] with i hi
  exact (le_max_left _ _).trans (log_of_upper (SharpSum.scale_pos _)
    (lt_of_lt_of_le (by positivity) hi.1) hi.2)

end Delay.Observation.Boundary
