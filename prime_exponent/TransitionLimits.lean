import TransitionScale
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Transition

/- Combine the all-times bound with the explicit lower event before taking the limit. -/
open Endpoint SharpSum
variable {H N p q t d j x y r m k : ℕ} {S F : State} {a L : ℕ → ℕ} {b : ℝ}


lemma log_cost (hk : 0 < k) (hn : 10^25 ≤ quota k) (hg : Deep k)
    (h : Room H (quota k) (leastPrime k) d) (hp : secondPrime k < H) :
    0 < primeMean k H ∧ -log (primeMean k H) ≤ 7*height k+(d:ℝ)*hi (quota k) (leastPrime k) d ^ 2/(1-hi (quota k) (leastPrime k) d ^ 2) := by
  have ⟨hl,_,hu,hu'⟩ := h.rates
  have hsize := h.size
  have hq := h.space
  have hn4 : 4 ≤ (quota k:ℝ) := by exact_mod_cast h.large
  have hn0 : 0 < (quota k:ℝ) := by linarith
  have hH : 0 < H := by omega
  have hc : (H:ℝ) ≤ 2*leastPrime k := by exact_mod_cast (show H ≤ 2*leastPrime k by omega)
  have he : (H:ℝ) ≤ (quota k:ℝ)^3 := by
    have hb := count_bound (separated_far hn hg)
    rw [pow_succ,mul_comm]
    apply hc.trans
    exact mul_le_mul (by linarith only [hn4]) hb (by positivity) hn0.le
  have hb : 1/(quota k:ℝ)^3 ≤ lo (quota k) H := by
    unfold lo
    exact (one_div_le_one_div_of_le (by positivity) he).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  exact cost_upper h.gap hl hu hu' hn4 hb (finite_shift hk hn h hp)

def bound (k r : ℕ) :=
  7*(height k/width k)+(1+relative k r)*top k r ^ 2/(1-ceiling k r ^ 2)

lemma log_upper (hk : 0 < k) (hn : 10^25 ≤ quota k) (hg : Deep k)
    (hr : 0 < r) (h : Room (len k r) (quota k) (leastPrime k) (last k r)) :
    0 < primeMean k (len k r) ∧ rate k r ≤ bound k r := by
  obtain ⟨hp,hu⟩ := log_cost hk hn hg h (Nat.lt_add_of_pos_right hr)
  have hd := gap_pos k
  have hs : (last k r:ℝ)*ceiling k r ^ 2 ≤ (1+relative k r)*top k r ^ 2*width k := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (show (last k r:ℝ) ≤ (gap k:ℝ)+r by exact_mod_cast (Nat.sub_le (gap k+r) 1))
      (sq_nonneg _))
    rw [hi_eq,width_formula,relative]
    apply le_of_eq
    field_simp
  have he : 0 < 1-ceiling k r ^ 2 := by
    have hx := h.rates.2.2
    unfold ceiling
    nlinarith [hx.1,hx.2]
  have hw := width_pos k
  refine ⟨hp,(div_le_iff₀ hw).mpr (hu.trans ?_)⟩
  rw [bound,add_mul,mul_assoc,div_mul_cancel₀ _ hw.ne',div_mul_eq_mul_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hs he.le)

namespace Near
variable (h : Near a L)
include h

lemma bound_limit : Tendsto (fun i => bound (a i) (L i)) atTop (𝓝 1) := by
  have hc : Tendsto (fun i => ceiling (a i) (L i)) atTop (𝓝 0) := by
    simp only [hi_eq]
    simpa only [one_mul] using h.coefficients.2.mul h.toRegime.sparse
  have hu := ((Endpoint.height_limit h.toRegime).const_mul 7).add
    (((h.little.const_add 1).mul (h.coefficients.2.pow 2)).div ((hc.pow 2).const_sub 1)
      (by norm_num))
  norm_num only [one_pow,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,
    sub_zero,mul_zero,zero_add,add_zero,mul_one,div_one] at hu
  exact hu

lemma above : ∀ᶠ i in atTop, 0 < primeMean (a i) (len (a i) (L i)) ∧
    rate (a i) (L i) ≤ bound (a i) (L i) := by
  filter_upwards [h.grow.eventually eventually_large,eventually_deep h.scale,h.positive,h.fits]
    with i hi' hd hr hs
  exact log_upper hi'.1 hi'.2 hd hr hs.1

lemma far : ∀ᶠ i in atTop, width (a i) ≤ farRate (quota (a i)) (leastPrime (a i)) := by
  filter_upwards [h.toRegime.delta_zero.eventually
    (Iio_mem_nhds (by norm_num : (0:ℝ) < 2/(3*10^10)))] with i hi'
  rw [width,farRate,speed_eq _ (least_spec _).1.pos]
  have he : primeGap (a i) < 2/(3*10^10) := hi'
  linarith only [mul_le_mul_of_nonneg_right he.le
    (show 0 ≤ (quota (a i):ℝ)^2/leastPrime (a i) by positivity)]

lemma below (hb : 0 ≤ b) : ∀ᶠ i in atTop,
    gain (a i) (L i) b - 4*(height (a i)/width (a i)) ≤ rate (a i) (L i) := by
  filter_upwards [h.grow.eventually eventually_large,eventually_deep h.scale,h.fits,h.far,h.above,
    (h.gains b).eventually (Iio_mem_nhds (sub_lt_self 1 (exp_pos (-b))))]
    with i hi' hd hs hf hp hg
  let k := a i
  let r := L i
  have hq := (least_spec k).1.pos
  have hl := (second_spec k).2.1
  have hbnd := local_bound (H:=len k r) (N:=quota k) hb (large_N hi'.2).1 hq hl (Nat.le_add_right _ _) hs.2
  rw [cost_id k r b] at hbnd
  have hw := width_pos k
  have hf' : gain k r b * width k ≤ farRate (quota k) (leastPrime k) :=
    (mul_le_of_le_one_left hw.le (show gain k r b ≤ 1 from le_of_lt hg)).trans hf
  have hN := split_big (least_spec k)
  have hh : quota k ≤ len k r := by unfold len quota; omega
  have hu := all_times (separated_far hi'.2 hd) (prime_admissible hi'.1)
    (fun m h1 h2 => (second_spec k).2.2 m (quota_split hi'.1 h2) h1) hh hbnd hf'
  have ht := log_le_log hp.1 hu
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp,log_mul (by norm_num) (by positivity),
    log_pow] at ht
  norm_num only [Nat.cast_ofNat] at ht
  have hnn : (2587:ℝ) ≤ quota k := by exact_mod_cast (show 2587 ≤ quota k from
    le_trans (by norm_num) hi'.2)
  have hc := log_le_log (by norm_num) hnn
  change log (primeMean k (len k r)) ≤ log 2587 + 3 * log (quota k:ℝ) + -(gain k r b * width k) at ht
  change gain k r b - 4*(log (quota k:ℝ)/width k) ≤ -log (primeMean k (len k r))/width k
  rw [le_div_iff₀ hw,sub_mul,mul_assoc,div_mul_cancel₀ _ hw.ne']
  linarith only [hc,ht]

end Near
end Delay.Observation.Transition
