import SecondBounds
open Real Filter Topology
noncomputable section
namespace Delay.Observation.SecondOrder
open Endpoint SharpSum Prefactor
variable {k N H q d j : ℕ} {a : ℕ → ℕ} {x y z u r b c δ w : ℝ}

/-- Error after removing the first two terms of the saddle exponent. -/
def remainder (k : ℕ) := log (Prefactor.core k) + width k - 2*decayScale k

lemma gap_id (k : ℕ) : primeGap k = (gap k:ℝ)/leastPrime k := by
  have hq := (least_spec k).1.pos
  rw [primeGap,relGap,Endpoint.split,Nat.cast_add,add_div,div_self (by positivity)]
  ring

lemma scale_width (hd : primeGap k ≤ 1) : decayScale k = primeGap k*width k := by
  rw [Observation.scale_eq hd,width]
  ring

theorem remainder_bounds (h : Room (size k) (quota k) (leastPrime k) (gap k)) :
    -59*primeGap k*decayScale k ≤ remainder k ∧ remainder k ≤ 3*density k^2-primeGap k*decayScale k := by
  have hq := (least_spec k).1.pos
  have hd : primeGap k ≤ 1 := by
    rw [gap_id,div_le_one (by positivity)]
    exact_mod_cast (by have := h.space; omega : gap k ≤ leastPrime k)
  have hn : quota k ≤ gap k := by
    have hu := quota_ratio k
    rw [gap_id,div_le_div_iff_of_pos_right (by positivity)] at hu
    exact_mod_cast hu
  rw [remainder,scale_width hd,gap_id,width_formula,density,Prefactor.core,Prefactor.count]
  obtain ⟨ha,hb⟩ := expansion h hn
  constructor <;> linarith only [ha,hb]

lemma scaled_core (r : Regime a) :
    Tendsto (fun i => remainder (a i) / decayScale (a i)) atTop (𝓝 0) := by
  have hl := r.delta_zero.const_mul (-59)
  rw [mul_zero] at hl
  have ht := ((r.sparse.pow 2).const_mul 3).div_atTop r.scale_grows
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht
  · filter_upwards [room r] with i hi
    exact (le_div_iff₀ (SharpSum.scale_pos _)).mpr (remainder_bounds hi).1
  filter_upwards [room r] with i hi
  have hp := SharpSum.scale_pos (a i)
  exact div_le_div_of_nonneg_right ((remainder_bounds hi).2.trans
    (sub_le_self _ (mul_pos (delta_pos _) hp).le)) hp.le

lemma density_pos (k : ℕ) : 0 < density k := by
  have := (least_spec k).1.pos
  unfold density quota
  positivity

lemma density_cost (r : Regime a) :
    Tendsto (fun i => log (density (a i)) / decayScale (a i)) atTop (𝓝 0) := by
  have ht := r.scale.neg
  rw [neg_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [r.grow.eventually eventually_large,eventually_deep r.scale] with i hi hg
    let k := a i
    have hn : 0 < (quota k:ℝ) := by unfold quota; positivity
    have hq := (least_spec k).1.pos
    have hu : (leastPrime k:ℝ) ≤ (quota k:ℝ)^2 := count_bound (separated_far hi.2 hg)
    have hc := log_le_log (by positivity) hu
    rw [log_pow,Nat.cast_ofNat] at hc
    change -(log (quota k:ℝ) / decayScale k) ≤ log ((quota k:ℝ)/leastPrime k)/decayScale k
    rw [← neg_div,div_le_div_iff_of_pos_right (SharpSum.scale_pos _),
      log_div hn.ne' (by positivity)]
    linarith only [hc]
  filter_upwards [r.sparse.eventually (Iio_mem_nhds zero_lt_one)] with i hi
  exact div_nonpos_of_nonpos_of_nonneg (log_nonpos (density_pos _).le (le_of_lt hi))
    (SharpSum.scale_pos _).le

end Delay.Observation.SecondOrder
