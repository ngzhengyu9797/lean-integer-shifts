import PrefCompare
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Prefactor
open Endpoint SharpSum
variable {H N p q t m n d j k : ℕ} {S : State} {a : ℕ → ℕ} {A : State → Prop}

lemma coefficients (r : Regime a) :
    Tendsto (fun i => lowCoeff (a i)) atTop (𝓝 1) ∧
    Tendsto (fun i => highCoeff (a i)) atTop (𝓝 1) := by
  obtain ⟨hf,ho⟩ := factors r
  have hu : Tendsto (fun i => high (a i)) atTop (𝓝 0) := by
    simp only [high_eq]
    simpa only [one_mul] using ho.mul r.sparse
  have hs : Tendsto (fun i => (quota (a i):ℝ)/size (a i)) atTop (𝓝 0) := by
    have ht := r.sparse.div (Boundary.next_length r) one_ne_zero
    rw [zero_div] at ht
    apply ht.congr'
    filter_upwards with i
    exact div_div_div_cancel_right₀ (show (leastPrime (a i):ℝ) ≠ 0 by
      exact_mod_cast (least_spec (a i)).1.pos.ne') _ _
  have hh : Tendsto (fun i => hold (size (a i)) (quota (a i))) atTop (𝓝 1) := by
    simpa only [sub_zero,div_one] using (tendsto_const_nhds (x:=(1:ℝ))).div
      (hs.const_sub 1) (by norm_num)
  constructor
  · simpa only [mul_zero,sub_zero,one_pow,one_mul] using
      (((hu.const_mul 2).const_sub 1).mul (hf.pow 2)).mul hh
  simpa only [one_pow,one_mul] using (ho.pow 2).mul hh

lemma negligible (r : Regime a) :
    ∀ᶠ i in atTop, 0 < primeMean (a i) (size (a i)) ∧
      tailCap (quota (a i)) ≤ exp (-width (a i))*primeMean (a i) (size (a i)) := by
  have ht := r.delta_zero.mul r.sparse
  rw [zero_mul] at ht
  filter_upwards [Endpoint.normalized r,
    (endpoint_rate r).eventually (Iio_mem_nhds (by norm_num : (1:ℝ)<2)),
    ht.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/(9*10^10)))] with i hi hu hb
  let k := a i
  have hp : 0 < primeMean k (size k) := hi.1
  have hw := width_pos k
  have hd : -log (primeMean k (size k)) / width k < 2 := hu
  have ha : primeGap k * ((quota k:ℝ)/leastPrime k) < 1/(9*10^10) := hb
  have hn : 0 < (quota k:ℝ) := by unfold quota; positivity
  have h1 : 3*width k ≤ 1/(3*10^10)*(quota k:ℝ) := by
    rw [width]
    linear_combination 3 * (mul_le_mul_of_nonneg_right ha.le hn.le)
  refine ⟨hp,?_⟩
  change exp (-(1/(3*10^10))*(quota k:ℝ)) ≤ exp (-width k)*primeMean k (size k)
  rw [← exp_log hp,← exp_add,exp_le_exp]
  linarith only [h1,(div_lt_iff₀ hw).mp hd]

lemma ratio_bounds (r : Regime a) :
    ∀ᶠ i in atTop, let k := a i
      0 < mainTerm k ∧ lowCoeff k ≤ primeMean k (size k) / mainTerm k ∧
      primeMean k (size k) / mainTerm k ≤ highCoeff k / (1-exp (-width k)) := by
  filter_upwards [r.grow.eventually eventually_large,room r,negligible r] with i hi hh hc
  let k := a i
  obtain ⟨h1,h2⟩ := finite hi.1 hi.2 hh
  obtain ⟨hl,hu⟩ := compare hi.2 hh
  have hx : 0 < 1-exp (-width k) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (width_pos k)))
  have hy : (1-exp (-width k))*primeMean k (size k) ≤ highCoeff k*mainTerm k := by
    change primeMean k (size k) ≤ _ at h2
    dsimp [k] at *
    linarith only [hc.2,h2,hu]
  have h0 : 0 ≤ mainTerm k := mul_nonneg (sq_nonneg _) (share_nn _ _ _)
  have hp : 0 < mainTerm k := by
    apply lt_of_le_of_ne h0
    intro he
    have hb := (mul_pos hx hc.1).trans_le hy
    rw [← he,mul_zero] at hb
    exact lt_irrefl _ hb
  refine ⟨hp,(le_div_iff₀ hp).mpr (hl.trans h1), (div_le_div_iff₀ hp hx).mpr ?_⟩
  rw [mul_comm]
  exact hy

/-- At the first length beyond p the prefactor relative to exact avoidance
of the interior pairs is (N/q)^2, with relative error tending to zero. -/
theorem endpoint_prefactor (r : Regime a) :
    Tendsto (fun i => primeMean (a i) (size (a i)) / mainTerm (a i)) atTop (𝓝 1) := by
  have ht := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp r.width_grows)
  have hu := (coefficients r).2.div (ht.const_sub 1) (by norm_num)
  rw [sub_zero,div_one] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (coefficients r).1 hu
    ((ratio_bounds r).mono fun _ hi => hi.2.1) ((ratio_bounds r).mono fun _ hi => hi.2.2)

end Delay.Observation.Prefactor
