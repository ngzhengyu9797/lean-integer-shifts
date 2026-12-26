import Witness
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : State}


open Filter Topology MeasureTheory

def pairMean (N : ℕ) := expectedDelay (boxSize N) N (firstMod N) (twoQuota N)

lemma pair_summable (hn : 10^9 ≤ N) :
    Summable (lag (boxSize N) N (firstMod N) (twoQuota N)) := by
  have h := witness_pair hn
  have hs : Summable (fun i => P (boxSize N) i (fun s => K (secondMod N) s < N)) := by
    apply summable_of_sum_range_le (fun _ => P_nn _ _ _) (c:=leftTime N (secondMod N) ∅)
    intro t
    have hn' : 0 ≤ avg (boxSize N) t (leftTime N (secondMod N)) := E_nn (left_nn h.big)
    have he := left_sum h t
    unfold boxSize at *
    linarith only [hn',he]
  apply Summable.of_nonneg_of_le (fun _ => P_nn _ _ _) _ hs
  intro i
  apply P_mono
  rintro s ⟨hq,hf⟩
  by_contra! hp
  apply hf
  intro m
  by_cases h1 : m = firstMod N
  · subst m; simpa [twoQuota,gridQuota] using hq
  by_cases h2 : m = secondMod N
  · subst m; rw [second_quota]; exact hp
  simp [twoQuota,gridQuota,h1,h2]

/-- An explicit lower bound for every N beyond one billion, using two
consecutive members of the grid. No primality restriction is placed on them. -/
theorem pair_lower (hn : 10^9 ≤ N) :
    (N:ℝ)^(1/3:ℝ)/10^7 ≤ pairMean N := by
  have h := witness_pair hn
  have ha := scaled_excess h rfl (by omega) (scale_witness hn)
  have hb := delay_from_excess h (second_quota N) (pair_summable hn)
  apply le_trans _ (ha.trans hb)
  unfold unitScale
  exact le_of_eq (by ring)

/-- The matching orders of growth for the explicit pair. -/
theorem pair_bounds (hn : 10^25 ≤ N) :
    (N:ℝ)^(1/3:ℝ)/10^7 ≤ pairMean N ∧ pairMean N ≤ 10^50*(N:ℝ)^(1/3:ℝ) := by
  have h : 10^9 ≤ N := by omega
  exact ⟨pair_lower h,(finite_and_limit hn (box_large h) (witness_quota h) 0).2.2.2.2⟩

/-- In particular, every smaller power fails, for any fixed coefficient. -/
theorem no_smaller_power {α : ℝ} (ha : α < 1/3) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^α < pairMean n := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3-α)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (10^9 : ℕ),ht.eventually (eventually_gt_atTop (C*10^7))]
    with n hn hc
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  change C*10^7 < (n:ℝ)^(1/3-α) at hc
  rw [Real.rpow_sub hn',lt_div_iff₀ (by positivity)] at hc
  apply lt_of_lt_of_le _ (pair_lower hn)
  rw [lt_div_iff₀ (by norm_num)]
  linarith only [hc]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → ℕ → Fin (boxSize N)}

/-- The lower bound is for the actual difference of stopping times on
a uniform stream. The interval may start at any natural number. -/
theorem sharp_delay (hn : 10^9 ≤ N) (hx : UniformStream μ X) (a : ℕ) :
    Integrable (extra X a N (firstMod N) (twoQuota N)) μ ∧
    (N:ℝ)^(1/3:ℝ)/10^7 ≤ ∫ ω, extra X a N (firstMod N) (twoQuota N) ω ∂μ := by
  obtain ⟨hi,he⟩ := expected_integral hx (witness_quota hn) (box_large hn) a (pair_summable hn)
  exact ⟨hi,(pair_lower hn).trans_eq he.symm⟩

#print axioms av_crt
#print axioms inc_stats
#print axioms second_lo
#print axioms fourth_hi
#print axioms delay_from_excess
#print axioms scaled_excess
#print axioms scale_witness
#print axioms pair_summable
#print axioms pair_lower
#print axioms pair_bounds
#print axioms no_smaller_power
#print axioms sharp_delay

end Delay

