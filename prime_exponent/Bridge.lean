import Moments
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : State}


open Filter Topology
variable {R : ℕ → ℕ}

/-- Averaged remaining cost decreases by one per active draw in expectation. -/
lemma left_sum (h : Pair N p q) (t : ℕ) :
    (∑ i ∈ range t, P (p*q) i (fun s => K p s < N)) + avg (p*q) t (leftTime N p) =
      leftTime N p ∅ := by
  induction t with
  | zero => simp [avg,E]
  | succ t ih =>
    have e : avg (p*q) (t+1) (leftTime N p) + P (p*q) t (fun s => K p s < N) =
        avg (p*q) t (leftTime N p) := by
      rw [avg_next]
      change _ + avg (p*q) t (fun s => ind (K p s < N)) = _
      rw [← avg_add]
      simp only [nextAv,left_av h.hh h.hp (dvd_mul_right p q) h.big,sub_add_cancel]
    rw [sum_range_succ]
    linarith

lemma excess_vanish (h : Pair N p q) :
    Tendsto (fun t => avg (p*q) t (excess N p q)) atTop (𝓝 0) := by
  have hs : Summable (fun i => P (p*q) i (fun s => K p s < N)) := by
    apply summable_of_sum_range_le (fun _ => P_nn _ _ _) (c:=leftTime N p ∅)
    intro t
    have hn : 0 ≤ avg (p*q) t (leftTime N p) := E_nn (left_nn h.big)
    linarith [left_sum h t]
  have hl := hs.tendsto_atTop_zero.const_mul (leftTime N p ∅)
  rw [mul_zero] at hl
  apply squeeze_zero (fun _ => E_nn fun _ => le_max_right _ _) _ hl
  intro t
  change _ ≤ leftTime N p ∅ * avg (p*q) t (fun s => ind (K p s < N))
  rw [← avg_mul]
  apply avg_le
  intro s _
  have h0 := left_nn h.big s
  apply le_trans (b:=leftTime N p s)
  · exact max_le (sub_le_self _ (left_nn h.first _)) h0
  by_cases hf : K p s < N
  · simp only [ind,if_pos hf,mul_one]
    unfold leftTime
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [mem_Ico,K,res,image_empty,card_empty,Nat.zero_le,true_and]
      exact (mem_Ico.mp hj).2
    · exact fun j hj _ => zero_le_one.trans (cost_bounds h.big (mem_Ico.mp hj).2).1
  · simp [ind,hf,left_zero (le_of_not_gt hf)]

lemma excess_step (h : Pair N p q) (hr : R p = N) (s : State) :
    excess N p q s ≤ ind (waiting N q R s) + nextAv (p*q) (excess N p q) s := by
  have he : diff N p q s - ind (K p s < N) + ind (K q s < N) ≤
      nextAv (p*q) (excess N p q) s := by
    apply le_trans (b:=nextAv (p*q) (diff N p q) s)
    · simp only [nextAv,diff,av_sub,left_av h.hh h.hp (dvd_mul_right p q) h.big,
        left_av h.hh h.hq (dvd_mul_left q p) h.first]
      linarith
    · exact av_mono fun _ _ => le_max_left _ _
  apply max_le
  · have ha : ind (K p s < N) ≤ ind (waiting N q R s) + ind (K q s < N) := by
      apply ind_le (add_nonneg (ind_nn _) (ind_nn _))
      intro hp
      by_cases hq : K q s < N
      · simpa [ind,hq] using (ind_nn (waiting N q R s))
      · have hw : waiting N q R s := ⟨le_of_not_gt hq,fun hd => by
          have := hd p; omega⟩
        simp [ind,hw,hq]
    linarith
  · apply add_nonneg (ind_nn _)
    exact div_nonneg (sum_nonneg fun _ _ => le_max_right _ _) (by positivity)

theorem delay_from_excess (h : Pair N p q) (hr : R p = N)
    (hs : Summable (lag (p*q) N q R)) :
    avg (p*q) N (excess N p q) ≤ expectedDelay (p*q) N q R := by
  have ha (t : ℕ) (ht : N ≤ t) :
      avg (p*q) N (excess N p q) ≤ (∑ i ∈ range t, lag (p*q) N q R i) +
        avg (p*q) t (excess N p q) := by
    induction t,ht using Nat.le_induction with
    | base => exact le_add_of_nonneg_left (sum_nonneg fun _ _ => P_nn _ _ _)
    | succ t ht ih =>
      rw [sum_range_succ,add_assoc,avg_next]
      apply ih.trans
      apply add_le_add le_rfl
      change avg (p*q) t _ ≤ avg (p*q) t (fun s => ind (waiting N q R s)) + _
      rw [← avg_add]
      exact avg_le fun s _ => excess_step h hr s
  have ht := hs.hasSum.tendsto_sum_nat.add (excess_vanish h)
  rw [add_zero] at ht
  exact ge_of_tendsto ht (eventually_atTop.2 ⟨N,ha⟩)

end Delay

