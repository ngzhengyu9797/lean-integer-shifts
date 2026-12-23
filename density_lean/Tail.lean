import Positive

open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace ShiftDensity
variable {m N p H B q : ℕ} {r : ℕ → ℕ}

-- Above H all residue patterns are the equality pattern of the tuple itself.
lemma bad_cover (hr : ∀ p : ℕ, p.Prime → r p < m) (hH : B ≤ H) :
    sel H (Partial (m:=m) r (below B)) ⊆ sel H (Universal (m:=m) r) ∪
      (Ico B (H+1)).biUnion (fun p => sel H (Sparse m p)) := by
  intro x hx
  obtain ⟨hb,hx'⟩ := inSel.mp hx
  apply mem_union.mpr
  by_cases hu : Universal r x
  · exact Or.inl (inSel.mpr ⟨hb,hu⟩)
  right
  unfold Universal at hu
  push Not at hu
  obtain ⟨p,hp,hf⟩ := hu
  have hpB : B ≤ p := le_of_not_gt fun h => hf (hx' p (mem_filter.mpr ⟨mem_range.mpr h,hp⟩))
  have hs := too_few (hr p hp) hf
  apply mem_biUnion.mpr
  by_cases hl : p ≤ H
  · exact ⟨p,mem_Ico.mpr ⟨hpB,Nat.lt_succ_of_le hl⟩, inSel.mpr ⟨hb,hs⟩⟩
  · refine ⟨H,mem_Ico.mpr ⟨hH,Nat.lt_succ_self _⟩,inSel.mpr ⟨hb,?_⟩⟩
    unfold Sparse at hs ⊢
    rw [red_small (p:=p) (x:=x) (fun i => (hb i).trans (lt_of_not_ge hl))] at hs
    rw [red_small hb]; exact hs

def tail (m B : ℕ) : ℝ := (∑' p, major m p) - ∑ p ∈ range B, major m p

lemma uniform_error (hm : 2 ≤ m) (hr : ∀ p : ℕ, p.Prime → r p < m)
    (hB : 0 < B) (hH : B ≤ H) :
    freq H (Partial (m:=m) r (below B)) - tail m B ≤ freq H (Universal (m:=m) r) := by
  have hc : (sel H (Partial (m:=m) r (below B))).card ≤ (sel H (Universal (m:=m) r)).card +
      ∑ p ∈ Ico B (H+1), (sel H (Sparse m p)).card :=
    (card_le_card (bad_cover hr hH)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have hs : (∑ p ∈ Ico B (H+1), major m p) ≤ tail m B := by
    unfold tail
    rw [le_sub_iff_add_le,add_comm,sum_range_add_sum_Ico _ (by omega : B ≤ H+1)]
    exact (sum_major m).sum_le_tsum _ fun i _ => major_nonneg _ _
  rw [sub_le_iff_le_add]
  calc
    _ ≤ freq H (Universal (m:=m) r) + ∑ p ∈ Ico B (H+1), freq H (Sparse m p) := by
      unfold freq
      rw [← sum_div, ← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hc
    _ ≤ _ := by
      apply add_le_add_right
      apply le_trans _ hs
      apply sum_le_sum
      intro p hp
      obtain ⟨hp1,hp2⟩ := mem_Ico.mp hp
      exact sparse_bound hm (hB.trans_le hp1) (Nat.le_of_lt_succ hp2)

theorem above (hm : 2 ≤ m) (hr : ∀ p : ℕ, p.Prime → r p < m)
    (hl : ∀ p : ℕ, p.Prime → r p ≤ p) :
    Tendsto (fun H => freq H (Universal (m:=m) r)) atTop (𝓝 (density r m)) ∧
    HasProd (factor r m) (density r m) ∧ 0 < density r m := by
  have h := product_positive hm hr hl
  have hp := h.1.tendsto_prod_nat
  refine ⟨tendsto_order.mpr ⟨?_,fun _ hb => upper_eventually hp hb⟩,h⟩
  intro a ha
  have ht : Tendsto (tail m) atTop (𝓝 0) := by
    simpa [tail] using ((sum_major m).hasSum.tendsto_sum_nat.const_sub (∑' p, major m p))
  have hc := hp.sub ht
  rw [sub_zero] at hc
  obtain ⟨B,hB,hlo⟩ := ((eventually_gt_atTop 0).and (hc.eventually (lt_mem_nhds ha))).exists
  have hf := (finite_limit r m B).sub_const (tail m B)
  filter_upwards [eventually_ge_atTop B,hf.eventually (lt_mem_nhds hlo)] with H hH ha'
  exact lt_of_lt_of_le ha' (uniform_error hm hr hB hH)
end ShiftDensity
