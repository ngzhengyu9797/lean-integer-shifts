import Critical
import Sparse
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Field

open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace ShiftDensity
variable {m N p H B q : ℕ} {r : ℕ → ℕ}

lemma consecutive_good (h : r p ≤ m) (hp : r p ≤ p) :
    Good r p (fun i : Fin m => i.val) := by
  unfold Good
  have inc : range (r p) ⊆ univ.image (red p (fun i : Fin m => i.val)) := by
    intro a ha
    have ha' := mem_range.mp ha
    exact mem_image.mpr ⟨⟨a,ha'.trans_le h⟩,mem_univ _, Nat.mod_eq_of_lt (ha'.trans_le hp)⟩
  simpa using card_le_card inc

lemma factor_pos (hr : ∀ p : ℕ, p.Prime → r p < m) (hl : ∀ p : ℕ, p.Prime → r p ≤ p)
    (p : ℕ) : 0 < factor r m p := by
  rw [factor]
  split
  next hp =>
    have hx := red_mem hp.pos (good_period r p) (consecutive_good (hr p hp).le (hl p hp))
    exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨_,hx⟩)) (pow_pos (Nat.cast_pos.mpr hp.pos) _)
  · norm_num

lemma defect_le (hm : 2 ≤ m) (hr : ∀ p : ℕ, p.Prime → r p < m) (p : ℕ) :
    1 - factor r m p ≤ major m p := by
  rw [factor]
  split
  next hp =>
    rw [← freq_not hp.pos]
    exact le_trans (freq_mono fun _ => too_few (hr p hp)) (sparse_bound hm hp.pos le_rfl)
  · rw [sub_self]; exact major_nonneg _ _

def density (r : ℕ → ℕ) (m : ℕ) := ∏' p, factor r m p

theorem product_positive (hm : 2 ≤ m) (hr : ∀ p : ℕ, p.Prime → r p < m)
    (hl : ∀ p : ℕ, p.Prime → r p ≤ p) :
    HasProd (factor r m) (density r m) ∧ 0 < density r m := by
  let f := fun p => factor r m p - 1
  have he : (fun p => 1 + f p) = factor r m := by funext p; simp [f]
  have hs : Summable (fun p => ‖f p‖) := by
    apply Summable.of_nonneg_of_le (fun p => norm_nonneg _) _ (sum_major m)
    intro p
    rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (factor_le r m p)),neg_sub]
    exact defect_le hm hr p
  have hne : ∀ p, 1 + f p ≠ 0 := by
    intro p
    rw [show 1 + f p = factor r m p from congrFun he p]
    exact (factor_pos hr hl p).ne'
  have hn := tprod_one_add_ne_zero_of_summable hne hs
  have h := multipliable_one_add_of_summable hs
  rw [he] at h
  change (∏' p, (fun i => 1 + f i) p) ≠ 0 at hn
  simp only [f,add_sub_cancel] at hn
  refine ⟨h.hasProd,lt_of_le_of_ne ?_ hn.symm⟩
  exact ge_of_tendsto h.hasProd.tendsto_prod_nat
    (Eventually.of_forall fun _ => prod_nonneg fun _ _ => factor_nonneg _ _ _)
end ShiftDensity
