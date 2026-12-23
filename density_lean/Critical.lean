import Boxes
import Reciprocal

open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace ShiftDensity
variable {m N p H B q : ℕ} {r : ℕ → ℕ}

lemma impossible [NeZero q] (h : m < N)
    (hs : ∀ p : ℕ, p.Prime → (p : ZMod q) = 1 → r p = N) (x : Tuple m) :
    ¬ Universal r x := by
  obtain ⟨p,hp,he⟩ := (Nat.infinite_setOf_prime_and_eq_mod (show IsUnit (1:ZMod q)
    from isUnit_one)).nonempty
  intro hu
  have hc := (hu p hp).trans card_image_le
  simp [hs p hp he] at hc
  omega

lemma factor_nonneg (r : ℕ → ℕ) (m p : ℕ) : 0 ≤ factor r m p := by
  unfold factor; split
  · exact freq_nonneg _ _
  · norm_num

lemma factor_le (r : ℕ → ℕ) (m p : ℕ) : factor r m p ≤ 1 := by
  unfold factor; split
  next hp =>
    have h := freq_nonneg p (fun x : Tuple m => ¬Good r p x)
    rw [freq_not hp.pos] at h
    exact sub_nonneg.mp h
  · exact le_rfl

-- Force two coordinates to coincide and count those lists by injection.
lemma duplicate_bound (n : ℕ) (hp : p.Prime) (he : r p = n+2) :
    factor r (n+2) p ≤ 1 - (p:ℝ)⁻¹ := by
  let dup (x : Tuple (n+1)) : Tuple (n+2) := Fin.cons (α:=fun _ => ℕ) (x 0) x
  let F := fun x : Tuple (n+2) => ¬Good r p x
  have hc : (box (n+1) p).card ≤ (sel p F).card := by
    apply card_le_card_of_injOn dup
    · intro x hx
      have hx' := inBox.mp hx
      apply inSel.mpr
      constructor
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [dup] using hx' 0
        · simpa [dup] using hx' j
      · intro hg
        unfold Good at hg
        have hi := card_image_iff.mp (le_antisymm card_image_le
          (show (univ : Finset (Fin (n+2))).card ≤ (univ.image (red p (dup x))).card by
            simpa [he] using hg))
        have e := hi (mem_univ (0:Fin (n+2))) (mem_univ (0:Fin (n+1)).succ) (by simp [red,dup])
        simp at e
    · intro x _ y _ hxy
      funext i
      simpa [dup] using congrFun hxy i.succ
  rw [boxCard] at hc
  have hpos := hp.pos
  have ha : (p:ℝ)⁻¹ ≤ freq p F := by
    calc
      _ = (p:ℝ)^(n+1) / (p:ℝ)^(n+2) := by rw [pow_succ _ (n+1)]; field_simp
      _ ≤ _ := by
        unfold freq
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast hc
  unfold F at ha
  rw [freq_not hp.pos] at ha
  rw [factor, if_pos hp]
  exact le_sub_comm.mp ha

lemma upper_eventually {D b : ℝ}
    (h : Tendsto (fun B => ∏ p ∈ range B, factor r m p) atTop (𝓝 D)) (hb : D < b) :
    ∀ᶠ H in atTop, freq H (Universal (m:=m) r) < b := by
  obtain ⟨B,hB⟩ := (h.eventually (gt_mem_nhds hb)).exists
  filter_upwards [(finite_limit r m B).eventually (gt_mem_nhds hB)] with H hH
  exact lt_of_le_of_lt (freq_mono fun x hx p hp => hx p (mem_filter.mp hp).2) hH

theorem critical [NeZero q] (hm : 2 ≤ m)
    (hs : ∀ p : ℕ, p.Prime → (p : ZMod q) = 1 → r p = m) :
    Tendsto (fun H => freq H (Universal (m:=m) r)) atTop (𝓝 0) := by
  have bound (p : ℕ) : factor r m p ≤ Real.exp (-recip q p) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [add_comm, ← sub_eq_add_neg, recip]
    split
    next h =>
      obtain ⟨n,hn⟩ : ∃ n, m = n + 2 := ⟨m-2,by omega⟩
      subst m
      exact duplicate_bound n h.1 (hs p h.1 h.2)
    next => rw [sub_zero]; exact factor_le _ _ _
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg (recip_nonneg q)).mp (recip_diverges q))
  have ht' : Tendsto (fun B => ∏ p ∈ range B, factor r m p) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · exact Eventually.of_forall fun B => prod_nonneg fun p _ => factor_nonneg _ _ _
    · apply Eventually.of_forall
      intro B
      simp only [Function.comp_apply, ← sum_neg_distrib, Real.exp_sum]
      exact prod_le_prod (fun _ _ => factor_nonneg _ _ _) fun p _ => bound p
  exact tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun H =>
    ha.trans_le (freq_nonneg _ _), fun _ hb => upper_eventually ht' hb⟩
end ShiftDensity
