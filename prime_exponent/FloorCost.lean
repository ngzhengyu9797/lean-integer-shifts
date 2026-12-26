import Sharpness
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : Finset ℕ}

lemma middle_floor (hn : 2 ≤ N) (hq : 2*N ≤ q) (ht : N ≤ t) (ht' : t ≤ 2*N)
    (hx : 0 < barrier N q) :
    P H t (middle N H q) * (barrier N q)^2 ≤ price N (barrier N q) := by
  let x := barrier N q
  have hq0 : 0 < q := by omega
  have hN : 0 < N := by omega
  by_cases hH : q ≤ H
  · by_cases early : barrier N q ≤ (N:ℝ)-mu H q t
    · have h := unit_bound (r:=1) (x:=x) (z:=(N:ℝ)-mu H q t) hq0 hH ht' (by decide) hx early
        (by simpa [barrier] using early)
        (A:=middle N H q) (by
          intro s hs
          have h : (N:ℝ) ≤ K q s := by exact_mod_cast hs.1
          exact le_abs.mpr (Or.inl (by linarith)))
      apply h.trans
      have hu := unit_sum (N:=N) (s:={1}) (by
        intro i hi
        rw [mem_singleton.mp hi]; exact ⟨by decide,Nat.pow_pos hN⟩) hx
      simpa using hu
    · let s := (range (N^4+1)).filter fun r =>
        0 < r ∧ q+2*N*r ≤ H ∧ q+2*N*r ≤ N^4
      let A := fun r y => K (q+2*N*r) y < N
      have hu : P H t (middle N H q) ≤ ∑ r ∈ s, P H t (A r) := by
        apply P_union
        rintro y ⟨_,r,hr,ha,hb,hc⟩
        exact ⟨r,mem_filter.mpr ⟨mem_range.mpr (by nlinarith),hr,ha,hb⟩,hc⟩
      apply le_trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
      rw [sum_mul]
      apply le_trans _ (unit_sum (s:=s) (by
        intro i hi
        exact ⟨(mem_filter.mp hi).2.1,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)⟩) hx)
      apply sum_le_sum
      intro r hr
      obtain ⟨hr,hh,_⟩ := (mem_filter.mp hr).2
      have g := gap_late hn hq hr rfl hh ht ht' (lt_of_not_ge early).le
      have hle : q+2*N ≤ q+2*N*r := by nlinarith
      have h1 := gap_base hn hq (hle.trans hh) ht ht'
      have h2 := mu_gap hn (by omega : 2*N ≤ q+2*N) hle hh ht ht'
      have h3 : (↑(q+2*N):ℝ) ≤ ↑(q+2*N*r) := by exact_mod_cast hle
      have h4 := mul_nonneg (sub_nonneg.mpr h3) (sq_nonneg ((N:ℝ)/(q+2*N*r:ℕ)))
      have hg : barrier N q ≤ mu H (q+2*N*r) t - N := by linarith
      apply unit_bound (by omega) hh ht' hr hx hg g.2
      intro y hy
      have hy' : (K (q+2*N*r) y:ℝ) < N := by exact_mod_cast (show K (q+2*N*r) y < N from hy)
      exact le_abs.mpr (Or.inr (by linarith))
  · have he : P H t (middle N H q) = 0 := by
      apply P_box
      rintro s _ _ ⟨_,r,_,h,_⟩
      omega
    rw [he,zero_mul]
    have := bcpos
    have := cpos
    unfold price; positivity


end Delay
