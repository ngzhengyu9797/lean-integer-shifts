import Barrier
open Finset Real Filter
open scoped BigOperators Classical
noncomputable section
namespace Delay
variable {N H q p t k d : ℕ} {R : ℕ → ℕ}

lemma later_fail (hn : 4 ≤ N) (hq : 2*N ≤ q) (h : BelowBarrier N q)
    (ht : N ≤ t) (ht' : t ≤ 2*N) (he : (N:ℝ)-mu H q t ≤ barrier N q)
    (hp : q+2*N ≤ p) (hh : p ≤ H) :
    P H t (fun s => K p s < N) ≤ 2/(N:ℝ)^8 := by
  have h1 := gap_base (by omega) hq (hp.trans hh) ht ht'
  have h2 := mu_gap (by omega) (by omega : 2*N ≤ q+2*N) hp hh ht ht'
  have h3 : (↑(q+2*N):ℝ) ≤ p := by exact_mod_cast hp
  have h4 := mul_nonneg (sub_nonneg.mpr h3) (sq_nonneg ((N:ℝ)/p))
  apply tiny_deviation hn hq h ht' (by omega : q ≤ p) hh
  intro s hs
  have h5 : (K p s:ℝ) < N := by exact_mod_cast hs
  exact le_abs.mpr (Or.inr (by linarith))

lemma tiny_middle (hn : 4 ≤ N) (hq : 2*N ≤ q) (h : BelowBarrier N q)
    (ht : N ≤ t) (ht' : t ≤ 2*N) (he : (N:ℝ)-mu H q t ≤ barrier N q) :
    P H t (middle N H q) ≤ 2/(N:ℝ)^2 := by
  let s := Icc (q+2*N) (min H (N^4))
  have hu : P H t (middle N H q) ≤ ∑ p ∈ s, P H t (fun y => K p y < N) := by
    apply P_union
    rintro y ⟨_,r,hr,ha,hb,hc⟩
    exact ⟨_,mem_Icc.mpr ⟨by nlinarith,le_min ha hb⟩,hc⟩
  have hc : (s.card:ℝ) ≤ (N:ℝ)^4 := by
    have hs : s.card ≤ N^4 := by
      unfold s; rw [Nat.card_Icc]; omega
    exact_mod_cast hs
  apply hu.trans
  have htiny (p) (hp : p ∈ s) := later_fail hn hq h ht ht' he (mem_Icc.mp hp).1
    ((mem_Icc.mp hp).2.trans (min_le_left _ _))
  apply le_trans (sum_le_card_nsmul s _ _ htiny)
  rw [nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hn0 : 0 < N := by omega
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  field_simp
  nlinarith

lemma fast_lag (hn : 4 ≤ N) (hh : N ≤ H) (hr : Admissible N q R)
    (h : BelowBarrier N q) (ht : N ≤ t) (ht' : t ≤ 2*N) :
    lag H N q R t ≤ (blockC+1026)/(N:ℝ)^2 := by
  have hH : 0 < H := by omega
  have h0 := blockC_pos
  have hq := hr.first
  have hs := (P_time hH (small_anti N H) ht).trans (block_small hn hh)
  by_cases hh' : q+2*N ≤ H
  · rcases le_or_gt (barrier N q) ((N:ℝ)-mu H q t) with he|he
    · apply le_trans (early_pass hn hq h ht' (by omega) he
        (A:=waiting N q R) (fun _ hw => hw.1))
      have hn' : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      gcongr <;> linarith
    have hl : N+2 ≤ t := by
      have h1 := gap_base (by omega) hq hh' ht ht'
      have h2 := mu_at_most hH (show 0 < q+2*N by omega) t
      have hb := floor_large hn hq h
      by_contra! ht0
      have h3 : (t:ℝ) ≤ N+1 := by exact_mod_cast (by omega : t ≤ N+1)
      linarith
    have hm := tiny_middle hn hq h ht ht' he.le
    have hr' := rare_le (H:=H) (by omega) hl ht'
    rw [add_div]
    apply (lag_middle hr).trans
    apply add_le_add hs
    rw [show (1026:ℝ) = 1024+2 by norm_num,add_div]
    exact add_le_add hr' hm
  · have h1 : lag H N q R t ≤ P H t (smallFail N H) := by
      apply P_local
      intro s hs hw
      rcases classify hr hs hw with h|⟨r,hr,hp,_⟩
      · exact h
      · exfalso; apply hh'; nlinarith
    exact h1.trans (hs.trans (by gcongr; linarith))

end Delay
