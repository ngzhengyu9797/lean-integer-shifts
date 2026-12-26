import Focus
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r k : ℕ} {S : State}
variable {L W D A B x y z v a : ℝ}


variable {R : ℕ → ℕ}

lemma classify_full (hr : Admissible N q R) (hs : S ⊆ range H) (hw : waiting N q R S) :
    smallFail N H S ∨
    (∃ r : ℕ, 0 < r ∧ q+2*N*r ≤ H ∧ R (q+2*N*r) = N ∧ K (q+2*N*r) S < N) := by
  obtain ⟨hk,hf⟩ := hw
  unfold done at hf
  push Not at hf
  obtain ⟨p,hp⟩ := hf
  have hc := hr.cases p (by omega)
  have hh : p ≤ H := by
    by_contra! hl
    have h1 : R p ≤ N := by rcases hc with h|h <;> omega
    rw [K_small (hs.trans (range_mono hl.le))] at hp
    have := K_le q S
    omega
  rcases hc with ⟨e,j,rfl⟩|⟨h1,h2,h3⟩
  · have hj : j ≠ 0 := by rintro rfl; simp at e hp; omega
    exact Or.inr ⟨j,Nat.pos_of_ne_zero hj,hh,e,hp.trans_eq e⟩
  · exact Or.inl ⟨p,h1,hh,by omega,by omega⟩

lemma lag_compete (hn : 2 ≤ N) (hr : Admissible N q R) :
    lag H N q R t ≤ P H t (smallFail N H) +
    (P H t (rare N H) + P H t (compete N H q R)) := by
  apply le_trans _ (add_le_add le_rfl (P_or _ _))
  apply le_trans _ (P_or _ _)
  apply P_local
  intro s hs hw
  rcases classify_full hr hs hw with h|⟨r,hr',hh,he,hk⟩
  · exact Or.inl h
  right
  by_cases h : q+2*N*r ≤ N^4
  · have h1 : r ≤ N^3 := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < N)
      rw [← pow_succ']
      change N*r ≤ N^4
      linarith only [h,Nat.zero_le q,Nat.zero_le (N*r)]
    exact Or.inr ⟨hw.1,r,mem_filter.mpr ⟨mem_range.mpr (by omega),hr',hh,he⟩,hk⟩
  exact Or.inl ⟨_,lt_of_not_ge h,hh,hk⟩

lemma compete_sum (c : Trial N L W D) (hiso : isolated N q R L (bandSize D)) (hn : 2 ≤ N) (hq : 2*N ≤ q) (hh : q ≤ H)
    :
    ∑ i ∈ range N, P H (N+i) (compete N H q R) ≤ 1600*windowC*W := by
  have hL := c.hw
  let f := fun i => phi W (mu H q (N+i)-N)
  have hH : 0 < H := by omega
  calc
    _ ≤ ∑ i ∈ range N, 800*windowC*W*(f (i+1)-f i) := by
      apply sum_le_sum
      intro i hi
      have ht : N+i ≤ 2*N := by have := mem_range.mp hi; omega
      apply charge hL _ (P_nn _ _ _) (P_le hH _ _)
      · intro hx
        exact compete_cost c hn hq (Nat.le_add_right _ _) ht hx hiso
      · rw [← Nat.add_assoc]
        linarith only [slope hq hn hh ht]
    _ ≤ _ := by
      rw [← mul_sum,sum_range_sub]
      have h : f N - f 0 ≤ 2 := by
        unfold f
        linarith only [(phi_bounds hL (mu H q (N+N)-N)).2,(phi_bounds hL (mu H q (N+0)-N)).1]
      have h0 : 0 < windowC := by linarith [window_one]
      linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 800*windowC*W)]

lemma compete_any (c : Trial N L W D) (hiso : isolated N q R L (bandSize D)) (hn : 2 ≤ N) (hq : 2*N ≤ q) (H : ℕ)
    :
    ∑ i ∈ range N, P H (N+i) (compete N H q R) ≤ 1600*windowC*W := by
  by_cases hh : q ≤ H
  · exact compete_sum c hiso hn hq hh
  have he (t : ℕ) : P H t (compete N H q R) = 0 := by
    apply P_box
    rintro s _ _ ⟨_,r,hr,_⟩
    have h := (options_mem hr).2.2.1
    omega
  simp only [he,sum_const_zero]
  have hW : 0 < windowC := by linarith [window_one]
  have hl : 0 < W := by linarith [c.hw]
  positivity

lemma isolated_front (hn : 4 ≤ N) (hh : N ≤ H) (hr : Admissible N q R)
    (c : Trial N L W D) (hiso : isolated N q R L (bandSize D)) :
    ∑ t ∈ range (2*N), lag H N q R t ≤
      2 + (blockC+1024) + 1600*windowC*W := by
  have hH : 0 < H := by omega
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h0 : 0 < N := by omega
  have hC : 0 < blockC := blockC_pos
  have h (i : ℕ) (hi : i ∈ range N) :
      lag H N q R (N+i) ≤ ind (i<2) + (blockC+1024)/(N:ℝ)^2 + P H (N+i) (compete N H q R) := by
    have hs := (P_time hH (small_anti N H) (Nat.le_add_right N i)).trans (block_small hn hh)
    have ht : N+i ≤ 2*N := by have := mem_range.mp hi; omega
    have he : P H (N+i) (rare N H) ≤ ind (i<2) + 1024/(N:ℝ)^2 := by
      by_cases h : i<2
      · rw [show ind (i<2) = 1 by simp [ind,h]]
        exact (P_le hH _ _).trans (le_add_of_nonneg_right (by positivity))
      rw [show ind (i<2)=0 by simp [ind,h],zero_add]
      exact rare_le (by omega) (by omega) ht
    rw [add_div]
    exact (lag_compete (by omega) hr).trans (by linarith only [hs,he])
  have hi : (∑ i ∈ range N, ind (i<2)) ≤ 2 := by
    have he : (range N).filter (fun i => i<2) = range 2 := by
      ext i; simp; omega
    calc
      _ = (((range N).filter (fun i => i<2)).card:ℝ) := by
        rw [← sum_boole]; apply sum_congr rfl
        intro i _
        by_cases h : i<2 <;> simp [ind,h]
      _ ≤ _ := by simp [he]
  rw [two_mul,sum_range_add,sum_eq_zero (s:=range N)
      (fun i h => lag_before (mem_range.mp h)),zero_add]
  apply le_trans (sum_le_sum h)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  apply add_le_add _ (compete_any c hiso (by omega) hr.first H)
  apply add_le_add hi
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ (N:ℝ)^2 by nlinarith)
    (show 0 ≤ blockC+1024 by positivity)]


lemma isolated_delay (hn : 10^25 ≤ N) (hh : N ≤ H) (hr : Admissible N q R)
    (c : Trial N L W D) (hiso : isolated N q R L (bandSize D)) :
    expectedDelay H N q R ≤ 1026 + 7*blockC + 1600*windowC*W := by
  obtain ⟨h4,hhb⟩ := large_N hn
  apply Real.tsum_le_of_sum_range_le (fun _ => P_nn _ _ _)
  intro n
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_add_left n (2*N))) (fun _ _ _ => P_nn _ _ _))
  rw [sum_range_add]
  apply le_trans (add_le_add (isolated_front h4 hh hr c hiso) (lag_late h4 hh hr hhb n))
  linarith

end Delay
