import FloorSum
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r k : ℕ} {S : State}


variable {R : ℕ → ℕ}

lemma early_front (hn : 4 ≤ N) (hh : N ≤ H) (hr : Admissible N q R)
    (hb : 1 ≤ barrier N q) :
    ∑ t ∈ range (2*N), lag H N q R t ≤
      2 + (blockC+1024) + earlyCost N q := by
  have hH : 0 < H := by omega
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h0 : 0 < N := by omega
  have hC : 0 < blockC := blockC_pos
  have h (i : ℕ) (hi : i ∈ range N) :
      lag H N q R (N+i) ≤ ind (i<2) + (blockC+1024)/(N:ℝ)^2 + P H (N+i) (middle N H q) := by
    have hs := (P_time hH (small_anti N H) (Nat.le_add_right N i)).trans (block_small hn hh)
    have ht : N+i ≤ 2*N := by have := mem_range.mp hi; omega
    have he : P H (N+i) (rare N H) ≤ ind (i<2) + 1024/(N:ℝ)^2 := by
      by_cases h : i<2
      · rw [show ind (i<2) = 1 by simp [ind,h]]
        exact (P_le hH _ _).trans (le_add_of_nonneg_right (by positivity))
      rw [show ind (i<2)=0 by simp [ind,h],zero_add]
      exact rare_le (by omega) (by omega) ht
    rw [add_div]
    exact (lag_middle hr).trans (by linarith only [hs,he])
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
  apply add_le_add _ (early_sum (by omega) hr.first H hb)
  apply add_le_add hi
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ (N:ℝ)^2 by nlinarith)
    (show 0 ≤ blockC+1024 by positivity)]


lemma early_delay (hn : 10^25 ≤ N) (hh : N ≤ H) (hr : Admissible N q R)
    (hb : 1 ≤ barrier N q) :
    expectedDelay H N q R ≤ 1026 + 7*blockC + earlyCost N q := by
  obtain ⟨h4,hhb⟩ := large_N hn
  apply Real.tsum_le_of_sum_range_le (fun _ => P_nn _ _ _)
  intro n
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_add_left n (2*N))) (fun _ _ _ => P_nn _ _ _))
  rw [sum_range_add]
  apply le_trans (add_le_add (early_front h4 hh hr hb) (lag_late h4 hh hr hhb n))
  linarith

lemma early_scale {L Y : ℝ} (hL : 1 ≤ L) (hN : (N:ℝ) = L^3) (hq : 0 < q)
    (hy : Y = 80*q/L^4) (hu : Y ≤ 1) :
    1 ≤ barrier N q ∧ earlyCost N q ≤ 1600*windowC*L*Y^16 := by
  have hl : 0 < L := by linarith
  have y0 : 0 < Y := by rw [hy]; positivity
  have he : barrier N q = L/Y^2 := by
    unfold barrier
    rw [hN,hy]
    field_simp
    ring
  have hc := cpos
  have hd := bcpos
  constructor
  · rw [he,le_div_iff₀ (by positivity)]
    nlinarith
  · have e : earlyCost N q = 1600*bigC*64*L*(Y^22 + 2*C^3*Y^16) := by
      unfold earlyCost price
      rw [he,hN]
      field_simp
    rw [e]
    have hp : Y^22 ≤ Y^16 := pow_le_pow_of_le_one y0.le hu (by decide)
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left hp (2*C^3*Y^16))
      (by positivity : 0 ≤ 1600*bigC*64*L))
    unfold windowC
    linarith only [show 0 ≤ L*Y^16 by positivity]

end Delay

