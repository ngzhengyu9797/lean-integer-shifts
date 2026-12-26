import LagExp
open Finset Real Filter
open scoped BigOperators Classical
noncomputable section
namespace Delay
variable {N H q p t k d m : ℕ} {R : ℕ → ℕ} {x y z g : ℝ}

lemma scaled_front (c : Separated N q m) (hr : Admissible N q R)
    (hm : nextAt N q m R) (hh : N ≤ H) :
    (∑ t ∈ range (2*N), lag H N q R t) * exp (2*speed N q m/3) ≤ 517*(N:ℝ)^3 := by
  rw [two_mul,sum_range_add,sum_eq_zero (s:=range N)
      (fun i hi => lag_before (mem_range.mp hi)),zero_add,sum_mul]
  apply le_trans (sum_le_card_nsmul _ _ (517*(N:ℝ)^2) ?_)
  · rw [nsmul_eq_mul,card_range]; exact le_of_eq (by ring)
  intro i hi
  exact lag_exp c hr hm hh (Nat.le_add_right N i) (by have := mem_range.mp hi; omega)

lemma scaled_late (c : Separated N q m) (hr : Admissible N q R) (hh : N ≤ H) (n : ℕ) :
    (∑ i ∈ range n, lag H N q R (2*N+i)) * exp (2*speed N q m/3) ≤ 2068*(N:ℝ)^3 := by
  obtain ⟨h4,hb⟩ := large_N c.large
  have hH : 0 < H := by omega
  have hf := (block_full h4 H).trans hb
  have h1 := P_time hH (small_anti N H) (by omega : N ≤ 2*N)
  have hs := (h1.trans (block_small h4 hh)).trans hb
  have hg : 0 ≤ speed N q m := by linarith [c.high]
  have h2 := (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans
    (small_exp c.big hh hg c.low)
  have h3 := full_exp (H:=H) c.big hg c.low
  have ht := block_sum hH (by omega : 0 < 2*N) (small_anti N H) hs n
  have hu := block_sum hH (by omega : 0 < 2*N) (full_anti N H) hf n
  apply le_trans (mul_le_mul_of_nonneg_right (sum_le_sum (s:=range n)
    (fun i _ => lag_end (t:=2*N+i) (H:=H) hr)) (exp_pos _).le)
  rw [sum_add_distrib]
  apply le_trans (mul_le_mul_of_nonneg_right (add_le_add ht hu) (exp_pos _).le)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h2 h3) (Nat.cast_nonneg (α:=ℝ) N)]

lemma absorb (c : Separated N q m) :
    2585*(N:ℝ)^3 ≤ exp (-(speed N q m)/4) * exp (2*speed N q m/3) := by
  have hn : (10:ℝ)^25 ≤ N := by exact_mod_cast c.large
  have h0 : (0:ℝ) < N := by linarith
  have h1 : (2585:ℝ)^3 ≤ N := by linarith
  have h2 := log_le_log (by norm_num) h1
  rw [log_pow] at h2
  rw [← exp_add,← log_le_iff_le_exp (by positivity),log_mul (by norm_num) (by positivity),log_pow]
  norm_num at h2 ⊢
  unfold speed
  linarith only [c.sep,h2]

theorem decay_upper (c : Separated N q m) (hr : Admissible N q R)
    (hm : nextAt N q m R) (hh : N ≤ H) :
    expectedDelay H N q R ≤ exp (-(speed N q m)/4) := by
  apply Real.tsum_le_of_sum_range_le (fun _ => P_nn _ _ _)
  intro n
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_add_left n (2*N))) (fun _ _ _ => P_nn _ _ _))
  rw [sum_range_add]
  apply le_of_mul_le_mul_right _ (exp_pos (2*speed N q m/3))
  rw [add_mul]
  exact (add_le_add (scaled_front c hr hm hh) (scaled_late c hr hh n)).trans
    (by linarith only [absorb c])

end Delay
