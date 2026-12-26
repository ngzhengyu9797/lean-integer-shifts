import FastLag
open Finset Real Filter
open scoped BigOperators Classical
noncomputable section
namespace Delay
variable {N H q p t k d : ℕ} {R : ℕ → ℕ}

open Topology
lemma fast_front (hn : 4 ≤ N) (hh : N ≤ H) (hr : Admissible N q R)
    (h : BelowBarrier N q) :
    ∑ t ∈ range (2*N), lag H N q R t ≤ (blockC+1026)/(N:ℝ) := by
  have h0 : 0 < N := by omega
  rw [two_mul,sum_range_add,sum_eq_zero (s:=range N)
      (fun i hi => lag_before (mem_range.mp hi)),zero_add]
  have ht (i : ℕ) (hi : i ∈ range N) : N+i ≤ 2*N := by
    have := mem_range.mp hi
    omega
  apply le_trans (sum_le_sum (s:=range N) fun i hi =>
    fast_lag hn hh hr h (Nat.le_add_right N i) (ht i hi))
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by field_simp)

lemma fast_late (hn : 4 ≤ N) (hh : N ≤ H) (hr : Admissible N q R)
    (hb : blockC/(N:ℝ)^2 ≤ 1/2) (n : ℕ) :
    ∑ i ∈ range n, lag H N q R (2*N+i) ≤ 8*blockC/N := by
  have h0 : 0 < N := by omega
  have hH : 0 < H := by omega
  have hf := block_full hn H
  have hs := (P_time hH (small_anti N H) (by omega : N ≤ 2*N)).trans (block_small hn hh)
  have hu (A) (h : ∀ x y : State, x ⊆ y → A y → A x)
      (he : P H (2*N) A ≤ blockC/(N:ℝ)^2) :
      ∑ i ∈ range n, P H (2*N+i) A ≤ 4*blockC/N := by
    apply le_trans (block_sum hH (by omega : 0 < 2*N) h (he.trans hb) n)
    apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
    push_cast
    exact le_of_eq (by field_simp; ring)
  apply le_trans (sum_le_sum (s:=range n) (fun i _ => lag_end (t:=2*N+i) (H:=H) hr))
  rw [sum_add_distrib]
  apply le_trans (add_le_add (hu _ (small_anti N H) hs) (hu _ (full_anti N H) hf))
  exact le_of_eq (by ring)

theorem fast_delay (hn : 10^25 ≤ N) (hh : N ≤ H) (hr : Admissible N q R)
    (h : BelowBarrier N q) : expectedDelay H N q R ≤ 10^50/(N:ℝ) := by
  obtain ⟨h4,hb⟩ := large_N hn
  have hc : 9*blockC + 1026 ≤ (10:ℝ)^50 := by
    have he : exp 1 ≤ 3 := by linarith [exp_one_lt_d9]
    unfold blockC coarseC bigC
    norm_num [Nat.factorial]
    linarith
  apply Real.tsum_le_of_sum_range_le (fun _ => P_nn _ _ _)
  intro n
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_add_left n (2*N))) (fun _ _ _ => P_nn _ _ _))
  rw [sum_range_add]
  apply le_trans (add_le_add (fast_front h4 hh hr h) (fast_late h4 hh hr hb n))
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- A bound on the first prime alone controls every interval length. -/
theorem prime_fast (hk : 0 < k) (hn : 10^25 ≤ 2^k)
    (h : 2*10^10 * (leastPrime k:ℝ)^3 * log ((2^k:ℕ):ℝ) ≤ ((2^k:ℕ):ℝ)^4) :
    worstMean k ≤ 10^50 / ((2^k:ℕ):ℝ) := by
  apply mean_le
  intro H hh
  exact fast_delay hn hh (prime_admissible hk) h

theorem first_prime_vanishing
    (h : ∀ᶠ k : ℕ in atTop, BelowBarrier (2^k) (leastPrime k)) :
    Tendsto worstMean atTop (𝓝 0) := by
  have hg : Tendsto (fun k : ℕ => ((2^k:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop hg)
    (eventually_large.mono fun _ hk => worst_nonneg hk.1 hk.2)
    ((eventually_large.and h).mono fun _ hk => prime_fast hk.1.1 hk.1.2 hk.2)

end Delay
