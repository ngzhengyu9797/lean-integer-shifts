import PrimeDecay
open Finset Real Filter
open scoped BigOperators Classical
noncomputable section
namespace Delay
variable {N H q p t k d m : ℕ} {R : ℕ → ℕ} {x y z g : ℝ}

/-- Matching order of the negative logarithm, with explicit constants. -/
theorem log_decay_rate (hk : 0 < k) (hn : 10^25 ≤ 2^k) (hg : Deep k)
    (hp : secondPrime k ≤ (2^k)^3) :
    0 < worstMean k ∧ decayScale k / (4*10^10) ≤ -log (worstMean k) ∧
      -log (worstMean k) ≤ 2*10^9 * decayScale k := by
  obtain ⟨hl,hu⟩ := sharp_log_decay hk hn hg hp
  have h0 := (exp_pos _).trans_le hl
  have h1 := log_le_log (exp_pos _) hl
  have h2 := log_le_log h0 hu
  rw [log_exp] at h1 h2
  exact ⟨h0,by linarith only [h2],by linarith only [h1]⟩

lemma log_square_rate (hn : 0 < N) (hq : 0 < q) (hl : 100 ≤ log (N:ℝ))
    (hu : (q:ℝ) ≤ 3*N * log (2*(N:ℝ)) * log (N:ℝ)) :
    (N:ℝ) / (216*10^10 * log (N:ℝ)^6) ≤ (N:ℝ)^4 / (10^10 * (q:ℝ)^3) := by
  have hl0 : 0 < log (N:ℝ) := by linarith
  rw [log_mul (by norm_num) (by positivity)] at hu
  have h1 : (q:ℝ) ≤ 6*N * log (N:ℝ)^2 := by
    apply hu.trans
    have hv : log 2 + log (N:ℝ) ≤ 2*log (N:ℝ) := by linarith [log_two_lt_d9]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (show 0 ≤ 3*(N:ℝ) by positivity)) hl0.le)
    exact le_of_eq (by ring)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 3)
    (Nat.cast_nonneg (α:=ℝ) N)]

/-- Quantitative version of fiori_vanishing, with the same explicit input. -/
theorem fiori_decay
    (h : ∀ᶠ k : ℕ in atTop, (leastPrime k:ℝ) ≤
      3*((2^k:ℕ):ℝ) * log (2*((2^k:ℕ):ℝ)) * log ((2^k:ℕ):ℝ)) :
    ∀ᶠ k : ℕ in atTop, worstMean k ≤
      exp (-(((2^k:ℕ):ℝ) / (216*10^10 * log ((2^k:ℕ):ℝ)^6))) := by
  filter_upwards [h,height_grows.eventually (eventually_ge_atTop 100),eventually_large]
    with k hk hl hn
  have hb := fiori_barrier (by positivity) hl hk
  exact (first_decay hn.1 hn.2 hb).1.trans (exp_le_exp.mpr
    (neg_le_neg (log_square_rate (by positivity) (least_spec k).1.pos hl hk)))

#print axioms six_hits
#print axioms mix_tail
#print axioms many_tail
#print axioms coarse_exp
#print axioms small_exp
#print axioms full_exp
#print axioms after_bound
#print axioms lag_exp
#print axioms scaled_late
#print axioms decay_upper
#print axioms finish_distinct
#print axioms second_collision
#print axioms birthday_lower
#print axioms decay_lower
#print axioms grid_floor
#print axioms barrier_deep
#print axioms prime_decay
#print axioms sharp_log_decay
#print axioms first_decay
#print axioms log_decay_rate
#print axioms fiori_decay
end Delay
