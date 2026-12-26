import Vanishing
open Finset Real Filter
open scoped BigOperators Classical
noncomputable section
namespace Delay
variable {N H q p t k d : ℕ} {R : ℕ → ℕ}

open Topology

lemma step_lower (k : ℕ) : 1 ≤ gapSteps k := by
  obtain ⟨hp,hl,_⟩ := second_spec k
  obtain ⟨j,hj⟩ := split_grid hp
  have hj' : 1 ≤ j := by
    by_contra! he
    rw [show j=0 by omega,mul_zero,add_zero] at hj
    omega
  have hgap : 2*2^k + leastPrime k ≤ secondPrime k := by nlinarith
  unfold gapSteps
  rw [one_le_div (by positivity), le_sub_iff_add_le]
  exact_mod_cast hgap

lemma ratio_cube (k : ℕ) :
    primeRatio k ^ 3 = (leastPrime k:ℝ)^3 / ((2^k:ℕ):ℝ)^4 := by
  unfold primeRatio
  rw [div_pow,critical_eq,← pow_mul,show 4*3 = 3*4 by decide,pow_mul]
  change _ / (rootN (2^k) ^ 3)^4 = _
  rw [← root_cube]

/-- The one-prime obstruction at the logarithmically corrected scale. -/
theorem necessary_scale (h : PrimeCondition) (B : ℝ) (hb : 0 < B) (K : ℕ) :
    ∃ k ≥ K, B * ((2^k:ℕ):ℝ)^4 < (leastPrime k:ℝ)^3 * log ((2^k:ℕ):ℝ) := by
  obtain ⟨k,hk,ht⟩ := h (1/B) (by positivity) K
  refine ⟨k,hk,?_⟩
  have hq := (least_spec k).1.pos
  have h1 := one_le_pow₀ (step_lower k) (n:=2)
  have h2 := lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) ht
  rw [ratio_cube] at h2
  have h3 := lt_of_le_of_lt (div_le_div_of_nonneg_right h1
    (by positivity : 0 ≤ (leastPrime k:ℝ)^3 / ((2^k:ℕ):ℝ)^4)) h2
  field_simp at h3
  linarith only [h3]

theorem saving_from_scale (B : ℝ) (hb : 0 < B)
    (h : ∀ᶠ k : ℕ in atTop, (leastPrime k:ℝ)^3 * log ((2^k:ℕ):ℝ) ≤ B * ((2^k:ℕ):ℝ)^4) :
    ∃ b : ℝ, b < 1/3 ∧ ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
      ∀ H : ℕ, 2^k ≤ H → primeMean k H ≤ C * ((2^k:ℕ):ℝ)^b := by
  have hx : ¬ PrimeCondition := by
    intro hc
    obtain ⟨K,hK⟩ := eventually_atTop.mp h
    obtain ⟨k,hk,ht⟩ := necessary_scale hc B hb K
    exact (hK k hk).not_gt ht
  have hn := mt no_power_saving_iff.mp hx
  unfold NoPowerSaving at hn
  push Not at hn
  exact hn

lemma log_budget {x : ℝ} (hx : 100 ≤ x) :
    (4320000000000:ℝ) * x^7 ≤ exp x := by
  have hx0 : 0 ≤ x := by linarith
  have ht : (4320000000000:ℝ) * (Nat.factorial 30:ℝ) ≤ x^23 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) hx 23)
    norm_num [Nat.factorial]
  apply le_trans _ (pow_div_factorial_le_exp x hx0 30)
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ht (pow_nonneg hx0 7)]

/-- Only the upper side of Fiori's Conjecture 9 at modulus 2N and
residue 1 is needed, and only eventually. -/
lemma fiori_barrier (hn : 0 < N) (hl : 100 ≤ log (N:ℝ))
    (hu : (q:ℝ) ≤ 3*N * log (2*(N:ℝ)) * log (N:ℝ)) :
    BelowBarrier N q := by
  have hl0 : 0 ≤ log (N:ℝ) := by linarith
  rw [log_mul (by norm_num) (by positivity)] at hu
  have h1 : (q:ℝ) ≤ 6*N * log (N:ℝ)^2 := by
    apply hu.trans
    have hv : log 2 + log (N:ℝ) ≤ 2*log (N:ℝ) := by linarith [log_two_lt_d9]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (show 0 ≤ 3*(N:ℝ) by positivity)) hl0)
    exact le_of_eq (by ring)
  have h2 := log_budget hl
  rw [exp_log (by positivity)] at h2
  unfold BelowBarrier
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h1 3) (by norm_num : (0:ℝ) ≤ 2*10^10)) hl0)
  linarith only [mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ (N:ℝ)^3 by positivity)]

theorem fiori_vanishing
    (h : ∀ᶠ k : ℕ in atTop, (leastPrime k:ℝ) ≤
      3*((2^k:ℕ):ℝ) * log (2*((2^k:ℕ):ℝ)) * log ((2^k:ℕ):ℝ)) :
    Tendsto worstMean atTop (𝓝 0) := by
  apply first_prime_vanishing
  filter_upwards [h,height_grows.eventually (eventually_ge_atTop 100)] with k hk hl
  exact fiori_barrier (by positivity) hl hk

#print axioms floor_large
#print axioms tiny_deviation
#print axioms tiny_middle
#print axioms fast_lag
#print axioms fast_delay
#print axioms prime_fast
#print axioms first_prime_vanishing
#print axioms step_lower
#print axioms ratio_cube
#print axioms necessary_scale
#print axioms saving_from_scale
#print axioms fiori_barrier
#print axioms fiori_vanishing
end Delay
