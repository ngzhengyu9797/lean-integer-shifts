import Hitting
import PrimeDelay
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : Finset ℕ}

open Filter Topology MeasureTheory

-- Deliberately loose numerical witnesses. These bounds are asymptotic.
lemma constants : 2*blockC ≤ (10:ℝ)^50 ∧ totalC ≤ (10:ℝ)^50 := by
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  unfold totalC windowC blockC coarseC bigC C
  norm_num [Nat.factorial]
  constructor <;> linarith

lemma large_N (hn : 10^25 ≤ N) :
    4 ≤ N ∧ blockC/(N:ℝ)^2 ≤ 1/2 := by
  have h : (10:ℝ)^25 ≤ N := by exact_mod_cast hn
  have h0 : 0 < N := by omega
  refine ⟨by omega,?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [constants.1, pow_le_pow_left₀ (by norm_num) h 2]

variable {R : ℕ → ℕ}

/-- The expected number of extra draws after the first modulus passes.
The bound holds at every finite horizon and in the limit, uniformly in the interval. -/
theorem finite_and_limit (hn : 10^25 ≤ N) (hh : N ≤ H)
    (hr : Admissible N q R) (a : ℕ) :
    (∀ m, 0 ≤ averageDelay H N q R a m ∧
      averageDelay H N q R a m ≤ 10^50*(N:ℝ)^(1/3:ℝ)) ∧
    Tendsto (averageDelay H N q R a) atTop (𝓝 (expectedDelay H N q R)) ∧
    Summable (lag H N q R) ∧
    0 ≤ expectedDelay H N q R ∧ expectedDelay H N q R ≤ 10^50*(N:ℝ)^(1/3:ℝ) := by
  obtain ⟨h4,hb⟩ := large_N hn
  have hH : 0 < H := by omega
  have hp (n : ℕ) : ∑ i ∈ range n, lag H N q R i ≤ 10^50*(N:ℝ)^(1/3:ℝ) :=
    (partial_bound h4 hh hr hb n).trans (mul_le_mul_of_nonneg_right constants.2 (by positivity))
  have h : ∀ t, 0 ≤ lag H N q R t := fun _ => P_nn _ _ _
  have sm := summable_of_sum_range_le h hp
  refine ⟨?_,delay_limit hr.required hH a sm,sm,tsum_nonneg h,Real.tsum_le_of_sum_range_le h hp⟩
  intro m
  rw [delay_identity hr.required hH]
  exact ⟨sum_nonneg fun i _ => h i,hp m⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → ℕ → Fin H}

/-- Main theorem, with the actual first hitting times on a common random stream.
No estimate on q beyond its lower bound, and no independence across moduli, is required. -/
theorem cube_root_theorem (hn : 10^25 ≤ N) (hh : N ≤ H)
    (hr : Admissible N q R) (hx : UniformStream μ X) (a : ℕ) :
    (∀ᵐ ω ∂μ, done R (shift a (seen X (jointTime X a R ω) ω)) ∧
      N ≤ K q (shift a (seen X (singleTime X a N q ω) ω)) ∧
      singleTime X a N q ω ≤ jointTime X a R ω) ∧
    Integrable (fun ω => (jointTime X a R ω:ℝ) - singleTime X a N q ω) μ ∧
    0 ≤ (∫ ω, (jointTime X a R ω:ℝ) - singleTime X a N q ω ∂μ) ∧
    (∫ ω, (jointTime X a R ω:ℝ) - singleTime X a N q ω ∂μ) ≤ 10^50*(N:ℝ)^(1/3:ℝ) := by
  obtain ⟨_,_,hs,hl,hu⟩ := finite_and_limit hn hh hr a
  obtain ⟨hi,he⟩ := expected_integral hx hr hh a hs
  exact ⟨hits hx hr hh a,hi,hl.trans_eq he.symm,he.trans_le hu⟩

/-- Specialization to all primes, with the least prime congruent to 1 modulo 2N. -/
theorem prime_cube_root_theorem {k : ℕ} (hk : 0 < k) (hn : 10^25 ≤ 2^k)
    (hh : 2^k ≤ H) (hx : UniformStream μ X) (a : ℕ) :
    Integrable (extra X a (2^k) (leastPrime k) (primeQuota k)) μ ∧
    0 ≤ (∫ ω, extra X a (2^k) (leastPrime k) (primeQuota k) ω ∂μ) ∧
    (∫ ω, extra X a (2^k) (leastPrime k) (primeQuota k) ω ∂μ) ≤
      10^50*((2^k:ℕ):ℝ)^(1/3:ℝ) :=
  (cube_root_theorem hn hh (prime_admissible hk) hx a).2

#print axioms deviation
#print axioms mu_gap
#print axioms middle_sum
#print axioms cube_root_delay
#print axioms prime_admissible
#print axioms delay_identity
#print axioms expected_integral
#print axioms finite_and_limit
#print axioms cube_root_theorem
#print axioms prime_cube_root_theorem

end Delay
