import PrimeUpper
import ClosePair
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r k : ℕ} {S : State}


open Filter MeasureTheory Topology

lemma prime_pair (k : ℕ) (hp : splitPrime k p) (h : leastPrime k < p) :
    Pair (2^k) p (leastPrime k) :=
  ⟨by positivity,(split_big (least_spec k)).le,h.le,
    (Nat.coprime_primes hp.1 (least_spec k).1).mpr h.ne'⟩

/-- A sufficient lower test. The later prime need not be the second prime.
Every other prime test remains in the definition of the delay. -/
theorem prime_lower {L : ℝ} (hk : 0 < k) (hn : 10^25 ≤ 2^k)
    (hp : splitPrime k p) (h : leastPrime k < p)
    (a : ClosePair (2^k) p (leastPrime k) L) :
    L/10000 ≤ primeMean k (p * leastPrime k) := by
  have pair := prime_pair k hp h
  have hh : 2^k ≤ p * leastPrime k := by
    have := pair.first
    exact le_trans (by omega : 2^k ≤ leastPrime k) (Nat.le_mul_of_pos_left _ pair.hp)
  have hs := (finite_and_limit hn hh (prime_admissible hk) 0).2.2.1
  exact (close_excess pair (by omega) a).trans (delay_from_excess pair (split_quota hp) hs)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem prime_integral_bounds {L : ℝ} (hk : 0 < k) (hn : 10^25 ≤ 2^k)
    (hp : splitPrime k p) (h : leastPrime k < p)
    (a : ClosePair (2^k) p (leastPrime k) L)
    {X : Ω → ℕ → Fin (p * leastPrime k)} (hx : UniformStream μ X) (b : ℕ) :
    Integrable (extra X b (2^k) (leastPrime k) (primeQuota k)) μ ∧
    L/10000 ≤ (∫ ω, extra X b (2^k) (leastPrime k) (primeQuota k) ω ∂μ) ∧
    (∫ ω, extra X b (2^k) (leastPrime k) (primeQuota k) ω ∂μ) ≤
      10^50 * rootN (2^k) := by
  have pair := prime_pair k hp h
  have hh : 2^k ≤ p * leastPrime k := by
    have := pair.first
    exact le_trans (by omega : 2^k ≤ leastPrime k) (Nat.le_mul_of_pos_left _ pair.hp)
  have hs := (finite_and_limit hn hh (prime_admissible hk) 0).2.2.1
  obtain ⟨hi,he⟩ := expected_integral hx (prime_admissible hk) hh b hs
  exact ⟨hi,(prime_lower hk hn hp h a).trans_eq he.symm,
    (prime_cube_root_theorem hk hn hh hx b).2.2⟩

/-- A persistent positive cube-root fraction is impossible on a subsequence
along which the least eligible prime is subcritical. -/
theorem prime_obstruction {K A : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hk : Tendsto K atTop atTop) (hh : ∀ᶠ i in atTop, 2^(K i) ≤ A i)
    (hd : ∀ᶠ i in atTop, c*rootN (2^(K i)) ≤ primeMean (K i) (A i)) :
    ¬ Tendsto (fun i => relSize (2^(K i)) (leastPrime (K i))) atTop (𝓝 0) := by
  intro hu
  have he := (subcritical hk hh hu).eventually (gt_mem_nhds hc)
  obtain ⟨i,hi,hdi⟩ := (he.and hd).exists
  have hl : 0 < rootN (2^(K i)) := zero_lt_one.trans_le (root_one (Nat.one_le_pow _ _ (by decide)))
  exact (not_lt_of_ge ((le_div_iff₀ hl).mpr hdi)) hi

#print axioms middle_floor
#print axioms early_sum
#print axioms early_delay
#print axioms refined_upper
#print axioms prime_refined_upper
#print axioms subcritical
#print axioms close_excess
#print axioms prime_lower
#print axioms prime_integral_bounds
#print axioms prime_obstruction

end Delay

