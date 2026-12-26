import ExpLower
import ExpUpper
open Finset Real Filter
open scoped BigOperators Classical
noncomputable section
namespace Delay
variable {N H q p t k d m : ℕ} {R : ℕ → ℕ} {x y z g : ℝ}

/-- Squared separation, capped at the variance scale when p ≥ 2q. -/
def decayScale (k : ℕ) : ℝ :=
  gapCost (2^k) (leastPrime k) (min (secondPrime k) (2*leastPrime k))

def Deep (k : ℕ) : Prop :=
  8*10^10 * log ((2^k:ℕ):ℝ) ≤ decayScale k

lemma grid_floor (k : ℕ) :
    4*((2^k:ℕ):ℝ)^4/(leastPrime k:ℝ)^3 ≤ decayScale k := by
  have ha := step_lower k
  unfold gapSteps at ha
  rw [one_le_div (by positivity),le_sub_iff_add_le] at ha
  have hp : 2*2^k+leastPrime k ≤ secondPrime k := by exact_mod_cast ha
  have hq := split_big (least_spec k)
  have hm : leastPrime k + 2*2^k ≤ min (secondPrime k) (2*leastPrime k) := by omega
  apply le_trans _ (gap_mono (2^k) (Nat.le_add_right _ _) hm)
  unfold gapCost
  push_cast
  exact le_of_eq (by ring)

lemma barrier_deep (h : BelowBarrier (2^k) (leastPrime k)) : Deep k := by
  have hq := (least_spec k).1.pos
  apply le_trans _ (grid_floor k)
  rw [le_div_iff₀ (by positivity)]
  unfold BelowBarrier at h
  linarith only [h]

lemma prime_separation (hn : 10^25 ≤ 2^k) (hg : Deep k) :
    Separated (2^k) (leastPrime k) (min (secondPrime k) (2*leastPrime k)) := by
  refine ⟨hn,(split_big (least_spec k)).le,le_min (second_spec k).2.1.le (by omega),
    min_le_right _ _,?_⟩
  unfold Deep decayScale at hg
  linarith only [hg]

/-- Finite two-sided estimate using only the size and gap of the first two primes. -/
theorem prime_decay (hk : 0 < k) (hn : 10^25 ≤ 2^k) (hg : Deep k) :
    exp (-(10^9 * decayScale k)) / secondPrime k ≤ worstMean k ∧
    worstMean k ≤ exp (-(decayScale k / (4*10^10))) := by
  have c := prime_separation hn hg
  obtain ⟨hp,hlt,hspec⟩ := second_spec k
  constructor
  · have pair := prime_pair k hp hlt
    have hh : 2^k ≤ secondPrime k * leastPrime k := by
      have := pair.first
      exact le_trans (by omega : 2^k ≤ leastPrime k) (Nat.le_mul_of_pos_left _ pair.hp)
    have hs := (finite_and_limit hn hh (prime_admissible hk) 0).2.2.1
    have h1 := c.high
    unfold speed at h1
    apply le_trans (decay_lower pair (split_quota hp) (by omega) hs (by linarith only [h1]))
    exact le_csSup (s:=meanValues k) ⟨_,values_bound hk hn⟩ ⟨_,hh,rfl⟩
  · apply mean_le
    intro H hh
    have hm : nextAt (2^k) (leastPrime k) (min (secondPrime k) (2*leastPrime k)) (primeQuota k) :=
      fun d hd he => (min_le_left _ _).trans (hspec d (quota_split hk he) hd)
    apply le_trans (decay_upper c (prime_admissible hk) hm hh)
    unfold speed decayScale
    exact le_of_eq (congrArg exp (by ring))

/-- When p is at most N³ the polynomial prefactor is absorbed. -/
theorem sharp_log_decay (hk : 0 < k) (hn : 10^25 ≤ 2^k) (hg : Deep k)
    (hp : secondPrime k ≤ (2^k)^3) :
    exp (-(2*10^9 * decayScale k)) ≤ worstMean k ∧
    worstMean k ≤ exp (-(decayScale k / (4*10^10))) := by
  obtain ⟨h1,h2⟩ := prime_decay hk hn hg
  refine ⟨le_trans ?_ h1,h2⟩
  have hp0 : (0:ℝ) < secondPrime k := by exact_mod_cast (second_spec k).1.1.pos
  have hl := log_le_log hp0 (show (secondPrime k:ℝ) ≤ ((2^k:ℕ):ℝ)^3 by exact_mod_cast hp)
  rw [log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hn0 : 0 ≤ log ((2^k:ℕ):ℝ) := log_nonneg (by exact_mod_cast Nat.one_le_pow k 2 (by decide))
  rw [le_div_iff₀ hp0,← log_le_log_iff (by positivity) (exp_pos _),
    log_mul (exp_pos _).ne' hp0.ne',log_exp,log_exp]
  unfold Deep at hg
  linarith only [hg,hn0,hl]

/-- Direct improvement over prime_fast under the very same hypothesis. -/
theorem first_decay (hk : 0 < k) (hn : 10^25 ≤ 2^k)
    (h : BelowBarrier (2^k) (leastPrime k)) :
    worstMean k ≤ exp (-(((2^k:ℕ):ℝ)^4 / (10^10 * (leastPrime k:ℝ)^3))) ∧
    exp (-(((2^k:ℕ):ℝ)^4 / (10^10 * (leastPrime k:ℝ)^3))) ≤ 1 / ((2^k:ℕ):ℝ)^2 := by
  have hq := (least_spec k).1.pos
  constructor
  · apply le_trans (prime_decay hk hn (barrier_deep h)).2
    rw [exp_le_exp,neg_le_neg_iff]
    apply le_trans _ (div_le_div_of_nonneg_right (grid_floor k) (by norm_num : (0:ℝ) ≤ 4*10^10))
    exact le_of_eq (by ring)
  · rw [exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by positivity),
      ← log_le_iff_le_exp (by positivity),log_pow,le_div_iff₀ (by positivity)]
    norm_num only [Nat.cast_ofNat]
    unfold BelowBarrier at h
    linarith only [h]

end Delay
