import PrimeCriterion
import LogLower
import LogWeight
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
open Real
variable {H N p q t r k d : ℕ}
variable {L W D F x y z a : ℝ}

open Filter

def height (k : ℕ) := log ((2^k:ℕ):ℝ)
def reward (k : ℕ) := log (1+worstMean k)
def primePenalty (k : ℕ) := penalty (2^k) (leastPrime k) (secondPrime k) (scaleAt k)

lemma height_grows : Tendsto height atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide)))

lemma height_eq (k : ℕ) : log (scaleAt k) = height k / 3 := by
  unfold scaleAt rootN height
  rw [log_rpow (by positivity)]
  ring

lemma worst_nonneg (hk : 0 < k) (hn : 10^25 ≤ 2^k) : 0 ≤ worstMean k := by
  have h := (norm_bounds hk hn).1
  rw [normalized,le_div_iff₀ (scale_pos k),zero_mul] at h
  exact h

lemma reward_bounds (hk : 0 < k) (hn : 10^25 ≤ 2^k) :
    0 ≤ reward k ∧ reward k ≤ height k/3 + log (1+10^50) := by
  have h := (norm_bounds hk hn).2
  rw [normalized,div_le_iff₀ (scale_pos k)] at h
  have ho : 1 ≤ scaleAt k := root_one (Nat.one_le_pow _ _ (by decide))
  have hm := worst_nonneg hk hn
  refine ⟨log_nonneg (by linarith),?_⟩
  rw [← height_eq,← log_mul (scale_pos k).ne' (by positivity)]
  exact log_le_log (by linarith) (by linarith)

lemma reward_lower (hk : 0 < k) (hn : 10^25 ≤ 2^k) :
    height k/3 ≤ reward k + loss*(1+primePenalty k) := by
  obtain ⟨hp,hlt,_⟩ := second_spec k
  have pair := prime_pair k hp hlt
  have hh : 2^k ≤ secondPrime k * leastPrime k := by
    have := pair.first
    exact le_trans (by omega : 2^k ≤ leastPrime k) (Nat.le_mul_of_pos_left _ pair.hp)
  have hs := (finite_and_limit hn hh (prime_admissible hk) 0).2.2.1
  have he := (delay_from_excess pair (split_quota hp) hs).trans
    (le_csSup (s:=meanValues k) ⟨_,values_bound hk hn⟩
      (show primeMean k (secondPrime k * leastPrime k) ∈ meanValues k from ⟨_,hh,rfl⟩))
  have h := lower_log pair (by omega) (worst_nonneg hk hn) he
  rw [log_variance (scale_pos k) (root_cube _) pair.hq,height_eq] at h
  have h0 : 0 ≤ gapCost (2^k) (leastPrime k) (secondPrime k) := by unfold gapCost; positivity
  unfold reward loss primePenalty penalty
  linarith only [h,h0,le_abs_self (log ((leastPrime k:ℝ)/(scaleAt k)^4)),
    abs_nonneg (log ((leastPrime k:ℝ)/(scaleAt k)^4))]

lemma reward_split (hk : 0 < k) (hn : 10^25 ≤ 2^k) (hx : 0 ≤ x)
    (hc : loss*(offset+x) < height k/3) :
    primePenalty k ≤ loss*(offset+x) ∨ reward k ≤ height k/3 - x + log (1+baseCost) := by
  rw [← height_eq] at hc
  have tr := trial_log (scale_pos k) (root_cube _) hx hc
  rcases lt_or_ge (baseCost / exp x) (normalized k) with h|h
  · exact Or.inl (qualified_cost (scale_pos k) (least_spec k).1.pos hx (peak_qualified hk hn tr h))
  right
  rw [normalized,div_le_iff₀ (scale_pos k)] at h
  have hb := base_pos
  have hm := worst_nonneg hk hn
  have h1 := tr.hw
  have h2 : 1+worstMean k ≤ scaleAt k/exp x * (1+baseCost) := by
    rw [mul_add,mul_one]
    apply add_le_add h1
    exact h.trans_eq (by ring)
  have hu := log_le_log (by linarith) h2
  have hp := scale_pos k
  rw [log_mul (by positivity) (by positivity),log_div hp.ne' (exp_pos _).ne',log_exp,height_eq] at hu
  exact hu

end Delay
