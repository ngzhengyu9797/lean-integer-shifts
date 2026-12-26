import Exponent
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
open Real
variable {H N p q t r k d : ℕ}
variable {L W D F x y z a : ℝ}

open Filter

def primeRatio (k : ℕ) : ℝ := leastPrime k / critical k

def gapSteps (k : ℕ) : ℝ :=
  ((secondPrime k:ℝ) - leastPrime k) / (2*((2^k:ℕ):ℝ))

lemma gap_identity (hL : 0 < L) (hn : (N:ℝ) = L^3) (hq : 0 < q) :
    gapCost N q p / 4 = (((p:ℝ)-q)/(2*N))^2 / ((q:ℝ)/L^4)^3 := by
  unfold gapCost
  rw [hn]
  field_simp
  ring

lemma primePenalty_eq (k : ℕ) :
    primePenalty k = |log (primeRatio k)| + gapSteps k ^ 2 / primeRatio k ^ 3 := by
  unfold primePenalty penalty primeRatio gapSteps
  rw [critical_eq,gap_identity (scale_pos k) (root_cube _) (least_spec k).1.pos]

/-- A number-theoretic condition, with no waiting times or probabilities. -/
def PrimeCondition : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ k ≥ K,
    |log (primeRatio k)| + gapSteps k ^ 2 / primeRatio k ^ 3 < ε * log ((2^k:ℕ):ℝ)

/-- The cube-root exponent is optimal precisely when the logarithmic
prime condition holds along arbitrarily large exponents. -/
theorem optimal_exponent_iff :
    limsup (fun k : ℕ => log (1+worstMean k) / log ((2^k:ℕ):ℝ)) atTop = 1/3 ↔
      PrimeCondition := by
  change limsup exponentAt atTop = 1/3 ↔ _
  rw [exponent_criterion]
  simp only [SmallPenalty,frequently_atTop,primePenalty_eq,height,PrimeCondition]

/-- Every proposed smaller uniform bound has actual finite interval
counterexamples with arbitrarily large k. -/
def NoPowerSaving : Prop :=
  ∀ b : ℝ, b < 1/3 → ∀ C : ℝ, 0 < C → ∀ K : ℕ, ∃ k ≥ K,
    ∃ H : ℕ, 2^k ≤ H ∧ C * ((2^k:ℕ):ℝ)^b < primeMean k H

lemma no_saving (he : limsup exponentAt atTop = 1/3) : NoPowerSaving := by
  intro b hb C hc K
  let v := max b 0
  have hv : v < 1/3 := max_lt hb (by norm_num)
  have hv0 : 0 ≤ v := le_max_right _ _
  let u := (v+1/3)/2
  have hvu : v < u := by unfold u; linarith
  have hu : u < 1/3 := by unfold u; linarith
  have hf : ∃ᶠ k in atTop, u < exponentAt k :=
    frequently_lt_of_lt_limsup (isBoundedUnder_of_eventually_ge exponent_nonneg).isCoboundedUnder_le
      (by rw [he]; exact hu)
  obtain ⟨k,hr,hK,⟨hk,hn⟩,ht,ho⟩ := (hf.and_eventually ((eventually_ge_atTop K).and
    (eventually_large.and (height_pos.and
      (large_height (sub_pos.mpr hvu) (log (1+C))))))).exists
  refine ⟨k,hK,?_⟩
  by_contra! hn'
  have hmm := mean_le hn'
  have h0 : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast (Nat.one_le_pow k 2 (by decide))
  have hm := worst_nonneg hk hn
  have hh : 1 + worstMean k ≤ (1+C)*((2^k:ℕ):ℝ)^v := by
    rw [add_mul,one_mul]
    exact add_le_add (Real.one_le_rpow h0 hv0) (hmm.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h0 (le_max_left b 0)) hc.le))
  have hx := log_le_log (by linarith) hh
  rw [log_mul (by positivity) (by positivity),log_rpow (by positivity)] at hx
  rw [exponentAt,lt_div_iff₀ ht] at hr
  change reward k ≤ log (1+C) + v * height k at hx
  linarith only [hx,hr,ho]

lemma optimal_of_no_saving (h : NoPowerSaving) : limsup exponentAt atTop = 1/3 := by
  refine le_antisymm exponent_ceiling ?_
  by_contra! hlt
  obtain ⟨b,hb,hb'⟩ := exists_between hlt
  have ht := eventually_lt_of_limsup_lt hb
    (isBoundedUnder_of_eventually_le (exponent_upper (show (0:ℝ) < 1 by norm_num)))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ht.and (eventually_large.and height_pos))
  obtain ⟨k,hk,H,hh,hm⟩ := h b hb' 1 one_pos K
  obtain ⟨he,⟨hk',hn⟩,hp⟩ := hK k hk
  have hw : primeMean k H ≤ worstMean k :=
    le_csSup (s:=meanValues k) ⟨_,values_bound hk' hn⟩ ⟨_,hh,rfl⟩
  rw [one_mul] at hm
  have hu := log_le_log (by positivity) (hm.le.trans (hw.trans (show worstMean k ≤ 1+worstMean k by linarith)))
  rw [log_rpow (by positivity)] at hu
  rw [exponentAt,div_lt_iff₀ hp] at he
  exact (not_le.mpr he) hu

theorem no_power_saving_iff : NoPowerSaving ↔ PrimeCondition :=
  ⟨fun h => optimal_exponent_iff.mp (optimal_of_no_saving h),
   fun h => no_saving (optimal_exponent_iff.mpr h)⟩

#print axioms gap_tail
#print axioms peak_qualified
#print axioms moderate_excess
#print axioms lower_log
#print axioms band_polynomial
#print axioms trial_log
#print axioms qualified_cost
#print axioms reward_lower
#print axioms reward_split
#print axioms exponent_ceiling
#print axioms exponent_criterion
#print axioms primePenalty_eq
#print axioms optimal_exponent_iff
#print axioms no_power_saving_iff
end Delay
