import PrimePeak
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r k : ℕ} {S : State}
variable {L W D A B x y z v a : ℝ}


open Filter Topology

def baseCost : ℝ := 1026 + 7*blockC + 1600*windowC

lemma base_pos : 0 < baseCost := by unfold baseCost; linarith [blockC_pos,window_one]

lemma eventual_trial (hd : 1 ≤ D) :
    ∀ᶠ k : ℕ in atTop, Trial (2^k) (scaleAt k) (scaleAt k / D) D := by
  have hd0 : 0 < D := by linarith
  have ht : Tendsto (fun k => scaleAt k / D) atTop atTop :=
    scale_grows.atTop_div_const hd0
  have h3 : Tendsto (fun k => (scaleAt k / D)^3) atTop atTop :=
    tendsto_atTop.2 fun n => by
      filter_upwards [ht.eventually (eventually_ge_atTop 1),ht.eventually
        (eventually_ge_atTop n)] with k hk hkn
      apply le_trans hkn
      simpa using pow_le_pow_right₀ hk (show 1 ≤ 3 by decide)
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    scale_grows.eventually (eventually_gt_atTop ((bandSize D)^2)),
    h3.eventually (eventually_ge_atTop (noiseC*D^9))] with k hw hl hc
  exact ⟨hd,hw,(mul_div_cancel₀ _ hd0.ne').symm,root_cube _,hl,hc⟩

/-- A delay above a fixed fraction forces the first two primes to be in a
common band, for all sufficiently large exponents. -/
lemma peak_qualified (hk : 0 < k) (hn : 10^25 ≤ 2^k)
    (c : Trial (2^k) (scaleAt k) W D)
    (hh : baseCost / D < normalized k) :
    primeQualified k (bandSize D) := by
  by_contra h
  have hd := c.hd
  have hd0 : 0 < D := by linarith
  apply (not_le.mpr hh)
  rw [normalized,div_le_iff₀ (scale_pos k)]
  apply mean_le
  intro H hH
  apply le_trans (isolated_delay hn hH (prime_admissible hk) c (prime_isolated hk h))
  rw [c.hL,← mul_assoc,div_mul_cancel₀ _ hd0.ne',baseCost]
  have hw := c.hw
  nlinarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ 1026 + 7*blockC by linarith [blockC_pos])]

lemma peak_band (hk : 0 < k) (hn : 10^25 ≤ 2^k)
    (c : Trial (2^k) (scaleAt k) W D)
    (hh : baseCost / D < normalized k) :
    primeBand k (bandSize D) := (peak_qualified hk hn c hh).1

theorem band_criterion :
    0 < limsup normalized atTop ↔
    ∃ F : ℝ, 1 ≤ F ∧ ∃ᶠ k : ℕ in atTop, primeBand k F := by
  have he : ∀ᶠ k : ℕ in atTop, 0 ≤ normalized k ∧ normalized k ≤ 10^50 :=
    eventually_large.mono fun _ h => norm_bounds h.1 h.2
  constructor
  · intro h
    obtain ⟨c,hc,hc'⟩ := exists_between h
    let D := baseCost/c+1
    have hd : 1 ≤ D := le_add_of_nonneg_left (div_nonneg base_pos.le hc.le)
    have hd0 : 0 < D := by linarith
    have ht : baseCost/D < c := by
      rw [div_lt_iff₀ hd0]
      unfold D; rw [mul_add,mul_div_cancel₀ _ hc.ne',mul_one]; linarith
    have hf : ∃ᶠ k : ℕ in atTop, baseCost/D < normalized k :=
      frequently_lt_of_lt_limsup
        (isBoundedUnder_of_eventually_ge (he.mono fun _ hn => hn.1)).isCoboundedUnder_le (ht.trans hc')
    refine ⟨bandSize D,(band_large hd).1,?_⟩
    exact (hf.and_eventually (eventually_large.and (eventual_trial hd))).mono
      fun _ hk => peak_band hk.2.1.1 hk.2.1.2 hk.2.2 hk.1
  · rintro ⟨F,hf,h⟩
    have hl := scale_grows.eventually (eventually_ge_atTop (8*strength F))
    have hh : ∃ᶠ k : ℕ in atTop, 1/amplitude F ≤ normalized k :=
      (h.and_eventually (eventually_large.and hl)).mono
        fun _ hk => band_peak hk.2.1.1 hk.2.1.2 hf hk.2.2 hk.1
    exact lt_of_lt_of_le (one_div_pos.mpr (amp_pos hf)) (le_limsup_of_frequently_le hh
      (isBoundedUnder_of_eventually_le (he.mono fun _ hn => hn.2)))

def critical (k : ℕ) := ((2^k:ℕ):ℝ)^(4/3:ℝ)

lemma critical_eq (k : ℕ) : critical k = (scaleAt k)^4 := by
  unfold critical scaleAt rootN
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- Prime-only criterion. The single constant F bounds both the ratio and
its reciprocal and bounds the prime gap in units of N. -/
theorem prime_delay_iff :
    0 < limsup (fun k : ℕ => worstMean k / ((2^k:ℕ):ℝ)^(1/3:ℝ)) atTop ↔
    ∃ F : ℝ, 1 ≤ F ∧ ∀ K : ℕ, ∃ k ≥ K,
      critical k / F ≤ leastPrime k ∧
      (leastPrime k:ℝ) ≤ F*critical k ∧
      (secondPrime k:ℝ) - leastPrime k ≤ F*((2^k:ℕ):ℝ) := by
  change 0 < limsup normalized atTop ↔ _
  rw [band_criterion]
  apply exists_congr
  intro F
  apply and_congr_right
  intro hf
  have hf0 : 0 < F := by linarith
  rw [frequently_atTop]
  apply forall_congr'
  intro K
  apply exists_congr
  intro k
  apply and_congr_right
  intro _
  rw [critical_eq, div_le_iff₀ hf0]
  constructor
  · intro h
    exact ⟨by linarith only [h.lo],h.hi,by linarith only [h.gap]⟩
  · rintro ⟨ha,hb,hc⟩
    exact ⟨by linarith only [ha],hb,by linarith only [hc]⟩

#print axioms exp_floor
#print axioms exp_ceiling
#print axioms band_excess
#print axioms detect_raw
#print axioms geometry
#print axioms test_budget
#print axioms compete_cost
#print axioms isolated_delay
#print axioms second_spec
#print axioms band_peak
#print axioms peak_band
#print axioms prime_delay_iff

end Delay

