import Isolate
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r k : ℕ} {S : State}
variable {L W D A B x y z v a : ℝ}


open Filter Topology
variable {F : ℝ}

lemma exists_second (k : ℕ) : ∃ p, splitPrime k p ∧ leastPrime k < p := by
  obtain ⟨p,hp,hl⟩ := (Nat.infinite_setOf_prime_and_eq_mod
    (show IsUnit (1:ZMod (2^(k+1))) from isUnit_one)).exists_gt (leastPrime k)
  exact ⟨p,hp,hl⟩

/-- The next prime in the same progression, with no intermediate eligible prime. -/
def secondPrime (k : ℕ) := Nat.find (exists_second k)

lemma second_spec (k : ℕ) :
    splitPrime k (secondPrime k) ∧ leastPrime k < secondPrime k ∧
    ∀ p, splitPrime k p → leastPrime k < p → secondPrime k ≤ p := by
  obtain ⟨hp,hl⟩ := Nat.find_spec (exists_second k)
  exact ⟨hp,hl,fun p h h' => Nat.find_min' (exists_second k) ⟨h,h'⟩⟩

lemma quota_split (hk : 0 < k) (he : primeQuota k p = 2^k) : splitPrime k p := by
  have hp : p.Prime := by
    by_contra h
    have h0 : 0 < 2^k := by positivity
    rw [primeQuota,if_neg h] at he
    omega
  by_contra h
  have ht := (nonsplit_quota hk hp h).1
  have h0 : 0 < 2^k := by positivity
  omega

abbrev scaleAt (k : ℕ) := rootN (2^k)
abbrev primeBand (k : ℕ) (F : ℝ) :=
  Band (2^k) (leastPrime k) (secondPrime k) (scaleAt k) F

abbrev primeQualified (k : ℕ) (F : ℝ) :=
  Qualified (2^k) (leastPrime k) (secondPrime k) (scaleAt k) F

lemma prime_isolated (hk : 0 < k) (h : ¬primeQualified k F) :
    isolated (2^k) (leastPrime k) (primeQuota k) (scaleAt k) F := by
  intro p hp he hb
  have h0 : 0 < 2^k := by positivity
  have hs := (second_spec k).2.2 p (quota_split hk he) (by omega)
  have he' : (secondPrime k : ℝ) ≤ p := by exact_mod_cast hs
  exact h ⟨⟨hb.1.lo,hb.1.hi,he'.trans hb.1.gap⟩,
    (gap_mono _ (second_spec k).2.1.le hs).trans hb.2⟩

def meanValues (k : ℕ) : Set ℝ :=
  {x | ∃ H : ℕ, 2^k ≤ H ∧ x = primeMean k H}

def worstMean (k : ℕ) := sSup (meanValues k)
def normalized (k : ℕ) := worstMean k / scaleAt k

lemma mean_nonempty (k : ℕ) : (meanValues k).Nonempty :=
  ⟨_,2^k,le_rfl,rfl⟩

lemma mean_le {x : ℝ} (h : ∀ H, 2^k ≤ H → primeMean k H ≤ x) :
    worstMean k ≤ x := by
  apply csSup_le (mean_nonempty _)
  rintro _ ⟨H,hH,rfl⟩
  exact h H hH

lemma values_bound (hk : 0 < k) (hn : 10^25 ≤ 2^k) :
    10^50 * scaleAt k ∈ upperBounds (meanValues k) := by
  rintro _ ⟨H,hH,rfl⟩
  exact (finite_and_limit hn hH (prime_admissible hk) 0).2.2.2.2

lemma scale_pos (k : ℕ) : 0 < scaleAt k :=
  zero_lt_one.trans_le (root_one (Nat.one_le_pow _ _ (by decide)))

lemma norm_bounds (hk : 0 < k) (hn : 10^25 ≤ 2^k) :
    0 ≤ normalized k ∧ normalized k ≤ 10^50 := by
  have h := values_bound hk hn
  have h0 : 0 ≤ primeMean k (2^k) := (finite_and_limit hn le_rfl (prime_admissible hk) 0).2.2.2.1
  exact ⟨div_nonneg (h0.trans (le_csSup (s:=meanValues k) ⟨_,h⟩ ⟨_,le_rfl,rfl⟩)) (scale_pos k).le,
    (div_le_iff₀ (scale_pos k)).mpr (csSup_le (mean_nonempty k) h)⟩

lemma eventually_large : ∀ᶠ k : ℕ in atTop, 0 < k ∧ 10^25 ≤ 2^k :=
  (eventually_gt_atTop 0).and ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
    (eventually_ge_atTop _))

lemma scale_grows : Tendsto scaleAt atTop atTop :=
  (tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))))

lemma amp_pos (hf : 1 ≤ F) : 0 < amplitude F := by
  unfold amplitude
  exact mul_pos (Real.exp_pos _) (zero_lt_one.trans_le (strong hf))

/-- A prime pair in a fixed band witnesses positive normalized delay at H=pq. -/
lemma band_peak (hk : 0 < k) (hn : 10^25 ≤ 2^k) (hf : 1 ≤ F)
    (hl : 8*strength F ≤ scaleAt k) (hb : primeBand k F) :
    1 / amplitude F ≤ normalized k := by
  obtain ⟨hp,hlt,_⟩ := second_spec k
  have pair := prime_pair k hp hlt
  have hh : 2^k ≤ secondPrime k * leastPrime k := by
    have := pair.first
    exact le_trans (by omega : 2^k ≤ leastPrime k) (Nat.le_mul_of_pos_left _ pair.hp)
  have hs := (finite_and_limit hn hh (prime_admissible hk) 0).2.2.1
  have hlower := (band_excess pair (by omega) hl (root_cube _) hf hb).trans
    (delay_from_excess pair (split_quota hp) hs)
  rw [normalized,le_div_iff₀ (scale_pos k)]
  apply le_trans _ (le_csSup (s:=meanValues k) ⟨_,values_bound hk hn⟩ ⟨_,hh,rfl⟩)
  rw [show 1 / amplitude F * scaleAt k = scaleAt k / amplitude F by ring]
  exact hlower

end Delay

