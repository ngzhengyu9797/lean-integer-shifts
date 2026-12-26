import Expected
import Mathlib.NumberTheory.Multiplicity
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : Finset ℕ}

-- This valuation lemma is shared with the earlier density project's Places.lean.
lemma two_power_bound {d k : ℕ} (hp : p.Prime) (hodd : ¬2 ∣ p) (hd : 0 < d)
    (hd' : Even d) (h : 2^(k+1) ∣ p^d - 1) : 2^(k+1) ≤ (p+1)*d := by
  have h1 := hp.one_lt
  have h2 := Nat.le_self_pow hd.ne' p
  have hv := (padicValNat_dvd_iff_le (by omega : p^d - 1 ≠ 0)).mp h
  have e := padicValNat.pow_two_sub_one h1 hodd hd.ne' hd'
  have ht : padicValNat 2 (p+1) ≤ 1 ∨ padicValNat 2 (p-1) ≤ 1 := by
    by_contra! hn
    have a : 4 ∣ p+1 := (padicValNat_dvd_iff_le (by omega : p+1 ≠ 0)).mpr
      (show 2 ≤ padicValNat 2 (p+1) from hn.1)
    have b : 4 ∣ p-1 := (padicValNat_dvd_iff_le (by omega : p-1 ≠ 0)).mpr
      (show 2 ≤ padicValNat 2 (p-1) from hn.2)
    omega
  have aux (a : ℕ) (ha : 0 < a) (ha' : a ≤ p+1)
      (hh : k+1 ≤ padicValNat 2 a + padicValNat 2 d) : 2^(k+1) ≤ (p+1)*d := by
    apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
    rw [pow_add]
    exact Nat.mul_le_mul ((Nat.le_of_dvd ha pow_padicValNat_dvd).trans ha')
      (Nat.le_of_dvd hd pow_padicValNat_dvd)
  rcases ht with ht|ht
  · exact aux (p-1) (by omega) (by omega) (by omega)
  · exact aux (p+1) (by omega) (by omega) (by omega)


def splitPrime (k p : ℕ) := p.Prime ∧ (p : ZMod (2^(k+1))) = 1
lemma exists_split (k : ℕ) : ∃ p, splitPrime k p :=
  (Nat.infinite_setOf_prime_and_eq_mod (show IsUnit (1:ZMod (2^(k+1))) from isUnit_one)).nonempty

def leastPrime (k : ℕ) := Nat.find (exists_split k)

def primeQuota (k p : ℕ) : ℕ :=
  if p.Prime then (if p=2 then 1 else 2^k / orderOf (p : ZMod (2^(k+1)))) else 0

variable {k : ℕ}
lemma least_spec (k) : splitPrime k (leastPrime k) := Nat.find_spec (exists_split k)

lemma split_cong (h : splitPrime k p) : p ≡ 1 [MOD 2^(k+1)] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa using h.2

lemma split_big (h : splitPrime k p) : 2*2^k < p := by
  have ht := h.1.one_lt
  have hd := (Nat.modEq_iff_dvd' h.1.one_le).mp (split_cong h).symm
  have he := Nat.le_of_dvd (by omega : 0 < p-1) hd
  rw [pow_succ,mul_comm] at he
  omega

lemma split_quota (h : splitPrime k p) : primeQuota k p = 2^k := by
  have hne : p ≠ 2 := by
    have := split_big h
    have : 0 < 2^k := by positivity
    omega
  rw [primeQuota,if_pos h.1,if_neg hne,orderOf_eq_one_iff.mpr h.2,Nat.div_one]

lemma split_grid (h : splitPrime k p) : ∃ j, p = leastPrime k+2*2^k*j := by
  have hl : leastPrime k ≤ p := Nat.find_min' (exists_split k) h
  have hd := (Nat.modEq_iff_dvd' hl).mp ((split_cong (least_spec k)).trans (split_cong h).symm)
  obtain ⟨j,hj⟩ := hd
  rw [pow_succ,mul_comm (2^k)] at hj
  exact ⟨j,by omega⟩

lemma nonsplit_quota (hk : 0 < k) (hp : p.Prime) (hs : ¬ splitPrime k p) :
    2*primeQuota k p ≤ 2^k ∧ 2*primeQuota k p ≤ p+1 := by
  rw [primeQuota,if_pos hp]
  split
  · have := Nat.le_self_pow hk.ne' 2
    omega
  next hne =>
    have co := (Nat.coprime_primes hp Nat.prime_two).mpr hne
    have hc := Nat.ModEq.pow_totient (co.pow_right (k+1))
    rw [Nat.totient_prime_pow_succ Nat.prime_two, show 2-1 = 1 by rfl, mul_one] at hc
    let d := orderOf (p : ZMod (2^(k+1)))
    have hdv : d ∣ 2^k := by
      apply orderOf_dvd_of_pow_eq_one
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
    have hd : 0 < d := Nat.pos_of_dvd_of_pos hdv (by positivity)
    have hm : p^d ≡ 1 [MOD 2^(k+1)] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simp [d]
    have h1 := hp.one_lt
    have h2 := Nat.le_self_pow hd.ne' p
    have he := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p^d)).mp hm.symm
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdv
    have hdn : d ≠ 1 := fun e => hs ⟨hp,orderOf_eq_one_iff.mp e⟩
    have hev : Even d := by
      cases j with
      | zero => simp at hj; contradiction
      | succ j => rw [hj,pow_succ]; exact even_two.mul_left _
    have hb := two_power_bound hp (Nat.prime_two.coprime_iff_not_dvd.mp co.symm) hd hev he
    rw [pow_succ] at hb
    change 2*(2^k/d) ≤ 2^k ∧ 2*(2^k/d) ≤ p+1
    have heq := Nat.div_mul_cancel hdv
    constructor
    · rw [mul_comm]
      exact le_trans (Nat.mul_le_mul_left (2^k/d) (by omega : 2 ≤ d)) heq.le
    · apply Nat.le_of_mul_le_mul_right _ hd
      rw [mul_assoc,heq,mul_comm]
      exact hb

lemma prime_admissible (hk : 0 < k) : Admissible (2^k) (leastPrime k) (primeQuota k) := by
  refine ⟨(split_big (least_spec k)).le,split_quota (least_spec k),?_⟩
  intro p h
  have hp : p.Prime := by
    by_contra he
    simp [primeQuota,he] at h
  by_cases hs : splitPrime k p
  · exact Or.inl ⟨split_quota hs,split_grid hs⟩
  · exact Or.inr ⟨hp.pos,nonsplit_quota hk hp hs⟩

theorem prime_cube_root_delay :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ k : ℕ, 0 < k → N₀ ≤ 2^k → ∀ H ≥ 2^k,
      Summable (lag H (2^k) (leastPrime k) (primeQuota k)) ∧
      0 ≤ expectedDelay H (2^k) (leastPrime k) (primeQuota k) ∧
      expectedDelay H (2^k) (leastPrime k) (primeQuota k) ≤ C*((2^k:ℕ):ℝ)^(1/3:ℝ) := by
  obtain ⟨C,hC,n,hn⟩ := cube_root_delay
  exact ⟨C,hC,n, fun _ hk h _ hh => hn _ h _ hh _ _ (prime_admissible hk)⟩

end Delay
