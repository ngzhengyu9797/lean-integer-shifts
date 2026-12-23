import Boxes

open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace ShiftDensity
variable {m N p H B q : ℕ} {r : ℕ → ℕ}

-- The arithmetic occupancy rule at prime moduli.
def places (k p : ℕ) : ℕ :=
  if p = 2 then 1 else 2^k / orderOf (p : ZMod (2^(k+1)))

lemma places_le (k p : ℕ) : places k p ≤ 2^k := by
  unfold places; split
  · exact Nat.one_le_pow k 2 (by decide)
  · exact Nat.div_le_self _ _

lemma places_split (k p : ℕ) (_hp : p.Prime) (h : (p : ZMod (2^(k+1))) = 1) :
    places k p = 2^k := by
  have he : p ≠ 2 := by
    intro e
    subst p
    have hc := (ZMod.natCast_eq_natCast_iff 2 1 (2^(k+1))).mp (by simpa using h)
    have hd := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp hc.symm
    have := Nat.le_of_dvd (by decide : 0 < 2-1) hd
    have := Nat.le_self_pow (Nat.succ_ne_zero k) 2
    omega
  rw [places, if_neg he, orderOf_eq_one_iff.mpr h, Nat.div_one]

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

lemma places_le_prime (k : ℕ) (hp : p.Prime) : places k p ≤ p := by
  unfold places
  split
  · exact hp.one_le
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
    change 2^k / d ≤ p
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdv
    cases j with
    | zero =>
      simp only [pow_zero] at hj
      rw [hj,pow_one] at he
      have := Nat.le_of_dvd (by omega : 0 < p-1) he
      rw [pow_succ] at this
      rw [hj,Nat.div_one]; omega
    | succ j =>
      have hev : Even d := by rw [hj,pow_succ]; exact even_two.mul_left _
      have hb := two_power_bound hp (Nat.prime_two.coprime_iff_not_dvd.mp co.symm) hd hev he
      rw [pow_succ,add_mul,one_mul] at hb
      apply Nat.div_le_of_le_mul
      rw [mul_comm d p]
      have := Nat.mul_le_mul_right d hp.one_le
      rw [one_mul] at this
      omega
end ShiftDensity
