import RootNear
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}


/-- Closed count of unordered pairs at positive distances divisible by m.
Including the final zero term when m divides H does not change the count. -/
def pairs (H m : ℕ) : ℝ :=
  let n := ((H/m:ℕ):ℝ)
  n * H - m*n*(n+1)/2

def pairEnergy (k H : ℕ) :=
  ((quota k:ℝ)/H)^2 * profile (pairs H (leastPrime k)) (pairs H (secondPrime k))

def pairRate (k H : ℕ) := -log (primeMean k H) / pairEnergy k H

lemma short_pairs (hm : 0 < m) (hh : m ≤ H) (hu : H ≤ 2*m) :
    pairs H m = ((H-m:ℕ):ℝ) := by
  rw [pairs,Nat.cast_sub hh]
  rcases hu.eq_or_lt with he|he
  · subst H
    rw [Nat.mul_div_cancel _ hm]
    push_cast
    ring
  have h : H/m=1 := Nat.div_eq_of_lt_le (by simpa using hh) (by simpa using he)
  simp only [h,Nat.cast_one]
  ring

lemma short_id (hp : secondPrime k < H) (hh : H ≤ 2*leastPrime k) :
    pairEnergy k H = Eroot k H := by
  have h := (second_spec k).2.1
  rw [pairEnergy,short_pairs (least_spec k).1.pos (by omega) hh,
    short_pairs (second_spec k).1.1.pos hp.le (by omega)]
  rfl

lemma pairs_mass (hq : 0 < q) (hm : 0 < m) (hh : m ≤ H) :
    Profile.mass ((H:ℝ)/q) ((m:ℝ)/q) = (q:ℝ)/H^2*pairs H m := by
  have hH := hm.trans_le hh
  have hf : ⌊(H:ℝ)/m⌋₊ = H/m := by
    apply (Nat.floor_eq_iff (by positivity : 0 ≤ (H:ℝ)/m)).mpr
    rw [le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    constructor
    · exact_mod_cast Nat.div_mul_le_self H m
    have h : H < (H/m+1)*m := by
      rw [add_mul,one_mul,mul_comm (H/m)]
      have := Nat.mod_add_div H m
      have := Nat.mod_lt H hm
      omega
    exact_mod_cast h
  simp only [Profile.mass,div_div_div_cancel_right₀ (show (q:ℝ) ≠ 0 by positivity),hf,pairs]
  field_simp

def firstMass (k H : ℕ) := Profile.mass (lengthRatio k H) 1
def nextMass (k H : ℕ) := Profile.mass (lengthRatio k H) (primeRatio k)
def slopeAt (k H : ℕ) := (firstMass k H-nextMass k H)/primeGap k

lemma pair_id (hp : secondPrime k ≤ H) :
    pairEnergy k H = (quota k:ℝ)^2/leastPrime k * profile (firstMass k H) (nextMass k H) := by
  have hq := (least_spec k).1.pos
  have hqp := (second_spec k).2.1
  have hH : 0 < H := by omega
  have he := pairs_mass hq hq (hqp.le.trans hp)
  rw [div_self (by positivity)] at he
  rw [pairEnergy,profile,profile,firstMass,nextMass,lengthRatio,primeRatio,he,
    pairs_mass hq (second_spec k).1.1.pos hp,sqrt_mul (by positivity),sqrt_mul (by positivity),
    ← mul_sub,mul_pow,sq_sqrt (by positivity)]
  field_simp

lemma normalized_id (hp : secondPrime k ≤ H) (hd : primeGap k ≤ 1)
    (ha : 0 < firstMass k H) :
    pairEnergy k H / decayScale k =
      slopeAt k H ^ 2 / (√(firstMass k H)+√(nextMass k H))^2 := by
  have hb : 0 ≤ nextMass k H := Profile.mass_nonneg (zero_lt_one.trans (ratio_gt k))
    (div_le_div_of_nonneg_right (by exact_mod_cast hp) (by positivity))
  have hq := (least_spec k).1.pos
  have hN : 0 < quota k := by unfold quota; positivity
  rw [pair_id hp,profile_scale ha hb,Observation.scale_eq hd,slopeAt]
  field_simp
end Delay.Observation.RootLaw
