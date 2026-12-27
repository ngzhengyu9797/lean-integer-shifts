import RootUpper
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}


def Eroot (k H : ℕ) := energy (quota k) H (leastPrime k) (secondPrime k)
def normalized (k H : ℕ) := -log (primeMean k H) / Eroot k H

lemma energy_bounds (hp : secondPrime k < H) (hh : H ≤ 2*leastPrime k)
    (hd : primeGap k ≤ 1) :
    decayScale k / 16 ≤ Eroot k H ∧ Eroot k H ≤ width k := by
  let q := leastPrime k
  let p := secondPrime k
  let N := quota k
  let A := ((H-q:ℕ):ℝ)
  let B := ((H-p:ℕ):ℝ)
  have hq : 0 < q := (least_spec k).1.pos
  have hqp : q < p := (second_spec k).2.1
  have hH : 0 < H := by omega
  have ha : 0 < A := by unfold A; exact_mod_cast (by omega : 0 < H-q)
  have hb : 0 ≤ B := by unfold B; positivity
  have hab : B ≤ A := by unfold A B; exact_mod_cast (by omega : H-p ≤ H-q)
  have hu : A ≤ q := by unfold A; exact_mod_cast (by omega : H-q ≤ q)
  have hgap : A-B=(p:ℝ)-q := by
    unfold A B
    rw [Nat.cast_sub (by omega : q ≤ H),Nat.cast_sub (by omega : p ≤ H)]; ring
  change _ ≤ ((N:ℝ)/H)^2 * profile A B ∧ ((N:ℝ)/H)^2 * profile A B ≤ _
  constructor
  · have hd' : (√A+√B)^2 ≤ 4*q := by
      nlinarith [sq_sqrt ha.le,sq_sqrt hb,sq_nonneg (√A-√B)]
    have hq' : 0 < (q:ℝ) := by positivity
    have hh' : (H:ℝ) ≤ 2*q := by exact_mod_cast hh
    rw [profile_scale ha hb,hgap,close_scale hd,gapCost]
    apply le_trans _ (mul_le_mul
      (pow_le_pow_left₀ (by positivity : 0 ≤ (N:ℝ)/(2*q))
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hh') 2)
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hd') (by positivity) (by positivity))
    change (((p:ℝ)-q)/q)^2 * ((N:ℝ)^2/q) / 16 ≤ _
    apply le_of_eq; ring
  have hu' : profile A B ≤ A-B := by
    unfold profile
    nlinarith [sq_sqrt ha.le,sq_sqrt hb,
      mul_le_mul_of_nonneg_right (sqrt_le_sqrt hab) (sqrt_nonneg B)]
  rw [width_formula,mul_comm (gap k:ℝ),gap,Nat.cast_sub (second_spec k).2.1.le]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (show (q:ℝ) ≤ H by exact_mod_cast (by omega : q ≤ H))) 2)
    (hu'.trans_eq hgap) (sq_nonneg _) (by positivity)

lemma upper_delay (hk : 0 < k) (hn : 10^25 ≤ quota k) (hg : Deep k)
    (hp : secondPrime k < H) (hh : H ≤ 2*leastPrime k) (hN : 2*quota k < H)
    (hf : Eroot k H ≤ farRate (quota k) (leastPrime k)) :
    primeMean k H ≤ 2587*(quota k:ℝ)^3 * exp (-(Eroot k H-2*log ((H:ℝ)+1))) := by
  have hl := log_nonneg (show 1 ≤ (H:ℝ)+1 by simp)
  apply all_times (separated_far hn hg) (prime_admissible hk)
    (fun m h1 h2 => (second_spec k).2.2 m (quota_split hk h2) h1) (show quota k ≤ H by omega)
    _ (by linarith)
  intro t _ ht m hm
  obtain ⟨_,hm1,hm2⟩ := mem_filter.mp hm
  rw [neg_sub,sub_eq_add_neg,exp_add,show exp (2*log ((H:ℝ)+1)) = ((H:ℝ)+1)^2 by rw [two_mul,exp_add,exp_log (by positivity),sq]]
  exact contest_upper (by positivity) hN (second_spec k).2.1 hp hh hm1 hm2 ht
end Delay.Observation.RootLaw
