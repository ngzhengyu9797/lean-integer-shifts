import RootUpper
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}


lemma log_floor (hx : -(1/2:ℝ) ≤ x) : x-2*x^2 ≤ log (1+x) := by
  have hp : 0 < 1+x := by linarith
  have he := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at he
  apply le_trans _ (neg_le.mp he)
  field_simp
  linarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]

lemma lower_mg (hx : x ∈ Set.Icc (0:ℝ) 1) (hz : 1 ≤ z) (hr : 0 ≤ reduced x z)
    (hm : -(1/2:ℝ) ≤ minus x z)
    (h1 : cover U q A) (h2 : cover U p B) (hq : A ≤ q) (hp : q < p) (hb : B ≤ A) :
    exp (exponent A B x z -
      (A*(2*minus x z ^ 2)+B*(2*add x z ^ 2+add x z*(2*x*z*(z-1))))) ≤ mg U x q A p B z := by
  apply le_trans _ (sandwich hx hz hr h1 h2 hq hp hb).1
  have hmp : 0 < 1+minus x z := by linarith
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp,log_mul (by positivity) (by positivity),log_pow,log_pow,exponent]
  have ht : reduced x z ≤ add x z := by
    have := hx.1
    have := sub_nonneg.mpr hz
    have : 0 ≤ z := by linarith
    unfold reduced add
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  have ha : add x z-(2*add x z ^ 2 + add x z*(2*x*z*(z-1))) ≤ log (1+reduced x z) := by
    apply le_trans _ (log_floor (by linarith : -(1/2:ℝ) ≤ reduced x z))
    have hh := pow_le_pow_left₀ hr ht 2
    unfold reduced at *
    linarith only [hh]
  linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) B),
    mul_le_mul_of_nonneg_left (log_floor hm) (Nat.cast_nonneg (α:=ℝ) A)]

def base (A B : ℕ) := √(A:ℝ)/√(B:ℝ)
def move (z ε : ℝ) := z+ε*(z-1)
def cost (A B : ℕ) (x : ℝ) := x^2 * profile A B

lemma base_eq (hb : 0 < B) : (A:ℝ) = B * base A B ^ 2 := by
  rw [base,div_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]

lemma base_gt (hb : 0 < B) (ha : B < A) : 1 < base A B :=
  (one_lt_div (by positivity)).mpr (sqrt_lt_sqrt (by positivity) (by exact_mod_cast ha))

lemma cost_eq (hb : 0 < B) (A : ℕ) (x : ℝ) :
    cost A B x = (B:ℝ)*x^2*(base A B-1)^2 := by
  have he : √(A:ℝ)-√(B:ℝ) = √(B:ℝ)*(base A B-1) := by
    rw [base,mul_sub,mul_div_cancel₀ _ (by positivity),mul_one]
  rw [cost,profile,he,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ B)]
  ring

lemma effect (hb : 0 < B) (ha : B < A) (he : 0 ≤ ε) (x : ℝ) :
    exponent A B x (move (base A B) ε) =
      -cost A B x + ε^2*cost A B x / move (base A B) ε := by
  have h := base_gt hb ha
  have h0 : 0 < move (base A B) ε := by unfold move; nlinarith
  rw [exponent,cost_eq hb,minus,add,base_eq hb (A:=A)]
  field_simp
  unfold move
  ring

lemma moved_lower (hx : 0 < x) (hz : 1 < base A B) (hm : base A B ≤ M)
    (he : 0 < ε) (he' : ε ≤ 1) (hs : 1000*M^2*x ≤ ε^2)
    (h1 : cover U q A) (h2 : cover U p B) (hq : A ≤ q) (hp : q < p)
    (hb : 0 < B) (ha : B < A) :
    exp (-cost A B x + ε^2/(4*M)*cost A B x) ≤ mg U x q A p B (move (base A B) ε) := by
  let z := base A B
  let w := move z ε
  have hz' : 1 < z := hz
  have hm' : z ≤ M := hm
  have hm1 : 1 < M := by linarith
  have hm0 : 0 < M := by linarith
  have hw : z ≤ w := by unfold w move; nlinarith
  have hw1 : 1 < w := by linarith
  have hw2 : w-1 ≤ 2*(z-1) := by unfold w move; nlinarith
  have hw3 : w ≤ 2*M := by linarith
  have hM : 1 ≤ M^2 := by nlinarith
  have hX : x ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_right hM hx.le]
  have hmz : -(1/2:ℝ) ≤ minus x w := by
    unfold minus
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1/w by positivity)]
  have hr : 0 ≤ reduced x w := by
    apply mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
    have h4 : w*(w-1) ≤ 4*M^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 hx.le]
  apply le_trans _ (lower_mg ⟨hx.le,by linarith⟩ hw1.le hr hmz h1 h2 hq hp ha.le)
  apply exp_le_exp.mpr
  have hneg : (A:ℝ)*minus x w ^ 2 ≤ (B:ℝ)*add x w ^ 2 := by
    have heq : minus x w * w = -add x w := by
      unfold minus add
      field_simp
      ring
    rw [base_eq hb (A:=A)]
    change (B:ℝ)*z^2*minus x w ^ 2 ≤ _
    have hv := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ z) hw 2)
      (sq_nonneg (minus x w))
    rw [mul_comm (w^2),← mul_pow (minus x w) w,heq,neg_sq] at hv
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  have herr : 4*add x w ^ 2 + add x w*(2*x*w*(w-1)) ≤
      ε^2/(4*M)*(x^2*(z-1)^2) := by
    have h5 : 4*x^2+2*x*w ≤ 8*M*x := by nlinarith
    have h6 : 4*(4*x^2+2*x*w) ≤ ε^2/(4*M) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right h5 hm0.le,hs,sq_nonneg ε]
    have h7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ w-1) hw2 2)
      (show 0 ≤ x^2*(4*x^2+2*x*w) by positivity)
    unfold add
    linarith only [h7,mul_le_mul_of_nonneg_right h6 (show 0 ≤ x^2*(z-1)^2 by positivity)]
  have ht : ε^2/(4*M)*cost A B x + ε^2/(4*M)*cost A B x ≤ ε^2*cost A B x/w := by
    have hJ : 0 ≤ cost A B x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [← two_mul,div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hw3 (mul_nonneg (sq_nonneg ε) hJ)]
  rw [show exponent A B x w = _ from effect hb ha he.le x]
  have hcost : cost A B x = (B:ℝ)*x^2*(z-1)^2 := cost_eq hb A x
  rw [hcost] at ht ⊢
  change _ ≤ -_ + _ / w - _
  linarith only [ht,hneg,mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg (α:=ℝ) B)]

end Delay.Observation.RootLaw
