import Mass
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : Finset ℕ}

open Real
lemma pow_lower {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/2) (h : t*x ≤ 2) :
    1/100 ≤ (1-x)^t := by
  have he : exp (-2*x) ≤ 1-x := by
    rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*x)) (by linarith : 0 ≤ 1-x)]
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le he t)
  rw [← Real.exp_nat_mul]
  have e : exp 4 < 100 := by
    have := pow_lt_pow_left₀ (Real.exp_one_lt_d9) (exp_pos 1).le (by decide : (4:ℕ) ≠ 0)
    rw [← Real.exp_nat_mul] at this
    norm_num at this
    linarith
  calc
    _ ≤ exp (-4) := by rw [Real.exp_neg,one_div]; exact inv_anti₀ (exp_pos _) e.le
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

lemma power_gap {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (n : ℕ) :
    ((n:ℝ)+1)*x^n*(y-x) ≤ y^(n+1)-x^(n+1) ∧
    y^(n+1)-x^(n+1) ≤ ((n:ℝ)+1)*y^n*(y-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hy := hx.trans h
    have a := mul_le_mul_of_nonneg_left ih.1 hx
    have b := mul_le_mul_of_nonneg_left ih.2 hy
    have c := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h (n+1)) (sub_nonneg.mpr h)
    push_cast
    simp only [pow_succ _ (n+1),pow_succ _ n] at a b c ⊢
    constructor <;> linarith only [a,b,c]

lemma intercept {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    ((n:ℝ)+1)*n/2*x^2*(1-x)^n ≤
    1-(1-x)^(n+1)-x*((n:ℝ)+1)*(1-x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 ≤ ((n:ℝ)+2)*(n+1)/2*x^3*(1-x)^n :=
      by have := sub_nonneg.mpr hx1; positivity
    push_cast
    simp only [pow_succ _ (n+1),pow_succ _ n] at ih ⊢
    linarith only [ih,h]

lemma slope (hq : 2*N ≤ q) (hn : 2 ≤ N) (hh : q ≤ H) (ht : t ≤ 2*N) :
    mu H q t + 1/100 ≤ mu H q (t+1) := by
  have hp : 0<q := by omega
  have hH := hp.trans_le hh
  have e (j) (hj : j ∈ range q) : 1/100 ≤ (1-w H q j)^t := by
    have h := wupper hp hh (mem_range.mp hj)
    have h4 : (4:ℝ) ≤ q := by exact_mod_cast (by omega : 4≤q)
    have htq : (t:ℝ) ≤ q := by exact_mod_cast ht.trans hq
    have h' := (le_div_iff₀ (by positivity)).mp h
    apply pow_lower (wnn _ _ _)
    · nlinarith [wnn H q j]
    · nlinarith [wnn H q j]
  have c : (1:ℝ)/100 = ∑ j ∈ range q, w H q j * (1/100) := by
    rw [← sum_mul,wsum hH hp, one_mul]
  unfold mu
  rw [c,← sum_add_distrib]
  exact sum_le_sum fun j hj => by
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left (e j hj) (wnn H q j)]

lemma av_squares (hp : 0 < p) (hh : p ≤ H) :
    (∑ j ∈ range p, (w H p j)^2) ≤ 9 / (8*(p:ℝ)) := by
  have hH := hp.trans_le hh
  let a : ℝ := (↑(H/p):ℝ) / H
  have e (j) (hj : j ∈ range p) : w H p j ^ 2 ≤ 3*a*w H p j - 2*a^2 := by
    have h : 1 ≤ (↑(H/p):ℝ) := by exact_mod_cast Nat.div_pos hh hp
    have h1 : a ≤ w H p j := by
      rw [wcount (mem_range.mp hj)]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (ind_nn _)) (by positivity)
    have h2 : w H p j ≤ 2*a := by
      rw [wcount (mem_range.mp hj)]
      unfold a; rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [ind_le (A:=j < H%p) (by norm_num : (0:ℝ)≤1) (fun _ => le_rfl)]
    nlinarith
  apply le_trans (sum_le_sum e)
  rw [sum_sub_distrib,← mul_sum,wsum hH hp,sum_const,card_range,nsmul_eq_mul]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg (4*a*p-3)]

lemma occ_lower {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (h : t*x ≤ 2) :
    (17/20)*(t*x) - (3/10)*(t*x)^2 ≤ 1 - (1-x)^t := by
  let z := (t:ℝ)*x
  have hz : 0 ≤ z := by unfold z; positivity
  have h2 : z ≤ 2 := h
  have he : (1-x)^t ≤ exp (-z) := by
    unfold z
    rw [← mul_neg,exp_nat_mul]
    apply pow_le_pow_left₀ (by linarith) _ _
    linarith [add_one_le_exp (-x)]
  rw [exp_neg] at he
  have h3 := Real.sum_le_exp_of_nonneg hz 4
  norm_num [sum_range_succ,Nat.factorial] at h3
  have h4 : 0 ≤ 1-(17/20*z-3/10*z^2) := by nlinarith [sq_nonneg (z-3/2)]
  have h5 : (exp z)⁻¹ ≤ 1-(17/20*z-3/10*z^2) := by
    rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h6 := mul_le_mul_of_nonneg_right h3 h4
    have h7 : 0 ≤ z^3 := by positivity
    have h8 : 0 ≤ z^5 := by positivity
    nlinarith [sq_nonneg (z^2),mul_le_mul_of_nonneg_left h2 hz]
  change 17/20*z-3/10*z^2 ≤ _
  linarith

lemma mu_lower (hp : 0 < p) (hh : p ≤ H) (ht : t ≤ p) :
    (41/80:ℝ)*t ≤ mu H p t := by
  have hH := hp.trans_le hh
  let a := 17/20*(t:ℝ)
  let b := 3/10*(t:ℝ)^2
  have e (j) (hj : j ∈ range p) :
      a*w H p j - b*(w H p j)^2 ≤ 1-(1-w H p j)^t := by
    have h := wupper hp hh (mem_range.mp hj)
    have h' := (le_div_iff₀ (by positivity)).mp h
    have htp : (t:ℝ) ≤ p := by exact_mod_cast ht
    have c := occ_lower (t:=t) (wnn H p j) (wle hH p j) (by nlinarith [wnn H p j])
    unfold a b; linarith
  apply le_trans _ (sum_le_sum e)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,wsum hH hp]
  have hh' : (t:ℝ)*(∑ j ∈ range p, (w H p j)^2) ≤ 9/8 := by
    have h := (le_div_iff₀ (by positivity)).mp (av_squares hp hh)
    have htp : (t:ℝ) ≤ p := by exact_mod_cast ht
    linarith [mul_le_mul_of_nonneg_right htp
      (by positivity : (0:ℝ) ≤ ∑ j ∈ range p, (w H p j)^2)]
  unfold a b
  linarith [mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α:=ℝ) t)]

end Delay
