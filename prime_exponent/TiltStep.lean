import PrimeTests
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r k : ℕ} {S : State}
variable {L W D A B x y z v a : ℝ}


open Real

lemma tilt_floor (hx : |x| ≤ 1/2) (hy : 0 ≤ y) :
    1+x+(1/4)*x^2+(1/2)*y ≤ exp (x+y) := by
  have h1 : (1+x/2)^2 ≤ exp x := by
    rw [show exp x = exp (x/2+x/2) by congr 1; ring]
    rw [exp_add,← sq]
    apply pow_le_pow_left₀ (by linarith [(abs_le.mp hx).1])
    linarith [add_one_le_exp (x/2)]
  have h2 : 1/2 ≤ exp x := by linarith [(abs_le.mp hx).1,add_one_le_exp x]
  rw [exp_add]
  linarith only [h1,mul_le_mul_of_nonneg_right h2 hy,
    mul_le_mul_of_nonneg_left (add_one_le_exp y) (exp_pos x).le]

lemma tilt_small (hx : 0 ≤ x) (hu : x ≤ 1) : exp x ≤ 1+2*x := by
  have e := (abs_le.mp (abs_exp_sub_one_sub_id_le (show |x| ≤ 1 by rwa [abs_of_nonneg hx]))).2
  nlinarith

def scoreTilt (N p q : ℕ) (a b : ℝ) (s : State) :=
  exp (a * diff N p q s + b * K q s)

lemma small_inc (h : Pair N p q) (hs : S.card < N) (ha : 0 ≤ a) (hu : a ≤ 1/4) (i : ℕ) :
    |a * inc N p q S i| ≤ 1/2 := by
  rw [abs_mul,abs_of_nonneg ha]
  have hx : |inc N p q S i| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [(inc_stats h hs).2.2.2 i]
  nlinarith

lemma tilt_growth (h : Pair N p q) (hs : S.card < N)
    (ha : 0 ≤ a) (hu : a ≤ 1/4) (hb : 0 ≤ B) (hb' : B ≤ 1) :
    exp (B/8 + (a^2/(8*q)) * K q S) ≤
    av (p*q) (fun i => exp (a*inc N p q S i + B*((K q (insert i S):ℝ)-K q S))) := by
  have hq := h.hq
  have hk : (K q S:ℝ) ≤ q := by exact_mod_cast
    ((K_le q S).trans (by have := h.first; omega : S.card ≤ q))
  have hx : a^2/(8*q) * K q S ≤ 1/8 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show a^2 ≤ 1 by nlinarith) (Nat.cast_nonneg (α:=ℝ) (K q S))]
  apply le_trans (tilt_small (by positivity) (by linarith))
  let g := fun i => (K q (insert i S):ℝ)-K q S
  apply le_trans (b:=av (p*q) (fun i => 1+a*inc N p q S i +
      (a^2/4)*inc N p q S i ^ 2 + (B/2)*g i))
  · obtain ⟨h0,hv,_⟩ := inc_stats h hs
    have hg : 1/2 ≤ av (p*q) g := by
      unfold g; rw [av_sub,av_const h.hh]; linarith only [occ_growth h hs]
    rw [av_add,av_add,av_add,av_const h.hh,av_mul,h0,av_mul,av_mul]
    rw [show a^2 / (8*q) * K q S = (a^2/8)*((K q S:ℝ)/q) by ring]
    unfold varStep at hv
    linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg a),mul_le_mul_of_nonneg_left hg hb]
  · apply av_mono; intro i _
    have hi : 0 ≤ g i := sub_nonneg.mpr (by exact_mod_cast K_mono q (subset_insert i S))
    exact le_trans (le_of_eq (by ring)) (tilt_floor (small_inc h hs ha hu i) (mul_nonneg hb hi))

end Delay

