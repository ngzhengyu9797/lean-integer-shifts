import JointCov
open Finset Real
open scoped Classical
noncomputable section
namespace Delay.Joint

/-- Two residue tests on the same uniform interval, with real tilt parameters. -/
structure Model where
  H : ℕ
  q : ℕ
  d : ℕ
  a : ℝ
  b : ℝ
  hq : 0 < q
  hd : q ≤ d
  hh : d ≤ H

namespace Model
variable (c : Model) (s : State) (i : ℕ)

lemma pos : 0 < c.H := c.hq.trans_le (c.hd.trans c.hh)
def w := |c.a| + |c.b|
def B := exp c.w
def L := c.B*c.w
def U := c.B*c.w^2
def m := 4/(c.q:ℝ)
lemma w0 : 0 ≤ c.w := by unfold w; positivity
lemma B1 : 1 ≤ c.B := one_le_exp_iff.mpr c.w0
lemma B0 : 0 < c.B := exp_pos _
lemma L0 : 0 ≤ c.L := mul_nonneg c.B0.le c.w0
lemma U0 : 0 ≤ c.U := mul_nonneg c.B0.le (sq_nonneg _)
lemma m0 : 0 ≤ c.m := by unfold m; positivity

/- A new letter i contributes x to the weighted repeat count. D averages
exp(x) − 1, X averages x, and R averages their difference. -/
def hit : Prop := i%c.q ∈ res c.q s ∨ i%c.d ∈ res c.d s
def x := c.a * ind (i%c.q ∈ res c.q s) + c.b * ind (i%c.d ∈ res c.d s)
def inc := exp (c.x s i) - 1
def remn := c.inc s i - c.x s i
def D := av c.H (c.inc s)
def R := av c.H (c.remn s)
def X := av c.H (c.x s)

lemma hits : av c.H (fun j => ind (c.hit s j)) ≤ s.card * c.m := by
  have aux (p : ℕ) (hp : c.q ≤ p) (hh : p ≤ c.H) :
      av c.H (fun j => ind (j%p ∈ res p s)) ≤ s.card * (2/(c.q:ℝ)) := by
    have hp0 := c.hq.trans_le hp
    rw [av_set hp0,inter_eq_right.mpr (res_sub hp0 s)]
    apply le_trans (sum_le_card_nsmul _ _ (2/(p:ℝ)) fun j hj =>
      wupper hp0 hh (mem_range.mp (res_sub hp0 s hj)))
    rw [nsmul_eq_mul]
    exact mul_le_mul (by exact_mod_cast (K_le p s) : ((res p s).card:ℝ) ≤ s.card)
      (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast c.hq) (by exact_mod_cast hp))
      (by positivity) (by positivity)
  apply le_trans (b:=av c.H (fun j => ind (j%c.q ∈ res c.q s) + ind (j%c.d ∈ res c.d s)))
  · apply av_mono
    intro j _
    unfold hit ind
    split_ifs <;> norm_num
    all_goals tauto
  rw [av_add]
  unfold m
  exact (add_le_add (aux c.q le_rfl (c.hd.trans c.hh)) (aux c.d c.hd c.hh)).trans_eq (by ring)

lemma single : av c.H (fun j => ind (c.hit {i} j)) ≤ c.m := by
  simpa using c.hits {i}

lemma symm_hit (j : ℕ) : c.hit {i} j ↔ c.hit {j} i := by
  simp [hit,res,eq_comm]

lemma x_bound : |c.x s i| ≤ c.w := by
  unfold x ind w
  split_ifs <;> simp <;> first | exact abs_add_le _ _ | positivity

lemma exp_bounds {y : ℝ} (h : |y| ≤ c.w) :
    1 ≤ c.B * exp y ∧ |exp y - 1| ≤ c.L ∧ |exp y - 1 - y| ≤ c.U := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have he := add_one_le_exp y
  have h' : exp y ≤ c.B := exp_le_exp.mpr hu
  have hh : exp y - 1 ≤ y*exp y := by
    have hx := mul_le_mul_of_nonneg_right (add_one_le_exp (-y)) (exp_pos y).le
    rw [← exp_add,neg_add_cancel,exp_zero] at hx
    linarith only [hx]
  have hL : |exp y-1| ≤ c.L := by
    unfold L
    rw [abs_le]
    constructor
    · linarith only [he,hl,mul_le_mul_of_nonneg_right c.B1 c.w0]
    · linarith only [hh,mul_le_mul_of_nonneg_right hu (exp_pos y).le,
        mul_le_mul_of_nonneg_right h' c.w0]
  refine ⟨?_,hL,?_⟩
  · rw [B,← exp_add,one_le_exp_iff]; linarith
  rw [abs_of_nonneg (by linarith only [he] : 0 ≤ exp y-1-y)]
  apply le_trans (b:=y*(exp y-1)) (by linarith only [hh])
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_mul h hL (abs_nonneg _) c.w0).trans_eq (by unfold L U; ring)

lemma miss (h : ¬ c.hit s i) : c.x s i = 0 := by
  unfold hit at h
  simp [x,ind,not_or.mp h]

lemma inc_bound : |c.inc s i| ≤ c.L * ind (c.hit s i) := by
  by_cases h : c.hit s i
  · simpa [ind,h,inc] using (c.exp_bounds (c.x_bound s i)).2.1
  simp [inc,c.miss s i h,ind,h]

lemma D_bound : |c.D s| ≤ c.L * (s.card * c.m) := by
  apply (av_abs (fun i _ => c.inc_bound s i) (H:=c.H)).trans
  rw [av_mul]
  exact mul_le_mul_of_nonneg_left (c.hits s) c.L0

lemma unchanged (j : ℕ) (h : ¬ c.hit {i} j) :
    c.x (insert i s) j = c.x s j := by
  simp only [hit,res,image_singleton,mem_singleton] at h
  simp [x,res,(not_or.mp h).1,(not_or.mp h).2]

lemma fresh (j : ℕ) (h : ¬ c.hit s j) : c.x (insert i s) j = c.x {i} j := by
  unfold hit at h
  simp only [x, res, image_insert,mem_insert,image_singleton,mem_singleton]
  unfold res at h
  simp [(not_or.mp h).1,(not_or.mp h).2]

lemma D_lip : Lip c.D (2*c.L*c.m) := by
  intro s i
  unfold D
  rw [← av_sub]
  apply le_trans (b:=av c.H (fun j => 2*c.L * ind (c.hit {i} j)))
  · apply av_abs
    intro j _
    by_cases h : c.hit {i} j
    · rw [ind,if_pos h]
      apply (abs_sub _ _).trans
      change |exp _ - 1| + |exp _ - 1| ≤ _
      linarith only [(c.exp_bounds (c.x_bound s j)).2.1,
        (c.exp_bounds (c.x_bound (insert i s) j)).2.1]
    simp [ind,h,inc,c.unchanged s i j h]
  rw [av_mul]
  exact mul_le_mul_of_nonneg_left (c.single i) (mul_nonneg (by norm_num) c.L0)

def pair := av c.H (fun i => c.R {i})

/-- The second difference vanishes unless the fresh draw hits both the old
state and the inserted letter. Each match may use either modulus. -/
lemma overlap (j : ℕ) :
    |c.remn (insert i s) j - c.remn s j - c.remn {i} j| ≤
      3*c.U * ind (c.hit s j) * ind (c.hit {j} i) := by
  rw [← c.symm_hit i j]
  by_cases h : c.hit {i} j
  · by_cases hs : c.hit s j
    · rw [ind,ind,if_pos h,if_pos hs]
      apply (abs_sub _ _).trans
      apply (add_le_add (abs_sub _ _) (le_refl _)).trans
      unfold remn inc
      linarith only [(c.exp_bounds (c.x_bound (insert i s) j)).2.2,
        (c.exp_bounds (c.x_bound s j)).2.2,(c.exp_bounds (c.x_bound {i} j)).2.2]
    simp [ind,hs,remn,inc,c.miss s j hs,c.fresh s i j hs]
  simp [ind,h,remn,inc,c.miss {i} j h,c.unchanged s i j h]

lemma R_step :
    |step c.H c.R s - c.R s - c.pair| ≤ 3*c.U*(s.card*c.m)*c.m := by
  have hu := c.U0
  have hm := c.m0
  unfold step pair
  conv_lhs => arg 1; lhs; rhs; rw [← av_const c.pos (c.R s)]
  rw [← av_sub,← av_sub]
  unfold R
  simp only [← av_sub]
  apply le_trans (b:=av c.H (fun i => av c.H
    (fun j => 3*c.U * ind (c.hit s j) * ind (c.hit {j} i))))
  · exact av_abs fun i _ => av_abs fun j _ => c.overlap s i j
  rw [av_swap c.H (fun i j => 3*c.U * ind (c.hit s j) * ind (c.hit {j} i))]
  apply le_trans (b:=av c.H (fun j => 3*c.U * ind (c.hit s j) * c.m))
  · apply av_mono
    intro j _
    rw [av_mul]
    exact mul_le_mul_of_nonneg_left (c.single j) (mul_nonneg (by positivity) (ind_nn _))
  rw [av_right,av_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (c.hits s) (by positivity)) hm

lemma R_error (t : ℕ) :
    |E c.H t ∅ c.R - t*c.pair| ≤ 3*c.U*t^2*c.m^2 := by
  have hu := c.U0
  have hm := c.m0
  induction t with
  | zero =>
    have he : c.remn ∅ = fun _ => 0 := by funext i; simp [remn,inc,x,res,ind]
    simp [E,R,he,av_const c.pos]
  | succ t ih =>
    have h : |E c.H t ∅ (step c.H c.R) - E c.H t ∅ c.R - c.pair| ≤
        3*c.U*(t*c.m)*c.m := by
      conv_lhs => arg 1; rhs; rw [← E_const (S:=∅) (t:=t) c.pos c.pair]
      rw [← E_sub,← E_sub]
      apply le_trans _ (E_const (S:=∅) (t:=t) c.pos _).le
      apply E_abs
      intro s hs
      apply (c.R_step s).trans
      have ht : (s.card:ℝ) ≤ t := by exact_mod_cast (by simpa using hs : s.card ≤ t)
      gcongr
    rw [step_time,Nat.cast_succ]
    convert (abs_add_le (E c.H t ∅ (step c.H c.R) - E c.H t ∅ c.R - c.pair)
      (E c.H t ∅ c.R - t*c.pair)).trans ((add_le_add h ih).trans
      (show _ ≤ 3*c.U*((t:ℝ)+1)^2*c.m^2 by
        linarith only [show 0 ≤ c.U*((t:ℝ)+1)*c.m^2 by positivity])) using 2
    ring

end Model
end Delay.Joint
