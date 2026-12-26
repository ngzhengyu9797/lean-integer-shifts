import TiltStep
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r k : ℕ} {S : State}
variable {L W D A B x y z v a : ℝ}


open Real

lemma exp_floor (h : Pair N p q) (ha : 0 ≤ a) (hu : a ≤ 1/4)
    (ht : S.card + t ≤ N) :
    exp (a*diff N p q S + (t:ℝ)*(a^2/(8*q))*K q S +
      t*((t:ℝ)-1)*(a^2/(8*q))/16) ≤ E (p*q) t S (fun s => exp (a*diff N p q s)) := by
  induction t generalizing S with
  | zero => simp [E]
  | succ t ih =>
    rw [E]
    let c := a^2/(8*q)
    let B := (t:ℝ)*c
    have hq := h.hq
    have htq : (t:ℝ) ≤ q := by exact_mod_cast (show t ≤ q by have := h.first; omega)
    have hb : 0 ≤ B := by unfold B c; positivity
    have hb' : B ≤ 1 := by
      unfold B c; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (show a^2 ≤ 1 by nlinarith) (Nat.cast_nonneg (α:=ℝ) t)]
    let d := a*diff N p q S + B*K q S + t*((t:ℝ)-1)*c/16
    have hh := tilt_growth h (show S.card < N by omega) ha hu hb hb'
    apply le_trans (b:=exp d * exp (B/8+c*K q S))
    · rw [← exp_add]
      apply le_of_eq; congr 1; unfold d B c; push_cast; ring
    apply le_trans (mul_le_mul_of_nonneg_left hh (exp_pos d).le)
    rw [← av_mul]
    apply av_mono
    intro i _
    apply le_trans _ (ih (S:=insert i S) (by have := card_insert_le i S; omega))
    rw [← exp_add,diff_step]
    apply le_of_eq; congr 1; unfold d B c; ring

lemma exp_ceiling (h : Pair N p q) (ha : 0 ≤ a) (hu : a ≤ 1/4)
    (ht : S.card + t ≤ N) :
    E (p*q) t S (fun s => exp (a*diff N p q s)) ≤
      exp (a*diff N p q S + t*a^2*rate N q) := by
  induction t generalizing S with
  | zero => simp [E]
  | succ t ih =>
    rw [E]
    have hs : S.card < N := by omega
    obtain ⟨h0,_,hv,_⟩ := inc_stats h hs
    have step : av (p*q) (fun i => exp (a*inc N p q S i)) ≤ exp (a^2*rate N q) := by
      apply le_trans (b:=av (p*q) (fun i => 1+a*inc N p q S i + a^2*inc N p q S i ^ 2))
      · apply av_mono; intro i _
        have he := (abs_le.mp (abs_exp_sub_one_sub_id_le
          ((small_inc h hs ha hu i).trans (by norm_num)))).2
        linarith only [he]
      rw [av_add,av_add,av_const h.hh,av_mul,h0,av_mul]
      change 1 + a*0 + a^2*varStep N p q S ≤ _
      change varStep N p q S ≤ rate N q at hv
      linarith only [add_one_le_exp (a^2*rate N q),mul_le_mul_of_nonneg_left hv (sq_nonneg a)]
    let d := a*diff N p q S + t*a^2*rate N q
    apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left step (exp_pos d).le) _)
    · rw [← av_mul]
      apply av_mono; intro i _
      apply le_trans (ih (S:=insert i S) (by have := card_insert_le i S; omega))
      rw [← exp_add,diff_step]
      apply le_of_eq; congr 1; unfold d; ring
    · rw [← exp_add]
      apply le_of_eq; congr 1; unfold d; push_cast; ring

lemma soft_plus (x B : ℝ) :
    exp x ≤ 1 + exp B * max x 0 + exp (-B) * exp (2*x) := by
  by_cases hx : x ≤ B
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add,add_neg_cancel,exp_zero] at he
    have h1 := mul_le_mul_of_nonneg_left (le_max_left x 0) (exp_pos x).le
    have h2 := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) (le_max_right x 0)
    linarith only [he,h1,h2]
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [← exp_add,exp_le_exp]; linarith

lemma tilt_payoff (h : Pair N p q) (ha : 0 < a) (hu : 2*a ≤ 1/4)
    (hlo : 2 ≤ a*diff N p q ∅ + N*((N:ℝ)-1)*(a^2/(8*q))/16)
    (hhi : 2*a*diff N p q ∅ + N*(2*a)^2*rate N q ≤ B) :
    1 ≤ (exp B*a)*avg (p*q) N (excess N p q) := by
  let f := fun b : ℝ => fun s => exp (b*diff N p q s)
  have hm : 3 ≤ avg (p*q) N (f a) := by
    have he := exp_floor (S:=∅) (t:=N) h ha.le (by linarith) (by simp)
    simp only [K,res,image_empty,card_empty,Nat.cast_zero,mul_zero,add_zero] at he
    apply le_trans _ he
    exact le_trans (by linarith only [hlo]) (add_one_le_exp _)
  have hn : avg (p*q) N (f (2*a)) ≤ exp B :=
    (exp_ceiling h (by positivity) hu (by simp)).trans (exp_le_exp.mpr hhi)
  have hv : avg (p*q) N (f a) ≤ avg (p*q) N (fun s => 1 +
      (exp B*a)*excess N p q s + exp (-B)*f (2*a) s) := by
    apply avg_le; intro s _
    unfold f excess
    have he := soft_plus (a*diff N p q s) B
    rw [← mul_assoc,← mul_zero a,← mul_max_of_nonneg _ _ ha.le] at he
    rwa [mul_assoc (exp B) a]
  rw [avg_add,avg_add,avg_const h.hh,avg_mul,avg_mul] at hv
  have hb := mul_le_mul_of_nonneg_left hn (exp_pos (-B)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hb
  linarith only [hm,hv,hb]

end Delay

