import Mass
open Finset
open scoped Classical
noncomputable section
namespace Delay.Relative

variable {H q d p : ℕ}

/-- Evaluate f at the probability mass of the class containing a uniform draw. -/
def law (H p : ℕ) (f : ℝ → ℝ) : ℝ := av H (fun i => f (w H p (i%p)))

lemma law_sum (hp : 0 < p) (f : ℝ → ℝ) :
    law H p f = ∑ j ∈ range p, f (w H p j) * w H p j :=
  av_res hp (fun j => f (w H p j))

lemma law_formula (hp : 0 < p) (hh : p ≤ H) (f : ℝ → ℝ) :
    let a := (↑(H/p):ℝ)/H
    let b := ((↑(H/p):ℝ)+1)/H
    law H p f = f a + (H%p:ℕ)*((f b-f a)*b) := by
  intro a b
  have h (j : ℕ) (hj : j ∈ range p) :
      f (w H p j) * w H p j =
        f a * w H p j + if j < H%p then (f b-f a)*b else 0 := by
    rw [wcount (mem_range.mp hj)]
    by_cases he : j < H%p
    · simp only [ind,if_pos he]
      change f b * b = f a * b + _
      ring
    simp [ind,he,a]
  have eq : (range p).filter (fun j => j < H%p) = range (H%p) := by
    ext i
    simp only [mem_filter,mem_range]
    have := Nat.mod_lt H hp
    omega
  rw [law_sum hp,sum_congr rfl h,sum_add_distrib,← mul_sum,wsum (hp.trans_le hh) hp,
    mul_one,← sum_filter,eq,sum_const,card_range,nsmul_eq_mul]

/-- The mass of a sampled class decreases in stochastic order as the modulus
increases. The interval is common to both draws. -/
theorem law_order (hq : 0 < q) (hd : q ≤ d) (hh : d ≤ H) {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → y ≤ 2/(q:ℝ) → f x ≤ f y) :
    law H d f ≤ law H q f := by
  have hd0 := hq.trans_le hd
  have hH := hd0.trans_le hh
  have hqH := hd.trans hh
  rcases (show H/d ≤ H/q from Nat.div_le_div_left hd hq).eq_or_lt with he|he
  · rw [law_formula hd0 hh,law_formula hq hqH,he]
    let a := (↑(H/q):ℝ)/H
    let b := ((↑(H/q):ℝ)+1)/H
    have hrem : H%d ≤ H%q := by
      have hu := Nat.mod_add_div H d
      rw [he] at hu
      have := Nat.mul_le_mul_right (H/q) hd
      have := Nat.mod_add_div H q
      omega
    by_cases hz : H%q = 0
    · simp [hz,show H%d = 0 by omega]
    have hb : b = w H q 0 := by rw [wcount hq]; simp [b,ind,Nat.pos_of_ne_zero hz]
    have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hfab : f a ≤ f b := hf _ _ (by unfold a; positivity) hab
      (hb.trans_le (wle hH _ _)) (hb.trans_le (wupper hq hqH hq))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hrem) (mul_nonneg (sub_nonneg.mpr hfab) (by positivity)))
  · apply av_mono
    intro i _
    have hi := Nat.mod_lt i hq
    apply hf _ _ (wnn _ _ _) _ (wle hH _ _) (wupper hq hqH hi)
    rw [wcount (Nat.mod_lt i hd0),wcount hi]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : (↑(H/d):ℝ)+1 ≤ ↑(H/q) := by exact_mod_cast he
    exact (add_le_add le_rfl (ind_le zero_le_one fun _ => le_rfl)).trans
      (h1.trans (le_add_of_nonneg_right (ind_nn _)))

lemma mean_eq (hp : 0 < p) (hh : 0 < H) (t : ℕ) :
    E H t ∅ (fun s => (K p s:ℝ)) = mu H p t := by
  suffices h : ∀ s, E H t s (fun x => (K p x:ℝ)) = score H p t s by
    rw [h,score_empty]
  induction t with
  | zero => intro s; exact (score_zero hp H s).symm
  | succ t ih =>
    intro s
    simp only [E,ih,score_step hp,av_add,av_const hh,score_center hp]

end Delay.Relative
