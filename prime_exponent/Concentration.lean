import Mass
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : Finset ℕ}

open Real
lemma av_exp (hH : 0 < H) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (a : ℝ) (ha : |a| ≤ 1) :
    av H (fun i => exp (a * f i)) ≤ exp (a * av H f + a^2 * av H f) := by
  have e (i) : exp (a*f i) ≤ 1 + a*f i + a^2*f i := by
    obtain ⟨h,g⟩ := hf i
    have h1 : |a*f i| ≤ 1 := by rw [abs_mul,abs_of_nonneg h]; nlinarith [abs_nonneg a]
    have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h1)).2
    nlinarith [mul_le_mul_of_nonneg_left (show (f i)^2 ≤ f i by nlinarith) (sq_nonneg a)]
  apply le_trans (av_mono (H:=H) (fun i _ => e i))
  rw [av_add,av_add,av_const hH,av_mul,av_mul]
  linarith [Real.add_one_le_exp (a * av H f + a^2 * av H f)]

lemma gain_bounds (hH : 0 < H) (p t s j) :
    0 ≤ 1 - gain H p t s j ∧ 1 - gain H p t s j ≤ 1 := by
  have h := sub_nonneg.mpr (wle hH p j)
  have hh : 1-w H p j ≤ 1 := sub_le_self _ (wnn _ _ _)
  unfold gain; split
  · norm_num
  · exact ⟨sub_nonneg.mpr (pow_le_one₀ h hh),sub_le_self _ (pow_nonneg h _)⟩

lemma miss_bound (hp : 0 < p) (hpH : p ≤ H) (t : ℕ) (s : State) :
    av H (fun i => 1 - gain H p t s (i%p)) ≤ ((s.card:ℝ)+t) * (2 / p) := by
  have hH := hp.trans_le hpH
  have h (j : ℕ) (hj : j < p) :
      1-gain H p t s j ≤ ind (j ∈ res p s) + (t:ℝ)*(2/p) := by
    by_cases he : j ∈ res p s
    · simp [gain,he,ind]; positivity
    · simp only [gain,if_neg he,ind,zero_add]
      have hn := wle hH p j
      have hh := one_add_mul_le_pow (a:=-w H p j) (by linarith) t
      rw [← sub_eq_add_neg] at hh
      linarith [mul_le_mul_of_nonneg_left (wupper hp hpH hj) (Nat.cast_nonneg (α:=ℝ) t)]
  apply le_trans (av_mono (H:=H) fun i _ => h (i%p) (Nat.mod_lt i hp))
  rw [av_add,av_const hH,add_mul]
  apply add_le_add_left
  rw [av_res hp (fun j => ind (j ∈ res p s))]
  calc
    _ ≤ ∑ j ∈ range p, ind (j ∈ res p s) * (2/(p:ℝ)) := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (wupper hp hpH (mem_range.mp hj)) (ind_nn _)
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have he : (∑ j ∈ range p, ind (j ∈ res p s)) = (K p s:ℝ) := by
        simpa [score] using score_zero hp H s
      rw [he]
      exact_mod_cast K_le p s

lemma mgf (hp : 0 < p) (hpH : p ≤ H) (a : ℝ) (ha : |a| ≤ 1)
    (B : ℝ) (hb : (S.card:ℝ)+t ≤ B) :
    E H t S (fun x => exp (a * K p x)) ≤
      exp (a * score H p t S + t * (a^2 * (B * (2/p)))) := by
  have hH := hp.trans_le hpH
  induction t generalizing S with
  | zero => simp [E,score_zero hp]
  | succ t ih =>
    let f := fun i => 1 - gain H p t S (i%p)
    let C := a * (score H p t S + 1) + t * (a^2 * (B * (2/p)))
    have hm : av H f ≤ B * (2/(p:ℝ)) := by
      apply (miss_bound hp hpH t S).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      push_cast at hb; linarith
    rw [E]
    calc
      _ ≤ av H (fun i => exp C * exp (-a * f i)) := by
        apply av_mono
        intro i _
        apply le_trans (ih (S:=insert i S) (by
          have h : ((insert i S).card:ℝ) ≤ S.card + 1 := by exact_mod_cast card_insert_le i S
          push_cast at hb; linarith))
        rw [← exp_add, score_step hp]
        unfold f C
        exact le_of_eq (congrArg exp (by ring))
      _ ≤ exp C * exp (-a * av H f + (-a)^2 * av H f) := by
        rw [av_mul]
        exact mul_le_mul_of_nonneg_left (av_exp hH f (fun i => gain_bounds hH _ _ _ _) _
          (by simpa using ha)) (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_add,exp_le_exp,score_center hp]
        have he : av H f = 1-av H (fun i => gain H p t S (i%p)) := by
          unfold f; rw [av_sub,av_const hH]
        unfold C
        push_cast
        linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg a),congrArg (a * ·) he]

def bigC : ℝ := 2 * Real.exp 1 * (Nat.factorial 12:ℝ)

lemma deviation (hp : 0 < p) (hpH : p ≤ H) (z : ℝ) (hz : 0 < z)
    {A : State → Prop} (he : ∀ s, A s → z ≤ |(K p s:ℝ) - mu H p t|) :
    P H t A * z^12 ≤ bigC * (1 + (t:ℝ)^2 * (2/p))^6 := by
  let V := 1 + (t:ℝ)^2 * (2/p)
  let a := (√V)⁻¹
  have hv : 1 ≤ V := le_add_of_nonneg_right (by positivity)
  have vpos : 0 < V := by linarith
  have hrt := Real.sq_sqrt vpos.le
  have ha : |a| ≤ 1 := by
    have h : 1 ≤ √V := by nlinarith [Real.sqrt_nonneg V]
    unfold a; rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ h
  have ap : 0 < a := by unfold a; positivity
  have hav : a^2 * V = 1 := by unfold a; rw [inv_pow,hrt,inv_mul_cancel₀ vpos.ne']
  let F (b : ℝ) (s : State) := exp (-(b*mu H p t)) * exp (b * K p s)
  have bd (b : ℝ) (hb : |b| ≤ 1) (hb' : b^2 = a^2) : E H t ∅ (F b) ≤ exp 1 := by
    unfold F
    rw [E_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (mgf (S:=∅) (t:=t) hp hpH b hb t (by simp))
      (exp_pos _).le)
    rw [← exp_add,exp_le_exp,score_empty,hb']
    unfold V at hav
    linarith [sq_nonneg a]
  have hF : P H t A * exp (a*z) ≤ 2 * exp 1 := by
    rw [mul_comm,P,← E_mul]
    apply le_trans _ (show E H t ∅ (fun s => F a s + F (-a) s) ≤ 2 * exp 1 by
      rw [E_add]
      linarith [bd a ha rfl,bd (-a) (by simpa using ha) (by ring)])
    apply E_mono
    intro s
    by_cases hs : A s
    · simp only [ind,if_pos hs,mul_one,F,← exp_add]
      rcases le_abs.mp (he s hs) with h|h
      · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
        rw [exp_le_exp]; linarith [mul_le_mul_of_nonneg_left h ap.le]
      · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
        rw [exp_le_exp]; linarith [mul_le_mul_of_nonneg_left h ap.le]
    · simp only [ind,if_neg hs,mul_zero,F]; positivity
  have hpow := (div_le_iff₀ (by positivity : (0:ℝ) < (Nat.factorial 12:ℝ))).mp
    (Real.pow_div_factorial_le_exp (a*z) (by positivity) 12)
  have h1 := mul_le_mul_of_nonneg_left hpow (P_nn H t A)
  have h2 := mul_le_mul_of_nonneg_right hF (Nat.cast_nonneg (α:=ℝ) (Nat.factorial 12))
  have h3 : P H t A * (a*z)^12 ≤ bigC := by unfold bigC; linarith only [h1,h2]
  calc
    _ = P H t A * (a*z)^12 * V^6 := by
      have e : (a^2 * V)^6 = 1 := by rw [hav,one_pow]
      linear_combination -(P H t A * z^12) * e
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ V^6)

end Delay
