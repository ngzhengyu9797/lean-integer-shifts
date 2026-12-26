import MomentStep
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : State}


lemma second_lo (h : Pair N p q) (ht : t ≤ N) :
    ((t:ℝ)^2-t)/(4*q) ≤ moment N p q t 2 := by
  induction t with
  | zero => simp [moment,avg,E,sq_nonneg]
  | succ t ih =>
    have hq := h.hq
    have hu : t ≤ N := by omega
    have ho := mul_le_mul_of_nonneg_left (avg_occ h hu) (show (0:ℝ) ≤ 1/q by positivity)
    calc
      _ = ((t:ℝ)^2-t)/(4*q) + 1/(q:ℝ)*(t/2) := by push_cast; field_simp; ring
      _ ≤ moment N p q t 2 + 1/(q:ℝ)*avg (p*q) t (fun s => (K q s:ℝ)) :=
        add_le_add (ih hu) ho
      _ ≤ _ := by
        unfold moment
        rw [← avg_mul,← avg_add,avg_next]
        apply avg_le
        intro s hs
        have hs' : s.card < N := by omega
        rw [square_step h hs']
        apply add_le_add le_rfl
        simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using (inc_stats h hs').2.1

lemma second_hi (h : Pair N p q) (ht : t ≤ N) :
    moment N p q t 2 ≤ diff N p q ∅ ^ 2 + t * rate N q := by
  induction t with
  | zero => simp [moment,avg,E]
  | succ t ih =>
    calc
      _ ≤ avg (p*q) t (fun s => diff N p q s ^ 2 + rate N q) := by
        rw [moment,avg_next]
        apply avg_le
        intro s hs
        have hs' : s.card < N := by omega
        rw [square_step h hs']
        exact add_le_add le_rfl (inc_stats h hs').2.2.1
      _ ≤ _ := by
        rw [avg_add,avg_const h.hh]
        change moment N p q t 2 + rate N q ≤ _
        push_cast; linarith [ih (by omega)]

lemma fourth_hi (h : Pair N p q) (ht : t ≤ N) :
    moment N p q t 4 ≤ diff N p q ∅ ^ 4 +
      t * rate N q * (8*(diff N p q ∅ ^ 2 + N * rate N q) + 12) := by
  induction t with
  | zero => simp [moment,avg,E]
  | succ t ih =>
    have hu : t ≤ N := by omega
    have hm := (second_hi h hu).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ N by exact_mod_cast hu) (rate_nn N q)))
    calc
      _ ≤ avg (p*q) t (fun s => diff N p q s ^ 4 + rate N q * (8*diff N p q s ^ 2+12)) := by
        rw [moment,avg_next]
        exact avg_le fun s hs => fourth_step h (by omega)
      _ ≤ _ := by
        rw [avg_add,avg_mul,avg_add,avg_mul,avg_const h.hh]
        change moment N p q t 4 + rate N q * (8*moment N p q t 2+12) ≤ _
        push_cast
        linarith only [ih hu,mul_le_mul_of_nonneg_left hm (rate_nn N q)]

def excess (N p q : ℕ) (s : State) := max (diff N p q s) 0

/-- A polynomial lower estimate for the positive part, valid at any scale b. -/
lemma positive_poly (x b : ℝ) (hb : 0 < b) :
    x^2 + b*x ≤ 2*b*max x 0 + (1/b^2)*x^4 := by
  have h1 : |x| = 2*max x 0 - x := by
    rcases le_total x 0 with h|h
    · rw [abs_of_nonpos h,max_eq_right h]; ring
    · rw [abs_of_nonneg h,max_eq_left h]; ring
  have h2 : x^2 ≤ b*|x| + (1/b^2)*x^4 := by
    rcases le_total |x| b with h|h
    · have e := mul_le_mul_of_nonneg_right h (abs_nonneg x)
      rw [abs_mul_abs_self,← sq] at e
      exact e.trans (le_add_of_nonneg_right (by positivity))
    · have he := pow_le_pow_left₀ hb.le h 2
      rw [sq_abs] at he
      apply le_add_of_nonneg_of_le (by positivity)
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg x)]
  rw [h1] at h2
  linarith

lemma positive_avg (h : Pair N p q) {b : ℝ} (hb : 0 < b) :
    moment N p q N 2 + b*diff N p q ∅ ≤
      2*b*avg (p*q) N (excess N p q) + (1/b^2)*moment N p q N 4 := by
  have ha : avg (p*q) N (fun s => diff N p q s ^ 2 + b * diff N p q s) ≤
      avg (p*q) N (fun s => 2*b*excess N p q s + (1/b^2)*diff N p q s ^ 4) :=
    avg_le fun _ _ => positive_poly _ _ hb
  simp only [avg_add,avg_mul,avg_diff h le_rfl] at ha
  exact ha

end Delay

