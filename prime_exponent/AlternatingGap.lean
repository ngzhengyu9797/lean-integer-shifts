import ClassOrder
open Finset
noncomputable section
namespace Delay.Relative
variable {H q d p : ℕ}

/-- The finite geometric sum, defined also at zero. -/
def geom : ℕ → ℝ → ℝ
  | 0, _ => 0
  | t+1, x => 1+(1-x)*geom t x

lemma geom_eq (t : ℕ) (x : ℝ) : geom t x * x = 1-(1-x)^t := by
  induction t with
  | zero => simp [geom]
  | succ t ih =>
    rw [geom,add_mul,mul_assoc,ih,pow_succ]
    ring

lemma geom_mean (hp : 0 < p) (t : ℕ) : law H p (geom t) = mu H p t := by
  rw [law_sum hp]
  simp only [geom_eq,mu]

lemma geom_anti (t : ℕ) {x y : ℝ} (h : x ≤ y) (hy : y ≤ 1) :
    0 ≤ geom t y ∧ geom t y ≤ geom t x := by
  induction t with
  | zero => simp [geom]
  | succ t ih =>
    rw [geom,geom]
    have hn := sub_nonneg.mpr hy
    exact ⟨add_nonneg zero_le_one (mul_nonneg hn ih.1),add_le_add le_rfl
      (mul_le_mul (sub_le_sub_left h 1) ih.2 ih.1 (sub_nonneg.mpr (h.trans hy)))⟩

/-- Signed remainder after the first k+1 terms of the binomial expansion
of geom t. The sign alternates so each remainder is nonnegative. -/
def err : ℕ → ℕ → ℝ → ℝ
  | 0, t, x => t - geom t x
  | k+1, t, x => (t.choose (k+2):ℝ)*x^(k+1) - err k t x

lemma err_time (k t : ℕ) (x : ℝ) :
    err (k+1) (t+1) x = err (k+1) t x + x*err k t x := by
  induction k with
  | zero =>
    simp only [err,geom,Nat.choose_succ_succ' t 1,Nat.choose_one_right,Nat.cast_add,Nat.cast_one]
    ring
  | succ k ih =>
    conv_rhs => lhs; rw [err]
    rw [err,ih,Nat.choose_succ_succ' t (k+2),Nat.cast_add,err]
    ring

lemma err_empty (k : ℕ) (x : ℝ) : err k 0 x = 0 := by
  induction k with
  | zero => simp [err,geom]
  | succ k ih => rw [err,ih]; simp

lemma err_zero (k t : ℕ) : err k t 0 = 0 := by
  induction k with
  | zero =>
    unfold err
    induction t with
    | zero => simp [geom]
    | succ t ih => rw [geom,Nat.cast_succ]; linarith
  | succ k ih => rw [err,ih]; simp

lemma err_order (k t : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    0 ≤ err k t x ∧ err k t x ≤ err k t y := by
  induction k generalizing t with
  | zero =>
    refine ⟨?_, sub_le_sub_left (geom_anti t h hy).2 _⟩
    rw [← err_zero 0 t,err,err]
    exact sub_le_sub_left (geom_anti t hx (h.trans hy)).2 _
  | succ k ih =>
    induction t with
    | zero => simp only [err_empty,le_refl,and_self]
    | succ t ht =>
      rw [err_time,err_time]
      exact ⟨add_nonneg ht.1 (mul_nonneg hx (ih t).1),add_le_add ht.2
        (mul_le_mul h (ih t).2 (ih t).1 (hx.trans h))⟩

/-- Compare expectations of a function of the mass of a sampled class. -/
def diff (H q d : ℕ) (f : ℝ → ℝ) := law H q f - law H d f
def moment (H q d k : ℕ) := diff H q d (fun x => x^k)
def tailGap (H q d k t : ℕ) := diff H q d (err k t)

lemma moment_nn (hq : 0 < q) (hd : q ≤ d) (hh : d ≤ H) (k : ℕ) :
    0 ≤ moment H q d k :=
  sub_nonneg.mpr (law_order hq hd hh (f:=fun x => x^k)
    (fun _ _ hx h _ _ => pow_le_pow_left₀ hx h k))

lemma tail_nn (hq : 0 < q) (hd : q ≤ d) (hh : d ≤ H) (k t : ℕ) :
    0 ≤ tailGap H q d k t :=
  sub_nonneg.mpr (law_order hq hd hh (f:=err k t)
    (fun _ _ hx h hy _ => (err_order k t hx h hy).2))

lemma tail_start (hq : 0 < q) (hd : q ≤ d) (t : ℕ) :
    tailGap H q d 0 t = mu H d t - mu H q t := by
  rw [← geom_mean hq t,← geom_mean (hq.trans_le hd) t]
  unfold tailGap diff law
  simp only [err,av_sub]
  ring

lemma tail_step (H q d k t : ℕ) :
    tailGap H q d (k+1) t = (t.choose (k+2):ℝ) * moment H q d (k+1) - tailGap H q d k t := by
  unfold tailGap moment diff law
  simp only [err,av_sub,av_mul]
  ring

/-- Every truncation has a one-sided error bounded by the next term,
even after subtracting occupancy means at two different moduli. -/
theorem alternating_gap (hq : 0 < q) (hd : q ≤ d) (hh : d ≤ H) (k t : ℕ) :
    0 ≤ tailGap H q d k t ∧
    tailGap H q d k t ≤ (t.choose (k+2):ℝ) * moment H q d (k+1) := by
  have h := tail_nn hq hd hh (k+1) t
  rw [tail_step] at h
  exact ⟨tail_nn hq hd hh k t,sub_nonneg.mp h⟩

/-- The first k terms, starting with the pair contribution. -/
def truncation (H q d k t : ℕ) : ℝ :=
  ∑ i ∈ range k, (-1:ℝ)^i * ((t.choose (i+2):ℝ) * moment H q d (i+1))

lemma series_eq (hq : 0 < q) (hd : q ≤ d) (H k t : ℕ) :
    mu H d t - mu H q t =
      truncation H q d k t + (-1:ℝ)^k * tailGap H q d k t := by
  induction k with
  | zero => simp [truncation,tail_start hq hd]
  | succ k ih =>
    unfold truncation at ih ⊢
    rw [ih,sum_range_succ,tail_step,pow_succ]
    ring

/-- Alternating bounds for the actual mean gap after any number of terms. -/
theorem alternating_series (hq : 0 < q) (hd : q ≤ d) (hh : d ≤ H) (k t : ℕ) :
    let e := (-1:ℝ)^k * (mu H d t - mu H q t - truncation H q d k t)
    0 ≤ e ∧ e ≤ (t.choose (k+2):ℝ) * moment H q d (k+1) := by
  dsimp only
  rw [series_eq hq hd H k t,add_sub_cancel_left,← mul_assoc,← mul_pow]
  norm_num
  exact alternating_gap hq hd hh k t

end Delay.Relative
