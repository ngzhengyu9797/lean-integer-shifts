import PairGeometry

open Real
noncomputable section
namespace Delay.Joint.Model
variable (c : Model) {p t : ℕ} {x : ℝ}

/-- A logarithmic tilt makes the pair contribution rational in x. -/
def reweight (x : ℝ) : Model := { c with a := -log (1+x), b := log (1+x) }

lemma choose_pair (t : ℕ) :
    (t.choose 2:ℝ) = (t:ℝ)*(t-1)/2 := by
  cases t with
  | zero => simp
  | succ n =>
    have he := Nat.choose_succ_right_eq (n+1) 1
    rw [Nat.choose_one_right,Nat.add_sub_cancel] at he
    have hh : ((n+1).choose 2:ℝ)*2 = ((n:ℝ)+1)*n := by exact_mod_cast he
    push_cast
    linarith only [hh]

lemma markov_step (hx : 0 ≤ x) (t : ℕ) :
    P c.H t (fun s => K c.d s < K c.q s) ≤ (c.reweight x).Z t := by
  have hy := log_nonneg (show 1 ≤ 1+x by linarith)
  apply E_mono
  intro s
  apply ind_le (exp_pos _).le
  intro hk
  apply one_le_exp_iff.mpr
  have h : (K c.d s:ℝ) ≤ K c.q s := by exact_mod_cast hk.le
  change 0 ≤ -log (1+x) * ((t:ℝ)-K c.q s) + log (1+x) * ((t:ℝ)-K c.d s)
  linarith only [mul_le_mul_of_nonneg_left h hy]

lemma pair_log_bound {A D J h : ℝ} (hx : 0 ≤ x) (hA : h ≤ A) (hJ : h ≤ J) :
    (exp (-log (1+x)) - 1 - -log (1+x)) * A +
    (exp (log (1+x)) - 1 - log (1+x)) * D +
    ((exp (-log (1+x)) - 1) * (exp (log (1+x)) - 1)) * J ≤
      (log (1+x)-x)*(A-D) + x^2*(A-h) := by
  have h1 : 0 < 1+x := by positivity
  rw [exp_neg,exp_log h1]
  have he : (1+x)⁻¹ = 1-x+x^2/(1+x) := by field_simp; ring
  rw [he]
  have ht : x^2/(1+x)*(A-J) ≤ x^2*(A-h) := by
    calc
      _ ≤ x^2/(1+x)*(A-h) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_self (sq_nonneg _) (by linarith))
        (sub_nonneg.mpr hA)
  apply le_trans _ (add_le_add le_rfl ht)
  apply le_of_eq
  field_simp
  ring

lemma moment_step (hx : 0 ≤ x) (hc : c.q.Coprime c.d) (t : ℕ) :
    (c.reweight x).logMGF t ≤
    (t.choose 2:ℝ) * ((log (1+x)-x)*(c.collision c.q - c.collision c.d) +
      x^2*(c.collision c.q - 1/(c.H:ℝ))) +
    128 * exp (3*(2*x)) * (2*x)^2 * (t:ℝ)^3 / (c.q:ℝ)^2 := by
  have hw : (c.reweight x).w ≤ 2*x := by
    have hp : 0 < 1+x := by positivity
    simp only [w,reweight,abs_neg,abs_of_nonneg (log_nonneg (show 1 ≤ 1+x by linarith))]
    linarith only [log_le_sub_one_of_pos hp]
  have hw0 := (c.reweight x).w0
  have he := (abs_le.mp ((c.reweight x).joint_mgf t hc)).2
  rw [← choose_pair] at he
  apply le_trans (sub_le_iff_le_add'.mp he)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact pair_log_bound hx (c.diagonal _) (c.diagonal _)
  · change 128 * exp (3*(c.reweight x).w) * (c.reweight x).w^2 * (t:ℝ)^3 / (c.q:ℝ)^2 ≤ _
    gcongr

lemma tilt_mean (x : ℝ) (t : ℕ) :
    (c.reweight x).meanScore t = -log (1+x) * (mu c.H c.d t - mu c.H c.q t) := by
  rw [meanScore_eq]
  simp only [reweight]
  ring

lemma gap_error (hx : 0 ≤ x) (t : ℕ) :
    log (1+x) * ((t.choose 2:ℝ) * (c.collision c.q - c.collision c.d) -
      (mu c.H c.d t - mu c.H c.q t)) ≤
    x * (2*t/(c.q:ℝ)) * ((t.choose 2:ℝ) * (c.collision c.q - c.collision c.d)) := by
  have h := c.relative_mean_gap t
  dsimp only at h
  rw [Delay.Relative.mean_eq (c.hq.trans_le c.hd) c.pos,Delay.Relative.mean_eq c.hq c.pos] at h
  have hq := c.hq
  have hm : 0 ≤ (t.choose 2:ℝ) * (c.collision c.q - c.collision c.d) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (c.collision_anti c.hq c.hd c.hh))
  have hη : 4*(↑(t-2:ℕ):ℝ)/(3*c.q) ≤ 2*t/(c.q:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hu : (↑(t-2:ℕ):ℝ) ≤ t := by exact_mod_cast Nat.sub_le t 2
    nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) c.q)]
  have hl : log (1+x) ≤ x := by linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+x)]
  rw [mul_assoc x]
  exact mul_le_mul hl (h.2.trans (mul_le_mul_of_nonneg_right hη hm)) h.1 hx

theorem logZ_bound (hp : c.q < p) (hc : c.q.Coprime c.d) (t : ℕ) :
    let δ := c.gapRatio p
    log ((c.reweight (δ/2)).Z t) ≤
      (t.choose 2:ℝ) * (-c.gainAt p +
        (2*t/(c.q:ℝ)) * (δ/2) * (c.collision c.q - c.collision c.d)) +
      128 * exp (3*δ) * δ^2 * (t:ℝ)^3 / (c.q:ℝ)^2 := by
  intro δ
  have hx : 0 ≤ δ/2 := div_nonneg (c.gap_pos hp).le (by norm_num)
  have h := c.moment_step hx hc t
  rw [logMGF_eq,centered,tilt_mean,show 2*(δ/2)=δ by ring] at h
  change _ ≤ (t.choose 2:ℝ) * (-(δ/2 * (c.collision c.q - c.collision c.d) -
    (δ/2)^2 * (c.collision c.q - 1/(c.H:ℝ))) + _) + _
  linarith only [h,c.gap_error hx t]

end Delay.Joint.Model
