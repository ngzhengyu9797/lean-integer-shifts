import JointHit
open Finset Real
open scoped Classical
noncomputable section
namespace Delay.Joint.Model
variable (c : Model) (t : ℕ) (s : State) (i : ℕ)

def score (s : State) := c.a * ((t:ℝ) - K c.q s) + c.b * ((t:ℝ) - K c.d s)
def W (s : State) := exp (c.score t s)
def Z := E c.H t ∅ (c.W t)
def meanScore := E c.H t ∅ (c.score t)
def ratio := c.Z (t+1) / c.Z t

lemma score_add : c.score (t+1) (insert i s) = c.score t s + c.x s i := by
  have h (p : ℕ) : (K p (insert i s):ℝ) = K p s + 1 - ind (i%p ∈ res p s) := by
    have he : res p (insert i s) = insert (i%p) (res p s) := by simp [res]
    unfold K
    rw [he]
    by_cases hp : i%p ∈ res p s
    · simp [ind,hp]
    simp [ind,hp,card_insert_of_notMem]
  rw [score,score,h,h,x,Nat.cast_succ]
  ring

lemma W_add : c.W (t+1) (insert i s) = c.W t s * exp (c.x s i) := by
  rw [W,W,score_add,exp_add]

lemma W_le : c.W t s ≤ c.B * step c.H (c.W (t+1)) s := by
  unfold step
  rw [← av_mul]
  apply le_trans (av_const c.pos (c.W t s)).symm.le
  apply av_mono
  intro j _
  rw [W_add,mul_left_comm]
  exact le_mul_of_one_le_right (exp_pos _).le (c.exp_bounds (c.x_bound s j)).1

lemma Z_lower : c.Z t ≤ c.B * c.Z (t+1) := by
  unfold Z
  rw [step_time, ← E_mul]
  exact E_mono (c.W_le t)

lemma Z_pos : 0 < c.Z t := by
  induction t with
  | zero => exact exp_pos _
  | succ t ih => exact pos_of_mul_pos_right (ih.trans_le (c.Z_lower t)) c.B0.le

/-- Removing a letter leaves the exponential weight unchanged unless it
repeats a residue. The t−1 weight serves as a common reference. -/
lemma near : Near c.H t (c.W t) (c.W (t-1)) (c.L*(t*c.m)*c.B) := by
  intro s hs
  cases t with
  | zero => omega
  | succ t =>
    simp only [Nat.succ_sub_one]
    have he (i : ℕ) : |c.W (t+1) (insert i s) - c.W t s| = c.W t s * |c.inc s i| := by
      rw [W_add,← mul_sub_one,abs_mul,abs_of_pos (show 0 < c.W t s from exp_pos _)]
      rfl
    simp only [he,av_mul]
    have h1 : av c.H (fun i => |c.inc s i|) ≤ c.L*((↑(t+1:ℕ):ℝ)*c.m) := by
      apply le_trans (av_mono fun i _ => c.inc_bound s i)
      rw [av_mul]
      exact mul_le_mul_of_nonneg_left ((c.hits s).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hs.le) c.m0)) c.L0
    have h2 : 0 ≤ c.W t s := (exp_pos _).le
    have h3 := c.m0
    have h4 := c.L0
    apply (mul_le_mul_of_nonneg_left h1 h2).trans
    rw [mul_comm (c.W t s),mul_assoc _ c.B]
    exact mul_le_mul_of_nonneg_left (c.W_le t s) (by positivity)

lemma Z_add : c.Z (t+1) = c.Z t + E c.H t ∅ (fun s => c.W t s * c.D s) := by
  unfold Z
  rw [step_time,← E_add]
  congr 1
  funext s
  unfold step D inc
  simp only [W_add,av_mul,av_sub,av_const c.pos]
  ring

lemma mean_add : c.meanScore (t+1) = c.meanScore t + E c.H t ∅ c.X := by
  unfold meanScore
  rw [step_time,← E_add]
  congr 1
  funext s
  unfold step X
  simp only [score_add,av_add,av_const c.pos]

lemma ratio_lower : 1 ≤ c.B * c.ratio t := by
  rw [ratio,← mul_div_assoc,le_div_iff₀ (c.Z_pos t),one_mul]
  exact c.Z_lower t

lemma ratio_pos : 0 < c.ratio t := div_pos (c.Z_pos _) (c.Z_pos _)

lemma ratio_diff : c.ratio t - 1 =
    E c.H t ∅ (fun s => c.W t s * c.D s) / c.Z t := by
  rw [ratio,Z_add,add_div,div_self (c.Z_pos t).ne']
  ring

lemma ratio_bound : |c.ratio t - 1| ≤ c.L*(t*c.m) := by
  rw [ratio_diff,abs_div,abs_of_pos (c.Z_pos t),div_le_iff₀ (c.Z_pos t), Z,← E_mul]
  apply E_abs
  intro s hs
  have ht : (s.card:ℝ) ≤ t := by exact_mod_cast (by simpa using hs : s.card ≤ t)
  have hp : 0 < c.W t s := exp_pos _
  rw [abs_mul,abs_of_pos hp,mul_comm]
  exact mul_le_mul_of_nonneg_right ((c.D_bound s).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ht c.m0) c.L0)) hp.le

lemma tilted_error : |c.ratio t - 1 - E c.H t ∅ c.D| ≤
    4*c.B*c.L^2*t^2*c.m^2 := by
  have hc := covariance c.pos (c.near t) c.D_lip
  rw [ratio_diff,div_sub' (c.Z_pos t).ne',abs_div,abs_of_pos (c.Z_pos t),
    div_le_iff₀ (c.Z_pos t)]
  unfold Z
  exact hc.trans_eq (by ring)

lemma log_error : |log (c.ratio t) - (c.ratio t - 1)| ≤
    c.B*c.L^2*t^2*c.m^2 := by
  let y := c.ratio t
  have hp : 0 < y := c.ratio_pos t
  have hi := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hi
  have he : |log y - (y-1)| ≤ (y-1)^2/y := by
    rw [abs_of_nonpos (sub_nonpos.mpr (log_le_sub_one_of_pos hp))]
    apply le_trans (b:=-(1-y⁻¹-(y-1))) (by linarith)
    apply le_of_eq
    field_simp
    ring
  apply he.trans
  rw [div_eq_mul_inv]
  have h : y⁻¹ ≤ c.B := (inv_le_iff_one_le_mul₀ hp).mpr (c.ratio_lower t)
  have h2 : (y-1)^2 ≤ (c.L*(t*c.m))^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (c.ratio_bound t) 2
  exact (mul_le_mul h2 h (by positivity) (sq_nonneg _)).trans_eq (by ring)

end Delay.Joint.Model
