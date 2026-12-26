import JointTilt
open Finset Real
open scoped Classical
noncomputable section
namespace Delay.Joint.Model
variable (c : Model) (t : ℕ)

/-- Probability that a pair of independent draws agrees modulo p. -/
def collision (p : ℕ) : ℝ := av c.H (fun i => av c.H (fun j => ind (j%p = i%p)))

lemma pair_formula (hc : c.q.Coprime c.d) :
    c.pair = (exp c.a - 1 - c.a) * c.collision c.q +
      (exp c.b - 1 - c.b) * c.collision c.d +
      ((exp c.a - 1)*(exp c.b - 1)) * c.collision (c.q*c.d) := by
  have he (i j : ℕ) : c.remn {i} j =
      (exp c.a - 1 - c.a) * ind (j%c.q = i%c.q) +
      (exp c.b - 1 - c.b) * ind (j%c.d = i%c.d) +
      ((exp c.a - 1)*(exp c.b - 1)) * ind (j%(c.q*c.d) = i%(c.q*c.d)) := by
    have hi : j%(c.q*c.d) = i%(c.q*c.d) ↔ j%c.q = i%c.q ∧ j%c.d = i%c.d :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).symm
    by_cases ha : j%c.q = i%c.q <;> by_cases hb : j%c.d = i%c.d <;>
      simp [remn,inc,x,res,ind,hi,ha,hb,exp_add]
    ring
  unfold pair R collision
  have he' (i : ℕ) : c.remn {i} = _ := funext (he i)
  simp only [he',av_add,av_mul]

def coeff := (5*c.B*c.L^2+3*c.U)*c.m^2
def centered := log (c.Z t) - c.meanScore t

lemma coeff_nn : 0 ≤ c.coeff := by
  have hu := c.U0
  have hb := c.B0
  unfold coeff
  positivity

/-- Decompose one step into the log error, the change of measure, and
the ordinary expected remainder beyond the single-pair contribution. -/
lemma centered_step :
    |c.centered (t+1) - c.centered t - t*c.pair| ≤ c.coeff*t^2 := by
  have h : E c.H t ∅ c.R = E c.H t ∅ c.D - E c.H t ∅ c.X := by
    have hh : c.R = fun s => c.D s - c.X s := by
      funext s
      unfold R D X remn
      rw [av_sub]
    rw [hh,E_sub]
  have hx : log (c.ratio t) = log (c.Z (t+1)) - log (c.Z t) :=
    log_div (c.Z_pos _).ne' (c.Z_pos _).ne'
  have he : c.centered (t+1) - c.centered t - t*c.pair =
      (log (c.ratio t) - (c.ratio t-1)) +
      (c.ratio t - 1 - E c.H t ∅ c.D) + (E c.H t ∅ c.R - t*c.pair) := by
    unfold centered
    rw [mean_add,hx,h]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  exact (add_le_add (add_le_add (c.log_error t) (c.tilted_error t)) (c.R_error t)).trans_eq
    (by unfold coeff; ring)

lemma centered_error :
    |c.centered t - ((t:ℝ)*(t-1)/2)*c.pair| ≤ c.coeff*t^3 := by
  induction t with
  | zero => simp [centered,Z,meanScore,E,W,score,K,res]
  | succ t ih =>
    have he : c.centered (t+1) - ((↑(t+1:ℕ):ℝ)*(↑(t+1:ℕ)-1)/2)*c.pair =
        (c.centered (t+1)-c.centered t-t*c.pair) +
        (c.centered t - ((t:ℝ)*(t-1)/2)*c.pair) := by
      push_cast
      ring
    rw [he]
    apply (abs_add_le _ _).trans
    apply (add_le_add (c.centered_step t) ih).trans
    have hn := c.coeff_nn
    push_cast
    linarith only [show 0 ≤ c.coeff*(2*(t:ℝ)^2 + 3*t + 1) by positivity]

/-- Log MGF of the two centered repeat counts on the same draws. -/
def logMGF := log (E c.H t ∅ (fun s => exp (c.score t s - c.meanScore t)))

lemma logMGF_eq : c.logMGF t = c.centered t := by
  have he (s : State) : exp (c.score t s - c.meanScore t) =
      exp (-c.meanScore t) * c.W t s := by rw [W,← exp_add]; congr 1; ring
  unfold logMGF
  simp only [he,E_mul]
  change log (exp _ * c.Z t) = _
  rw [log_mul (exp_pos _).ne' (c.Z_pos t).ne',log_exp,centered]
  ring

/-- Explicit finite version of equation (3) in LEADING.md. The two parameters
are unrestricted, and q and d need only be coprime with 1 ≤ q ≤ d ≤ H. -/
theorem joint_mgf (hc : c.q.Coprime c.d) :
    |c.logMGF t - ((t:ℝ)*(t-1)/2) *
      ((exp c.a - 1 - c.a) * c.collision c.q +
       (exp c.b - 1 - c.b) * c.collision c.d +
       ((exp c.a - 1)*(exp c.b - 1)) * c.collision (c.q*c.d))| ≤
    128 * exp (3*c.w) * c.w^2 * (t:ℝ)^3 / (c.q:ℝ)^2 := by
  rw [logMGF_eq,← c.pair_formula hc]
  apply (c.centered_error t).trans
  have h : c.U ≤ c.B*c.L^2 := by
    have h1 := c.B1
    have h2 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1 (n:=2)) c.B0.le
    unfold U L
    linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg c.w)]
  have he : exp (3*c.w) = c.B^3 := by
    simpa [B] using exp_nat_mul c.w 3
  rw [he]
  unfold coeff
  apply le_trans (b:=(5*c.B*c.L^2+3*(c.B*c.L^2))*c.m^2*(t:ℝ)^3)
  · gcongr
  exact le_of_eq (by unfold L m; ring)

#print axioms Delay.Joint.covariance
#print axioms D_lip
#print axioms R_error
#print axioms tilted_error
#print axioms log_error
#print axioms pair_formula
#print axioms centered_step
#print axioms centered_error
#print axioms logMGF_eq
#print axioms joint_mgf
end Delay.Joint.Model
