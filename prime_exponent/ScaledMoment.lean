import MomentInputs
open Real Filter Topology
noncomputable section
namespace Delay.Observation
open SharpSum
variable {a H : ℕ → ℕ} {k L : ℕ}

def Y (k L : ℕ) := centeredCount k L (leastPrime k)
def V (k L : ℕ) := centeredCount k L (secondPrime k)

def weight (k L : ℕ) (x y : ℝ) (s : State) :=
  exp (decayScale k * (x*Y k L s + y*V k L s))

def massExp (k L : ℕ) (x y : ℝ) := E L (tick k L) ∅ (weight k L x y)
def logRate (k L : ℕ) (x y : ℝ) := log (massExp k L x y) / decayScale k

def approx (k L : ℕ) (x y : ℝ) :=
  let d := primeGap k
  let t := (tick k L:ℝ) / quota k
  t * (t - 1/quota k) / 2 *
    (quad d (-x) * firstC k L + quad d (-y) * secondC k L +
      lin d (-x) * lin d (-y) * bothC k L)

def errorTerm (k L : ℕ) (x y : ℝ) :=
  let m := |x| + |y|
  128 * exp (3 * (primeGap k*m)) * m^2 *
    ((tick k L:ℝ)/quota k)^3 * ((quota k:ℝ)/leastPrime k)

lemma scale_eq (hd : primeGap k ≤ 1) :
    decayScale k = primeGap k ^ 2 * ((quota k:ℝ)^2/leastPrime k) := by
  rw [close_scale hd,gap_eq _ (least_spec _).1.pos]
  rfl

lemma exp_mean_pos (hL : 0 < L) (x y : ℝ) : 0 < massExp k L x y := by
  suffices h : ∀ (t : ℕ) (s : State), 0 < E L t s (weight k L x y) from h _ _
  intro t
  induction t with
  | zero => exact fun _ => exp_pos _
  | succ t ih =>
    intro s
    rw [E,av]
    exact div_pos (Finset.sum_pos (fun _ _ => ih _) (Finset.nonempty_range_iff.mpr hL.ne'))
      (by positivity)

lemma logRate_exact (hL : 0 < L) (x y : ℝ) :
    massExp k L x y = exp (decayScale k * logRate k L x y) := by
  rw [logRate,mul_div_cancel₀ _ (SharpSum.scale_pos k).ne',exp_log (exp_mean_pos hL x y)]

private lemma scale_algebra {n q d : ℝ} (hn : 0 < n) (hq : 0 < q) (hd : 0 < d)
    (t x y A B C : ℝ) :
    (t*(t-1)/2 * ((exp (d*x)-1-d*x)*A + (exp (d*y)-1-d*y)*B +
      ((exp (d*x)-1)*(exp (d*y)-1))*C)) / (d^2*(n^2/q)) =
    t/n * (t/n - 1/n) / 2 *
      (quad d x * (q*A) + quad d y * (q*B) + lin d x * lin d y * (q*C)) := by
  unfold quad lin
  field_simp

set_option maxHeartbeats 800000 in
theorem scaled_error (hh : secondPrime k ≤ L) (hd : primeGap k ≤ 1) (x y : ℝ) :
    |logRate k L x y - approx k L x y| ≤ errorTerm k L x y := by
  have hq := (least_spec k).1.pos
  have hn : 0 < quota k := by unfold quota; positivity
  have hd0 := delta_pos k
  have hc := (Nat.coprime_primes (least_spec k).1 (second_spec k).1.1).mpr
    (second_spec k).2.1.ne
  let d := primeGap k
  let c : Joint.Model := ⟨L,leastPrime k,secondPrime k,d*(-x),d*(-y),hq,(second_spec k).2.1.le,hh⟩
  let t := tick k L
  have hs : c.logMGF t = log (massExp k L x y) := by
    have hw : (fun s => exp (c.score t s - c.meanScore t)) = weight k L x y := by
      funext s
      rw [c.meanScore_eq,Joint.Model.score,weight,scale_eq hd]
      unfold Y V centeredCount width
      dsimp only [c,t,d]
      congr 1
      field_simp
      ring
    rw [Joint.Model.logMGF,hw]
    rfl
  have hw : c.w = d*(|x|+|y|) := by
    simp only [Joint.Model.w,c,d,abs_mul,abs_neg,abs_of_pos hd0,mul_add]
  have h := c.joint_mgf t hc
  rw [hs,hw] at h
  have h1 := div_le_div_of_nonneg_right h (SharpSum.scale_pos k).le
  rw [← abs_of_pos (SharpSum.scale_pos k),← abs_div,sub_div] at h1
  rw [abs_of_pos (SharpSum.scale_pos k)] at h1
  have h2 := scale_algebra (show (0:ℝ) < quota k by positivity)
    (show (0:ℝ) < leastPrime k by positivity) hd0 t (-x) (-y)
    (c.collision c.q) (c.collision c.d) (c.collision (c.q*c.d))
  rw [← scale_eq hd] at h2
  change _ = approx k L x y at h2
  unfold logRate
  rw [← h2]
  apply h1.trans
  apply le_of_eq
  rw [scale_eq hd]
  unfold errorTerm
  dsimp only [c,t,d]
  field_simp

end Delay.Observation
