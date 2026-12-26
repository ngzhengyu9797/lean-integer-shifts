import AlternatingGap
import Curves
import JointMoment
open Finset
noncomputable section
namespace Delay.Relative
variable {H q d : ℕ}

/-- Higher collision differences are controlled by the pair difference. -/
theorem moment_bound (hq : 0 < q) (hd : q ≤ d) (hh : d ≤ H) (k : ℕ) :
    moment H q d (k+1) ≤ ((k:ℝ)+1)*(2/(q:ℝ))^k * moment H q d 1 := by
  let C := ((k:ℝ)+1)*(2/(q:ℝ))^k
  have h := law_order hq hd hh (f:=fun x => C*x - x^(k+1)) (by
    intro x y hx hxy _ hy
    have hb : ((k:ℝ)+1)*y^k ≤ C := by
      unfold C
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx.trans hxy) hy k) (by positivity)
    linarith only [(power_gap hx hxy k).2,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hxy)])
  change moment H q d (k+1) ≤ C * moment H q d 1
  unfold moment diff law
  unfold law at h
  simp only [av_sub,av_mul,pow_one] at h ⊢
  linarith only [h]

def mainTerm (H q d t : ℕ) : ℝ := (t.choose 2:ℝ) * moment H q d 1
def correction (H q d t : ℕ) : ℝ := (t.choose 3:ℝ) * moment H q d 2

lemma choose3 (t : ℕ) :
    (t.choose 3:ℝ) = (t.choose 2:ℝ) * (↑(t-2:ℕ):ℝ) / 3 := by
  have h : (t.choose 3:ℝ) * 3 = (t.choose 2:ℝ) * (↑(t-2:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq t 2
  linarith

lemma choose4 (t : ℕ) :
    (t.choose 4:ℝ) = (t.choose 3:ℝ) * (↑(t-3:ℕ):ℝ) / 4 := by
  have h : (t.choose 4:ℝ) * 4 = (t.choose 3:ℝ) * (↑(t-3:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq t 3
  linarith

lemma err_one (hq : 0 < q) (hd : q ≤ d) (H t : ℕ) :
    tailGap H q d 1 t = mainTerm H q d t - (mu H d t - mu H q t) := by
  rw [tail_step,tail_start hq hd]
  rfl

lemma first_bound (hq : 0 < q) (hd : q ≤ d) (hh : d ≤ H) (t : ℕ) :
    0 ≤ mainTerm H q d t - (mu H d t - mu H q t) ∧
    mainTerm H q d t - (mu H d t - mu H q t) ≤ correction H q d t := by
  rw [← err_one hq hd]
  exact alternating_gap hq hd hh 1 t

lemma correction_bound (hq : 0 < q) (hd : q ≤ d) (hh : d ≤ H) (t : ℕ) :
    correction H q d t ≤ 4*(↑(t-2:ℕ):ℝ)/(3*q) * mainTerm H q d t := by
  apply (mul_le_mul_of_nonneg_left (moment_bound hq hd hh 1)
    (Nat.cast_nonneg (α:=ℝ) (t.choose 3))).trans
  rw [choose3]
  unfold mainTerm
  norm_num
  exact le_of_eq (by ring)

/-- The error has a fixed sign and is bounded relative to the pair term.
The natural subtraction t-2 handles t = 0, 1 as well. -/
theorem relative_gap (hq : 0 < q) (hd : q ≤ d) (hh : d ≤ H) (t : ℕ) :
    0 ≤ mainTerm H q d t - (mu H d t - mu H q t) ∧
    mainTerm H q d t - (mu H d t - mu H q t) ≤
      4*(↑(t-2:ℕ):ℝ)/(3*q) * mainTerm H q d t := by
  obtain ⟨h1,h2⟩ := first_bound hq hd hh t
  exact ⟨h1,h2.trans (correction_bound hq hd hh t)⟩

/-- Including the triple correction gives quadratic relative accuracy. -/
theorem corrected_gap (hq : 0 < q) (hd : q ≤ d) (hh : d ≤ H) (t : ℕ) :
    let r := mu H d t - mu H q t - (mainTerm H q d t - correction H q d t)
    0 ≤ r ∧ r ≤ (↑(t-2:ℕ):ℝ) * (↑(t-3:ℕ):ℝ) / (q:ℝ)^2 * mainTerm H q d t := by
  intro r
  have hr : r = tailGap H q d 2 t := by
    rw [tail_step,err_one hq hd]
    unfold r correction
    norm_num
    ring
  rw [hr]
  obtain ⟨h1,h2⟩ := alternating_gap hq hd hh 2 t
  refine ⟨h1, h2.trans ?_⟩
  apply (mul_le_mul_of_nonneg_left (moment_bound hq hd hh 2)
    (Nat.cast_nonneg (α:=ℝ) (t.choose 4))).trans
  rw [choose4,choose3]
  unfold mainTerm
  norm_num
  exact le_of_eq (by ring)

end Delay.Relative

namespace Delay.Joint.Model
open Delay.Relative
variable (c : Model) (t : ℕ)

lemma pair_diff : moment c.H c.q c.d 1 = c.collision c.q - c.collision c.d := by
  simp only [moment, Relative.diff,law,pow_one,collision,Delay.w]

lemma meanScore_eq : c.meanScore t =
    c.a * (t - mu c.H c.q t) + c.b * (t - mu c.H c.d t) := by
  unfold meanScore score
  rw [E_add,E_mul,E_mul,E_sub,E_sub,E_const c.pos,mean_eq c.hq c.pos,
    mean_eq (c.hq.trans_le c.hd) c.pos]

/-- Equation (2) of LEADING.md in the same model as joint_mgf.
Coprimality and primality are unnecessary for the mean comparison. -/
theorem relative_mean_gap :
    let P := (t.choose 2:ℝ) * (c.collision c.q - c.collision c.d)
    let M := E c.H t ∅ (fun s => (K c.d s:ℝ)) - E c.H t ∅ (fun s => (K c.q s:ℝ))
    0 ≤ P - M ∧ P - M ≤ 4*(↑(t-2:ℕ):ℝ)/(3*c.q) * P := by
  dsimp only
  rw [mean_eq (c.hq.trans_le c.hd) c.pos,mean_eq c.hq c.pos,← pair_diff]
  exact relative_gap c.hq c.hd c.hh t

#print axioms Delay.Relative.law_order
#print axioms Delay.Relative.mean_eq
#print axioms Delay.Relative.err_order
#print axioms Delay.Relative.tail_start
#print axioms Delay.Relative.tail_step
#print axioms Delay.Relative.alternating_gap
#print axioms Delay.Relative.alternating_series
#print axioms Delay.Relative.moment_bound
#print axioms Delay.Relative.first_bound
#print axioms Delay.Relative.relative_gap
#print axioms Delay.Relative.corrected_gap
#print axioms pair_diff
#print axioms meanScore_eq
#print axioms relative_mean_gap
end Delay.Joint.Model
