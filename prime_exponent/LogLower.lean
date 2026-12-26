import GapTail
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
open Real
variable {H N p q t r k d : ℕ}
variable {L W D F x y z a : ℝ}

variable {s J M : ℝ}

/-- Tilt by the gap measured in standard deviations. -/
lemma moderate_excess (h : Pair N p q) (hn : 2 ≤ N)
    (hs : 0 < s) (he : s^2 = (N:ℝ)^2/q)
    (hz : z = ((p:ℝ)-q)/q*s) (hj : J = 256*(4*z+2))
    (hj1 : 1 ≤ J) (hl : 8*J ≤ s) :
    s ≤ avg (p*q) N (excess N p q) * (exp (16*J^2)*J) := by
  have hq := h.hq
  have hj0 : 0 < J := by linarith
  have ha : 2*(J/s) ≤ 1/4 := by rw [← mul_div_assoc,div_le_iff₀ hs]; linarith
  obtain ⟨h1,h2⟩ := initial_any h
  have hb : 4*(N:ℝ)^2*(p-q:ℝ)/q^2 = 4*z*s := by
    rw [hz]
    field_simp
    rw [eq_div_iff (by positivity)] at he
    linear_combination (-(p-q:ℝ)) * he
  have h3 : 2 ≤ (J/s)*diff N p q ∅ + N*((N:ℝ)-1)*((J/s)^2/(8*q))/16 := by
    have hh : -(J*(4*z)) ≤ (J/s)*diff N p q ∅ := by
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (show -(4*z*s) ≤ diff N p q ∅ by linarith) (by positivity : 0 ≤ J/s))
      exact le_of_eq (by field_simp)
    have ht : (N:ℝ)^2 ≤ 2*N*((N:ℝ)-1) := by
      have : (2:ℝ) ≤ N := by exact_mod_cast hn
      nlinarith
    have hm : J^2/256 ≤ N*((N:ℝ)-1)*((J/s)^2/(8*q))/16 := by
      field_simp
      rw [eq_div_iff (by positivity)] at he
      linarith only [he,ht]
    linarith only [hm,hh,hj1,congrArg (J * ·) hj]
  have h4 : 2*(J/s)*diff N p q ∅ + N*(2*(J/s))^2*rate N q ≤ 16*J^2 := by
    apply le_trans (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)))
    unfold rate
    field_simp
    rw [eq_div_iff (by positivity)] at he
    linarith only [he]
  have hp := tilt_payoff h (by positivity) ha h3 h4
  field_simp at hp
  linarith only [hp]

lemma lower_log (h : Pair N p q) (hn : 2 ≤ N)
    (hm : 0 ≤ M) (hm' : avg (p*q) N (excess N p q) ≤ M) :
    log ((N:ℝ)^2/q) ≤ 2*log (1+M) + 10^9*(1 + gapCost N q p) := by
  let s := √((N:ℝ)^2/q)
  have hq := h.hq
  have hn0 := h.pos
  have hs : 0 < s := by unfold s; positivity
  have he : s^2 = (N:ℝ)^2/q := sq_sqrt (by positivity)
  let z := ((p:ℝ)-q)/q*s
  have hz : 0 ≤ z := mul_nonneg (div_nonneg (sub_nonneg.mpr
    (by exact_mod_cast h.order)) (by positivity)) hs.le
  have hc : gapCost N q p = z^2 := by unfold z; rw [mul_pow,he]; rfl
  let J := 256*(4*z+2)
  have hj1 : 1 ≤ J := by unfold J; linarith
  have hj : 0 < J := by linarith
  have h0 : 0 < 1+M := by linarith
  have hh : log s ≤ log (1+M) + 20*J^2 := by
    rcases le_total (8*J) s with hl|hl
    · have ht := moderate_excess h hn hs he (z:=z) rfl rfl hj1 hl
      have hm1 := ht.trans (mul_le_mul_of_nonneg_right (hm'.trans
        (show M ≤ 1+M by linarith)) (by positivity))
      have hw := log_le_log hs hm1
      rw [log_mul h0.ne' (by positivity),log_mul (exp_pos _).ne' hj.ne',log_exp] at hw
      nlinarith [log_le_sub_one_of_pos hj]
    · have hw := log_le_log hs hl
      rw [log_mul (by norm_num) hj.ne'] at hw
      nlinarith [log_le_sub_one_of_pos hj,log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num),
        log_nonneg (show 1 ≤ 1+M by linarith)]
  rw [← he,log_pow,hc]
  norm_num
  unfold J at hh
  nlinarith [sq_nonneg (z-1)]

end Delay
