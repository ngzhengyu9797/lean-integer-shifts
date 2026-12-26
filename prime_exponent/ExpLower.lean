import Collision
import Separation
open Finset Real Filter
open scoped BigOperators Classical
noncomputable section
namespace Delay
variable {N H q p t k d m : ℕ} {R : ℕ → ℕ} {x y z g : ℝ}

lemma close_lower (h : Pair N p q) (hr : R p = N) (hn : 2 ≤ N)
    (hs : Summable (lag (p*q) N q R))
    (hc : 1 ≤ gapCost N q p) :
    exp (-(10^9 * gapCost N q p)) / p ≤ expectedDelay (p*q) N q R := by
  let s := √((N:ℝ)^2/q)
  have hq := h.hq
  have hp := h.hp
  have hn0 := h.pos
  have hs0 : 0 < s := by unfold s; positivity
  have he : s^2 = (N:ℝ)^2/q := sq_sqrt (by positivity)
  let z := ((p:ℝ)-q)/q*s
  have hz : 0 ≤ z := mul_nonneg (div_nonneg (sub_nonneg.mpr
    (by exact_mod_cast h.order)) (by positivity)) hs0.le
  have hz2 : gapCost N q p = z^2 := by unfold z; rw [mul_pow,he]; rfl
  have hz1 : 1 ≤ z := by nlinarith
  let J := 256*(4*z+2)
  have hj : 1 ≤ J := by unfold J; linarith
  have hj0 : 0 < J := by linarith
  have hj2 : 128*J^2 ≤ 10^9 * gapCost N q p := by
    have hu : J ≤ 1536*z := by unfold J; linarith
    rw [hz2]
    nlinarith only [pow_le_pow_left₀ hj0.le hu 2,sq_nonneg z]
  rcases le_total s (8*J) with hl|hl
  · apply le_trans _ (birthday_lower h hr hn hs)
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [exp_le_exp]
    nlinarith only [he,hj2,pow_le_pow_left₀ hs0.le hl 2]
  have ht := moderate_excess h hn hs0 he (z:=z) rfl rfl hj hl
  apply le_trans _ (delay_from_excess h hr hs)
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  apply le_trans (div_le_self (exp_pos _).le hp1)
  apply le_of_mul_le_mul_right _ (show 0 < exp (16*J^2)*J by positivity)
  apply le_trans _ ht
  rw [← mul_assoc,← exp_add]
  have hx : exp (-(10^9 * gapCost N q p) + 16*J^2) ≤ 1 :=
    exp_le_one_iff.mpr (by nlinarith only [hj2,sq_nonneg J])
  exact (mul_le_of_le_one_left hj0.le hx).trans (by linarith)

theorem decay_lower (h : Pair N p q) (hr : R p = N) (hn : 2 ≤ N)
    (hs : Summable (lag (p*q) N q R))
    (hc : 1 ≤ gapCost N q (min p (2*q))) :
    exp (-(10^9 * gapCost N q (min p (2*q)))) / p ≤ expectedDelay (p*q) N q R := by
  rcases le_total p (2*q) with he|he
  · rw [min_eq_left he] at hc ⊢
    exact close_lower h hr hn hs hc
  · rw [min_eq_right he]
    have hq := h.hq
    have hx : gapCost N q (2*q) = (N:ℝ)^2/q := by
      unfold gapCost
      push_cast
      rw [show 2*(q:ℝ)-q = q by ring,div_self (by positivity),one_pow,one_mul]
    apply le_trans _ (birthday_lower h hr hn hs)
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [exp_le_exp,hx]
    linarith [show 0 ≤ (N:ℝ)^2/q by positivity]

end Delay
