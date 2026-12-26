import BandGrowth
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
open Real
variable {H N p q t r k d : ℕ}
variable {L W D F x y z a : ℝ}

def penalty (N q p : ℕ) (L : ℝ) := |log ((q:ℝ)/L^4)| + gapCost N q p / 4

lemma penalty_nn (N q p : ℕ) (L : ℝ) : 0 ≤ penalty N q p L := by
  unfold penalty gapCost
  positivity

lemma qualified_cost (hL : 0 < L) (hq : 0 < q) (hx : 0 ≤ x)
    (h : Qualified N q p L (bandSize (exp x))) :
    penalty N q p L ≤ loss*(offset+x) := by
  let F := bandSize (exp x)
  have hf : 1 ≤ F := (band_large (one_le_exp_iff.mpr hx)).1
  have hf0 : 0 < F := by linarith
  have hsize : |log ((q:ℝ)/L^4)| ≤ log F := by
    apply abs_le.mpr
    constructor
    · rw [← neg_le_neg_iff,neg_neg,← log_inv,inv_div]
      exact log_le_log (by positivity) ((div_le_iff₀ (by positivity)).mpr h.1.lo)
    · exact log_le_log (by positivity) ((div_le_iff₀ (by positivity)).mpr h.1.hi)
  have hg : gapCost N q p ≤ 10^10 * log (2*F^4) := h.2
  rw [log_mul (by norm_num) (by positivity),log_pow] at hg
  norm_num at hg
  have ht : log F ≤ offset + 49*x := band_growth hx
  unfold penalty loss
  linarith [offset_one,log_two_lt_d9]

lemma log_variance (hL : 0 < L) (hn : (N:ℝ) = L^3) (hq : 0 < q) :
    log ((N:ℝ)^2/q) = 2*log L - log ((q:ℝ)/L^4) := by
  rw [hn,log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_pow, log_pow, log_pow]
  norm_num
  ring

end Delay
