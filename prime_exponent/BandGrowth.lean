import Budget
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
open Real
variable {H N p q t r k d : ℕ}
variable {L W D F x y z a : ℝ}

lemma band_polynomial (hd : 1 ≤ D) :
    bandSize D ≤ bandSize 1 * D^49 := by
  have hn := noise_pos
  have hd0 : 0 < D := by linarith
  have h1 : detectC D ≤ detectC 1 * D^9 := by
    unfold detectC
    linarith only [one_le_pow₀ hd (n:=9)]
  have h2 : sizeC D ≤ sizeC 1 * D^18 := by
    unfold sizeC
    have := detect_one hd
    linarith only [one_le_pow₀ hd (n:=18),mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) h1 2) hn.le]
  have h3 : maxSize D ≤ maxSize 1 * D^20 := by
    unfold maxSize
    linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg D)]
  have hd1 := detect_one (D:=1) le_rfl
  have hm := max_one hd
  have h4 := detect_one hd
  unfold bandSize
  calc
    _ ≤ 12800*(detectC 1 * D^9) * (maxSize 1 * D^20)^2 := by gcongr
    _ = _ := by ring

def offset := 1 + |log (bandSize 1)| + |log noiseC|
def loss : ℝ := 10^14

lemma offset_one : 1 ≤ offset := by unfold offset; linarith [abs_nonneg (log (bandSize 1)), abs_nonneg (log noiseC)]

lemma band_growth (hx : 0 ≤ x) : log (bandSize (exp x)) ≤ offset + 49*x := by
  have he := one_le_exp_iff.mpr hx
  have hp := (band_large he).1
  have hp' := (band_large (D:=1) le_rfl).1
  have h := log_le_log (by linarith) (band_polynomial he)
  rw [log_mul (by linarith) (by positivity), log_pow,log_exp] at h
  unfold offset
  norm_num at h
  linarith [le_abs_self (log (bandSize 1)), abs_nonneg (log noiseC)]

lemma trial_log (hL : 0 < L) (hn : (N:ℝ) = L^3) (hx : 0 ≤ x)
    (h : loss*(offset+x) < log L) : Trial N L (L/exp x) (exp x) := by
  have ho := offset_one
  unfold loss at h
  have he := one_le_exp_iff.mpr hx
  have hp := (band_large he).1
  refine ⟨he,(one_le_div (exp_pos x)).mpr ?_,(mul_div_cancel₀ _ (exp_pos x).ne').symm,hn,?_,?_⟩
  · rw [← log_le_log_iff (exp_pos _) hL, log_exp]; linarith
  · have h0 : 0 < bandSize (exp x) := by linarith
    rw [← log_lt_log_iff (by positivity) hL, log_pow]
    norm_num
    linarith [band_growth hx]
  · have h0 := noise_pos
    have h1 : log noiseC ≤ offset := by
      unfold offset; linarith [le_abs_self (log noiseC), abs_nonneg (log (bandSize 1))]
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul h0.ne' (by positivity), log_pow,log_pow,log_div hL.ne' (exp_pos _).ne',log_exp]
    norm_num
    linarith

end Delay
