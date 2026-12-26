import BandLower
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r k : ℕ} {S : State}
variable {L W D A B x y z v a : ℝ}


/- A deviation that exceeds its allocated probability must come from
a modulus on the critical scale. D is the ratio L/W. -/
def noiseC := bigC*9^6
def detectC (D : ℝ) := 1 + noiseC*(6400*D^3)^3
def sizeC (D : ℝ) := 1 + noiseC*(detectC D)^2

lemma noise_pos : 0 < noiseC := by have := bcpos; unfold noiseC; positivity
lemma detect_one (hd : 1 ≤ D) : 1 ≤ detectC D := by
  have := noise_pos
  unfold detectC
  exact le_add_of_nonneg_right (by positivity)
lemma size_one (D : ℝ) : 1 ≤ sizeC D := by
  have := noise_pos
  unfold sizeC
  exact le_add_of_nonneg_right (by positivity)

lemma detect_core {R : ℝ} (hr : 1 ≤ R) (hz : 1 ≤ z) (hv : 0 ≤ v)
    (h : z^10 ≤ noiseC*R^2*v^6) (hb : v^2*R ≤ 6400*D^3*z) :
    z ≤ detectC D ∧ 1 ≤ sizeC D * v := by
  have h0 := noise_pos
  have hr0 : 0 < R := by linarith
  have hz0 : 0 < z := by linarith
  have hu : z^7*R ≤ noiseC*(6400*D^3)^3 := by
    apply le_of_mul_le_mul_right _ (show 0 < z^3 by positivity)
    have ht := pow_le_pow_left₀ (by positivity) hb 3
    linarith only [mul_le_mul_of_nonneg_right h hr0.le,mul_le_mul_of_nonneg_left ht h0.le]
  have h1 : z ≤ z^7 := by simpa using pow_le_pow_right₀ hz (show 1 ≤ 7 by decide)
  have h2 : 1 ≤ z^7 := one_le_pow₀ hz
  have hb' : R ≤ detectC D := by unfold detectC; nlinarith
  refine ⟨by unfold detectC; nlinarith,?_⟩
  rcases le_total 1 v with h3|h3
  · exact one_le_mul_of_one_le_of_one_le (size_one D) h3
  have he : v^6 ≤ v := by simpa using pow_le_pow_of_le_one hv h3 (show 1 ≤ 6 by decide)
  unfold sizeC
  calc
    _ ≤ z^10 := one_le_pow₀ hz
    _ ≤ _ := h
    _ ≤ noiseC * (detectC D)^2 * v := by gcongr
    _ ≤ _ := by linarith

lemma detect_raw {R U : ℝ}
    (hd : 1 ≤ D) (hw : 1 ≤ W) (hn : (N:ℝ) = (D*W)^3)
    (hl : noiseC*D^9 ≤ W^3)
    (hr : 1 ≤ R) (hz : W ≤ z) (ha : 0 ≤ a) (hu : 0 ≤ U)
    (he : a*z^12 ≤ bigC*(1+8*U)^6)
    (hh : W^2/(N:ℝ)^3 < a*z^2) (ht : W^2/R^2 < a*z^2)
    (hg : U^2*R ≤ 6400*N*z) :
    z ≤ detectC D * W ∧ W^2 ≤ sizeC D * U := by
  have hw0 : 0 < W := by linarith
  have hd0 : 0 < D := by linarith
  have hn0 : (0:ℝ) < N := by rw [hn]; positivity
  have hr0 : 0 < R := by linarith
  have hb := bcpos
  have hu1 : 1 ≤ U := by
    by_contra! hs
    have h1 : a*z^2*W^10 ≤ a*z^12 := by
      have hx := pow_le_pow_left₀ hw0.le hz 10
      linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg ha (sq_nonneg z))]
    have h2 : bigC*(1+8*U)^6 ≤ noiseC := by unfold noiseC; gcongr; linarith
    have h3 : noiseC ≤ W^2/(N:ℝ)^3*W^10 := by
      rw [hn]; field_simp
      linarith only [hl]
    linarith only [he,h1,h2,h3,mul_lt_mul_of_pos_right hh (show 0 < W^10 by positivity)]
  have h1 : (z/W)^10 ≤ noiseC*R^2*(U/W^2)^6 := by
    have hz0 : 0 < z := by linarith
    have he' : bigC*(1+8*U)^6 ≤ noiseC*U^6 := by
      unfold noiseC; rw [mul_assoc,← mul_pow]
      gcongr; linarith
    rw [div_lt_iff₀ (by positivity)] at ht
    field_simp
    linarith only [mul_lt_mul_of_pos_right ht (show 0 < z^10 by positivity),
      mul_le_mul_of_nonneg_right (he.trans he') (sq_nonneg R)]
  have h2 : (U/W^2)^2*R ≤ 6400*D^3*(z/W) := by
    rw [hn] at hg; field_simp; linarith only [hg]
  obtain ⟨ha1,ha2⟩ := detect_core hr ((one_le_div hw0).mpr hz) (by positivity) h1 h2
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at ha2
  exact ⟨(div_le_iff₀ hw0).mp ha1,ha2⟩

end Delay

