import RatioRates
open Real Filter Topology
noncomputable section
namespace Delay.Profile

/-- Scaled difference of collision probabilities. Keeping the difference
intact avoids an error divided by the small relative gap. -/
def contrast (u r : ℝ) := 2*(mass u 1-mass u r)/(r-1)

variable {u r : ℝ}

/-- The upper companion to mass_gap uses the number of terms at modulus 1. -/
lemma mass_gap_upper (hr : 1 < r) (hu : r ≤ u) :
    2*u^2*(mass u 1-mass u r) ≤ (r-1)*(⌊u⌋₊:ℝ)*((⌊u⌋₊:ℝ)+1) := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 < u := by linarith
  have hm : ⌊u/r⌋₊ ≤ ⌊u⌋₊ := Nat.floor_mono (div_le_self hu0.le hr.le)
  let n : ℝ := ⌊u⌋₊
  let m : ℝ := ⌊u/r⌋₊
  have hw : u < (m+1)*r := (div_lt_iff₀ hr0).mp (Nat.lt_floor_add_one _)
  have ha : 0 ≤ (n-m)*(r*(n+m+1)-2*u) := by
    rcases hm.eq_or_lt with he|he
    · have hx : m=n := by unfold m n; exact_mod_cast he
      rw [hx,sub_self,zero_mul]
    have hx : m+1 ≤ n := by unfold m n; exact_mod_cast (Nat.succ_le_of_lt he)
    exact mul_nonneg (by linarith)
      (by linarith only [hw,mul_le_mul_of_nonneg_right hx hr0.le])
  simp only [mass,div_one,one_mul]
  change 2*u^2*((n*u-n*(n+1)/2)/u^2-(m*u-r*m*(m+1)/2)/u^2) ≤ (r-1)*n*(n+1)
  field_simp
  linarith only [ha]

lemma floor_pair {w : ℝ} (hw : 0 ≤ w) :
    w^2-w ≤ (⌊w⌋₊:ℝ)*((⌊w⌋₊:ℝ)+1) ∧
      (⌊w⌋₊:ℝ)*((⌊w⌋₊:ℝ)+1) ≤ w^2+w := by
  have hl := Nat.floor_le hw
  have hh := Nat.lt_floor_add_one w
  constructor
  · linarith only [mul_nonneg (show 0 ≤ (⌊w⌋₊:ℝ)+1-w by linarith)
      (show 0 ≤ (⌊w⌋₊:ℝ)+w by positivity)]
  · linarith only [mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ (⌊w⌋₊:ℝ)+w+1 by positivity)]

/-- Uniform for all relative lengths u ≥ r, regardless of (r-1)*u. -/
theorem contrast_bounds (hr : 1 < r) (hu : r ≤ u) :
    1/r^2-1/u ≤ contrast u r ∧ contrast u r ≤ 1+1/u := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 < u := by linarith
  have hd := sub_pos.mpr hr
  have h1 := (floor_pair (show 0 ≤ u/r by positivity)).1
  have h2 := (floor_pair hu0.le).2
  constructor
  · have h3 : (1/r^2-1/u)*u^2 ≤ (⌊u/r⌋₊:ℝ)*((⌊u/r⌋₊:ℝ)+1) := by
      rw [sub_mul,show (1/r^2)*u^2=(u/r)^2 by ring,
        show 1/u*u^2=u by field_simp]
      linarith only [h1,div_le_self hu0.le hr.le]
    rw [contrast,le_div_iff₀ hd]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu0)
    linarith only [mass_gap hr hu,mul_le_mul_of_nonneg_left h3 hd.le]
  · have h3 : (⌊u⌋₊:ℝ)*((⌊u⌋₊:ℝ)+1) ≤ (1+1/u)*u^2 := by
      rw [add_mul,one_mul,show 1/u*u^2=u by field_simp]
      exact h2
    rw [contrast,div_le_iff₀ hd]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu0)
    linarith only [mass_gap_upper hr hu,mul_le_mul_of_nonneg_left h3 hd.le]

lemma tilt_contrast (hr : 1 < r) (u : ℝ) :
    tilt u r = contrast u r/4 - mass u 1/4 := by
  have hd := sub_pos.mpr hr
  unfold tilt contrast
  field_simp
  ring

end Delay.Profile
