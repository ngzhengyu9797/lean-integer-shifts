import ExactRates
open Real Filter Topology
noncomputable section
namespace Delay.Profile
variable {u r : ℝ}

/-- The excess above 2q, measured in units of p-q. -/
def excess (u r : ℝ) := max (u-2) 0 / (r-1)

lemma excess_nn (hr : 1 < r) (u : ℝ) : 0 ≤ excess u r :=
  div_nonneg (le_max_right _ _) (sub_nonneg.mpr hr.le)

lemma first_mass (hu : 1 ≤ u) (hu' : u < 3) :
    mass u 1 = (u-1+max (u-2) 0)/u^2 := by
  unfold mass
  rw [div_one]
  by_cases h : u < 2
  · have e : ⌊u⌋₊ = 1 := Nat.floor_eq_iff (by linarith) |>.mpr (by push_cast; constructor <;> linarith)
    rw [e,max_eq_right (by linarith : u-2 ≤ 0)]
    push_cast
    ring
  have e : ⌊u⌋₊ = 2 := Nat.floor_eq_iff (by linarith) |>.mpr (by push_cast; constructor <;> linarith)
  rw [e,max_eq_left (by linarith : 0 ≤ u-2)]
  push_cast
  ring

lemma early_masses (hr : 1 < r) (hu : r ≤ u) (hw : u < 2*r) (hu' : u < 3) :
    mass u 1 = (u-1+(r-1)*excess u r)/u^2 ∧
    mass u r = (u-r)/u^2 := by
  have hr0 : 0 < r := by linarith
  constructor
  · rw [first_mass (hr.le.trans hu) hu',excess,mul_div_cancel₀ _ (sub_pos.mpr hr).ne']
  have e : ⌊u/r⌋₊ = 1 := by
    apply (Nat.floor_eq_iff (by have := hr0.trans_le hu; positivity)).mpr
    push_cast
    exact ⟨(one_le_div hr0).mpr hu,(div_lt_iff₀ hr0).mpr (by linarith)⟩
  simp only [mass,e,Nat.cast_one]
  ring

theorem early_tilt (hr : 1 < r) (hu : r ≤ u) (hw : u < 2*r) (hu' : u < 3) :
    tilt u r = (3-u+(3-r)*excess u r)/(4*u^2) := by
  obtain ⟨h1,h2⟩ := early_masses hr hu hw hu'
  rw [tilt,h1,h2]
  have := sub_pos.mpr hr
  have : 0 < u := by linarith
  field_simp
  ring

/-- Away from the first interval the integer m is at least two, improving
the slope bound from 1/4 to 1/3. -/
lemma late_slope (hr : 1 < r) (hw : 2*r ≤ u) :
    (1/3 + mass u 1 - 2*(r-1))*u^2 ≤
      (⌊u/r⌋₊ : ℝ) * ((⌊u/r⌋₊ : ℝ)+1) := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 < u := by linarith
  let m : ℝ := ⌊u/r⌋₊
  let n : ℝ := ⌊u⌋₊
  have hm : 2 ≤ m := by
    unfold m
    exact_mod_cast (Nat.le_floor (show (↑(2:ℕ):ℝ) ≤ u/r by
      push_cast; exact (le_div_iff₀ hr0).mpr hw))
  have hn : n ≤ u := Nat.floor_le hu0.le
  have hn0 : 0 ≤ n := by unfold n; positivity
  have h1 : u ≤ m+1 + u*(r-1) := by
    have he := (Nat.lt_floor_add_one (u/r)).le
    have he' : u ≤ (m+1)*r := (div_le_iff₀ hr0).mp he
    by_cases h : m+1 ≤ u
    · linarith only [he',mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hr.le)]
    linarith only [h,mul_nonneg hu0.le (sub_nonneg.mpr hr.le)]
  have h2 : 2*u^2-4*(r-1)*u^2 ≤ 3*m*(m+1) := by
    linarith only [mul_le_mul_of_nonneg_left h1 hu0.le,sq_nonneg (u-(m+1)),
      mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ m+1 by linarith)]
  have h3 : 2*u^2*mass u 1 ≤ m*(m+1)+2*(r-1)*u^2 := by
    have he : 2*u^2*mass u 1 = n*(2*u-n-1) := by
      simp only [mass,div_one,one_mul]
      change 2*u^2*((n*u-n*(n+1)/2)/u^2) = _
      field_simp; ring
    rw [he]
    have hx : 0 ≤ (n-m)*(n-m-1) := by
      rcases (Nat.floor_mono (div_le_self hu0.le hr.le)).eq_or_lt with h|h
      · have eq : m=n := by unfold m n; exact_mod_cast h
        rw [eq,sub_self,zero_mul]
      have hg : m+1 ≤ n := by unfold m n; exact_mod_cast Nat.succ_le_of_lt h
      exact mul_nonneg (by linarith) (by linarith)
    linarith only [hx,mul_le_mul_of_nonneg_left h1 hn0,
      mul_le_mul_of_nonneg_right hn (mul_nonneg hu0.le (sub_nonneg.mpr hr.le))]
  change _ ≤ m*(m+1)
  linarith only [h2,h3,mul_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg u)]

theorem late_tilt (hr : 1 < r) (hw : 2*r ≤ u) :
    1/12 - (r-1)/2 ≤ tilt u r := by
  have h := mass_gap hr (by linarith : r ≤ u)
  rw [mul_assoc] at h
  have h1 := mul_le_mul_of_nonneg_left (late_slope hr hw) (sub_nonneg.mpr hr.le)
  have hu0 : 0 < u := by linarith
  rw [tilt,le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hr))]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu0)
  linarith only [mul_le_mul_of_nonneg_left (h1.trans h) (sub_nonneg.mpr hr.le)]

end Delay.Profile

namespace Delay.Profile
variable {u r η : ℝ}

/-- A near-minimal tilt forces both a small displacement in q units and
a small positive displacement in gap units. -/
theorem rigidity (hr : 1 < r) (hu : r ≤ u) (hd : r-1 < η) (he : η ≤ 1/100)
    (ht : tilt u r < 1/16+η) :
    |u-2| < 42*η ∧ excess u r < 42*η := by
  have hw : u < 2*r := by
    by_contra! h
    linarith only [late_tilt hr h,ht,hd,he]
  have hu3 : u < 3 := by linarith
  have hu0 : 0 < u := by linarith
  have hη : 0 < η := by linarith
  rw [early_tilt hr hu hw hu3,div_lt_iff₀ (by positivity)] at ht
  have hs : u^2 < 4+10*η := by
    linarith only [mul_lt_mul_of_pos_right (show u-2 < 2*η by linarith)
      (show 0 < u+2 by positivity),mul_lt_mul_of_pos_left hu3 hη]
  have hs' := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hu3 hu0.le (by decide : (2:ℕ) ≠ 0)) hη
  have h0 := excess_nn hr u
  have h1 := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 3-r by linarith) h0
  rw [abs_lt]
  constructor
  · constructor <;> linarith
  · linarith

end Delay.Profile
