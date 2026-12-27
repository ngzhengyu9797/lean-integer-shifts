import OptimalLengths
open Real Filter Topology
noncomputable section
namespace Delay.Observation
open SharpSum Profile

/-- The increase in the scaled collision gap stops when H reaches 2p. -/
def stretch (x : ℝ) := 1 + min (max x 0) 2
def offset (k L : ℕ) := ((L:ℝ)-2*leastPrime k)/((secondPrime k:ℝ)-leastPrime k)
def slope (k L : ℕ) := stretch (offset k L)
def profileRate (x : ℝ) := (stretch x)^2/16

lemma stretch_range (x : ℝ) : 1 ≤ stretch x ∧ stretch x ≤ 3 := by
  unfold stretch
  constructor
  · exact le_add_of_nonneg_right (le_min (le_max_right _ _) (by norm_num))
  linarith only [min_le_right (max x 0) 2]

lemma slope_pos (k L : ℕ) : 0 < slope k L :=
  zero_lt_one.trans_le (stretch_range _).1

lemma offset_identity (k L : ℕ) :
    lengthRatio k L = 2 + primeGap k * offset k L := by
  have hq := (least_spec k).1.pos
  have hp : (0:ℝ) < (secondPrime k:ℝ)-leastPrime k :=
    sub_pos.mpr (by exact_mod_cast (second_spec k).2.1)
  unfold lengthRatio primeGap relGap offset
  field_simp
  ring

variable {u r x : ℝ}

/-- Exact mass of the second test on both sides of the second breakpoint. -/
lemma second_mass (hr : 1 < r) (hu : r ≤ u) (hu' : u < 3) :
    mass u r = (u-r+max (u-2*r) 0)/u^2 := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 < u := by linarith
  by_cases h : u < 2*r
  · rw [(early_masses hr hu h hu').2,max_eq_right (by linarith : u-2*r ≤ 0),add_zero]
  have e : ⌊u/r⌋₊ = 2 := by
    apply (Nat.floor_eq_iff (by positivity)).mpr
    push_cast
    exact ⟨(le_div_iff₀ hr0).mpr (by linarith),(div_lt_iff₀ hr0).mpr (by linarith)⟩
  simp only [mass,e,max_eq_left (by linarith : 0 ≤ u-2*r)]
  push_cast
  ring

lemma clipped_gap (hr : 1 < r) (hx : u = 2+(r-1)*x) :
    max (u-2) 0 - max (u-2*r) 0 = (r-1) * min (max x 0) 2 := by
  have hd := sub_pos.mpr hr
  rcases le_or_gt x 0 with h|h
  · have ha := mul_nonpos_of_nonneg_of_nonpos hd.le h
    rw [max_eq_right h,min_eq_left (by norm_num : (0:ℝ) ≤ 2),
      max_eq_right (by linarith : u-2 ≤ 0),max_eq_right (by linarith : u-2*r ≤ 0)]
    ring
  have ha := mul_pos hd h
  rw [max_eq_left h.le,max_eq_left (by linarith : 0 ≤ u-2)]
  rcases le_or_gt x 2 with he|he
  · have hb := mul_le_mul_of_nonneg_left he hd.le
    rw [min_eq_left he,max_eq_right (by linarith : u-2*r ≤ 0)]
    linarith
  have hb := mul_lt_mul_of_pos_left he hd
  rw [min_eq_right he.le,max_eq_left (by linarith : 0 ≤ u-2*r)]
  ring

theorem mass_difference (hr : 1 < r) (hu : r ≤ u) (hu' : u < 3)
    (hx : u = 2+(r-1)*x) :
    mass u 1 - mass u r = (r-1)*stretch x/u^2 := by
  rw [first_mass (hr.le.trans hu) hu',second_mass hr hu hu',← sub_div,stretch]
  congr 1
  linarith only [clipped_gap hr hx]

/-- Coefficient for the tilt (p/q-1)*stretch/2. -/
def baseGain (u : ℝ) := 1/(2*u^2) - mass u 1/4

structure Band (k L : ℕ) : Prop where
  fits : secondPrime k ≤ L
  small : lengthRatio k L < 3

variable {a H : ℕ → ℕ} {k L : ℕ}

lemma Band.ratio (h : Band k L) : primeRatio k ≤ lengthRatio k L :=
  div_le_div_of_nonneg_right (by exact_mod_cast h.fits) (by positivity)

lemma Band.diff (h : Band k L) :
    mass (lengthRatio k L) 1 - mass (lengthRatio k L) (primeRatio k) =
      primeGap k*slope k L/(lengthRatio k L)^2 :=
  mass_difference (ratio_gt _) h.ratio h.small (offset_identity k L)

lemma eventually_band (r : Regime a)
    (hu : Tendsto (fun i => lengthRatio (a i) (H (a i))) atTop (𝓝 2)) :
    ∀ᶠ i in atTop, Band (a i) (H (a i)) := by
  filter_upwards [r.ratio.eventually_lt hu (by norm_num),
    hu.eventually (Iio_mem_nhds (by norm_num : (2:ℝ) < 3))] with i hi hj
  have hq := (least_spec (a i)).1.pos
  have h : (secondPrime (a i):ℝ) / leastPrime (a i) <
      (H (a i):ℝ) / leastPrime (a i) := hi
  exact ⟨by exact_mod_cast ((div_lt_div_iff_of_pos_right (by positivity)).mp h).le,hj⟩

end Delay.Observation
