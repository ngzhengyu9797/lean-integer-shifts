import RelativeGap
import IntervalCost
open Finset Real
noncomputable section
namespace Delay.Joint.Model
open Delay.Relative Delay.Profile
variable (c : Model) {p : ℕ}

lemma collision_law (p : ℕ) : c.collision p = law c.H p (fun x => x) := rfl

lemma collision_anti {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hn : n ≤ c.H) :
    c.collision n ≤ c.collision m :=
  law_order hm hmn hn (f:=fun x => x) (fun _ _ _ h _ _ => h)

lemma collision_upper : c.collision c.q ≤ 2/(c.q:ℝ) := by
  apply le_trans _ (av_const c.pos _).le
  exact av_mono fun i _ => wupper c.hq (c.hd.trans c.hh) (Nat.mod_lt i c.hq)

/-- Identical integers always match, even for moduli exceeding H. -/
lemma diagonal (m : ℕ) : 1/(c.H:ℝ) ≤ c.collision m := by
  apply le_trans (av_const c.pos _).symm.le
  apply av_mono
  intro i hi
  unfold av
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := single_le_sum (f:=fun j => ind (j%m=i%m))
    (fun j _ => ind_nn _) (mem_range.mpr hi)
  simpa [ind] using h

lemma collision_multiple (hp : 0 < p) (hh : p ≤ c.H) (h : p ∣ c.H) :
    c.collision p = 1/(p:ℝ) := by
  have hH := c.pos
  have he : (↑(c.H/p):ℝ) * p = c.H := by exact_mod_cast Nat.div_mul_cancel h
  rw [collision_law,law_formula hp hh,Nat.mod_eq_zero_of_dvd h]
  simp only [Nat.cast_zero,zero_mul,add_zero]
  rw [div_eq_div_iff (by positivity) (by positivity),one_mul,he]

/-- The interval profile is half the off-diagonal collision probability
after scaling by the first modulus. -/
theorem collision_profile (hp : 0 < p) (hh : p ≤ c.H) :
    c.collision p = 1/(c.H:ℝ) + (2/(c.q:ℝ))*mass (c.H/c.q) (p/c.q) := by
  have hH := c.pos
  have hq := c.hq
  have he : (↑(c.H%p):ℝ) = (c.H:ℝ) - p * (↑(c.H/p):ℝ) := by
    apply eq_sub_of_add_eq
    exact_mod_cast Nat.mod_add_div c.H p
  have hx : (c.H:ℝ)/c.q / (p/c.q) = (c.H:ℝ)/p := by field_simp
  rw [collision_law,law_formula hp hh,mass]
  have hf : ⌊(c.H:ℝ)/p⌋₊ = c.H/p := by
    apply (Nat.floor_eq_iff (by positivity : 0 ≤ (c.H:ℝ)/p)).mpr
    rw [le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    constructor
    · exact_mod_cast Nat.div_mul_le_self c.H p
    · have h : c.H < (c.H/p+1)*p := by
        rw [add_mul,one_mul,mul_comm (c.H/p)]
        have := Nat.mod_add_div c.H p
        have := Nat.mod_lt c.H hp
        omega
      exact_mod_cast h
  simp only [hx,hf,he]
  field_simp
  ring

def gapRatio (p : ℕ) := (p:ℝ)/c.q - 1

lemma gap_pos (hp : c.q < p) : 0 < c.gapRatio p := by
  have hq := c.hq
  exact sub_pos.mpr ((one_lt_div (by positivity : 0 < (c.q:ℝ))).mpr (by exact_mod_cast hp))

/-- A lower bound on the gain per draw-pair before the finite sampling errors. -/
def gainAt (p : ℕ) :=
  c.gapRatio p/2 * (c.collision c.q - c.collision c.d) -
  (c.gapRatio p/2)^2 * (c.collision c.q - 1/(c.H:ℝ))

lemma gain_ge (hp : c.q < p) (hd : p ≤ c.d) :
    c.gapRatio p/2 * (c.collision c.q - c.collision p) -
    (c.gapRatio p/2)^2 * (c.collision c.q - 1/(c.H:ℝ)) ≤ c.gainAt p := by
  unfold gainAt
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (c.collision_anti (c.hq.trans hp) hd c.hh) _)
    (div_nonneg (c.gap_pos hp).le (by norm_num))) le_rfl

theorem interval_gain (hp : c.q < p) (hd : p ≤ c.d) :
    2/(c.q:ℝ) * c.gapRatio p^2 * (1/16 - c.gapRatio p/2) ≤ c.gainAt p := by
  have hq := c.hq
  have hpH := hd.trans c.hh
  have hr := (one_lt_div (by positivity : 0 < (c.q:ℝ))).mpr
    (by exact_mod_cast hp : (c.q:ℝ) < p)
  have hu : (p:ℝ)/c.q ≤ c.H/c.q := by gcongr
  have ht := mul_le_mul_of_nonneg_left (Delay.Profile.tilt_floor hr hu)
    (show (0:ℝ) ≤ 2/c.q by positivity)
  apply le_trans _ (c.gain_ge hp hd)
  rw [c.collision_profile hq (c.hd.trans c.hh),c.collision_profile (hq.trans hp) hpH,
    div_self (by positivity : (c.q:ℝ) ≠ 0)]
  unfold gapRatio
  linarith only [ht]

/-- For a common multiple of both moduli the stronger coefficient is 1/8. -/
theorem multiple_gain (hp : c.q < p) (hd : p ≤ c.d)
    (hqH : c.q ∣ c.H) (hpH : p ∣ c.H) :
    2/(c.q:ℝ) * c.gapRatio p^2 * (1/8 - c.gapRatio p/2) ≤ c.gainAt p := by
  have hq := c.hq
  have hp0 := hq.trans hp
  have hx := c.gap_pos hp
  let x := c.gapRatio p
  have he : 1/(c.q:ℝ) - 1/p = x/(1+x) * (1/c.q) := by
    have h : 1+x = (p:ℝ)/c.q := by unfold x gapRatio; ring
    rw [h]
    unfold x gapRatio
    field_simp
  have hl : x-x^2 ≤ x/(1+x) := by
    rw [le_div_iff₀ (by change 0 < 1+c.gapRatio p; positivity)]
    linarith only [show 0 ≤ x^3 by unfold x; positivity]
  apply le_trans _ (c.gain_ge hp hd)
  rw [c.collision_multiple hq (c.hd.trans c.hh) hqH,
      c.collision_multiple hp0 (hd.trans c.hh) hpH,he]
  change 2/(c.q:ℝ)*x^2*(1/8-x/2) ≤ x/2*(x/(1+x)*(1/c.q)) - (x/2)^2*(1/c.q-1/c.H)
  have hx0 : 0 < x := hx
  have h := mul_le_mul_of_nonneg_right hl (show 0 ≤ x/c.q by positivity)
  have h1 : 0 ≤ x^3/c.q := by positivity
  have h2 : 0 ≤ x^2/c.H := by positivity
  simp only [div_eq_mul_inv] at h h1 h2 ⊢
  linarith only [h,h1,h2]

end Delay.Joint.Model
