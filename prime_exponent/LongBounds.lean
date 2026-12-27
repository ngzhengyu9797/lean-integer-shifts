import LongProfile
open Real Filter Topology
noncomputable section
namespace Delay.Observation
open Profile SharpSum

lemma mass_sandwich {u : ℝ} (hu : 1 ≤ u) :
    1/2-1/u ≤ mass u 1 ∧ mass u 1 ≤ 1/2 := by
  have hu0 : 0 < u := by linarith
  let n : ℝ := ⌊u⌋₊
  have hl : n ≤ u := Nat.floor_le hu0.le
  have hh : u < n+1 := Nat.lt_floor_add_one _
  have hn : 0 ≤ n := by unfold n; positivity
  have hs : (u-n)^2 ≤ 1 := by nlinarith
  have he : 2*u^2*mass u 1 = u^2-(u-n)^2-n := by
    simp only [mass,div_one,one_mul]
    change 2*u^2*((n*u-n*(n+1)/2)/u^2) = _
    field_simp
    ring
  have hf : 1/u*u^2 = u := by field_simp
  constructor <;> apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu0)
  · linarith only [hs,he,hf,hu,hl]
  · linarith only [he,sq_nonneg (u-n),hn]

/-- The simultaneous collision term vanishes for every long interval.
Below pq only identical draws match. Beyond pq use the residue class bound. -/
lemma both_bound {k L : ℕ} (hL : 0 < L) :
    0 ≤ bothC k L ∧ bothC k L ≤ 1/lengthRatio k L + 2/(secondPrime k:ℝ) := by
  have hq := (least_spec k).1.pos
  have hp := (second_spec k).1.1.pos
  have hm := Nat.mul_pos hq hp
  rcases le_total L (leastPrime k * secondPrime k) with hl|hl
  · rw [bothC,col_large hL hl,lengthRatio]
    constructor
    · positivity
    exact le_add_of_le_of_nonneg (by field_simp; exact le_rfl) (by positivity)
  let c : Joint.Model := ⟨L,leastPrime k*secondPrime k,leastPrime k*secondPrime k,
    0,0,hm,le_rfl,hl⟩
  have h1 : 1/(L:ℝ) ≤ col L (leastPrime k * secondPrime k) := c.diagonal _
  have h2 : col L (leastPrime k * secondPrime k) ≤
      2/(↑(leastPrime k * secondPrime k:ℕ):ℝ) := c.collision_upper
  push_cast at h2
  unfold bothC
  constructor
  · exact mul_nonneg (by positivity) ((by positivity : (0:ℝ) ≤ 1/L).trans h1)
  apply le_add_of_nonneg_of_le (by unfold lengthRatio; positivity)
  apply (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans_eq
  field_simp

variable {a H : ℕ → ℕ}

structure Long (a H : ℕ → ℕ) : Prop where
  regime : Regime a
  grow : Tendsto (fun i => lengthRatio (a i) (H (a i))) atTop atTop

namespace Long
variable (h : Long a H)
include h

lemma fits : Fits a H := by
  filter_upwards [h.grow.eventually (eventually_ge_atTop 2),h.regime.fits_short] with i hi hp
  have hq := (least_spec (a i)).1.pos
  have hu : 2 ≤ lengthRatio (a i) (H (a i)) := hi
  rw [lengthRatio,le_div_iff₀ (by positivity)] at hu
  exact hp.trans (by unfold shortLength; exact_mod_cast hu)

lemma inv_length : Tendsto (fun i => 1/lengthRatio (a i) (H (a i))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop h.grow

lemma mass_lim : Tendsto (fun i => mass (lengthRatio (a i) (H (a i))) 1) atTop (𝓝 (1/2)) := by
  have hl := h.inv_length.const_sub (1/2)
  rw [sub_zero] at hl
  have hb := (h.grow.eventually (eventually_ge_atTop 1)).mono fun _ hw => mass_sandwich hw
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (hb.mono fun _ hx => hx.1) (hb.mono fun _ hx => hx.2)

lemma contrast_lim :
    Tendsto (fun i => contrast (lengthRatio (a i) (H (a i))) (primeRatio (a i)))
      atTop (𝓝 1) := by
  have hr : Tendsto (fun i => primeRatio (a i)) atTop (𝓝 1) := h.regime.ratio
  have hl := ((tendsto_const_nhds (x:=(1:ℝ))).div (hr.pow 2) (by norm_num)).sub h.inv_length
  have hu := h.inv_length.const_add 1
  rw [one_pow,div_one,sub_zero] at hl
  rw [add_zero] at hu
  have hb := h.fits.mono fun i hx => contrast_bounds (ratio_gt (a i))
    (show primeRatio (a i) ≤ lengthRatio (a i) (H (a i)) from
      div_le_div_of_nonneg_right (by exact_mod_cast hx) (by positivity))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hb.mono fun _ hx => hx.1) (hb.mono fun _ hx => hx.2)

lemma tilt_lim :
    Tendsto (fun i => tilt (lengthRatio (a i) (H (a i))) (primeRatio (a i)))
      atTop (𝓝 (1/8)) := by
  have ht := (h.contrast_lim.div_const 4).sub (h.mass_lim.div_const 4)
  rw [show (1:ℝ)/4-(1/2)/4 = 1/8 by norm_num] at ht
  exact ht.congr' (Eventually.of_forall fun _ => (tilt_contrast (ratio_gt _) _).symm)

end Long
end Delay.Observation
