import LongMoments
open Real Filter Topology
noncomputable section
namespace Delay.Observation
open Profile SharpSum
variable {a H : ℕ → ℕ} {ε : ℝ}

namespace Long
variable (h : Long a H)
include h

theorem upper (he : 0 < ε) :
    ∀ᶠ i in atTop, primeMean (a i) (H (a i)) ≤
      exp (-(1/8-ε)*decayScale (a i)) := by
  let η := min (ε/2) (1/16)
  have hη : 0 < η := by unfold η; positivity
  have hb : 0 ≤ 1/8-η := by linarith only [show η ≤ 1/16 from min_le_right _ _]
  have hb' : 1/8-η < 1/8 := sub_lt_self _ hη
  filter_upwards [h.fits,h.tilt_lim.eventually (Ioi_mem_nhds hb'),
    profile_upper h.regime (half_pos he) hb hb'.le] with i hi ht hu
  have hN : 2^(a i) ≤ H (a i) := by
    have := split_big (second_spec (a i)).1
    omega
  apply (hu _ hN (fun _ => le_of_lt ht)).trans
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (SharpSum.scale_pos _).le
  linarith only [show η ≤ ε/2 from min_le_left _ _]

theorem lower (he : 0 < ε) :
    ∀ᶠ i in atTop, exp (-(1/8+ε)*decayScale (a i)) ≤
      primeMean (a i) (H (a i)) := by
  have ht := delay_lower h.regime h.fits h.moments.1
    (by rw [show (1:ℝ)/2/2=1/4 by norm_num]; exact h.moments.2) (by norm_num) he
  rw [show (1:ℝ)/2/4=1/8 by norm_num] at ht
  exact ht

theorem sandwich (he : 0 < ε) :
    ∀ᶠ i in atTop, exp (-(1/8+ε)*decayScale (a i)) ≤ primeMean (a i) (H (a i)) ∧
      primeMean (a i) (H (a i)) ≤ exp (-(1/8-ε)*decayScale (a i)) :=
  (h.lower he).and (h.upper he)

theorem rate :
    Tendsto (fun i => -log (primeMean (a i) (H (a i))) / decayScale (a i))
      atTop (𝓝 (1/8)) :=
  rate_squeeze (fun i => SharpSum.scale_pos (a i)) (fun _ he => h.sandwich he)

end Long

/-- For H/q tending to infinity the normalized log rate is always 1/8.
No upper growth bound, divisibility or additional relation to p-q is needed. -/
theorem unbounded_interval (r : Regime a)
    (hu : Tendsto (fun i => (H (a i):ℝ)/leastPrime (a i)) atTop atTop) :
    Tendsto (fun i => -log (primeMean (a i) (H (a i))) / decayScale (a i))
      atTop (𝓝 (1/8)) :=
  (show Long a H from ⟨r,hu⟩).rate

end Delay.Observation
