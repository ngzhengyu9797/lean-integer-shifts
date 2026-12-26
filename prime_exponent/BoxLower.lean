import TiltBox
open Real Filter Topology
noncomputable section
namespace Delay.Observation
open SharpSum
variable {a H : ℕ → ℕ} {u b s t ε : ℝ} {k L : ℕ}

lemma zero_mass (hL : 0 < L) : massExp k L 0 0 = 1 := by
  have he : weight k L 0 0 = fun _ => 1 := by funext v; simp [weight]
  rw [massExp,he,E_const hL]

/-- At tilt (b,-b), the limiting gradient is (u*b,-u*b).
Each of the four sides loses 3s²/4 in its limiting exponent. -/
theorem box_lower (r : Regime a) (hh : Fits a H) (hl : MomentLimit a H u)
    (hb : 0 < b) (hs : 0 < s) (ht : u*b^2+2*b*s < t) :
    ∀ᶠ i in atTop, exp (-t*decayScale (a i)) ≤ boxProb (a i) (H (a i)) (u*b) s := by
  have h1 := side_small r hh hl (b:=b) (x:=b+s) (y:=-b) (c:=s*(u*b)+s^2)
    (by unfold limitForm; linarith only [sq_pos_of_pos hs])
  have h2 := side_small r hh hl (b:=b) (x:=b-s) (y:=-b) (c:=-s*(u*b)+s^2)
    (by unfold limitForm; linarith only [sq_pos_of_pos hs])
  have h3 := side_small r hh hl (b:=b) (x:=b) (y:=-b+s) (c:=-s*(u*b)+s^2)
    (by unfold limitForm; linarith only [sq_pos_of_pos hs])
  have h4 := side_small r hh hl (b:=b) (x:=b) (y:=-b-s) (c:=s*(u*b)+s^2)
    (by unfold limitForm; linarith only [sq_pos_of_pos hs])
  have h0 := side_small r hh hl (b:=b) (x:=0) (y:=0) (c:=t-2*b*(u*b+s))
    (by unfold limitForm; linarith only [ht])
  filter_upwards [hh,h0,h1,h2,h3,h4] with i hL h0 h1 h2 h3 h4
  have hp := (second_spec (a i)).1.1.pos.trans_le hL
  rw [cost,zero_mass hp,mul_one,show -decayScale (a i)*(t-2*b*(u*b+s)) =
    decayScale (a i)*(2*b*(u*b+s)) + -t*decayScale (a i) by ring,exp_add] at h0
  apply le_of_mul_le_mul_left _ (exp_pos (decayScale (a i)*(2*b*(u*b+s))))
  linarith only [h0,h1,h2,h3,h4,exp_mean_pos (k:=a i) hp b (-b),tilted_box (a i) (H (a i)) hb (u*b) hs]

lemma choose_box (hu : 0 < u) (he : 0 < ε) :
    ∃ b s : ℝ, 0 < b ∧ 0 < s ∧ u/2 < u*b-s ∧ u*b^2+2*b*s < u/4+ε := by
  let f (x : ℝ) := u*(1/2+x)^2+2*(1/2+x)*(u*x/2)
  have ht : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (u/4)) := by
    have hc : Continuous f := by unfold f; fun_prop
    rw [show u/4=f 0 by unfold f; ring]
    exact hc.continuousWithinAt
  obtain ⟨x,hx,hfx⟩ := (Filter.Eventually.and (show ∀ᶠ x : ℝ in 𝓝[>] 0, 0<x from self_mem_nhdsWithin)
    (ht.eventually (Iio_mem_nhds (show u/4 < u/4 + ε by linarith)))).exists
  exact ⟨1/2+x,u*x/2,by positivity,by positivity,by linarith only [mul_pos hu hx],hfx⟩

theorem delay_lower (r : Regime a) (hh : Fits a H) (hl : MomentLimit a H u)
    (ht : Thresholds a H (u/2)) (hu : 0 < u) (he : 0 < ε) :
    ∀ᶠ i in atTop, exp (-(u/4+ε)*decayScale (a i)) ≤ primeMean (a i) (H (a i)) := by
  obtain ⟨b,s,hb,hs,hm,hc⟩ := choose_box hu he
  filter_upwards [box_lower r hh hl hb hs hc,box_delay r hh ht hm] with i h1 h2
  exact h1.trans h2

end Delay.Observation
