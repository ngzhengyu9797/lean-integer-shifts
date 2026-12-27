import RatioMoments
open Real Filter Topology
noncomputable section
namespace Delay.Observation.Ratio
open SharpSum
variable {a H : ℕ → ℕ} {n : ℕ} {u z b s x y c t ε : ℝ}

namespace Limits
variable (h : Limits a H n u z)
include h

lemma side_small
    (hd : form n u x y - c < form n u b (-b)) :
    ∀ᶠ i in atTop, cost (a i) (H (a i)) x y c ≤ massExp (a i) (H (a i)) b (-b) / 6 := by
  have hz : Tendsto (fun i => log 6 / decayScale (a i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h.regime.scale_grows
  have he := (((h.moments x y).sub_const c).add hz).eventually_lt (h.moments b (-b)) (by simpa using hd)
  filter_upwards [he,h.fits] with i hi hL
  have hp := (second_spec (a i)).1.1.pos.trans_le hL
  unfold cost
  rw [logRate_exact hp x y,logRate_exact hp b (-b),le_div_iff₀ (by norm_num)]
  conv_lhs => rhs; rw [← exp_log (by norm_num : (0:ℝ) < 6)]
  rw [← exp_add,← exp_add,exp_le_exp]
  have hg := SharpSum.scale_pos (a i)
  have h := mul_le_mul_of_nonneg_left hi.le hg.le
  rw [mul_add,mul_div_cancel₀ _ hg.ne'] at h
  linarith only [h]

theorem box_bound
    (hb : 0 < b) (hs : 0 < s) (ht : volume n u*b^2+2*b*s < t) :
    ∀ᶠ i in atTop, exp (-t*decayScale (a i)) ≤ boxProb (a i) (H (a i)) (volume n u*b) s := by
  have h1 := h.side_small (b:=b) (x:=b+s) (y:=-b) (c:=s*(volume n u*b)+s^2)
    (by unfold form; linarith only [mul_lt_mul_of_pos_right h.variance_lt (sq_pos_of_pos hs)])
  have h2 := h.side_small (b:=b) (x:=b-s) (y:=-b) (c:=-s*(volume n u*b)+s^2)
    (by unfold form; linarith only [mul_lt_mul_of_pos_right h.variance_lt (sq_pos_of_pos hs)])
  have h3 := h.side_small (b:=b) (x:=b) (y:=-b+s) (c:=-s*(volume n u*b)+s^2)
    (by unfold form; linarith only [mul_lt_mul_of_pos_right h.variance_lt (sq_pos_of_pos hs)])
  have h4 := h.side_small (b:=b) (x:=b) (y:=-b-s) (c:=s*(volume n u*b)+s^2)
    (by unfold form; linarith only [mul_lt_mul_of_pos_right h.variance_lt (sq_pos_of_pos hs)])
  have h0 := h.side_small (b:=b) (x:=0) (y:=0) (c:=t-2*b*(volume n u*b+s))
    (by unfold form; linarith only [ht])
  filter_upwards [h.fits,h0,h1,h2,h3,h4] with i hL h0 h1 h2 h3 h4
  have hp := (second_spec (a i)).1.1.pos.trans_le hL
  rw [cost,zero_mass hp,mul_one,show -decayScale (a i)*(t-2*b*(volume n u*b+s)) =
    decayScale (a i)*(2*b*(volume n u*b+s)) + -t*decayScale (a i) by ring,exp_add] at h0
  apply le_of_mul_le_mul_left _ (exp_pos (decayScale (a i)*(2*b*(volume n u*b+s))))
  linarith only [h0,h1,h2,h3,h4,exp_mean_pos (k:=a i) hp b (-b),tilted_box (a i) (H (a i)) hb (volume n u*b) hs]

lemma select_box (he : 0 < ε) :
    ∃ b s : ℝ, 0 < b ∧ 0 < s ∧ volume n u*mult n u z/2 < volume n u*b-s ∧
      volume n u*b^2+2*b*s < exponent n u z+ε := by
  let m := mult n u z
  have hm : 0 < m := h.mult_pos
  obtain ⟨b,s,hb,hs,hgap,hc⟩ := choose_box h.cell.bounds.1 (show 0 < ε/m^2 by positivity)
  refine ⟨m*b,m*s,by positivity,by positivity,?_,?_⟩
  · change volume n u*m/2 < _
    linarith only [mul_lt_mul_of_pos_left hgap hm]
  have hh := mul_lt_mul_of_pos_left hc (sq_pos_of_pos hm)
  rw [mul_add,mul_add,mul_div_cancel₀ _ (sq_pos_of_pos hm).ne'] at hh
  rw [h.exponent_id]
  change _ < volume n u/4*m^2+ε
  linarith only [hh]

theorem lower (he : 0 < ε) :
    ∀ᶠ i in atTop, exp (-(exponent n u z+ε)*decayScale (a i)) ≤
      primeMean (a i) (H (a i)) := by
  obtain ⟨b,s,hb,hs,hm,hc⟩ := h.select_box he
  filter_upwards [h.box_bound hb hs hc,box_delay h.regime h.fits h.thresholds hm]
    with i hlo hhi
  exact hlo.trans hhi

theorem rate :
    Tendsto (fun i => -log (primeMean (a i) (H (a i))) / decayScale (a i))
      atTop (𝓝 (exponent n u z)) := by
  apply rate_squeeze (fun i => SharpSum.scale_pos (a i))
  intro ε he
  exact (h.lower he).and (h.upper he)

end Limits
end Delay.Observation.Ratio
