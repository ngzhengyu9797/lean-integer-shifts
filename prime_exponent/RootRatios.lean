import RootPairs
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}


lemma transfer (h : Regime a) (hp : Fits a L) (hu : 0 < u) (hz : 0 < z)
    (hf : Tendsto (fun i => firstMass (a i) (L (a i))) atTop (𝓝 u))
    (hs : Tendsto (fun i => slopeAt (a i) (L (a i))) atTop (𝓝 z))
    (hr : Tendsto (fun i => -log (primeMean (a i) (L (a i))) / decayScale (a i))
      atTop (𝓝 (z^2/(4*u)))) :
    Tendsto (fun i => pairRate (a i) (L (a i))) atTop (𝓝 1) := by
  have hn : Tendsto (fun i => nextMass (a i) (L (a i))) atTop (𝓝 u) := by
    have ht := hf.sub (hs.mul h.delta_zero)
    rw [mul_zero,sub_zero] at ht
    apply ht.congr'
    filter_upwards with i
    simp only [slopeAt,div_mul_cancel₀ _ (delta_pos _).ne',
      sub_sub_cancel]
  have he : Tendsto (fun i => pairEnergy (a i) (L (a i))/decayScale (a i))
      atTop (𝓝 (z^2/(4*u))) := by
    have ht := (hs.pow 2).div ((hf.sqrt.add hn.sqrt).pow 2) (by positivity)
    rw [← two_mul,mul_pow,sq_sqrt hu.le,show (2:ℝ)^2=4 by norm_num] at ht
    apply ht.congr'
    filter_upwards [hp,h.delta_zero.eventually (Iio_mem_nhds zero_lt_one),
      hf.eventually (Ioi_mem_nhds hu)] with i hi hd ha
    exact (normalized_id hi (le_of_lt hd) ha).symm
  have ht := hr.div he (by positivity)
  rw [div_self (by positivity)] at ht
  apply ht.congr'
  filter_upwards with i
  exact div_div_div_cancel_right₀ (SharpSum.scale_pos (a i)).ne' _ _

lemma long_rate (h : Long a L) :
    Tendsto (fun i => pairRate (a i) (L (a i))) atTop (𝓝 1) := by
  apply transfer h.regime h.fits (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2)
    h.mass_lim
  · apply (h.contrast_lim.div_const 2).congr'
    filter_upwards with i
    unfold Profile.contrast slopeAt firstMass nextMass primeGap relGap primeRatio
    ring
  convert h.rate using 2
  norm_num

lemma cell_rate (h : Ratio.Limits a L n u z) :
    Tendsto (fun i => pairRate (a i) (L (a i))) atTop (𝓝 1) := by
  have hu := h.upos
  have hz := h.zpos
  apply transfer h.regime h.fits h.cell.bounds.1 (by positivity : 0 < z/u^2) h.mass_lim
  · apply (h.weight.div (h.length.pow 2) (by positivity)).congr'
    filter_upwards [h.windows] with i hi
    simp only [Pi.div_apply,slopeAt,firstMass,nextMass,hi.diff]
    have := delta_pos (a i)
    rw [div_right_comm,mul_div_cancel_left₀ _ this.ne']
  rw [show (z/u^2)^2/(4*Ratio.volume n u) = Ratio.exponent n u z by
    rw [Ratio.volume,Ratio.exponent]
    field_simp]
  exact h.rate
end Delay.Observation.RootLaw
