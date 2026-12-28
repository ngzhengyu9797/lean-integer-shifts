import SecondCore
open Real Filter Topology
noncomputable section
namespace Delay.Observation.SecondOrder
open Endpoint SharpSum Prefactor
variable {k N H q d j : ℕ} {a : ℕ → ℕ} {x y z u r b c δ w : ℝ}

/-- Logarithmic error in the relative estimate at p+1. -/
def residual (k : ℕ) := log (primeMean k (size k)/approximation k)

lemma residual_limit (r : Regime a) :
    Tendsto (fun i => residual (a i)) atTop (𝓝 0) := by
  have ht := (saddle_prefactor r).log one_ne_zero
  rw [log_one] at ht
  exact ht

lemma decomposition (hp : 0 < primeMean k (size k)) :
    log (primeMean k (size k)) + width k =
      residual k + 2*log (density k) + remainder k + 2*decayScale k := by
  have hc : 0 < Prefactor.core k := exp_pos _
  rw [residual,log_div hp.ne' (Prefactor.positive k).ne',approximation,
    log_mul (pow_ne_zero _ (density_pos k).ne') hc.ne',log_pow,Nat.cast_ofNat,remainder]
  ring

/-- Second-order correction to the logarithm of the all-prime mean. -/
theorem second_order (r : Regime a) :
    Tendsto (fun i => (log (primeMean (a i) (secondPrime (a i)+1)) + width (a i)) /
      decayScale (a i)) atTop (𝓝 2) := by
  have ht := ((((residual_limit r).div_atTop r.scale_grows).add
    ((density_cost r).const_mul 2)).add (scaled_core r)).add_const 2
  rw [mul_zero,add_zero,add_zero,zero_add] at ht
  apply ht.congr'
  filter_upwards [Prefactor.negligible r] with i hi
  let k := a i
  change residual k/decayScale k + 2*(log (density k)/decayScale k) +
    remainder k/decayScale k + 2 = (log (primeMean k (size k)) + width k)/decayScale k
  rw [decomposition hi.1]
  have := SharpSum.scale_pos k
  field_simp
  ring

/-- The leading exponential alone underestimates the delay by an unbounded factor. -/
theorem leading_ratio (r : Regime a) :
    Tendsto (fun i => primeMean (a i) (secondPrime (a i)+1)/exp (-width (a i)))
      atTop atTop := by
  have ht : Tendsto (fun i => log (primeMean (a i) (size (a i)))+width (a i))
      atTop atTop := by
    apply tendsto_atTop_mono' _ _ r.scale_grows
    filter_upwards [(second_order r).eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)<2))]
      with i hi
    exact (one_lt_div (SharpSum.scale_pos _)).mp hi |>.le
  apply (tendsto_exp_atTop.comp ht).congr'
  filter_upwards [Prefactor.negligible r] with i hi
  rw [Function.comp_apply,exp_add,exp_log hi.1,exp_neg,div_inv_eq_mul]
  rfl

end Delay.Observation.SecondOrder
