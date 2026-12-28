import SecondRate
open Real Filter Topology
noncomputable section
namespace Delay.Observation.SecondOrder
open Endpoint SharpSum Prefactor
variable {k N H q d j : ℕ} {a : ℕ → ℕ} {x y z u r b c δ w : ℝ}

/-- Keep the endpoint multiplier but truncate the exponent after 2G. -/
def twoTerm (k : ℕ) := density k^2 * exp (-width k+2*decayScale k)

lemma twoTerm_pos (k : ℕ) : 0 < twoTerm k :=
  mul_pos (pow_pos (density_pos k) _) (exp_pos _)

lemma log_ratio (hp : 0 < primeMean k (size k)) :
    log (primeMean k (size k) / twoTerm k) = residual k + remainder k := by
  rw [log_div hp.ne' (twoTerm_pos k).ne',twoTerm,
    log_mul (pow_ne_zero _ (density_pos k).ne') (exp_pos _).ne',log_pow,
    Nat.cast_ofNat,log_exp]
  linarith only [decomposition hp]

lemma small_remainder_iff (r : Regime a) :
    Tendsto (fun i => remainder (a i)) atTop (𝓝 0) ↔
    Tendsto (fun i => primeGap (a i)*decayScale (a i)) atTop (𝓝 0) := by
  have hu := (r.sparse.pow 2).const_mul 3
  norm_num only [zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero] at hu
  constructor
  · intro ht
    have hb := hu.sub ht
    rw [sub_zero] at hb
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    · exact Eventually.of_forall fun _ => (mul_pos (delta_pos _) (SharpSum.scale_pos _)).le
    filter_upwards [room r] with i hi
    exact le_sub_comm.mp (remainder_bounds hi).2
  intro ht
  have hl := ht.const_mul (-59)
  have hb := hu.sub ht
  rw [mul_zero] at hl
  rw [sub_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hb
  · filter_upwards [room r] with i hi
    rw [← mul_assoc]
    exact (remainder_bounds hi).1
  exact (room r).mono fun _ hi => (remainder_bounds hi).2

/-- Exactly when the second-order exponent and endpoint multiplier suffice.
The test makes no assumption that the third scale has a limit. -/
theorem relative_iff (r : Regime a) :
    Tendsto (fun i => primeMean (a i) (secondPrime (a i)+1)/twoTerm (a i))
      atTop (𝓝 1) ↔
    Tendsto (fun i => primeGap (a i)*decayScale (a i)) atTop (𝓝 0) := by
  rw [← small_remainder_iff r]
  constructor
  · intro ht
    have hu := (ht.log one_ne_zero).sub (residual_limit r)
    rw [log_one,sub_zero] at hu
    apply hu.congr'
    filter_upwards [Prefactor.negligible r] with i hi
    change log (primeMean (a i) (size (a i))/twoTerm (a i)) - residual (a i) = _
    rw [log_ratio hi.1,add_sub_cancel_left]
  intro ht
  have hu := (residual_limit r).add ht
  rw [add_zero] at hu
  have hb := (Real.continuous_exp.tendsto _).comp hu
  rw [exp_zero] at hb
  apply hb.congr'
  filter_upwards [Prefactor.negligible r] with i hi
  change exp (residual (a i) + remainder (a i)) = _
  rw [← log_ratio hi.1,exp_log (div_pos hi.1 (twoTerm_pos _))]
  rfl

theorem overestimate (r : Regime a)
    (ht : Tendsto (fun i => primeGap (a i)*decayScale (a i)) atTop atTop) :
    Tendsto (fun i => primeMean (a i) (secondPrime (a i)+1)/twoTerm (a i))
      atTop (𝓝 0) := by
  have hu := (residual_limit r).add ((r.sparse.pow 2).const_mul 3)
  have hb : Tendsto (fun i => residual (a i) + 3*density (a i)^2 -
      primeGap (a i)*decayScale (a i)) atTop atBot := by
    apply tendsto_atBot.mpr
    intro z
    filter_upwards [hu.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)+3*0^2<1)),
      ht.eventually (eventually_ge_atTop (1-z))] with i hi he
    have hh : residual (a i)+3*density (a i)^2 < 1 := hi
    linarith only [hh,he]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_exp_atBot.comp hb)
  · filter_upwards [Prefactor.negligible r] with i hi
    exact (div_pos hi.1 (twoTerm_pos _)).le
  filter_upwards [room r,Prefactor.negligible r] with i hi hp
  apply (log_le_iff_le_exp (div_pos hp.1 (twoTerm_pos _))).mp
  rw [log_ratio hp.1]
  change residual (a i) + remainder (a i) ≤ residual (a i) + 3*density (a i)^2 -
    primeGap (a i)*decayScale (a i)
  linarith only [(remainder_bounds hi).2]

end Delay.Observation.SecondOrder

#print axioms Delay.Observation.SecondOrder.saddle_log
#print axioms Delay.Observation.SecondOrder.log_remainder
#print axioms Delay.Observation.SecondOrder.square_error
#print axioms Delay.Observation.SecondOrder.rounding
#print axioms Delay.Observation.SecondOrder.inverse_square
#print axioms Delay.Observation.SecondOrder.length_bounds
#print axioms Delay.Observation.SecondOrder.root_shift
#print axioms Delay.Observation.SecondOrder.saddle_error
#print axioms Delay.Observation.SecondOrder.expansion
#print axioms Delay.Observation.SecondOrder.gap_id
#print axioms Delay.Observation.SecondOrder.scale_width
#print axioms Delay.Observation.SecondOrder.remainder_bounds
#print axioms Delay.Observation.SecondOrder.scaled_core
#print axioms Delay.Observation.SecondOrder.density_pos
#print axioms Delay.Observation.SecondOrder.density_cost
#print axioms Delay.Observation.SecondOrder.residual_limit
#print axioms Delay.Observation.SecondOrder.decomposition
#print axioms Delay.Observation.SecondOrder.second_order
#print axioms Delay.Observation.SecondOrder.leading_ratio
#print axioms Delay.Observation.SecondOrder.twoTerm_pos
#print axioms Delay.Observation.SecondOrder.log_ratio
#print axioms Delay.Observation.SecondOrder.small_remainder_iff
#print axioms Delay.Observation.SecondOrder.relative_iff
#print axioms Delay.Observation.SecondOrder.overestimate
