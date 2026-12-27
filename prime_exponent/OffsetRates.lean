import OffsetLower
open Real Filter Topology
noncomputable section
namespace Delay.Observation
open SharpSum
variable {a H : ℕ → ℕ} {x : ℝ}

theorem profile_cases (x : ℝ) :
    (x ≤ 0 → profileRate x = 1/16) ∧
    (0 ≤ x → x ≤ 2 → profileRate x = (1+x)^2/16) ∧
    (2 ≤ x → profileRate x = 9/16) := by
  unfold profileRate stretch
  refine ⟨fun h => ?_,fun h1 h2 => ?_,fun h => ?_⟩
  · rw [max_eq_right h]; norm_num
  · rw [max_eq_left h1,min_eq_left h2]
  · rw [max_eq_left (by linarith : 0 ≤ x),min_eq_right h]; norm_num

/-- The displacement may converge to any real value. In particular,
integer rounding does not require a restriction to rational displacements. -/
theorem offset_rate (r : Regime a)
    (hx : Tendsto (fun i => offset (a i) (H (a i))) atTop (𝓝 x)) :
    Tendsto (fun i => -log (primeMean (a i) (H (a i))) / decayScale (a i))
      atTop (𝓝 (profileRate x)) := by
  have hu := (r.delta_zero.mul hx).const_add 2
  rw [zero_mul,add_zero] at hu
  have hz := ((hx.max (tendsto_const_nhds (x:=(0:ℝ)))).min
    (tendsto_const_nhds (x:=(2:ℝ)))).const_add 1
  exact band_rate r (H:=H) (z:=stretch x)
    (hu.congr' (Eventually.of_forall fun _ => (offset_identity _ _).symm)) hz

def floorLength (x : ℝ) (k : ℕ) :=
  ⌊2*(leastPrime k:ℝ) + x*((secondPrime k:ℝ)-leastPrime k)⌋₊

lemma gap_ge_quota (k : ℕ) : (quota k:ℝ) ≤ (secondPrime k:ℝ)-leastPrime k := by
  have h := step_lower k
  unfold gapSteps at h
  rw [one_le_div (by positivity)] at h
  unfold quota
  linarith [Nat.cast_nonneg (α:=ℝ) (2^k)]

lemma floor_offset (r : Regime a) (x : ℝ) :
    Tendsto (fun i => offset (a i) (floorLength x (a i))) atTop (𝓝 x) := by
  have ht := r.inv_quota.const_sub x
  rw [sub_zero] at ht
  have hv := r.delta_zero.mul_const x
  rw [zero_mul] at hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards with i
    have hn : (0:ℝ) < quota (a i) := by unfold quota; positivity
    have hg := gap_ge_quota (a i)
    have hp := hn.trans_le hg
    have h := Nat.lt_floor_add_one (2*(leastPrime (a i):ℝ) +
      x*((secondPrime (a i):ℝ)-leastPrime (a i)))
    apply le_trans (sub_le_sub_left (one_div_le_one_div_of_le hn hg) x)
    rw [offset,le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    unfold floorLength
    linarith only [h]
  filter_upwards [hv.eventually (Ioi_mem_nhds (by norm_num : (-2:ℝ) < 0))] with i h
  have hq : (0:ℝ) < leastPrime (a i) := by exact_mod_cast (least_spec (a i)).1.pos
  have hp := lt_of_lt_of_le (by unfold quota; positivity : (0:ℝ) < quota (a i))
    (gap_ge_quota (a i))
  have hx : -2 < primeGap (a i)*x := h
  have he := mul_lt_mul_of_pos_right hx hq
  unfold primeGap relGap at he
  rw [mul_right_comm,sub_mul,div_mul_cancel₀ _ hq.ne'] at he
  rw [offset,div_le_iff₀ hp,sub_le_iff_le_add',floorLength]
  exact Nat.floor_le (by linarith only [he])

/-- The exact rate for the floor convention, for every fixed x. -/
theorem fixed_displacement (r : Regime a) (x : ℝ) :
    Tendsto (fun i => -log (primeMean (a i) (floorLength x (a i))) / decayScale (a i))
      atTop (𝓝 ((1+min (max x 0) 2)^2/16)) :=
  offset_rate r (H:=floorLength x) (floor_offset r x)

theorem sum_rate (r : Regime a) :
    Tendsto (fun i => -log (primeMean (a i) (leastPrime (a i)+secondPrime (a i))) /
      decayScale (a i)) atTop (𝓝 (1/4)) := by
  rw [show (1:ℝ)/4 = profileRate 1 by norm_num [profileRate,stretch]]
  apply offset_rate r (H:=fun k => leastPrime k+secondPrime k)
  apply tendsto_const_nhds.congr'
  filter_upwards with i
  have hp := lt_of_lt_of_le (by unfold quota; positivity : (0:ℝ) < quota (a i))
    (gap_ge_quota (a i))
  rw [offset,Nat.cast_add,show (leastPrime (a i):ℝ)+secondPrime (a i)-2*leastPrime (a i)
    = (secondPrime (a i):ℝ)-leastPrime (a i) by ring,div_self hp.ne']

end Delay.Observation

#print axioms Delay.Observation.clipped_gap
#print axioms Delay.Observation.mass_difference
#print axioms Delay.Joint.Model.free_log
#print axioms Delay.Joint.Model.free_exponent
#print axioms Delay.Joint.Model.free_bound
#print axioms Delay.Observation.Band.gain
#print axioms Delay.Observation.Band.local_bound
#print axioms Delay.Observation.beta_limit
#print axioms Delay.Observation.coeff_limit
#print axioms Delay.Observation.offset_upper
#print axioms Delay.Observation.Band.collisions
#print axioms Delay.Observation.offset_moments
#print axioms Delay.Observation.scaled_box
#print axioms Delay.Observation.offset_lower
#print axioms Delay.Observation.band_rate
#print axioms Delay.Observation.profile_cases
#print axioms Delay.Observation.offset_rate
#print axioms Delay.Observation.floor_offset
#print axioms Delay.Observation.fixed_displacement
#print axioms Delay.Observation.sum_rate
