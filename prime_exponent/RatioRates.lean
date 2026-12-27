import RatioLaw
open Real Filter Topology
noncomputable section
namespace Delay.Observation.Ratio
open SharpSum
variable {a H : ℕ → ℕ} {n : ℕ} {u x : ℝ}

lemma denominator_pos (g : Cell n u) : 0 < 4*u^2*((n:ℝ)*u-tri n) := by
  have hu := zero_lt_one.trans g.gt
  have he : (n:ℝ)*u-tri n = volume n u*u^2 := by
    rw [volume,div_mul_cancel₀ _ (sq_pos_of_pos hu).ne']
  have hv := g.bounds.1
  rw [he]
  positivity

/-- A limiting log rate exists precisely when the clipped displacement
has a limit. The forward implication follows by recovering the positive
square root from the rate. -/
theorem convergence_iff (r : Regime a) (g : Cell n u)
    (hu : Tendsto (fun i => lengthRatio (a i) (H (a i))) atTop (𝓝 u)) :
    (∃ y : ℝ, Tendsto (fun i => normalizedLog (a i) (H (a i))) atTop (𝓝 y)) ↔
    (∃ c : ℝ, Tendsto (fun i => clip n (displacement (n+1) (a i) (H (a i))))
      atTop (𝓝 c)) := by
  constructor
  · rintro ⟨y,hy⟩
    let D := 4*u^2*((n:ℝ)*u-tri n)
    have hD : 0 < D := denominator_pos g
    have he := hy.sub (tracking r g hu)
    rw [sub_zero] at he
    refine ⟨√(y*D)-tri n,?_⟩
    apply (((he.mul_const D).sqrt).sub_const (tri n)).congr'
    filter_upwards with i
    have hw : 0 ≤ weightAt n (a i) (H (a i)) :=
      (tri_pos g.one).le.trans (weight_bounds _ _ _).1
    rw [sub_sub_cancel,exponent,show 4*u^2*((n:ℝ)*u-tri n) = D by rfl,
      div_mul_cancel₀ _ hD.ne',Real.sqrt_sq hw,weightAt,shift_eq,add_sub_cancel_left]
  rintro ⟨c,hc⟩
  have hw : Tendsto (fun i => weightAt n (a i) (H (a i))) atTop (𝓝 (tri n+c)) := by
    simpa only [weightAt,shift_eq] using hc.const_add (tri n)
  exact ⟨_,(show Limits a H n u (tri n+c) from ⟨r,g,hu,hw⟩).rate⟩

theorem interior_formula (r : Regime a) (hn : 1 ≤ n)
    (hl : (n:ℝ) < u) (hh : u < (n:ℝ)+1)
    (hu : Tendsto (fun i => lengthRatio (a i) (H (a i))) atTop (𝓝 u)) :
    Tendsto (fun i => normalizedLog (a i) (H (a i))) atTop
      (𝓝 ((n:ℝ)*(n+1)^2 / (8*u^2*(2*u-n-1)))) := by
  have he : exponent n u (tri n) = (n:ℝ)*(n+1)^2 / (8*u^2*(2*u-n-1)) := by
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hid : (n:ℝ)*u-tri n = (n:ℝ)*(2*u-n-1)/2 := by unfold tri; ring
    rw [exponent,hid,tri]
    rw [show ((n:ℝ)*(n+1)/2)^2 = (n:ℝ)^2*(n+1)^2/4 by ring,
      show 4*u^2*((n:ℝ)*(2*u-n-1)/2) = n*(8*u^2*(2*u-n-1))/4 by ring,
      div_div_div_cancel_right₀ (by norm_num : (4:ℝ) ≠ 0),
      show (n:ℝ)^2*(n+1)^2 = n*(n*(n+1)^2) by ring,
      mul_div_mul_left _ _ hn0.ne']
  rw [← he]
  exact interior r hn hl hh hu

lemma integer_formula (n : ℕ) (x : ℝ) :
    exponent n ((n:ℝ)+1) (tri n+clip n x) =
      ((n:ℝ)*(n+1)/2+clip n x)^2 / (2*((n:ℝ)+1)^3*n) := by
  unfold exponent tri
  congr 1
  ring

def rounded (m : ℕ) (x : ℝ) (k : ℕ) :=
  ⌊(m:ℝ)*leastPrime k + x*((secondPrime k:ℝ)-leastPrime k)⌋₊

lemma rounded_offset (r : Regime a) {m : ℕ} (hm : 0 < m) (x : ℝ) :
    Tendsto (fun i => displacement m (a i) (rounded m x (a i))) atTop (𝓝 x) := by
  have ht := r.inv_quota.const_sub x
  rw [sub_zero] at ht
  have hv := r.delta_zero.mul_const x
  rw [zero_mul] at hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards with i
    have hn : (0:ℝ) < quota (a i) := by unfold quota; positivity
    have hg := gap_ge_quota (a i)
    have hp := hn.trans_le hg
    have h := Nat.lt_floor_add_one ((m:ℝ)*leastPrime (a i) +
      x*((secondPrime (a i):ℝ)-leastPrime (a i)))
    apply le_trans (sub_le_sub_left (one_div_le_one_div_of_le hn hg) x)
    rw [displacement,le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    unfold rounded
    linarith only [h]
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  filter_upwards [hv.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hm0))] with i h
  have hq : (0:ℝ) < leastPrime (a i) := by exact_mod_cast (least_spec (a i)).1.pos
  have hp := lt_of_lt_of_le (by unfold quota; positivity : (0:ℝ) < quota (a i))
    (gap_ge_quota (a i))
  have hx : -(m:ℝ) < primeGap (a i)*x := h
  have he := mul_lt_mul_of_pos_right hx hq
  unfold primeGap relGap at he
  rw [mul_right_comm,sub_mul,div_mul_cancel₀ _ hq.ne'] at he
  rw [displacement,div_le_iff₀ hp,sub_le_iff_le_add',rounded]
  exact Nat.floor_le (by linarith only [he])

/-- At the integer m=n+1 the transition extends over m prime gaps. -/
theorem integer_floor (r : Regime a) (hn : 1 ≤ n) (x : ℝ) :
    Tendsto (fun i => normalizedLog (a i) (rounded (n+1) x (a i))) atTop
      (𝓝 (((n:ℝ)*(n+1)/2+min (max x 0) ((n:ℝ)+1))^2 / (2*((n:ℝ)+1)^3*n))) := by
  have h := integer_offset r hn (H:=rounded (n+1) x) (rounded_offset r (by omega) x)
  rw [integer_formula] at h
  exact h

end Delay.Observation.Ratio

#print axioms Delay.Observation.Ratio.Cell.bounds
#print axioms Delay.Observation.Ratio.mass_cell
#print axioms Delay.Observation.Ratio.corner
#print axioms Delay.Observation.Ratio.Window.diff
#print axioms Delay.Observation.Ratio.Limits.windows
#print axioms Delay.Observation.Ratio.Limits.mass_lim
#print axioms Delay.Observation.Ratio.Window.gain
#print axioms Delay.Observation.Ratio.Window.local_bound
#print axioms Delay.Observation.Ratio.Limits.exponent_id
#print axioms Delay.Observation.Ratio.Limits.net_lim
#print axioms Delay.Observation.Ratio.Limits.far
#print axioms Delay.Observation.Ratio.Limits.upper
#print axioms Delay.Observation.Ratio.Window.collisions
#print axioms Delay.Observation.Ratio.Limits.inputs
#print axioms Delay.Observation.Ratio.Limits.thresholds
#print axioms Delay.Observation.Ratio.Limits.moments
#print axioms Delay.Observation.Ratio.Limits.box_bound
#print axioms Delay.Observation.Ratio.Limits.lower
#print axioms Delay.Observation.Ratio.Limits.rate
#print axioms Delay.Observation.Ratio.tracking
#print axioms Delay.Observation.Ratio.all_ratios
#print axioms Delay.Observation.Ratio.interior
#print axioms Delay.Observation.Ratio.integer_offset
#print axioms Delay.Observation.Ratio.convergence_iff
#print axioms Delay.Observation.Ratio.interior_formula
#print axioms Delay.Observation.Ratio.integer_formula
#print axioms Delay.Observation.Ratio.rounded_offset
#print axioms Delay.Observation.Ratio.integer_floor
