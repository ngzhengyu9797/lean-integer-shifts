import ScaledMoment
open Real Filter Topology
noncomputable section
namespace Delay.Observation
open SharpSum
variable {a H : ℕ → ℕ} {u : ℝ}

/-- This form makes the opposite tilts (x,-x) particularly simple. -/
def limitForm (u x y : ℝ) := (x+y)^2/4 - u*x*y

def MomentLimit (a H : ℕ → ℕ) (u : ℝ) :=
  ∀ x y : ℝ, Tendsto (fun i => logRate (a i) (H (a i)) x y) atTop (𝓝 (limitForm u x y))

lemma error_zero (r : Regime a) (hh : Fits a H) (x y : ℝ) :
    Tendsto (fun i => errorTerm (a i) (H (a i)) x y) atTop (𝓝 0) := by
  let m := |x|+|y|
  have h := (r.delta_zero.mul_const m).const_mul 3
  have he := (Real.continuous_exp.tendsto _).comp h
  have ht := ((((he.const_mul 128).mul_const (m^2)).mul
    ((r.tick_limit hh).pow 3)).mul r.sparse)
  rw [mul_zero] at ht
  exact ht

theorem moment_limit (r : Regime a) (hh : Fits a H)
    (hq : Tendsto (fun i => firstC (a i) (H (a i))) atTop (𝓝 1))
    (hp : Tendsto (fun i => secondC (a i) (H (a i))) atTop (𝓝 1))
    (hb : Tendsto (fun i => bothC (a i) (H (a i))) atTop (𝓝 (1-2*u))) :
    MomentLimit a H u := by
  intro x y
  apply approx_limit (g:=fun i => approx (a i) (H (a i)) x y) _ (error_zero r hh x y)
  · filter_upwards [hh,r.delta_zero.eventually (Iio_mem_nhds zero_lt_one)] with i hi hd
    exact scaled_error hi (le_of_lt hd) x y
  have ht := r.tick_limit hh
  have h1 := (ht.mul (ht.sub r.inv_quota)).div_const 2
  have h2 := ((r.quad_limit (-x)).mul hq).add ((r.quad_limit (-y)).mul hp)
  have h3 := ((r.lin_limit (-x)).mul (r.lin_limit (-y))).mul hb
  have h := h1.mul (h2.add h3)
  rw [show (1:ℝ)*(1-0)/2 * ((-x)^2/2*1+(-y)^2/2*1+(-x)*(-y)*(1-2*u)) =
    limitForm u x y by unfold limitForm; ring] at h
  exact h

theorem short_limit (r : Regime a) : MomentLimit a shortLength (1/4) := by
  apply moment_limit r r.fits_short
  · exact tendsto_const_nhds.congr' (r.fits_short.mono fun _ hh =>
      (short_collisions hh).1.symm)
  · have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (r.delta_zero.div_const 2)
    rw [zero_div,sub_zero] at h
    exact h.congr' (r.fits_short.mono fun _ hh => (short_collisions hh).2.1.symm)
  · rw [show (1:ℝ)-2*(1/4)=1/2 by norm_num]
    exact tendsto_const_nhds.congr' (r.fits_short.mono fun _ hh =>
      (short_collisions hh).2.2.symm)

theorem product_limit (r : Regime a) : MomentLimit a productLength (1/2) := by
  apply moment_limit r (fits_product _)
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun _ =>
      (product_collisions _).1.symm)
  · have h := r.ratio.inv₀ (by norm_num)
    rw [inv_one] at h
    exact h.congr' (Eventually.of_forall fun _ => (product_collisions _).2.1.symm)
  · rw [show (1:ℝ)-2*(1/2)=0 by norm_num]
    have h : Tendsto (fun i => 1/(secondPrime (a i):ℝ)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r.inv_quota
      · exact Eventually.of_forall fun _ => by positivity
      filter_upwards with i
      have hq := split_big (second_spec (a i)).1
      exact one_div_le_one_div_of_le (by unfold quota; positivity)
        (by exact_mod_cast (by omega : 2^(a i) ≤ secondPrime (a i)))
    exact h.congr' (Eventually.of_forall fun _ => (product_collisions _).2.2.symm)

/-- Both joint limits, for arbitrary fixed real coefficients. -/
theorem joint_limits (r : Regime a) (x y : ℝ) :
    Tendsto (fun i => logRate (a i) (shortLength (a i)) x y) atTop
      (𝓝 ((x^2+x*y+y^2)/4)) ∧
    Tendsto (fun i => logRate (a i) (productLength (a i)) x y) atTop
      (𝓝 ((x^2+y^2)/4)) := by
  rw [show (x^2+x*y+y^2)/4 = limitForm (1/4) x y by unfold limitForm; ring,
    show (x^2+y^2)/4 = limitForm (1/2) x y by unfold limitForm; ring]
  exact ⟨short_limit r x y,product_limit r x y⟩

end Delay.Observation
