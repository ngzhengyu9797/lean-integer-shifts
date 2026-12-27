import BoundarySmall
open Real Filter Topology
noncomputable section
namespace Delay.Observation.Boundary
open SharpSum Profile Ratio
variable {k L : ℕ} {a : ℕ → ℕ} {t : ℝ}

/-- In the first interval, taking a large fixed tilt multiplier t is
permitted in a one-sided neighborhood of q of relative width 1/t. -/
lemma gain_bounds (ht : 4 ≤ t) (hp : secondPrime k ≤ L)
    (hu : lengthRatio k L ≤ 1+1/t) :
    Window 1 k L ∧ 1/(16*t) ≤ gainCoeff 1 k L t ∧ gainCoeff 1 k L t ≤ 1/8 := by
  let u := lengthRatio k L
  have ht0 : 0 < t := by linarith
  have hr : primeRatio k ≤ u := div_le_div_of_nonneg_right (by exact_mod_cast hp) (by positivity)
  have hu1 := (ratio_gt k).trans_le hr
  have hu0 : 0 < u := by linarith
  have hu' : u ≤ 1+1/t := hu
  have hu2 : u < 2 := by
    linarith only [hu',one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) ht]
  have hx : Ratio.shift 1 k L ≤ 0 := by
    unfold Ratio.shift
    push_cast
    exact div_nonpos_of_nonpos_of_nonneg (by change u-(1+1) ≤ 0; linarith) (delta_pos _).le
  have hw : weightAt 1 k L = 1 := by
    rw [weightAt,clip,max_eq_right hx]
    norm_num [tri]
  have hm : mass u 1 = (u-1)/u^2 := by
    rw [first_mass hu1.le (by linarith),max_eq_right (by linarith : u-2 ≤ 0),add_zero]
  refine ⟨⟨le_rfl,hp,by simpa using hr,by change u < _; norm_num; linarith⟩,?_⟩
  rw [gainCoeff,hw]
  change 1/(16*t) ≤ 1/(2*t*u^2)-mass u 1/4 ∧ 1/(2*t*u^2)-mass u 1/4 ≤ 1/8
  rw [hm]
  have hu3 : (u-1)*t ≤ 1 := (le_div_iff₀ ht0).mp (by linarith only [hu'])
  have hs : u^2 ≤ 4 := by nlinarith
  have hs' : 1 ≤ u^2 := by nlinarith
  constructor
  · field_simp
    linarith only [hu3,hs]
  · field_simp
    linarith only [ht,mul_le_mul_of_nonneg_left hs' ht0.le,
      mul_nonneg (sub_nonneg.mpr hu1.le) ht0.le]

def baseRate (k : ℕ) (t : ℝ) :=
  Joint.Model.rate (1/(16*t)) (primeGap k*t) (1/quota k) (quota k/leastPrime k)

lemma base_limit (r : Regime a) (t : ℝ) :
    Tendsto (fun i => baseRate (a i) t) atTop (𝓝 (1/(16*t))) := by
  have hd := r.delta_zero.mul_const t
  rw [zero_mul] at hd
  exact Joint.Model.rate_limit _ hd r.inv_quota r.sparse

lemma base_le (hb : 1/(16*t) ≤ gainCoeff 1 k L t) : baseRate k t ≤ net 1 k L t := by
  have hn : (1:ℝ) ≤ quota k := by exact_mod_cast Nat.one_le_pow k 2 (by decide)
  have he := mul_nonneg (sub_nonneg.mpr hb)
    (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hn))
  unfold baseRate net Joint.Model.rate
  rw [div_one] at he
  linarith only [he]

lemma local_estimate (ht : 4 ≤ t) (hu : lengthRatio k L ≤ 1+1/t)
    (hq : 4*quota k ≤ leastPrime k) (hg : primeGap k ≤ 1)
    (hc : 0 ≤ baseRate k t) :
    localBound L (quota k) (leastPrime k) (secondPrime k)
      (baseRate k t * t^2 * decayScale k) := by
  by_cases hp : secondPrime k ≤ L
  · obtain ⟨hw,hl,hh⟩ := gain_bounds ht hp hu
    have ht0 : 0 < t := by linarith
    have hn := base_le hl
    have hlocal := hw.local_bound ht0 hq ((by positivity : 0 ≤ 1/(16*t)).trans hl) hh
      (hc.trans hn) hg
    exact local_weaken hlocal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hn (sq_nonneg t)) (SharpSum.scale_pos _).le)
  intro j _ _ d hd
  obtain ⟨_,hl,hh⟩ := Finset.mem_filter.mp hd
  exact False.elim (hp (hl.trans hh))

end Delay.Observation.Boundary
