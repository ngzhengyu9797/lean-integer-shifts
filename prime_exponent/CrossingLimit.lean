import Observation
open Real Filter Topology
noncomputable section
namespace Delay.Observation
open SharpSum

abbrev quota (k : ℕ) := 2^k
def shortLength (k : ℕ) := 2 * leastPrime k
def width (k : ℕ) := primeGap k * ((quota k:ℝ)^2/leastPrime k)
def tick (k H : ℕ) := crossing H (quota k) (leastPrime k) (secondPrime k)
def mid (k H : ℕ) := midpoint H (leastPrime k) (secondPrime k) (tick k H)

/-- Sequences of exponents under the hypotheses of close_upper. -/
structure Regime (a : ℕ → ℕ) : Prop where
  grow : Tendsto a atTop atTop
  ratio : Tendsto (fun i => (secondPrime (a i):ℝ) / leastPrime (a i)) atTop (𝓝 1)
  scale : Tendsto (fun i => height (a i) / decayScale (a i)) atTop (𝓝 0)

variable {a H : ℕ → ℕ} {k h : ℕ}

def Fits (a H : ℕ → ℕ) := ∀ᶠ i in atTop, secondPrime (a i) ≤ H (a i)

lemma fits_product (a : ℕ → ℕ) : Fits a productLength :=
  Eventually.of_forall fun _ => Nat.le_mul_of_pos_right _ (least_spec _).1.pos

lemma delta_pos (k : ℕ) : 0 < primeGap k := by
  have hq := (least_spec k).1.pos
  unfold primeGap relGap
  exact sub_pos.mpr ((one_lt_div (by positivity)).mpr (by exact_mod_cast (second_spec k).2.1))

lemma width_pos (k : ℕ) : 0 < width k := by
  have hq := (least_spec k).1.pos
  have hd := delta_pos k
  unfold width quota
  positivity

lemma tick_spec (hh : secondPrime k ≤ h) :
    quota k ≤ tick k h ∧ tick k h ≤ 2*quota k ∧
    (quota k:ℝ) ≤ mid k h ∧ mid k h < (quota k:ℝ)+1 ∧
    (tick k h:ℝ) ≤ quota k + 1 + 4*(quota k:ℝ)^2/leastPrime k := by
  obtain ⟨h1,h2,h3,h4,_,h5⟩ := crossing_spec (by positivity : 0 < 2^k)
    (split_big (least_spec k)).le (second_spec k).2.1.le hh
  exact ⟨h1,h2,h3,h4,h5⟩

namespace Regime
variable (r : Regime a)
include r

lemma delta_zero : Tendsto (fun i => primeGap (a i)) atTop (𝓝 0) := by
  simpa [primeGap,relGap] using r.ratio.sub_const 1

lemma fits_short : Fits a shortLength := by
  filter_upwards [r.ratio.eventually (Iio_mem_nhds (show (1:ℝ) < 2 by norm_num))] with i hi
  have hq := (least_spec (a i)).1.pos
  have hx : (secondPrime (a i):ℝ)/leastPrime (a i) < 2 := hi
  rw [div_lt_iff₀ (by positivity)] at hx
  unfold shortLength
  exact_mod_cast hx.le

lemma inv_quota : Tendsto (fun i => 1/(quota (a i):ℝ)) atTop (𝓝 0) := by
  have hn := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide)).comp r.grow
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)

lemma sparse : Tendsto (fun i => (quota (a i):ℝ)/leastPrime (a i)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r.delta_zero
    (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun _ => quota_ratio _)

lemma scale_grows : Tendsto (fun i => decayScale (a i)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (height_grows.comp r.grow)
  filter_upwards [eventually_deep r.scale, r.grow.eventually height_pos] with i hi hp
  change height (a i) ≤ decayScale (a i)
  change 8*10^10*height (a i) ≤ decayScale (a i) at hi
  linarith only [hi,hp]

lemma width_grows : Tendsto (fun i => width (a i)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ r.scale_grows
  filter_upwards [r.delta_zero.eventually (Iio_mem_nhds zero_lt_one)] with i hi
  have h1 : primeGap (a i) ≤ 1 := le_of_lt hi
  rw [close_scale h1,gap_eq _ (least_spec _).1.pos]
  unfold width
  exact mul_le_mul_of_nonneg_right (by
    change primeGap (a i)^2 ≤ primeGap (a i)
    nlinarith [delta_pos (a i)]) (by positivity)

theorem tick_limit (hh : Fits a H) :
    Tendsto (fun i => (tick (a i) (H (a i)):ℝ)/quota (a i)) atTop (𝓝 1) := by
  have htop := ((tendsto_const_nhds (x:=(1:ℝ))).add r.inv_quota).add (r.sparse.const_mul 4)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [mul_zero,add_zero] using htop)
  · filter_upwards [hh] with i hi
    exact (one_le_div (by unfold quota; positivity)).mpr (by exact_mod_cast (tick_spec hi).1)
  filter_upwards [hh] with i hi
  have hn : 0 < (quota (a i):ℝ) := by unfold quota; positivity
  have hq := (least_spec (a i)).1.pos
  apply (div_le_div_of_nonneg_right (tick_spec hi).2.2.2.2 hn.le).trans
  apply le_of_eq
  field_simp

theorem overshoot_limit (hh : Fits a H) :
    Tendsto (fun i => (mid (a i) (H (a i)) - quota (a i))/width (a i)) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => 1/width (a i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop r.width_grows
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [hh] with i hi
    exact div_nonneg (sub_nonneg.mpr (tick_spec hi).2.2.1) (width_pos _).le
  filter_upwards [hh] with i hi
  exact div_le_div_of_nonneg_right (by linarith only [(tick_spec hi).2.2.2.1]) (width_pos _).le

end Regime
end Delay.Observation
