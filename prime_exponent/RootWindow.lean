import RootLogs
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}


structure Window (a L : ℕ → ℕ)  : Prop extends Regime a where
  past : ∀ᶠ i in atTop, secondPrime (a i) < L i
  ratioH : Tendsto (fun i => (L i:ℝ)/leastPrime (a i)) atTop (𝓝 1)

namespace Window
variable (h : Window a L)
include h

lemma density : Tendsto (fun i => (quota (a i):ℝ)/L i) atTop (𝓝 0) := by
  have ht := h.toRegime.sparse.div h.ratioH one_ne_zero
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards with i
  exact div_div_div_cancel_right₀ (show (leastPrime (a i):ℝ) ≠ 0 by exact_mod_cast (least_spec (a i)).1.pos.ne') _ _

lemma fraction : Tendsto (fun i => ((L i-leastPrime (a i):ℕ):ℝ)/L i) atTop (𝓝 0) := by
  have ht := h.ratioH.inv₀ one_ne_zero
  rw [inv_one] at ht
  have hu := ht.const_sub 1
  rw [sub_self] at hu
  apply hu.congr'
  filter_upwards [h.past] with i hi
  have hq := (second_spec (a i)).2.1.trans hi
  have hl : 0 < L i := by omega
  rw [Nat.cast_sub hq.le,sub_div,div_self (by positivity),inv_div]

lemma room : ∀ᶠ i in atTop, 4*(L i-leastPrime (a i)) ≤ L i ∧ 8*quota (a i)+4 ≤ L i ∧
    L i ≤ 2*leastPrime (a i) := by
  filter_upwards [h.past,h.fraction.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    h.density.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/12))] with i hi hf hd
  have hl : 0 < (L i:ℝ) := by exact_mod_cast (by omega : 0 < L i)
  have ha : 4*((L i-leastPrime (a i):ℕ):ℝ) < L i := by linarith only [(div_lt_iff₀ hl).mp hf]
  have hb : 12*(quota (a i):ℝ) < L i := by linarith only [(div_lt_iff₀ hl).mp hd]
  have hc : 0 < quota (a i) := by unfold quota; positivity
  norm_cast at ha hb
  omega

lemma control : ∀ᶠ i in atTop, decayScale (a i)/16 ≤ Eroot (a i) (L i) ∧
    Eroot (a i) (L i) ≤ farRate (quota (a i)) (leastPrime (a i)) := by
  filter_upwards [h.past,h.room,h.toRegime.delta_zero.eventually
    (Iio_mem_nhds (by norm_num : (0:ℝ) < 2/(3*10^10)))] with i hi hr hd
  have he : primeGap (a i) < 2/(3*10^10) := hd
  obtain ⟨h1,h2⟩ := energy_bounds hi hr.2.2 (by linarith)
  refine ⟨h1,h2.trans ?_⟩
  rw [width,farRate,speed_eq _ (least_spec _).1.pos]
  linarith only [mul_le_mul_of_nonneg_right he.le
    (show 0 ≤ (quota (a i):ℝ)^2/leastPrime (a i) by positivity)]

lemma grows : Tendsto (fun i => Eroot (a i) (L i)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (h.toRegime.scale_grows.atTop_div_const (by norm_num : (0:ℝ)<16))
  exact h.control.mono fun _ hi => hi.1

lemma negligible : Tendsto (fun i => height (a i)/Eroot (a i) (L i)) atTop (𝓝 0) := by
  have ht := h.scale.const_mul 16
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [h.grow.eventually height_pos,h.grows.eventually (eventually_gt_atTop 0)]
      with i hi he
    exact div_nonneg hi.le he.le
  filter_upwards [h.grow.eventually height_pos,h.control] with i hi he
  have hs : 0 < decayScale (a i) := SharpSum.scale_pos _
  exact (div_le_div_of_nonneg_left hi.le (by positivity) he.1).trans_eq (by ring)

end Window
end Delay.Observation.RootLaw
