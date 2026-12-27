import RootWindow
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}


def shape (k H : ℕ) := base (H-leastPrime k) (H-secondPrime k)

namespace Window
variable (h : Window a L)
include h

lemma estimates (hM : 0 < M) (hm : ∀ᶠ i in atTop, shape (a i) (L i) ≤ M)
    (he : 0 < ε) (he' : ε ≤ 1) (hs : 32*M*ε ≤ 1) :
    ∀ᶠ i in atTop, 1-10*(height (a i)/Eroot (a i) (L i)) ≤ normalized (a i) (L i) ∧
      normalized (a i) (L i) ≤ loss M ε+4*(height (a i)/Eroot (a i) (L i)) := by
  have hx := h.density.const_mul (2000*M^2)
  have hy := h.fraction.const_mul 1024
  rw [mul_zero] at hx hy
  have hz := h.grows.const_mul_atTop (show 0 < ε^2/(4*M) by positivity)
  filter_upwards [h.grow.eventually eventually_large,eventually_deep h.scale,h.past,h.room,
    h.control,hm,hx.eventually (Iio_mem_nhds (sq_pos_of_pos he)),
    hy.eventually (Iio_mem_nhds (sq_pos_of_pos he)),h.grows.eventually (eventually_ge_atTop 1),
    hz.eventually (eventually_ge_atTop 2)] with i hi hd hp hr hc hb h1 h2 h3 h4
  have hq := (second_spec (a i)).2.1.trans hp
  have hn := hr.2.1
  apply logs hi.1 hi.2 hd hp hr.2.2 (by omega) hc.2 (zero_lt_one.trans_le h3)
  exact lower_delay hi.2 (Nat.add_sub_of_le hq.le).symm (Nat.add_sub_of_le hp.le).symm
    (Nat.sub_pos_of_lt hp) hr.1 hn hb he he' hs (le_of_lt h1) (le_of_lt h2) h3 h4

theorem bounded (hM : 0 < M) (hm : ∀ᶠ i in atTop, shape (a i) (L i) ≤ M) :
    Tendsto (fun i => normalized (a i) (L i)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    obtain ⟨ε,he,he',hs,_⟩ := choose_loss M (by norm_num : (1:ℝ)<2)
    have hl := (h.negligible.const_mul 10).const_sub 1
    rw [mul_zero,sub_zero] at hl
    filter_upwards [hl.eventually (Ioi_mem_nhds hz),h.estimates hM hm he he' hs] with i hi hu
    exact lt_of_lt_of_le hi hu.1
  intro z hz
  obtain ⟨ε,he,he',hs,hl⟩ := choose_loss M hz
  have hu := (h.negligible.const_mul 4).const_add (loss M ε)
  rw [mul_zero,add_zero] at hu
  filter_upwards [hu.eventually (Iio_mem_nhds hl),h.estimates hM hm he he' hs] with i hi ht
  exact lt_of_le_of_lt ht.2 hi

end Window

end Delay.Observation.RootLaw
