import LongBounds
open Real Filter Topology
noncomputable section
namespace Delay.Observation
open Profile SharpSum

/-- Collision identities with no upper restriction on the length. -/
lemma long_collisions {k L : ℕ} (hL : secondPrime k ≤ L) :
    let u := lengthRatio k L
    let r := primeRatio k
    firstC k L = 1/u+2*mass u 1 ∧
    secondC k L = firstC k L-primeGap k*contrast u r ∧
    factor k L = contrast u r := by
  have hq := (least_spec k).1.pos
  have hp := (second_spec k).1.1.pos
  have hlt := (second_spec k).2.1
  have hL0 := hp.trans_le hL
  let c : Joint.Model := ⟨L,leastPrime k,secondPrime k,0,0,hq,hlt.le,hL⟩
  have hq0 : 0 < c.q := hq
  have h1' : firstC k L = 1/lengthRatio k L + 2*Profile.mass (lengthRatio k L) 1 := by
    change (c.q:ℝ)*c.collision c.q = 1/((c.H:ℝ)/c.q) + 2*Profile.mass (c.H/c.q) 1
    rw [c.collision_profile hq0 (c.hd.trans c.hh),div_self (by positivity : (c.q:ℝ) ≠ 0)]
    have := c.pos
    field_simp
  have h2' : secondC k L = 1/lengthRatio k L +
      2*Profile.mass (lengthRatio k L) (primeRatio k) := by
    change (c.q:ℝ)*c.collision c.d = 1/((c.H:ℝ)/c.q) + 2*Profile.mass (c.H/c.q) (c.d/c.q)
    rw [c.collision_profile hp c.hh]
    have := c.pos
    field_simp
    rfl
  have he : factor k L = (firstC k L - secondC k L) / primeGap k := by
    unfold factor Relative.moment Relative.diff firstC secondC col
    simp only [pow_one]
    ring
  have hg : primeGap k*contrast (lengthRatio k L) (primeRatio k) =
      2*(mass (lengthRatio k L) 1-mass (lengthRatio k L) (primeRatio k)) := by
    unfold contrast
    exact mul_div_cancel₀ _ (delta_pos k).ne'
  refine ⟨h1',?_,?_⟩
  · rw [hg,h1',h2']
    ring
  rw [he,div_eq_iff (delta_pos k).ne',mul_comm (contrast _ _),hg,h1',h2']
  ring

namespace Long
variable {a H : ℕ → ℕ} (h : Long a H)
include h

lemma both_lim :
    Tendsto (fun i => bothC (a i) (H (a i))) atTop (𝓝 0) := by
  have ht := h.inv_length.add (h.regime.inv_quota.const_mul 2)
  rw [mul_zero,add_zero] at ht
  have hb := h.fits.mono fun i hx =>
    both_bound (k:=a i) ((second_spec (a i)).1.1.pos.trans_le hx)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (hb.mono fun _ he => he.1)
  filter_upwards [hb] with i hi
  apply hi.2.trans
  apply add_le_add le_rfl
  rw [← mul_div_assoc,mul_one]
  have hl := split_big (second_spec (a i)).1
  exact div_le_div_of_nonneg_left (by norm_num) (by unfold quota; positivity)
    (by unfold quota; exact_mod_cast (show 2^(a i) ≤ secondPrime (a i) by omega))

theorem inputs :
    Tendsto (fun i => firstC (a i) (H (a i))) atTop (𝓝 1) ∧
    Tendsto (fun i => secondC (a i) (H (a i))) atTop (𝓝 1) ∧
    Tendsto (fun i => bothC (a i) (H (a i))) atTop (𝓝 0) ∧
    Tendsto (fun i => factor (a i) (H (a i))) atTop (𝓝 1) := by
  have hc := h.fits.mono fun _ hf => long_collisions hf
  have ht := h.inv_length.add (h.mass_lim.const_mul 2)
  rw [show (0:ℝ)+2*(1/2)=1 by norm_num] at ht
  have hq := ht.congr' (hc.mono fun _ hi => hi.1.symm)
  have hp := hq.sub (h.regime.delta_zero.mul h.contrast_lim)
  rw [zero_mul,sub_zero] at hp
  exact ⟨hq,hp.congr' (hc.mono fun _ hi => hi.2.1.symm),h.both_lim,
    h.contrast_lim.congr' (hc.mono fun _ hi => hi.2.2.symm)⟩

/-- The product-length limiting log moments and thresholds hold throughout
the long-interval regime, without assuming independence at finite length. -/
theorem moments : MomentLimit a H (1/2) ∧ Thresholds a H (1/4) := by
  obtain ⟨hq,hp,hb,hf⟩ := h.inputs
  constructor
  · apply moment_limit h.regime h.fits hq hp
    rw [show (1:ℝ)-2*(1/2)=0 by norm_num]
    exact hb
  exact centered_limits h.regime h.fits hf

end Long
end Delay.Observation
