import RatioUpper
open Real Filter Topology
noncomputable section
namespace Delay.Observation.Ratio
open SharpSum Profile
variable {a H : ℕ → ℕ} {n k L : ℕ} {u z : ℝ}

theorem Window.collisions (h : Window n k L) (hlarge : n+2 ≤ secondPrime k) :
    let u := lengthRatio k L
    firstC k L = 1/u + 2*mass u 1 ∧
    secondC k L = 1/u + 2*mass u 1 - primeGap k*(2*weightAt n k L/u^2) ∧
    bothC k L = 1/u ∧ factor k L = 2*weightAt n k L/u^2 := by
  have hL := h.fits
  have hu := h.high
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
  have hd := h.diff
  refine ⟨h1',?_,?_,?_⟩
  · rw [h2']
    rw [show mass (lengthRatio k L) (primeRatio k) =
        mass (lengthRatio k L) 1 - primeGap k*weightAt n k L/(lengthRatio k L)^2 by
          linarith only [hd]]
    ring
  · have hl : L ≤ leastPrime k * secondPrime k := by
      unfold lengthRatio at hu
      have h3 : L < (n+2)*leastPrime k := by
        exact_mod_cast (div_lt_iff₀ (by positivity)).mp hu
      rw [mul_comm]
      exact h3.le.trans (Nat.mul_le_mul_right _ hlarge)
    rw [bothC,col_large hL0 hl,lengthRatio]
    field_simp
  · have he : factor k L = (firstC k L - secondC k L) / primeGap k := by
      unfold factor Relative.moment Relative.diff firstC secondC col
      simp only [pow_one]
      ring
    rw [he,h1',h2']
    have hd0 := delta_pos k
    rw [show mass (lengthRatio k L) (primeRatio k) =
        mass (lengthRatio k L) 1 - primeGap k*weightAt n k L/(lengthRatio k L)^2 by
          linarith only [hd]]
    have hu0 : 0 < lengthRatio k L := by unfold lengthRatio; positivity
    field_simp
    ring

def variance (n : ℕ) (u : ℝ) := 1/u + 2*volume n u
def form (n : ℕ) (u x y : ℝ) :=
  variance n u * (x+y)^2/4 - volume n u*x*y

namespace Limits
variable (h : Limits a H n u z)
include h

lemma large : ∀ᶠ i in atTop, n+2 ≤ secondPrime (a i) := by
  have hn := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide)).comp h.regime.grow
  filter_upwards [hn.eventually (eventually_ge_atTop (n+2))] with i hi
  have hh : n+2 ≤ 2^(a i) := hi
  have := split_big (second_spec (a i)).1
  omega

lemma inputs :
    Tendsto (fun i => firstC (a i) (H (a i))) atTop (𝓝 (variance n u)) ∧
    Tendsto (fun i => secondC (a i) (H (a i))) atTop (𝓝 (variance n u)) ∧
    Tendsto (fun i => bothC (a i) (H (a i))) atTop (𝓝 (1/u)) ∧
    Tendsto (fun i => factor (a i) (H (a i))) atTop (𝓝 (2*z/u^2)) := by
  have hc := (h.windows.and h.large).mono fun _ hw => hw.1.collisions hw.2
  have h1 := (tendsto_const_nhds (x:=(1:ℝ))).div h.length h.upos.ne'
  have h2 := h1.add (h.mass_lim.const_mul 2)
  have h3 := (h.weight.const_mul 2).div (h.length.pow 2) (sq_pos_of_pos h.upos).ne'
  have h4 := h2.sub (h.regime.delta_zero.mul h3)
  rw [zero_mul,sub_zero] at h4
  exact ⟨h2.congr' (hc.mono fun _ hw => hw.1.symm),
    h4.congr' (hc.mono fun _ hw => hw.2.1.symm),
    h1.congr' (hc.mono fun _ hw => hw.2.2.1.symm),
    h3.congr' (hc.mono fun _ hw => hw.2.2.2.symm)⟩

lemma thresholds : Thresholds a H (volume n u * mult n u z / 2) := by
  rw [h.split_id,show z/u^2/2 = 2*z/u^2/4 by ring]
  exact centered_limits h.regime h.fits h.inputs.2.2.2

theorem moments (x y : ℝ) :
    Tendsto (fun i => logRate (a i) (H (a i)) x y) atTop (𝓝 (form n u x y)) := by
  have r := h.regime
  have hh := h.fits
  obtain ⟨hq,hp,hb,_⟩ := h.inputs
  apply approx_limit (g:=fun i => approx (a i) (H (a i)) x y) _ (error_zero r hh x y)
  · filter_upwards [hh,r.delta_zero.eventually (Iio_mem_nhds zero_lt_one)] with i hi hd
    exact scaled_error hi (le_of_lt hd) x y
  have ht := r.tick_limit hh
  have h1 := (ht.mul (ht.sub r.inv_quota)).div_const 2
  have h2 := ((r.quad_limit (-x)).mul hq).add ((r.quad_limit (-y)).mul hp)
  have h3 := ((r.lin_limit (-x)).mul (r.lin_limit (-y))).mul hb
  have hm := h1.mul (h2.add h3)
  rw [show (1:ℝ)*(1-0)/2 * ((-x)^2/2*variance n u+(-y)^2/2*variance n u+
    (-x)*(-y)*(1/u)) = form n u x y by unfold form variance; ring] at hm
  exact hm

lemma variance_lt : variance n u < 4 := by
  have hv := h.cell.bounds.2
  have hh := (div_lt_one h.upos).mpr h.cell.gt
  unfold variance
  linarith

end Limits
end Delay.Observation.Ratio
