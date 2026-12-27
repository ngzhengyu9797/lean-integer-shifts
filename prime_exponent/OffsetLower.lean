import OffsetUpper
open Real Filter Topology
noncomputable section
namespace Delay.Observation
open SharpSum Profile
variable {a H : ℕ → ℕ} {k L : ℕ} {z ε : ℝ}

/-- Pair counts through the whole band p ≤ L < 3q. -/
theorem Band.collisions (h : Band k L) :
    let u := lengthRatio k L
    firstC k L = 1/u + 2*mass u 1 ∧
    secondC k L = 1/u + 2*mass u 1 - primeGap k*(2*slope k L/u^2) ∧
    bothC k L = 1/u ∧ factor k L = 2*slope k L/u^2 := by
  have hL := h.fits
  have hu := h.small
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
        mass (lengthRatio k L) 1 - primeGap k*slope k L/(lengthRatio k L)^2 by
          linarith only [hd]]
    ring
  · have hl : L ≤ leastPrime k * secondPrime k := by
      unfold lengthRatio at hu
      have h3 : L < 3*leastPrime k := by
        exact_mod_cast (div_lt_iff₀ (by positivity)).mp hu
      rw [mul_comm]
      exact h3.le.trans (Nat.mul_le_mul_right _ (by have := (least_spec k).1.two_le; omega))
    rw [bothC,col_large hL0 hl,lengthRatio]
    field_simp
  · have he : factor k L = (firstC k L - secondC k L) / primeGap k := by
      unfold factor Relative.moment Relative.diff firstC secondC col
      simp only [pow_one]
      ring
    rw [he,h1',h2']
    have hd0 := delta_pos k
    rw [show mass (lengthRatio k L) (primeRatio k) =
        mass (lengthRatio k L) 1 - primeGap k*slope k L/(lengthRatio k L)^2 by
          linarith only [hd]]
    have hu0 : 0 < lengthRatio k L := by unfold lengthRatio; positivity
    field_simp
    ring

theorem offset_moments (r : Regime a)
    (hu : Tendsto (fun i => lengthRatio (a i) (H (a i))) atTop (𝓝 2))
    (hz : Tendsto (fun i => slope (a i) (H (a i))) atTop (𝓝 z)) :
    MomentLimit a H (1/4) ∧ Thresholds a H (z/8) := by
  have hband := eventually_band r hu
  have hh : Fits a H := hband.mono fun _ h => h.fits
  have hc := hband.mono fun _ h => h.collisions
  have h1 := (tendsto_const_nhds (x:=(1:ℝ))).div hu (by norm_num)
  have h2 := h1.add ((mass_limit r hu).const_mul 2)
  rw [show (1:ℝ)/2+2*(1/4) = 1 by norm_num] at h2
  have h3 := (hz.const_mul 2).div (hu.pow 2) (by norm_num)
  rw [show 2*z/2^2 = z/2 by ring] at h3
  constructor
  · apply moment_limit r hh
    · exact h2.congr' (hc.mono fun _ h => h.1.symm)
    · have h4 := h2.sub (r.delta_zero.mul h3)
      rw [zero_mul,sub_zero] at h4
      exact h4.congr' (hc.mono fun _ h => h.2.1.symm)
    · rw [show (1:ℝ)-2*(1/4)=1/2 by norm_num]
      exact h1.congr' (hc.mono fun _ h => h.2.2.1.symm)
  have hf : Tendsto (fun i => factor (a i) (H (a i))) atTop (𝓝 (z/2)) :=
    h3.congr' (hc.mono fun _ h => h.2.2.2.symm)
  rw [show z/8=z/2/4 by ring]
  exact centered_limits r hh hf

lemma scaled_box (hz : 0 < z) (he : 0 < ε) :
    ∃ b s : ℝ, 0 < b ∧ 0 < s ∧ z/8 < 1/4*b-s ∧ 1/4*b^2+2*b*s < z^2/16+ε := by
  obtain ⟨b,s,hb,hs,hm,hc⟩ := choose_box (by norm_num : (0:ℝ) < 1/4)
    (show 0 < ε/z^2 by positivity)
  refine ⟨z*b,z*s,by positivity,by positivity,?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_left hm hz]
  have h := mul_lt_mul_of_pos_left hc (sq_pos_of_pos hz)
  rw [mul_add,mul_add,mul_div_cancel₀ _ (sq_pos_of_pos hz).ne'] at h
  linarith only [h]

theorem offset_lower (r : Regime a)
    (hu : Tendsto (fun i => lengthRatio (a i) (H (a i))) atTop (𝓝 2))
    (hz : Tendsto (fun i => slope (a i) (H (a i))) atTop (𝓝 z)) (he : 0 < ε) :
    ∀ᶠ i in atTop, exp (-(z^2/16+ε)*decayScale (a i)) ≤ primeMean (a i) (H (a i)) := by
  have hh : Fits a H := (eventually_band r hu).mono fun _ h => h.fits
  obtain ⟨hl,ht⟩ := offset_moments r hu hz
  obtain ⟨b,s,hb,hs,hm,hc⟩ := scaled_box (zero_lt_one.trans_le (slope_range hz).1) he
  filter_upwards [box_lower r hh hl hb hs hc,box_delay r hh ht hm] with i h1 h2
  exact h1.trans h2

theorem band_rate (r : Regime a)
    (hu : Tendsto (fun i => lengthRatio (a i) (H (a i))) atTop (𝓝 2))
    (hz : Tendsto (fun i => slope (a i) (H (a i))) atTop (𝓝 z)) :
    Tendsto (fun i => -log (primeMean (a i) (H (a i))) / decayScale (a i))
      atTop (𝓝 (z^2/16)) := by
  apply rate_squeeze (fun i => SharpSum.scale_pos (a i))
  intro ε he
  exact (offset_lower r hu hz he).and (offset_upper r hu hz he)

end Delay.Observation
