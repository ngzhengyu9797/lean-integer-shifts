import NecessaryLength
open Real Filter Topology
noncomputable section
namespace Delay.Observation
open SharpSum
variable {a H : ℕ → ℕ} {k L : ℕ}

def Early (k L : ℕ) :=
  secondPrime k ≤ L ∧ lengthRatio k L < 2*primeRatio k ∧ lengthRatio k L < 3

lemma Shape.early (hs : Shape a H) (r : Regime a) :
    ∀ᶠ i in atTop, Early (a i) (H (a i)) := by
  filter_upwards [r.ratio.eventually_lt hs.1 (by norm_num),
    hs.1.eventually (Iio_mem_nhds (by norm_num : (2:ℝ) < 3)),
    hs.2.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 2))] with i h1 h2 h3
  have hq := (least_spec (a i)).1.pos
  have hL : secondPrime (a i) ≤ H (a i) := by
    have h : (secondPrime (a i):ℝ) / leastPrime (a i) <
        (H (a i):ℝ) / leastPrime (a i) := h1
    exact_mod_cast ((div_lt_div_iff_of_pos_right (by positivity)).mp h).le
  refine ⟨hL,?_,h2⟩
  have h : overrun (a i) (H (a i)) < 2 := h3
  rw [overrun,Profile.excess,div_lt_iff₀ (sub_pos.mpr (ratio_gt _))] at h
  linarith only [(le_max_left _ _).trans_lt h]

theorem early_collisions (hh : Early k L) :
    let u := lengthRatio k L
    let e := overrun k L
    let d := primeGap k
    firstC k L = 1/u + 2*((u-1+d*e)/u^2) ∧
    secondC k L = 1/u + 2*((u-primeRatio k)/u^2) ∧
    bothC k L = 1/u ∧ factor k L = 2*(1+e)/u^2 := by
  obtain ⟨hL,hw,hu⟩ := hh
  have hq := (least_spec k).1.pos
  have hp := (second_spec k).1.1.pos
  have hlt := (second_spec k).2.1
  have hL0 := hp.trans_le hL
  have hr : primeRatio k ≤ lengthRatio k L :=
    div_le_div_of_nonneg_right (by exact_mod_cast hL) (by positivity)
  obtain ⟨h1,h2⟩ := Profile.early_masses (ratio_gt k) hr hw hu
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
  rw [h1] at h1'
  rw [h2] at h2'
  refine ⟨h1',h2',?_,?_⟩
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
    have hd : 0 < primeRatio k-1 := delta_pos k
    have hu0 : 0 < lengthRatio k L := by unfold lengthRatio; positivity
    change _ / (primeRatio k-1) = 2*(1+Profile.excess (lengthRatio k L) (primeRatio k)) /
      (lengthRatio k L)^2
    field_simp
    ring

theorem Shape.limits (hs : Shape a H) (r : Regime a) :
    MomentLimit a H (1/4) ∧ Thresholds a H (1/8) := by
  have hh : Fits a H := (hs.early r).mono fun _ h => h.1
  have hu := hs.1
  have he := hs.2
  have hz := (tendsto_const_nhds (x:=(1:ℝ))).div hu (by norm_num)
  have hv := hu.pow 2
  have hr : Tendsto (fun i => primeRatio (a i)) atTop (𝓝 1) := r.ratio
  have hc := (hs.early r).mono fun _ h => early_collisions h
  constructor
  · apply moment_limit r hh
    · have h := hz.add ((((hu.sub_const 1).add (r.delta_zero.mul he)).div hv
        (by norm_num)).const_mul 2)
      norm_num at h
      simp only [← one_div] at h
      exact h.congr' (hc.mono fun _ h => h.1.symm)
    · have h := hz.add (((hu.sub hr).div hv (by norm_num)).const_mul 2)
      norm_num at h
      simp only [← one_div] at h
      exact h.congr' (hc.mono fun _ h => h.2.1.symm)
    · rw [show (1:ℝ)-2*(1/4)=1/2 by norm_num]
      exact hz.congr' (hc.mono fun _ h => h.2.2.1.symm)
  have hf : Tendsto (fun i => factor (a i) (H (a i))) atTop (𝓝 (1/2)) := by
    have h := ((he.const_add 1).const_mul 2).div hv (by norm_num)
    rw [show (2:ℝ)*(1+0)/2^2=1/2 by norm_num] at h
    exact h.congr' (hc.mono fun _ h => h.2.2.2.symm)
  convert centered_limits r hh hf using 1
  norm_num

theorem shape_optimal (r : Regime a) (hs : Shape a H) : Optimal a H := by
  have hh : Fits a H := (hs.early r).mono fun _ h => h.1
  obtain ⟨hl,ht⟩ := hs.limits r
  unfold Optimal
  apply rate_squeeze (fun i => SharpSum.scale_pos (a i))
  intro ε he
  have hlo := delay_lower r hh hl
    (by rw [show (1:ℝ)/4/2=1/8 by norm_num]; exact ht) (by norm_num) he
  rw [show (1:ℝ)/4/4=1/16 by norm_num] at hlo
  filter_upwards [r.grow.eventually eventually_large,hh,hlo,
    close_upper r.grow r.ratio r.scale he] with i hi hL h1 h2
  have hN : 2^(a i) ≤ H (a i) := by
    have := split_big (second_spec (a i)).1
    omega
  exact ⟨h1,(le_csSup (s:=meanValues (a i)) ⟨_,values_bound hi.1 hi.2⟩
    ⟨_,hN,rfl⟩).trans h2.1⟩

/-- Classification of all integer length functions on the leading log scale. -/
theorem optimal_iff (r : Regime a) (hh : ∀ᶠ i in atTop, 2^(a i) ≤ H (a i)) :
    Optimal a H ↔ Shape a H :=
  ⟨optimal_shape r hh,shape_optimal r⟩

end Delay.Observation
