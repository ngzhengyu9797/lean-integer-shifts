import Mathlib.Tactic
open Real Filter Topology
noncomputable section
namespace Delay
namespace Profile

/-- Sum of the lengths (u − jv)₊ over positive integers j, divided by u².
For u = H/q and v = d/q this is q/2 times the probability that two
uniform draws are different integers congruent modulo d. -/
def mass (u v : ℝ) : ℝ :=
  let n : ℝ := ⌊u/v⌋₊
  (n*u - v*n*(n+1)/2) / u^2

def cost (u r : ℝ) : ℝ := (√(mass u 1) - √(mass u r))^2

variable {u r : ℝ}

lemma mass_nonneg (hr : 0 < r) (hu : r ≤ u) : 0 ≤ mass u r := by
  let n : ℝ := ⌊u/r⌋₊
  have h1 : 1 ≤ n := by
    unfold n
    exact_mod_cast (Nat.le_floor (show (↑(1:ℕ):ℝ) ≤ u/r by
      simpa using (one_le_div hr).mpr hu))
  have h2 : n*r ≤ u := (le_div_iff₀ hr).mp (Nat.floor_le (by have := hr.trans_le hu; positivity))
  change 0 ≤ (n*u-r*n*(n+1)/2)/u^2
  apply div_nonneg _ (sq_nonneg _)
  have hn : 0 ≤ n := by linarith
  linarith only [mul_le_mul_of_nonneg_right h2 hn,
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hr.le hn)]

lemma mass_gap (hr : 1 < r) (hu : r ≤ u) :
    (r-1) * (⌊u/r⌋₊ : ℝ) * ((⌊u/r⌋₊ : ℝ)+1) ≤
      2 * u^2 * (mass u 1 - mass u r) := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 < u := by linarith
  have hm : ⌊u/r⌋₊ ≤ ⌊u⌋₊ := Nat.floor_mono (div_le_self hu0.le hr.le)
  let n : ℝ := ⌊u⌋₊
  let m : ℝ := ⌊u/r⌋₊
  have hn : n ≤ u := Nat.floor_le hu0.le
  have ha : 0 ≤ (n-m)*(2*u-n-m-1) := by
    rcases hm.eq_or_lt with he|he
    · have hx : m=n := by unfold m n; exact_mod_cast he
      rw [hx,sub_self,zero_mul]
    have hx : m+1 ≤ n := by unfold m n; exact_mod_cast (Nat.succ_le_of_lt he)
    exact mul_nonneg (by linarith) (by linarith)
  simp only [mass,div_one,one_mul]
  change (r-1)*m*(m+1) ≤ 2*u^2*((n*u-n*(n+1)/2)/u^2-(m*u-r*m*(m+1)/2)/u^2)
  field_simp
  linarith only [ha]

lemma slope_bound (hr : 1 < r) (hu : r ≤ u) :
    (1/4 + mass u 1 - 2*(r-1))*u^2 ≤
      (⌊u/r⌋₊ : ℝ) * ((⌊u/r⌋₊ : ℝ)+1) := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 < u := by linarith
  let w := u/r
  let m : ℝ := ⌊u/r⌋₊
  have h1 : 1 ≤ w := (one_le_div hr0).mpr hu
  have h2 : w ≤ u := div_le_self hu0.le hr.le
  have hm : 1 ≤ m := by
    unfold m
    exact_mod_cast (Nat.le_floor (show (↑(1:ℕ):ℝ) ≤ u/r by simpa using h1))
  have hw : w ≤ m+1 := (Nat.lt_floor_add_one w).le
  have h3 : u = w*r := (div_mul_cancel₀ u hr0.ne').symm
  have h4 : u-w ≤ u*(r-1) := by
    linarith only [h3,mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hr.le)]
  have hs : u^2 - 2*(r-1)*u^2 ≤ w^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left h4 hu0.le,sq_nonneg (u-w)]
  have ha : w^2 ≤ 2*m*(m+1) := by
    nlinarith only [pow_le_pow_left₀ (by linarith : 0 ≤ w) hw 2,one_le_pow₀ hm (n:=2)]
  let n : ℝ := ⌊u⌋₊
  have hn : n ≤ u := Nat.floor_le hu0.le
  have hnm : m ≤ n := by unfold m n; exact_mod_cast Nat.floor_mono h2
  have hcross : 0 ≤ (n-m)*(n-m-1) := by
    rcases (Nat.floor_mono h2).eq_or_lt with h|h
    · have e : m = n := by unfold m n; exact_mod_cast h
      rw [e,sub_self,zero_mul]
    · have e : m+1 ≤ n := by
        unfold m n
        exact_mod_cast (Nat.succ_le_of_lt h)
      exact mul_nonneg (by linarith) (by linarith)
  have hb : 2*u^2*mass u 1 ≤ m*(m+1)+2*(r-1)*u^2 := by
    have hx : 2*u^2*mass u 1 = n*(2*u-n-1) := by
      simp only [mass,div_one,one_mul]
      change 2*u^2*((n*u-n*(n+1)/2)/u^2) = _
      field_simp; ring
    rw [hx]
    have h5 : u ≤ m+1 + u*(r-1) := by linarith only [h4,hw]
    linarith only [hcross,mul_le_mul_of_nonneg_left h5 (show 0 ≤ n by linarith),
      mul_le_mul_of_nonneg_right hn (mul_nonneg hu0.le (sub_nonneg.mpr hr.le))]
  change _ ≤ m*(m+1)
  linarith only [ha,hb,hs,mul_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg u)]

/-- The leading quadratic Chernoff bound with tilt (r−1)/2. -/
lemma tilt_floor (hr : 1 < r) (hu : r ≤ u) :
    (r-1)^2 * (1/16 - (r-1)/2) ≤
      (r-1)/2 * (mass u 1 - mass u r) - (r-1)^2/4 * mass u 1 := by
  have h := mass_gap hr hu
  rw [mul_assoc] at h
  have h1 := mul_le_mul_of_nonneg_left (slope_bound hr hu) (sub_nonneg.mpr hr.le)
  have hu0 : 0 < u := by linarith
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu0)
  linarith only [mul_le_mul_of_nonneg_left (h1.trans h) (sub_nonneg.mpr hr.le)]

lemma cost_lower (hr : 1 < r) (hu : r ≤ u) :
    1/16 - (r-1)/2 ≤ cost u r / (r-1)^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hr)),mul_comm]
  apply (tilt_floor hr hu).trans
  let a := √(mass u 1)
  let b := √(mass u r)
  have ha : a^2 = mass u 1 := sq_sqrt (mass_nonneg one_pos (hr.le.trans hu))
  have hb : b^2 = mass u r := sq_sqrt (mass_nonneg (by linarith) hu)
  change _ ≤ (a-b)^2
  rw [← ha,← hb]
  linarith only [sq_nonneg ((a-b)-(r-1)/2*a),
    mul_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg (a-b))]

lemma mass_two (hr : 1 < r) (hr2 : r ≤ 2) :
    mass 2 1 = 1/4 ∧ mass 2 r = (2-r)/4 := by
  have hr0 : 0 < r := by linarith
  have hf : ⌊2/r⌋₊ = 1 := by
    apply (Nat.floor_eq_iff (by positivity : 0 ≤ 2/r)).mpr
    norm_num
    exact ⟨(one_le_div hr0).mpr hr2, (div_lt_iff₀ hr0).mpr (by linarith)⟩
  have ha : mass 2 1 = 1/4 := by norm_num [mass]
  have hb : mass 2 r = (2-r)/4 := by simp only [mass,hf,Nat.cast_one]; ring
  exact ⟨ha,hb⟩

def tilt (u r : ℝ) : ℝ :=
  ((r-1)/2 * (mass u 1 - mass u r) - (r-1)^2/4 * mass u 1) / (r-1)^2

lemma tilt_two (hr : 1 < r) (hr2 : r ≤ 2) : tilt 2 r = 1/16 := by
  obtain ⟨ha,hb⟩ := mass_two hr hr2
  rw [tilt,ha,hb,div_eq_iff (sq_pos_of_pos (sub_pos.mpr hr)).ne']
  ring

theorem tilt_limit : Tendsto (fun r => ⨅ u : Set.Ici r, tilt u.val r)
    (𝓝[>] 1) (𝓝 (1/16)) := by
  have he : ∀ᶠ r : ℝ in 𝓝[>] 1, 1/16 - (r-1)/2 ≤ (⨅ u : Set.Ici r, tilt u.val r) ∧
      (⨅ u : Set.Ici r, tilt u.val r) ≤ 1/16 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (1:ℝ) < 2 by norm_num))] with r hr h2
    have hx : 1 < r := hr
    have hl : ∀ u : Set.Ici r, 1/16 - (r-1)/2 ≤ tilt u.val r := by
      intro u
      rw [tilt,le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hx)),mul_comm]
      exact tilt_floor hx u.property
    refine ⟨le_ciInf hl, ?_⟩
    have h := ciInf_le (f := fun u : Set.Ici r => tilt u.val r)
      ⟨1/16 - (r-1)/2,by rintro _ ⟨u,rfl⟩; exact hl u⟩ ⟨2,show r ≤ 2 from le_of_lt h2⟩
    exact h.trans_eq (tilt_two hx (le_of_lt h2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ tendsto_const_nhds
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)
  simpa [ContinuousWithinAt] using
    (show Continuous (fun r : ℝ => 1/16 - (r-1)/2) by fun_prop).continuousWithinAt
      (x := 1) (s := Set.Ioi 1)

lemma cost_two (hr : 1 < r) (hr2 : r ≤ 2) :
    cost 2 r / (r-1)^2 = 1 / (4*(1+√(2-r))^2) := by
  obtain ⟨ha,hb⟩ := mass_two hr hr2
  let s := √(2-r)
  have hs : s^2 = 2-r := sq_sqrt (by linarith)
  have hx : r-1 = (1-s)*(1+s) := by linarith
  have h4 : √(4:ℝ) = 2 := by norm_num
  rw [cost,ha,hb,sqrt_div (by norm_num),sqrt_one,sqrt_div (by linarith),h4]
  change (1/2-s/2)^2 / (r-1)^2 = 1 / (4*(1+s)^2)
  have hp : 0 < 1+s := by unfold s; positivity
  have hpos : 0 < r-1 := by linarith
  field_simp
  rw [hx]
  ring

def optimum (r : ℝ) : ℝ := ⨅ u : Set.Ici r, cost u.val r / (r-1)^2

theorem optimum_bounds (hr : 1 < r) (hr2 : r ≤ 2) :
    1/16 - (r-1)/2 ≤ optimum r ∧ optimum r ≤ 1/16 + (r-1) := by
  have hl : ∀ u : Set.Ici r, 1/16 - (r-1)/2 ≤ cost u.val r / (r-1)^2 :=
    fun u => cost_lower hr u.property
  constructor
  · exact le_ciInf hl
  have h := ciInf_le (f := fun u : Set.Ici r => cost u.val r / (r-1)^2)
    ⟨1/16 - (r-1)/2,by rintro _ ⟨u,rfl⟩; exact hl u⟩ ⟨2,hr2⟩
  apply h.trans
  rw [cost_two hr hr2]
  let s := √(2-r)
  have hs : s^2 = 2-r := sq_sqrt (by linarith)
  have h0 : 0 ≤ s := sqrt_nonneg _
  change 1 / (4*(1+s)^2) ≤ _
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ (1+s)^2 from
    one_le_pow₀ (by linarith)) (sub_nonneg.mpr hr.le),hs,
    mul_nonneg h0 (show 0 ≤ 1-s by nlinarith),hr]

theorem optimum_limit : Tendsto optimum (𝓝[>] 1) (𝓝 (1/16)) := by
  have he : ∀ᶠ r : ℝ in 𝓝[>] 1, 1/16 - (r-1)/2 ≤ optimum r ∧
      optimum r ≤ 1/16 + (r-1) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (1:ℝ) < 2 by norm_num))]
      with r h h2
    exact optimum_bounds h (le_of_lt h2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ (he.mono fun _ h => h.1)
    (he.mono fun _ h => h.2)
  · simpa [ContinuousWithinAt] using (show Continuous (fun r : ℝ => 1/16 - (r-1)/2) by fun_prop).continuousWithinAt
      (x := 1) (s := Set.Ioi 1)
  · simpa [ContinuousWithinAt] using (show Continuous (fun r : ℝ => 1/16 + (r-1)) by fun_prop).continuousWithinAt
      (x := 1) (s := Set.Ioi 1)

#print axioms tilt_floor
#print axioms tilt_two
#print axioms tilt_limit
#print axioms cost_lower
#print axioms cost_two
#print axioms optimum_bounds
#print axioms optimum_limit

end Profile
end Delay
