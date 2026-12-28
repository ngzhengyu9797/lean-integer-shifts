import PrefRate
open Real Filter Topology
noncomputable section
namespace Delay.Observation.SecondOrder
open Endpoint SharpSum Prefactor
variable {k N H q d j : ℕ} {a : ℕ → ℕ} {x y z u r b c δ w : ℝ}

/-- The loss in replacing (d-1)(N/H)^2 by d(N/(H-1))^2 is at most 3(N/q)^2. -/
lemma rounding {p : ℝ} (hp : 0 < p) (hd : 1 ≤ w) (hd' : w ≤ p)
    (hy : 0 < y) (hz : z ≤ r) (he : p*(z-y)=y) :
    0 ≤ w*z^2-(w-1)*y^2 ∧ w*z^2-(w-1)*y^2 ≤ 3*r^2 := by
  have hzy : 0 < z-y := pos_of_mul_pos_right (show 0 < p*(z-y) by rwa [he]) hp.le
  have h1 : w*(z-y) ≤ r := by
    linarith only [mul_le_mul_of_nonneg_right hd' hzy.le,he,hzy,hz]
  have h2 : y^2 ≤ r^2 := pow_le_pow_left₀ hy.le (by linarith) 2
  constructor
  · linarith only [mul_nonneg (show 0 ≤ w by linarith)
      (show 0 ≤ z^2-y^2 by nlinarith),sq_nonneg y]
  have ht := mul_le_mul h1 (by linarith : z+y ≤ 2*r) (by linarith) (by linarith)
  linarith only [ht,h2]

lemma inverse_square (hd : 0 < δ) (hu : δ ≤ 1) :
    1-2*δ+δ^2 ≤ 1/(1+δ)^2 ∧ 1/(1+δ)^2 ≤ 1-2*δ+3*δ^2 := by
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · linarith only [sq_nonneg δ, mul_le_mul_of_nonneg_right
      (show δ^2 ≤ 1 by nlinarith) (sq_nonneg δ)]
  linarith only [show 0 ≤ δ^3 by positivity,show 0 ≤ δ^4 by positivity]

lemma length_bounds (h : Room H N q d) :
    let δ := (d:ℝ)/q
    let r := (N:ℝ)/q
    let W := d*r^2
    let B := ((d:ℝ)-1)*((N:ℝ)/H)^2
    W-2*δ*W+δ^2*W-3*r^2 ≤ B ∧ B ≤ W-2*δ*W+3*δ^2*W := by
  obtain ⟨hs,hd,hn,hq⟩ := h
  have hq' : 0 < q := by omega
  have hH : 0 < H := by omega
  have hp : 0 < (q:ℝ)+d := by positivity
  have ha : (N:ℝ)/((q:ℝ)+d) ≤ (N:ℝ)/q :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by simp)
  have he : ((q:ℝ)+d)*((N:ℝ)/((q:ℝ)+d)-(N:ℝ)/H)=(N:ℝ)/H := by
    rw [hs,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  obtain ⟨hl,hu⟩ := rounding hp (show (1:ℝ) ≤ d by exact_mod_cast hd)
    (by simp) (by positivity) ha he
  obtain ⟨h1,h2⟩ := inverse_square (show 0 < (d:ℝ)/q by positivity)
    ((div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : d ≤ q)))
  have hw : 0 ≤ (d:ℝ)*((N:ℝ)/q)^2 := by positivity
  have h3 : 1/(1+(d:ℝ)/q)^2*(d*((N:ℝ)/q)^2) = d*((N:ℝ)/((q:ℝ)+d))^2 := by
    field_simp
  have hx := mul_le_mul_of_nonneg_right h1 hw
  have hy := mul_le_mul_of_nonneg_right h2 hw
  rw [h3] at hx hy
  dsimp only
  constructor <;> linarith only [hx,hy,hl,hu]

end Delay.Observation.SecondOrder
