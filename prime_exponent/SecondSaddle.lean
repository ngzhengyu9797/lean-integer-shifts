import PrefRate
open Real Filter Topology
noncomputable section
namespace Delay.Observation.SecondOrder
open Endpoint SharpSum Prefactor
variable {k N H q d j : ℕ} {a : ℕ → ℕ} {x y z u r b c δ w : ℝ}

/-- The two minimizers bound the logarithm without expanding the large powers. -/
lemma saddle_log (h : Room H N q d) (hj : j ≤ d) :
    j*log (1-root H N j^2) ≤ log (saddle H N j) ∧
    log (saddle H N j) ≤ j*log (1-((N:ℝ)/H)^2) := by
  have ⟨hs,_,hn,hq⟩ := h
  have hH : 0 < H := by omega
  have hy : 0 < (N:ℝ)/H := by positivity
  have hy' : (N:ℝ)/H < 1 := (div_lt_one (by positivity)).mpr
    (by exact_mod_cast (by omega : N < H))
  have he : ((H:ℝ)-N)*(N/H:ℝ)+((H:ℝ)-2*(0:ℕ))*((N:ℝ)/H)^2=N := by
    rw [Nat.cast_zero]; field_simp; ring
  obtain ⟨hx,_,hx',he'⟩ := root_spec h hj
  have ha := tangent hy hy' hx (by linarith) (by omega) he
  have hb := tangent hx (by linarith) hy hy' (by omega) he'
  rw [saddle,log_exp]
  simp only [Prefactor.phi,Nat.cast_zero,zero_mul] at ha hb ⊢
  constructor <;> linarith only [ha,hb]

lemma log_remainder (hx : 0 < x) (hx' : x ≤ 1/4) :
    -(x^2+2*x^4) ≤ log (1-x^2) := by
  have hp : 0 < 1-x^2 := by nlinarith
  have he := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at he
  have hb : (1-x^2)⁻¹ ≤ (x^2+2*x^4)+1 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith only [mul_nonneg (show 0 ≤ 1-2*x^2 by nlinarith) (show 0 ≤ x^4 by positivity)]
  linarith

lemma square_error (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ 2*y)
    (hr : y ≤ r) (hd : r ≤ δ) (he : x-y ≤ 2*δ*x^2) :
    x^2+2*x^4 ≤ y^2+56*δ^2*r^2 := by
  have hr' := hy.trans_le hr
  have hd' := hr'.trans_le hd
  have h1 : x^2 ≤ 4*r^2 := by
    have := pow_le_pow_left₀ hx.le (by linarith : x ≤ 2*r) 2
    linarith
  have h2 : x^2 ≤ 4*δ^2 := by nlinarith
  have h3 : x^2-y^2 ≤ 24*δ^2*r^2 := by
    have hh : x-y ≤ 8*δ*r^2 := by
      linarith only [he,mul_le_mul_of_nonneg_left h1 hd'.le]
    have ht := mul_le_mul hh (by linarith : x+y ≤ 3*δ) (by positivity) (by positivity)
    linarith only [ht]
  linarith only [h3,mul_le_mul h1 h2 (sq_nonneg _) (by positivity)]

end Delay.Observation.SecondOrder
