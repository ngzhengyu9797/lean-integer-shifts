import SecondSaddle
import SecondLength
open Real Filter Topology
noncomputable section
namespace Delay.Observation.SecondOrder
open Endpoint SharpSum Prefactor
variable {k N H q d j : ℕ} {a : ℕ → ℕ} {x y z u r b c δ w : ℝ}

lemma root_shift (h : Room H N q d) (hj : j ≤ d) :
    root H N j - (N:ℝ)/H ≤ 2*((d:ℝ)/q)*root H N j^2 := by
  have ⟨hs,_,_,hq⟩ := h
  have hH : 0 < H := by omega
  have hq' : 0 < q := by omega
  obtain ⟨hx,_,_,he⟩ := root_spec h hj
  let x := root H N j
  have ha : (H:ℝ)*(1+x)*(x-(N:ℝ)/H) = 2*j*x^2 := by
    rw [mul_sub,mul_comm (H:ℝ) (1+x),mul_assoc (1+x) (H:ℝ) ((N:ℝ)/H),mul_div_cancel₀ _ (by positivity)]
    unfold x
    linarith only [he]
  have hb : (j:ℝ)/H ≤ (d:ℝ)/q :=
    div_le_div₀ (by positivity) (by exact_mod_cast hj) (by positivity)
      (by exact_mod_cast (by omega : q ≤ H))
  have hc : 0 < x := hx
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg x))
  apply le_of_mul_le_mul_left _ (show 0 < (H:ℝ)*(1+x) by positivity)
  rw [ha,show (H:ℝ)*(1+x)*(2*(j/H)*x^2) = (1+x)*(2*j*x^2) by field_simp]
  exact le_mul_of_one_le_left (by positivity) (by linarith)

lemma saddle_error (h : Room H N q d) (hj : j ≤ d) (hn : N ≤ d) :
    let y := (N:ℝ)/H
    let r := (N:ℝ)/q
    let δ := (d:ℝ)/q;
    -(j*y^2)-56*δ^2*(d*r^2) ≤ log (saddle H N j) ∧
      log (saddle H N j) ≤ -(j*y^2) := by
  have ⟨hs,_,_,hq⟩ := h
  have hH : 0 < H := by omega
  have hq' : 0 < q := by omega
  have hy : 0 < (N:ℝ)/H := by have := h.large; positivity
  have hy' : (N:ℝ)/H < 1 := (div_lt_one (by positivity)).mpr
    (by exact_mod_cast (by omega : N < H))
  have hr : (N:ℝ)/H ≤ (N:ℝ)/q := div_le_div_of_nonneg_left (by positivity)
    (by positivity) (by exact_mod_cast (by omega : q ≤ H))
  have hd : (N:ℝ)/q ≤ (d:ℝ)/q := div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  obtain ⟨hx,hx',hu,_⟩ := root_spec h hj
  obtain ⟨ha,hb⟩ := saddle_log h hj
  have hc := square_error hx hy hx' hr hd (root_shift h hj)
  have he := log_remainder hx hu
  have ht := log_le_sub_one_of_pos (by nlinarith : 0 < 1-((N:ℝ)/H)^2)
  have hj' : 0 ≤ (j:ℝ) := by positivity
  dsimp only
  constructor
  · have hh := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ d by exact_mod_cast hj)
      (show 0 ≤ ((d:ℝ)/q)^2*((N:ℝ)/q)^2 by positivity)
    linarith only [ha,hh,mul_le_mul_of_nonneg_left he hj',mul_le_mul_of_nonneg_left hc hj']
  linarith only [hb,mul_le_mul_of_nonneg_left ht hj']

theorem expansion (h : Room H N q d) (hn : N ≤ d) :
    let r := (N:ℝ)/q
    let δ := (d:ℝ)/q
    let W := d*r^2
    let e := log (saddle H N (d-1))+W-2*δ*W;
    -59*δ^2*W ≤ e ∧ e ≤ 3*r^2-δ^2*W := by
  have ⟨hl,hu⟩ := length_bounds h
  have ⟨ha,hb⟩ := saddle_error h (Nat.sub_le d 1) hn
  rw [Nat.cast_sub h.gap,Nat.cast_one] at ha hb
  dsimp only
  constructor <;> linarith only [ha,hb,hl,hu]

end Delay.Observation.SecondOrder
