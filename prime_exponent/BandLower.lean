import TiltBounds
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r k : ℕ} {S : State}
variable {L W D A B x y z v a : ℝ}


open Real

structure Band (N q p : ℕ) (L F : ℝ) : Prop where
  lo : L^4 ≤ F*q
  hi : (q:ℝ) ≤ F*L^4
  gap : (p:ℝ) ≤ q + F*N

variable {F : ℝ}

def strength (F : ℝ) := 256*F*(4*F^3+2)
def amplitude (F : ℝ) := exp (16*(strength F)^2*F)*strength F

lemma strong (hf : 1 ≤ F) : 1 ≤ strength F := by
  unfold strength
  have := one_le_pow₀ hf (n:=3)
  nlinarith

lemma band_bias (h : Pair N p q) (hl : 0 < L) (hn : (N:ℝ) = L^3)
    (hf : 1 ≤ F) (hb : Band N q p L F) :
    -(4*F^3*L) ≤ diff N p q ∅ ∧ diff N p q ∅ ≤ 0 := by
  have hq := h.hq
  have hf0 : 0 < F := by linarith
  obtain ⟨h1,h2⟩ := initial_any h
  have he : 4*(N:ℝ)^2*(p-q:ℝ)/q^2 ≤ 4*F^3*L := by
    rw [div_le_iff₀ (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_left
      (show (p:ℝ)-q ≤ F*N by linarith only [hb.gap]) (by positivity))
    rw [hn]
    have hs := pow_le_pow_left₀ (by positivity) hb.lo 2
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*F*L by positivity)]
  constructor <;> linarith

lemma band_excess (h : Pair N p q) (h2 : 2 ≤ N) (hl : 8*strength F ≤ L)
    (hn : (N:ℝ) = L^3) (hf : 1 ≤ F) (hb : Band N q p L F) :
    L / amplitude F ≤ avg (p*q) N (excess N p q) := by
  have hq := h.hq
  have hf0 : 0 < F := by linarith
  have hj := strong hf
  have hl0 : 0 < L := by linarith
  let J := strength F
  have hj0 : 0 < J := zero_lt_one.trans_le hj
  have ha : 2*(J/L) ≤ 1/4 := by rw [← mul_div_assoc,div_le_iff₀ hl0]; change 8*J ≤ L at hl; linarith
  obtain ⟨hlo,hhi⟩ := band_bias h hl0 hn hf hb
  have h3 : 2 ≤ (J/L)*diff N p q ∅ + N*((N:ℝ)-1)*((J/L)^2/(8*q))/16 := by
    have he : -(J*(4*F^3)) ≤ (J/L)*diff N p q ∅ := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ J/L))
      exact le_of_eq (by field_simp)
    have hs : (N:ℝ)^2 ≤ 2*N*((N:ℝ)-1) := by
      have : (2:ℝ) ≤ N := by exact_mod_cast h2
      nlinarith
    have hm : J^2/(256*F) ≤ N*((N:ℝ)-1)*((J/L)^2/(8*q))/16 := by
      field_simp
      have hu := mul_le_mul_of_nonneg_left hb.hi (sq_nonneg L)
      have hv : (N:ℝ)^2 = L^6 := by rw [hn]; ring
      nlinarith only [mul_le_mul_of_nonneg_left hs hf0.le,hu,congrArg (F * ·) hv]
    have hj' : J^2/(256*F) = J*(4*F^3+2) := by
      rw [sq,div_eq_iff (by positivity)]
      nth_rw 2 [show J = 256*F*(4*F^3+2) from rfl]
      ring
    change 1 ≤ J at hj
    linarith only [hm,hj',he,hj]
  have h4 : 2*(J/L)*diff N p q ∅ + N*(2*(J/L))^2*rate N q ≤ 16*J^2*F := by
    apply le_trans (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) hhi))
    unfold rate
    rw [hn]; field_simp
    linarith only [hb.lo]
  have ha' := tilt_payoff h (by positivity) ha h3 h4
  have hx : 0 < amplitude F := by unfold amplitude; positivity
  rw [div_le_iff₀ hx]
  change 1 ≤ (exp (16*J^2*F)*(J/L))*_ at ha'
  change L ≤ _ * (exp (16*J^2*F)*J)
  field_simp at ha'
  linarith only [ha']

end Delay

