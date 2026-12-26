import Sharpness
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r k : ℕ} {S : State}


variable {L : ℝ}

lemma cost_gap_any (h : Pair N p q) (hi : i < N) :
    0 ≤ cost q i - cost p i ∧ cost q i - cost p i ≤ 4*(N:ℝ)*(p-q:ℝ)/q^2 := by
  have nq : 2*(N:ℝ) ≤ q := by exact_mod_cast h.first
  have pq : (q:ℝ) ≤ p := by exact_mod_cast h.order
  have ep : (0:ℝ) ≤ p-q := sub_nonneg.mpr pq
  have ni : (i:ℝ) < N := by exact_mod_cast hi
  have q0 : (0:ℝ) < q := by exact_mod_cast h.hq
  have qi : 0 < (q:ℝ)-i := by linarith
  have pi : 0 < (p:ℝ)-i := by linarith
  have e : cost q i - cost p i = (i:ℝ)*(p-q:ℝ)/(((q:ℝ)-i)*(p-i)) := by
    unfold cost; field_simp; ring
  rw [e]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (N:ℝ)*(p-q:ℝ)/((q/2:ℝ)*(q/2:ℝ)) := by
      refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ni.le
        (show (0:ℝ) ≤ p-q from ep)) (by positivity)) ?_
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul (by linarith) (by linarith) (by positivity) qi.le
    _ = _ := by field_simp; ring

lemma initial_any (h : Pair N p q) :
    0 ≤ -diff N p q ∅ ∧ -diff N p q ∅ ≤ 4*(N:ℝ)^2*(p-q:ℝ)/q^2 := by
  have h0 (a : ℕ) : K a ∅ = 0 := by simp [K,res]
  rw [diff,neg_sub,leftTime,leftTime,h0,h0,← sum_sub_distrib]
  constructor
  · exact sum_nonneg fun _ hi => (cost_gap_any h (mem_Ico.mp hi).2).1
  · apply le_trans (sum_le_card_nsmul _ _ (4*(N:ℝ)*(p-q:ℝ)/q^2)
      fun _ hi => (cost_gap_any h (mem_Ico.mp hi).2).2)
    simp only [Nat.card_Ico,tsub_zero,nsmul_eq_mul]
    exact le_of_eq (by ring)


structure ClosePair (N p q : ℕ) (L : ℝ) : Prop where
  one : 1 ≤ L
  low : (N:ℝ)^2 ≤ q*L^2
  high : (q:ℝ)*L^2 ≤ 2*(N:ℝ)^2
  gap : 4*(N:ℝ)^2*(p-q:ℝ)/q^2 ≤ L/1000000

lemma ClosePair.pos (a : ClosePair N p q L) : 0 < L := zero_lt_one.trans_le a.one

lemma close_bias (h : Pair N p q) (a : ClosePair N p q L) :
    -L/1000000 ≤ diff N p q ∅ ∧ diff N p q ∅ ≤ 0 := by
  obtain ⟨h0,hi⟩ := initial_any h
  constructor <;> linarith [a.gap]

lemma close_second (h : Pair N p q) (hn : 2 ≤ N) (a : ClosePair N p q L) :
    L^2/16 ≤ moment N p q N 2 := by
  have hq := h.hq
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
  apply le_trans _ (second_lo h le_rfl)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [a.high]

lemma close_fourth (h : Pair N p q) (a : ClosePair N p q L) :
    moment N p q N 4 ≤ 209*L^4 := by
  have hq := h.hq
  have hl := a.one
  have hl0 := a.pos
  have hd : diff N p q ∅ ^ 2 ≤ L^2 := by
    obtain ⟨h1,h2⟩ := close_bias h a
    nlinarith
  have hd4 : diff N p q ∅ ^ 4 ≤ L^4 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) hd 2
  have hr : N * rate N q ≤ 4*L^2 := by
    rw [rate,← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [a.low]
  have h2 : 8*(diff N p q ∅ ^ 2 + N*rate N q)+12 ≤ 52*L^2 := by nlinarith
  apply le_trans (fourth_hi h le_rfl)
  have hv := rate_nn N q
  have hu := mul_le_mul hr h2 (by positivity) (by positivity)
  linarith only [hd4,hu]

theorem close_excess (h : Pair N p q) (hn : 2 ≤ N) (a : ClosePair N p q L) :
    L/10000 ≤ avg (p*q) N (excess N p q) := by
  have hl := a.pos
  have b := positive_avg h (show 0 < 128*L by positivity)
  have hu := mul_le_mul_of_nonneg_left (close_fourth h a) (show 0 ≤ 1/(128*L)^2 by positivity)
  rw [show 1/(128*L)^2 * (209*L^4) = (209/16384)*L^2 by field_simp; ring] at hu
  have hd := mul_le_mul_of_nonneg_left (close_bias h a).1 hl.le
  apply le_of_mul_le_mul_left _ hl
  linarith only [b,hu,hd,close_second h hn a,sq_nonneg L]


end Delay

