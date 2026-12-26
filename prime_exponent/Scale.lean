import Bridge
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : State}


variable {L : ℝ}

lemma start_cost_gap (h : Pair N p q) (he : p = q + 2*N) (hi : i < N) :
    0 ≤ cost q i - cost p i ∧ cost q i - cost p i ≤ 8*(N:ℝ)^2/q^2 := by
  have nq : 2*(N:ℝ) ≤ q := by exact_mod_cast h.first
  have pq : (q:ℝ) ≤ p := by exact_mod_cast h.order
  have ep : (p:ℝ) = q + 2*N := by exact_mod_cast he
  have ni : (i:ℝ) < N := by exact_mod_cast hi
  have q0 : (0:ℝ) < q := by exact_mod_cast h.hq
  have qi : 0 < (q:ℝ)-i := by linarith
  have pi : 0 < (p:ℝ)-i := by linarith
  have e : cost q i - cost p i = (i:ℝ)*(2*N)/(((q:ℝ)-i)*(p-i)) := by
    unfold cost; field_simp; rw [ep]; ring
  rw [e]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (N:ℝ)*(2*N)/((q/2:ℝ)*(q/2:ℝ)) := by
      refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ni.le
        (show (0:ℝ) ≤ 2*N by positivity)) (by positivity)) ?_
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul (by linarith) (by linarith) (by positivity) qi.le
    _ = _ := by field_simp; ring

lemma initial_diff (h : Pair N p q) (he : p = q + 2*N) :
    0 ≤ -diff N p q ∅ ∧ -diff N p q ∅ ≤ 8*(N:ℝ)^3/q^2 := by
  have h0 (a : ℕ) : K a ∅ = 0 := by simp [K,res]
  rw [diff,neg_sub,leftTime,leftTime,h0,h0,← sum_sub_distrib]
  constructor
  · exact sum_nonneg fun _ hi => (start_cost_gap h he (mem_Ico.mp hi).2).1
  · apply le_trans (sum_le_card_nsmul _ _ (8*(N:ℝ)^2/q^2)
      fun _ hi => (start_cost_gap h he (mem_Ico.mp hi).2).2)
    simp only [Nat.card_Ico,tsub_zero,nsmul_eq_mul]
    exact le_of_eq (by ring)

structure Scale (N q : ℕ) (L : ℝ) : Prop where
  one : 1 ≤ L
  size : (N:ℝ) = 10^9*L^3
  low : (N:ℝ)^2 ≤ q*L^2
  high : (q:ℝ)*L^2 ≤ 2*(N:ℝ)^2

lemma Scale.pos (a : Scale N q L) : 0 < L := zero_lt_one.trans_le a.one

lemma small_bias (h : Pair N p q) (he : p = q+2*N) (a : Scale N q L) :
    -L/1000000 ≤ diff N p q ∅ ∧ diff N p q ∅ ≤ 0 := by
  obtain ⟨h0,hi⟩ := initial_diff h he
  have hn := h.pos
  have hq := h.hq
  have hl := a.pos
  have ht : 8*(N:ℝ)^3/q^2 ≤ L/1000000 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by positivity)
    calc
      _ = 8*((N:ℝ)^2/q)^2 := by ring
      _ ≤ 8*(L^2)^2 := by
        have hh : (N:ℝ)^2/q ≤ L^2 := by rw [div_le_iff₀ (by positivity)]; linarith [a.low]
        gcongr
      _ ≤ _ := by rw [a.size]; nlinarith [show 0 ≤ L^4 by positivity]
  constructor <;> linarith

lemma scaled_second (h : Pair N p q) (hn : 2 ≤ N) (a : Scale N q L) :
    L^2/16 ≤ moment N p q N 2 := by
  have hq := h.hq
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
  apply le_trans _ (second_lo h le_rfl)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [a.high]

lemma scaled_fourth (h : Pair N p q) (he : p = q+2*N) (a : Scale N q L) :
    moment N p q N 4 ≤ 209*L^4 := by
  have hq := h.hq
  have hl := a.one
  have hl0 := a.pos
  have hd : diff N p q ∅ ^ 2 ≤ L^2 := by
    obtain ⟨h1,h2⟩ := small_bias h he a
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

theorem scaled_excess (h : Pair N p q) (he : p = q+2*N) (hn : 2 ≤ N) (a : Scale N q L) :
    L/10000 ≤ avg (p*q) N (excess N p q) := by
  have hl := a.pos
  have b := positive_avg h (show 0 < 128*L by positivity)
  have hu := mul_le_mul_of_nonneg_left (scaled_fourth h he a) (show 0 ≤ 1/(128*L)^2 by positivity)
  rw [show 1/(128*L)^2 * (209*L^4) = (209/16384)*L^2 by field_simp; ring] at hu
  have hd := mul_le_mul_of_nonneg_left (small_bias h he a).1 hl.le
  apply le_of_mul_le_mul_left _ hl
  linarith only [b,hu,hd,scaled_second h hn a,sq_nonneg L]

end Delay

