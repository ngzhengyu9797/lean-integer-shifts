import FloorCost
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r k : ℕ} {S : State}


lemma price_decreases {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    price N y ≤ price N x := by
  have := cpos
  have := bcpos
  unfold price
  gcongr

lemma barrier_weight (hn : 2 ≤ N) (hq : 2*N ≤ q) (ht : N ≤ t) (ht' : t ≤ 2*N)
    (hb : 1 ≤ barrier N q) :
    P H t (middle N H q) * (barrier N q + |mu H q t - N|)^2 ≤ 4*price N (barrier N q) := by
  have hp := P_nn H t (middle N H q)
  have hb0 := zero_lt_one.trans_le hb
  rcases le_total |mu H q t - N| (barrier N q) with h|h
  · have he := pow_le_pow_left₀ (by positivity : 0 ≤ barrier N q + |mu H q t - N|)
      (by linarith : barrier N q + |mu H q t - N| ≤ 2*barrier N q) 2
    linarith only [mul_le_mul_of_nonneg_left he hp,middle_floor (H:=H) hn hq ht ht' hb0]
  · have he := pow_le_pow_left₀ (by positivity : 0 ≤ barrier N q + |mu H q t - N|)
      (by linarith : barrier N q + |mu H q t - N| ≤ 2*|mu H q t - N|) 2
    have hu := (middle_cost hn hq ht ht' (hb0.trans_le h)).trans (price_decreases hb0 h)
    linarith only [mul_le_mul_of_nonneg_left he hp,hu]

def earlyCost (N q : ℕ) := 1600*price N (barrier N q) / barrier N q

lemma early_sum (hn : 2 ≤ N) (hq : 2*N ≤ q) (H : ℕ)
    (hb : 1 ≤ barrier N q) :
    ∑ i ∈ range N, P H (N+i) (middle N H q) ≤ earlyCost N q := by
  let B := barrier N q
  let f := fun i => phi B (mu H q (N+i)-N)
  have h0 : 0 < B := zero_lt_one.trans_le hb
  have hc : 0 ≤ price N B := by have := cpos; have := bcpos; unfold price; positivity
  by_cases hh : q ≤ H
  · calc
      _ ≤ ∑ i ∈ range N, (800*price N B/B)*(f (i+1)-f i) := by
        apply sum_le_sum
        intro i hi
        have ht : N+i ≤ 2*N := by have := mem_range.mp hi; omega
        have hs : mu H q (N+i) - N + 1/100 ≤ mu H q (N+(i+1)) - N := by
          rw [← Nat.add_assoc]
          linarith only [slope hq hn hh ht]
        have he := phi_step hb hs
        have hu := barrier_weight (H:=H) hn hq (Nat.le_add_right _ _) ht hb
        apply le_of_mul_le_mul_right _ (by positivity : 0 < (B+|mu H q (N+i)-N|)^2)
        apply le_trans hu
        rw [mul_assoc]
        apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 800*price N B/B))
        change 4*price N B ≤ 800*price N B/B * (B/200)
        exact le_of_eq (by field_simp; ring)
      _ ≤ _ := by
        rw [← mul_sum,sum_range_sub]
        have he : f N - f 0 ≤ 2 := by
          unfold f
          linarith only [(phi_bounds hb (mu H q (N+N)-N)).2,(phi_bounds hb (mu H q (N+0)-N)).1]
        apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
        change _ ≤ 1600*price N B/B
        exact le_of_eq (by ring)
  · have he (t : ℕ) : P H t (middle N H q) = 0 := by
      apply P_box
      rintro s _ _ ⟨_,r,_,h,_⟩
      omega
    simp only [he,sum_const_zero]
    change 0 ≤ 1600*price N B/B
    positivity

end Delay

