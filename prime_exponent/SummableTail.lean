import PrimeScale
open Finset Real Filter
open scoped BigOperators Classical
noncomputable section
namespace Delay
variable {N H q p t k d m : ℕ} {R : ℕ → ℕ} {x y z g : ℝ}

lemma six_hits (hp : 0 < p) (hh : p ≤ H) (ht : t ≤ 2*N)
    {A : State → Prop} (h : ∀ s, A s → K p s + 6 ≤ t) :
    P H t A ≤ (8*(N:ℝ)^2/p)^6 := by
  have ha := repeats_aux (t:=t) hp hh t 6 ∅ (by simp [K,res]) (by simp [K,res])
  simp only [show K p ∅ = 0 by simp [K,res],zero_add] at ha
  apply (P_mono h).trans
  apply ha.trans
  have ht' : (t:ℝ) ≤ 2*N := by exact_mod_cast ht
  rw [show (t:ℝ)*(t*(2/p)) = 2*t^2/p by ring]
  gcongr (?_ / _) ^ 6
  nlinarith

lemma mix_tail (hx : 0 ≤ x) (he : x * exp g ≤ 2) (hy : x ≤ y^6) :
    x * exp (2*g/3) ≤ 2*y^2 := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  calc
    _ = (x * exp g)^2 * x := by
      rw [mul_pow,mul_pow,← exp_nat_mul,← exp_nat_mul]
      norm_num
      rw [show 3*(2*g/3) = 2*g by ring]; ring
    _ ≤ 2^2 * y^6 := by gcongr
    _ ≤ _ := by nlinarith only [show 0 ≤ y^6 by positivity]

lemma many_tail (hn : 0 < N) (ht : t ≤ 2*N) (hg : 0 ≤ g)
    (I : Finset ℕ) (A : ℕ → State → Prop) {B : State → Prop}
    (cover : ∀ s, B s → ∃ i ∈ I, A i s)
    (rangeI : ∀ i ∈ I, 0 < i ∧ i ≤ H)
    (dev : ∀ i ∈ I, P H t (A i) * exp g ≤ 2)
    (hit : ∀ i ∈ I, ∀ s, A i s → K i s + 6 ≤ t) :
    P H t B * exp (2*g/3) ≤ 258*(N:ℝ)^2 := by
  apply le_trans (mul_le_mul_of_nonneg_right (P_union I A cover) (exp_pos _).le)
  rw [sum_mul,← sum_filter_add_sum_filter_not I (fun i => i < N^2)]
  have h1 : ∑ i ∈ I.filter (fun i => i < N^2), P H t (A i) * exp (2*g/3) ≤ 2*(N:ℝ)^2 := by
    have hs : I.filter (fun i => i < N^2) ⊆ range (N^2) :=
      fun i hi => mem_range.mpr (mem_filter.mp hi).2
    apply le_trans (sum_le_card_nsmul _ _ 2 ?_)
    · rw [nsmul_eq_mul,mul_comm]
      have hc := card_le_card hs
      rw [card_range] at hc
      gcongr
      exact_mod_cast hc
    intro i hi
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith : 2*g/3 ≤ g))
      (P_nn _ _ _)).trans (dev i (mem_filter.mp hi).1)
  let J := I.filter (fun i => ¬ i < N^2)
  have h2 : ∑ i ∈ J, P H t (A i) * exp (2*g/3) ≤ 256*(N:ℝ)^2 := by
    calc
      _ ≤ ∑ i ∈ J, 128*(N:ℝ)^4 * (1/(i:ℝ)^2) := by
        apply sum_le_sum
        intro i hi
        have hu := (mem_filter.mp hi).1
        obtain ⟨hp,hh⟩ := rangeI i hu
        apply le_trans (mix_tail (P_nn _ _ _) (dev i hu) (six_hits hp hh ht (hit i hu)))
        exact le_of_eq (by ring)
      _ ≤ _ := by
        rw [← mul_sum]
        apply le_trans (mul_le_mul_of_nonneg_left
          (tail_sq J (by positivity : 0 < N^2) (fun _ hi => le_of_not_gt (mem_filter.mp hi).2))
          (by positivity))
        push_cast
        exact le_of_eq (by field_simp; ring)
  exact (add_le_add h1 h2).trans_eq (by ring)

end Delay
