import Separation
import ExpBlocks
open Finset Real Filter
open scoped BigOperators Classical
noncomputable section
namespace Delay
variable {N H q p t k d m : ℕ} {R : ℕ → ℕ} {x y z g : ℝ}

def after (N H q m : ℕ) (s : State) :=
  N ≤ K q s ∧ ∃ d, m ≤ d ∧ d ≤ H ∧ K d s < N

lemma after_bound (c : Separated N q m) (ht : N ≤ t) (ht' : t ≤ 2*N) :
    P H t (after N H q m) * exp (2*speed N q m/3) ≤ 258*(N:ℝ)^2 := by
  have hn := c.big
  have hg := c.high
  have hq := c.lo
  by_cases hh : m ≤ H
  · let z := (mu H m t - mu H q t)/2
    have he := c.mean_gap hh ht ht'
    have hz : 6 ≤ z := c.edge_large he
    rcases le_total z ((N:ℝ)-mu H q t) with early|late
    · have hu := c.dev ht' le_rfl (hq.trans hh) he
        (A:=after N H q m) (by
          intro s hs
          have hk : (N:ℝ) ≤ K q s := by exact_mod_cast hs.1
          apply le_abs.mpr; left
          unfold z at early; linarith)
      apply le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (by linarith : 2*speed N q m/3 ≤ speed N q m)) (P_nn _ _ _))
      exact hu.trans (by nlinarith [show (12:ℝ) ≤ N by exact_mod_cast hn])
    have hl : (N:ℝ)+6 ≤ mu H m t := by unfold z at *; linarith
    have ht6 : N+6 ≤ t := by
      have h1 := mu_at_most (c.qpos.trans_le (hq.trans hh)) (c.qpos.trans_le hq) t
      exact_mod_cast hl.trans h1
    apply many_tail (by omega : 0 < N) ht' (by linarith) (Icc m H) (fun i s => K i s < N)
    · rintro s ⟨_,i,hi,hi',hs⟩
      exact ⟨i,mem_Icc.mpr ⟨hi,hi'⟩,hs⟩
    · intro i hi
      exact ⟨c.qpos.trans_le (hq.trans (mem_Icc.mp hi).1),(mem_Icc.mp hi).2⟩
    · intro i hi
      obtain ⟨hmi,hiH⟩ := mem_Icc.mp hi
      have h1 := mu_gap (by omega) (c.first.trans hq) hmi hiH ht ht'
      have h2 : (m:ℝ) ≤ i := by exact_mod_cast hmi
      have h3 := mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg ((N:ℝ)/i))
      apply c.dev ht' (hq.trans hmi) hiH he
      intro s hs
      have hk : (K i s:ℝ) < N := by exact_mod_cast hs
      apply le_abs.mpr; right
      unfold z at late
      linarith
    · intro i _ s hs; omega
  · have h0 : P H t (after N H q m) = 0 := by
      apply P_box
      rintro s _ _ ⟨_,i,hi,hi',_⟩
      omega
    rw [h0,zero_mul]
    positivity

def nextAt (N q m : ℕ) (R : ℕ → ℕ) :=
  ∀ d, q < d → R d = N → m ≤ d

lemma lag_exp (c : Separated N q m) (hr : Admissible N q R)
    (hm : nextAt N q m R) (hh : N ≤ H) (ht : N ≤ t) (ht' : t ≤ 2*N) :
    lag H N q R t * exp (2*speed N q m/3) ≤ 517*(N:ℝ)^2 := by
  have hn := c.big
  have hH : 0 < H := by omega
  have h : lag H N q R t ≤ P H t (smallFail N H) + P H t (after N H q m) := by
    apply le_trans _ (P_or _ _)
    apply P_local
    intro s hs hw
    rcases classify_full hr hs hw with h|⟨r,h0,h1,h2,h3⟩
    · exact Or.inl h
    exact Or.inr ⟨hw.1,_,hm _ (by nlinarith) h2,h1,h3⟩
  have hc : 0 ≤ speed N q m := by linarith [c.high]
  have hs := (mul_le_mul_of_nonneg_right (P_time hH (small_anti N H) ht)
    (exp_pos _).le).trans (small_exp hn hh hc c.low)
  apply le_trans (mul_le_mul_of_nonneg_right h (exp_pos _).le)
  rw [add_mul]
  exact (add_le_add hs (after_bound c ht ht')).trans_eq (by ring)

end Delay
