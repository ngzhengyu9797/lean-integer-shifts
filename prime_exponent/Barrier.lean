import Arithmetic
open Finset Real Filter
open scoped BigOperators Classical
noncomputable section
namespace Delay
variable {N H q p t k d : ℕ} {R : ℕ → ℕ}

/-- A sufficient condition involving only the first full-quota modulus. -/
def BelowBarrier (N q : ℕ) : Prop :=
  2*10^10 * (q:ℝ)^3 * log (N:ℝ) ≤ (N:ℝ)^4

lemma floor_large (hn : 4 ≤ N) (hq : 2*N ≤ q) (h : BelowBarrier N q) :
    1 ≤ barrier N q := by
  have hn' : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hq' : 2*(N:ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0:ℝ) < q := by linarith
  have hl : 1 ≤ log (N:ℝ) := by
    rw [← exp_le_exp,exp_log (by linarith)]
    linarith [exp_one_lt_d9]
  unfold BelowBarrier at h
  unfold barrier
  field_simp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by linarith)
  linarith only [h,mul_le_mul_of_nonneg_left hl (pow_pos h0 3).le,
    mul_le_mul_of_nonneg_right hq' (sq_nonneg (q:ℝ)),pow_pos h0 3]

lemma tiny_deviation (hn : 4 ≤ N) (hq : 2*N ≤ q) (h : BelowBarrier N q)
    (ht : t ≤ 2*N) (hd : q ≤ d) (hh : d ≤ H)
    {A : State → Prop} (he : ∀ s, A s → barrier N q ≤ |(K d s:ℝ) - mu H d t|) :
    P H t A ≤ 2/(N:ℝ)^8 := by
  have hn0 : 0 < N := by omega
  have hq0 : 0 < q := by omega
  have hq' : 2*(N:ℝ) ≤ q := by exact_mod_cast hq
  have hs : (↑(q+2*N):ℝ) - q = 2*N := by push_cast; ring
  have ed : edge N q (q+2*N) (barrier N q) := by
    unfold edge barrier
    rw [hs,min_eq_left hq']
    field_simp
    exact le_of_eq (by ring)
  have hb := gap_tail hq0 hd hh ht (Nat.le_add_right q (2*N)) (hs.le.trans hq') ed he
  have hp : (N:ℝ)^8 ≤ exp (gapCost N q (q+2*N) / 10^10) := by
    rw [← log_le_iff_le_exp (by positivity),log_pow,gapCost,hs]
    norm_num
    unfold BelowBarrier at h
    field_simp
    linarith only [h]
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hp (P_nn H t A)).trans hb

lemma mu_at_most (hH : 0 < H) (hp : 0 < p) (t : ℕ) : mu H p t ≤ t := by
  calc
    _ ≤ ∑ i ∈ range p, (t:ℝ)*w H p i := by
      apply sum_le_sum
      intro i _
      have h := one_add_mul_le_pow (a:=-w H p i) (by linarith [wle hH p i]) t
      rw [← sub_eq_add_neg] at h
      linarith
    _ = _ := by rw [← mul_sum,wsum hH hp,mul_one]

lemma early_pass (hn : 4 ≤ N) (hq : 2*N ≤ q) (h : BelowBarrier N q)
    (ht : t ≤ 2*N) (hh : q ≤ H) (he : barrier N q ≤ (N:ℝ)-mu H q t)
    {A : State → Prop} (ha : ∀ s, A s → N ≤ K q s) :
    P H t A ≤ 2/(N:ℝ)^8 := by
  apply tiny_deviation hn hq h ht le_rfl hh
  intro s hs
  have hx : (N:ℝ) ≤ K q s := by exact_mod_cast ha s hs
  exact le_abs.mpr (Or.inl (by linarith))

end Delay
