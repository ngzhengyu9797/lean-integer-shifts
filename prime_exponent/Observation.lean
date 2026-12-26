import CloseLog
open Finset Real
open scoped Classical
noncomputable section
namespace Delay.Observation
variable {H N q p t : ℕ}

def midpoint (H q p t : ℕ) : ℝ := (mu H q t + mu H p t)/2

/-- The first time the average of the two expected occupancies reaches N.
The fallback is unused whenever 2N ≤ q ≤ p ≤ H. -/
def crossing (H N q p : ℕ) : ℕ :=
  if h : ∃ t, (N:ℝ) ≤ midpoint H q p t then Nat.find h else 0

lemma increment (hq : 0 < q) (hp : q ≤ p) (hh : p ≤ H) (t : ℕ) :
    1 - (t:ℝ)*(2/q) ≤ mu H p (t+1) - mu H p t ∧
    mu H p (t+1) - mu H p t ≤ 1 := by
  have hp0 := hq.trans_le hp
  have hH := hp0.trans_le hh
  have h1 : mu H p (t+1) - mu H p t =
      ∑ j ∈ range p, (1-w H p j)^t * w H p j := by
    rw [mu,mu,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [pow_succ]
    ring
  rw [h1]
  constructor
  · calc
      _ = ∑ j ∈ range p, (1-(t:ℝ)*(2/q)) * w H p j := by
        rw [← mul_sum,wsum hH hp0,mul_one]
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        have h2 := one_add_mul_le_pow (a:=-w H p j) (by linarith [wle hH p j]) t
        rw [← sub_eq_add_neg] at h2
        have hw := (wupper hp0 hh (mem_range.mp hj)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hq)
            (by exact_mod_cast hp : (q:ℝ) ≤ p))
        apply mul_le_mul_of_nonneg_right _ (wnn _ _ _)
        linarith only [h2,mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) t)]
  · apply le_trans _ (wsum hH hp0).le
    apply sum_le_sum
    intro j _
    exact mul_le_of_le_one_left (wnn _ _ _)
      (pow_le_one₀ (sub_nonneg.mpr (wle hH p j)) (sub_le_self _ (wnn _ _ _)))

lemma loss_bound (hq : 0 < q) (hp : q ≤ p) (hh : p ≤ H) (t : ℕ) :
    (t:ℝ) - mu H p t ≤ (t:ℝ)^2/q := by
  induction t with
  | zero => simp [mu]
  | succ t ih =>
    have h := (increment hq hp hh t).1
    push_cast
    simp only [div_eq_mul_inv] at ih h ⊢
    linarith only [ih,h,show 0 ≤ (q:ℝ)⁻¹ by positivity]

lemma exists_crossing (hn : 0 < N) (hq : 2*N ≤ q) (hp : q ≤ p) (hh : p ≤ H) :
    (N:ℝ) ≤ midpoint H q p (2*N) := by
  have hq0 : 0 < q := by omega
  have h1 := mu_lower hq0 (hp.trans hh) hq
  have h2 := mu_lower (hq0.trans_le hp) hh (hq.trans hp)
  unfold midpoint
  push_cast at h1 h2
  linarith

theorem crossing_spec (hn : 0 < N) (hq : 2*N ≤ q) (hp : q ≤ p) (hh : p ≤ H) :
    let T := crossing H N q p
    N ≤ T ∧ T ≤ 2*N ∧ (N:ℝ) ≤ midpoint H q p T ∧ midpoint H q p T < N+1 ∧
    (∀ j < T, midpoint H q p j < N) ∧
    (T:ℝ) ≤ N + 1 + 4*(N:ℝ)^2/q := by
  have hex : ∃ j, (N:ℝ) ≤ midpoint H q p j := ⟨_,exists_crossing hn hq hp hh⟩
  intro T
  have hT : T = Nat.find hex := dif_pos hex
  have hlo : (N:ℝ) ≤ midpoint H q p T := hT.symm ▸ Nat.find_spec hex
  have hhi : T ≤ 2*N := hT.trans_le (Nat.find_min' hex (exists_crossing hn hq hp hh))
  have hq0 : 0 < q := by omega
  have hH : 0 < H := by omega
  have hmin (j : ℕ) (hj : j < T) : midpoint H q p j < N :=
    lt_of_not_ge (Nat.find_min hex (hj.trans_eq hT))
  have hN : N ≤ T := by
    have h : (N:ℝ) ≤ T := by
      unfold midpoint at hlo
      linarith only [hlo,mu_at_most hH hq0 T,mu_at_most hH (hq0.trans_le hp) T]
    exact_mod_cast h
  have hover : midpoint H q p T < N+1 := by
    have h := hmin (T-1) (by omega)
    have h1 := (increment hq0 le_rfl (hp.trans hh) (T-1)).2
    have h2 := (increment hq0 hp hh (T-1)).2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ T)] at h1 h2
    unfold midpoint at h ⊢
    linarith only [h,h1,h2]
  refine ⟨hN,hhi,hlo,hover,hmin,?_⟩
  have hu : (T:ℝ)^2/q ≤ 4*(N:ℝ)^2/q := by
    have ht : (T:ℝ) ≤ 2*N := by exact_mod_cast hhi
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (pow_le_pow_left₀ (by positivity) ht 2).trans_eq (by ring)
  unfold midpoint at hover
  linarith only [hover,hu,loss_bound hq0 le_rfl (hp.trans hh) T,loss_bound hq0 hp hh T]

end Delay.Observation
