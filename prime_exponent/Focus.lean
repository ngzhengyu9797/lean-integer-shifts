import Budget
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r k : ℕ} {S : State}
variable {L W D A B x y z v a : ℝ}


variable {R : ℕ → ℕ}

def options (N H q : ℕ) (R : ℕ → ℕ) := (range (N^3+1)).filter fun r =>
    0 < r ∧ q+2*N*r ≤ H ∧ R (q+2*N*r) = N

def compete (N H q : ℕ) (R : ℕ → ℕ) (s : State) :=
    N ≤ K q s ∧ ∃ r ∈ options N H q R, K (q+2*N*r) s < N

def isolated (N q : ℕ) (R : ℕ → ℕ) (L F : ℝ) :=
  ∀ p, q+2*N ≤ p → R p = N → ¬ Qualified N q p L F

lemma options_mem (hr : r ∈ options N H q R) :
    0 < r ∧ r ≤ N^3 ∧ q+2*N*r ≤ H ∧ R (q+2*N*r) = N :=
  ⟨(mem_filter.mp hr).2.1,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hr).1),
    (mem_filter.mp hr).2.2⟩

lemma early_test (c : Trial N L W D) (hn : 2 ≤ N) (hq : 2*N ≤ q)
    (ht : N ≤ t) (ht' : t ≤ 2*N) (hx : W ≤ |mu H q t - N|)
    (hi : isolated N q R L (bandSize D))
    (hr : r ∈ options N H q R)
    (hg : mu H (q+2*N*r) t - mu H q t ≤ 2*((N:ℝ)-mu H q t)) :
    P H t (compete N H q R) * |mu H q t - N|^2 ≤ windowC*W^2 := by
  obtain ⟨hr0,_,hh,he⟩ := options_mem hr
  have hp : q+2*N ≤ q+2*N*r := by nlinarith
  have hh' := hp.trans hh
  have hb := gap_base hn hq hh' ht ht'
  have h1 := mu_gap hn (by omega : 2*N ≤ q+2*N) hp hh ht ht'
  have h2 : (↑(q+2*N):ℝ) ≤ ↑(q+2*N*r) := by exact_mod_cast hp
  have h3 := mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg ((N:ℝ)/(q+2*N*r:ℕ)))
  have h4 : barrier N q ≤ (N:ℝ)-mu H q t := by linarith
  have h5 : 0 ≤ barrier N q := by unfold barrier; positivity
  have h6 : |mu H q t-N| ≤ (N:ℝ)-mu H q t := by rw [abs_of_nonpos (by linarith)]; linarith
  have htoll := toll_sum (W:=W) hn {1} (by
    intro i hi; rw [mem_singleton.mp hi]; exact ⟨by decide, Nat.pow_pos (by omega)⟩)
  rw [sum_singleton] at htoll
  apply le_trans _ htoll
  apply test_budget c hn hq hp le_rfl (by omega : q ≤ H) ht' (by decide) hx h6
    (edge_of_gap hn hq (by omega) hh ht ht' hg) (by simpa [barrier] using h4) (by simpa using hp) (hi _ hp he)
  intro s hs
  have hs' : (N:ℝ) ≤ K q s := by exact_mod_cast hs.1
  exact le_abs.mpr (Or.inl (by linarith))

lemma compete_cost (c : Trial N L W D) (hn : 2 ≤ N) (hq : 2*N ≤ q)
    (ht : N ≤ t) (ht' : t ≤ 2*N) (hx : W ≤ |mu H q t - N|)
    (hi : isolated N q R L (bandSize D)) :
    P H t (compete N H q R) * |mu H q t - N|^2 ≤ windowC*W^2 := by
  by_cases early : ∃ r ∈ options N H q R,
      mu H (q+2*N*r) t - mu H q t ≤ 2*((N:ℝ)-mu H q t)
  · obtain ⟨r,hr,hg⟩ := early
    exact early_test c hn hq ht ht' hx hi hr hg
  push Not at early
  let s := options N H q R
  let A := fun r y => K (q+2*N*r) y < N
  have hu : P H t (compete N H q R) ≤ ∑ r ∈ s, P H t (A r) :=
    P_union s A (fun _ hy => hy.2)
  apply le_trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
  rw [sum_mul]
  apply le_trans _ (toll_sum hn s (fun i h => ⟨(options_mem h).1,(options_mem h).2.1⟩))
  apply sum_le_sum
  intro r hr
  obtain ⟨hr0,_,hh,he⟩ := options_mem hr
  have hp : q+2*N ≤ q+2*N*r := by nlinarith
  have ha := early r hr
  have h1 := mu_gap hn hq (by omega : q ≤ q+2*N*r) hh ht ht'
  have e : (↑(q+2*N*r):ℝ)-q = 2*N*r := by push_cast; ring
  rw [e] at h1
  have hb : 0 ≤ (2*(N:ℝ)*r)*((N:ℝ)/(q+2*N*r:ℕ))^2/1600 := by positivity
  have hg : mu H (q+2*N*r) t - mu H q t ≤ 2*(mu H (q+2*N*r) t - N) := by linarith
  have hl : |mu H q t-N| ≤ mu H (q+2*N*r) t - N := by apply abs_le.mpr; constructor <;> linarith
  apply test_budget c hn hq hp (by omega : q ≤ q+2*N*r) hh ht' hr0 hx hl
    (edge_of_gap hn hq (by omega) hh ht ht' hg) (by linarith) le_rfl (hi _ hp he)
  intro y hy
  have hy' : (K (q+2*N*r) y:ℝ) < N := by exact_mod_cast (show K (q+2*N*r) y < N from hy)
  exact le_abs.mpr (Or.inr (by linarith))

end Delay

