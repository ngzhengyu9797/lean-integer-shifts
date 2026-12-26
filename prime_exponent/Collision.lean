import PrimeScale
open Finset Real Filter
open scoped BigOperators Classical
noncomputable section
namespace Delay
variable {N H q p t k d m : ℕ} {R : ℕ → ℕ} {x y z g : ℝ}

variable {S : State} {n : ℕ}

def successCost (N q n : ℕ) := exp (-(2*(N:ℝ)/q)*n)

lemma priced_step (h : Pair N p q) (hs : K q S < N) :
    successCost N q (n+1) * cost q (K q S) ≤ successCost N q n := by
  have hc := (cost_bounds h.first hs).2.2.2
  have he : cost q (K q S) ≤ exp (2*(N:ℝ)/q) := by
    linarith [add_one_le_exp (2*(N:ℝ)/q)]
  unfold successCost
  apply le_trans (mul_le_mul_of_nonneg_left he (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  push_cast
  exact le_of_eq (by ring)

lemma finish_distinct (h : Pair N p q) (hr : R p = N)
    (hs : K q S + n = N) (ht : K p S + n < N) :
    successCost N q n ≤ E (p*q) n S (fun s => ind (waiting N q R s)) := by
  induction n generalizing S with
  | zero =>
    have hw : waiting N q R S := ⟨by omega, fun hf => by have := hf p; omega⟩
    simp [successCost,E,ind,hw]
  | succ n ih =>
    have hk : K q S < N := by omega
    rw [E]
    calc
      _ = av (p*q) (fun i => successCost N q (n+1) * pay N q S (i%q)) := by
        rw [av_mul,pay_av h.hh h.hq (dvd_mul_left q p) h.first]
        simp [ind,hk]
      _ ≤ _ := by
        apply av_mono
        intro i _
        unfold pay
        split
        · rename_i hv
          have h1 : K q (insert i S) = K q S + 1 := by
            rw [K,show res q (insert i S) = insert (i%q) (res q S) by simp [res],
              card_insert_of_notMem hv.2]; rfl
          have h2 : K p (insert i S) ≤ K p S + 1 := by
            rw [K,show res p (insert i S) = insert (i%p) (res p S) by simp [res]]
            exact card_insert_le _ _
          exact (priced_step h hk).trans (ih (by omega) (by omega))
        · rw [mul_zero]
          exact E_nn fun _ => ind_nn _

lemma second_collision (h : Pair N p q) (hr : R p = N)
    (hn : n+2=N) (i : ℕ) :
    successCost N q (n+1) * (1/(p:ℝ)) ≤
    E (p*q) (n+1) {i} (fun s => ind (waiting N q R s)) := by
  let f := fun j : ℕ => ind (j=i%p)
  have hf : av p f = 1/(p:ℝ) := by
    unfold av
    rw [sum_eq_single (i%p)]
    · simp [f,ind]
    · intro j _ hj; simp [f,ind,hj]
    · exact fun hn => (hn (mem_range.mpr (Nat.mod_lt i h.hp))).elim
  have hk : K q {i} < N := by simp [K,res]; omega
  rw [E]
  calc
    _ = av (p*q) (fun j => successCost N q (n+1) * (f (j%p) * pay N q {i} (j%q))) := by
      rw [av_mul,av_crt h.hp h.hq h.cop f (pay N q {i}),hf,pay_one h.hq h.first hk,mul_one]
    _ ≤ _ := by
      apply av_mono
      intro j _
      by_cases he : j%p = i%p
      · simp only [f,ind,if_pos he,one_mul]
        unfold pay
        split
        · rename_i hv
          have h1 : K q (insert j {i}) = 2 := by
            rw [K,show res q (insert j {i}) = insert (j%q) (res q {i}) by simp [res],
              card_insert_of_notMem hv.2]
            simp [res]
          have h2 : K p (insert j {i}) = 1 := by simp [K,res,he]
          exact (priced_step h hk).trans (finish_distinct h hr (by omega) (by omega))
        · rw [mul_zero]
          exact E_nn fun _ => ind_nn _
      · simp only [f,ind,if_neg he,zero_mul,mul_zero]
        exact E_nn fun _ => ind_nn _

theorem birthday_lower (h : Pair N p q) (hr : R p = N) (hn : 2 ≤ N)
    (hs : Summable (lag (p*q) N q R)) :
    exp (-2*((N:ℝ)^2/q)) / p ≤ expectedDelay (p*q) N q R := by
  obtain ⟨n,he⟩ : ∃ n, n+2=N := ⟨N-2,by omega⟩
  apply le_trans _ (hs.le_tsum N (fun i _ => P_nn _ _ _))
  have hu : exp (-2*((N:ℝ)^2/q)) ≤ successCost N q (n+1) := by
    unfold successCost
    rw [exp_le_exp]
    have hq := h.hq
    have ht : (↑(n+1):ℝ) ≤ N := by exact_mod_cast (by omega : n+1 ≤ N)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) N)]
  apply le_trans (div_le_div_of_nonneg_right hu (Nat.cast_nonneg _))
  rw [div_eq_mul_one_div]
  change _ ≤ E (p*q) N ∅ (fun s => ind (waiting N q R s))
  conv_rhs => arg 2; rw [← he]
  rw [E]
  exact (av_const h.hh _).ge.trans (av_mono fun i _ => second_collision h hr he i)

end Delay
