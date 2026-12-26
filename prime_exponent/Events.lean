import Concentration
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : Finset ℕ}

lemma P_dec {A : State → Prop} (h : ∀ x y, x ⊆ y → A y → A x) :
    P H (t+u) A ≤ P H t A * P H u A := by
  unfold P
  rw [E_time,mul_comm,← E_mul]
  apply E_mono
  intro x
  by_cases hx : A x
  · simp only [ind,if_pos hx,mul_one]
    apply E_state _ (empty_subset x)
    intro y z hy
    by_cases hz : A z
    · simp [h y z hy hz,hz]
    · simp [hz]; split <;> norm_num
  · have he : E H u x (fun s => ind (A s)) = 0 := by
      apply E_hit
      intro s hs
      simp [ind,show ¬ A s from fun ha => hx (h _ _ hs ha)]
    rw [he]
    simp [ind,hx]

lemma P_time (hH : 0 < H) {A : State → Prop} (h : ∀ x y, x ⊆ y → A y → A x)
    (ht : t ≤ u) : P H u A ≤ P H t A := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ht
  exact (P_dec h).trans (mul_le_of_le_one_right (P_nn _ _ _) (P_le hH v A))

lemma P_box {A : State → Prop} (h : ∀ s, s ⊆ range H → s.card ≤ t → ¬ A s) :
    P H t A = 0 := by
  suffices he : ∀ n s, s ⊆ range H → s.card+n ≤ t → E H n s (fun x => ind (A x)) = 0 from
    he _ ∅ (empty_subset _) (by simp)
  intro n
  induction n with
  | zero =>
    intro s hs hc
    simp [E,ind,h s hs (by omega)]
  | succ n ih =>
    intro s hs hc
    rw [E,av,sum_eq_zero,zero_div]
    intro i hi
    exact ih _ (insert_subset hi hs) (by have := card_insert_le i s; omega)

lemma av_set (hp : 0 < p) (s : State) :
    av H (fun i => ind (i%p ∈ s)) = ∑ j ∈ (range p ∩ s), w H p j := by
  rw [av_res hp (fun j => ind (j ∈ s))]
  simp [ind,ite_mul]

-- k repeats among t draws. Bound after a prescribed initial state.
lemma repeats_aux (hp : 0 < p) (hh : p ≤ H)
    (n k : ℕ) (s : State) (hs : K p s ≤ t)
    (ht : K p s+n ≤ t) :
    E H n s (fun x => ind (K p x+k ≤ K p s+n)) ≤
      (n*((t:ℝ)*(2/p)))^k := by
  have hH := hp.trans_le hh
  let B := (t:ℝ)*(2/p)
  have hB : 0 ≤ B := by unfold B; positivity
  induction n generalizing k s with
  | zero =>
    cases k <;> simp [E,ind]
  | succ n ih =>
    cases k with
    | zero =>
      rw [pow_zero]
      apply le_trans _ (E_const (S:=s) (t:=n+1) hH 1).le
      exact E_mono fun _ => ind_le (by norm_num) fun _ => le_rfl
    | succ k =>
      have hav : av H (fun i => ind (i%p ∈ res p s)) ≤ B := by
        rw [av_set hp,inter_eq_right.mpr (res_sub hp s)]
        apply le_trans (sum_le_card_nsmul _ _ (2/(p:ℝ))
          fun j hj => wupper hp hh (mem_range.mp (res_sub hp s hj)))
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs : ((res p s).card:ℝ) ≤ t)
          (by positivity)
      rw [E]
      calc
        _ ≤ av H (fun i => ((n:ℝ)*B)^(k+1) +
            ((n:ℝ)*B)^k * ind (i%p ∈ res p s)) := by
          apply av_mono
          intro i _
          have hi : res p (insert i s) = insert (i%p) (res p s) := by simp [res]
          by_cases h : i%p ∈ res p s
          · have e : K p (insert i s) = K p s := by rw [K,hi,insert_eq_of_mem h]; rfl
            have hu := ih k (insert i s) (by omega) (by omega)
            simp only [ind,if_pos h,mul_one]
            refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
            simpa only [Nat.add_succ, Nat.succ_le_succ_iff,e,ind,B] using hu
          · have e : K p (insert i s) = K p s+1 := by rw [K,hi,card_insert_of_notMem h]; rfl
            have hu := ih (k+1) (insert i s) (by omega) (by omega)
            rw [show ind (i%p ∈ res p s) = 0 by simp [ind,h],mul_zero,add_zero]
            simpa only [e,Nat.add_assoc,Nat.add_comm 1,B] using hu
        _ ≤ _ := by
          rw [av_add,av_const hH,av_mul]
          change _ ≤ ((↑(n+1):ℝ)*B)^(k+1)
          push_cast
          have h : ((n:ℝ)*B)^k ≤ (((n:ℝ)+1)*B)^k := by gcongr; linarith
          rw [pow_succ,pow_succ]
          apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hav (by positivity)))
          linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((n:ℝ)+1)*B)]

lemma repeats (hp : 0 < p) (hh : p ≤ H) (hk : N+2 ≤ t) (ht : t ≤ 2*N) :
    P H t (fun s => K p s < N) ≤ (8*(N:ℝ)^2/p)^3 := by
  have h := repeats_aux (t:=t) hp hh t 3 ∅ (by simp [K,res]) (by simp [K,res])
  simp only [show K p ∅ = 0 by simp [K,res],zero_add] at h
  apply le_trans (P_mono (fun s (hs : K p s < N) => show K p s + 3 ≤ t by omega))
  apply le_trans h
  have ht' : (t:ℝ) ≤ 2*N := by exact_mod_cast ht
  have he : (t:ℝ)*(t*(2/p)) = 2*t^2/p := by ring
  rw [he]
  gcongr (?_ / _) ^ 3
  nlinarith

lemma inv_sum (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < i) :
    ∑ i ∈ s, 1/(i:ℝ)^2 ≤ 2 := by
  let f := fun i : ℕ => 2/((i:ℝ)+1)
  have h (i : ℕ) : 0 ≤ f i - f (i+1) := by
    unfold f; push_cast; apply sub_nonneg.mpr; gcongr; linarith
  calc
    _ ≤ ∑ i ∈ s, (2/(i:ℝ)-f i) := by
      apply sum_le_sum
      intro i hi
      have hi' : (1:ℝ) ≤ i := by exact_mod_cast hs i hi
      have hi0 : (0:ℝ) < i := by linarith
      unfold f
      field_simp
      linarith
    _ ≤ ∑ i ∈ range (s.sup id), (f i - f (i+1)) := by
      let u := s.image (fun i => i-1)
      have hu : u ⊆ range (s.sup id) := by
        intro j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        have : i ≤ s.sup id := le_sup (f:=id) hi
        exact mem_range.mpr (by have := hs i hi; omega)
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu fun i _ _ => h i)
      unfold u
      rw [sum_image (by
        intro x hx y hy he
        have := hs x hx
        have := hs y hy
        simp only at he
        omega)]
      apply sum_le_sum
      intro i hi
      rw [Nat.sub_add_cancel (hs i hi)]
      have e : f (i-1) = 2/(i:ℝ) := by unfold f; rw [Nat.cast_sub (hs i hi)]; simp
      rw [e]
    _ ≤ 2 := by rw [sum_range_sub']; unfold f; simp; positivity

end Delay
