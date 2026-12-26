import Grid
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : State}


/-- A full interval of length pq gives independent uniform residues. -/
lemma av_crt (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (f g : ℕ → ℝ) :
    av (p*q) (fun i => f (i%p) * g (i%q)) = av p f * av q g := by
  let F := fun i : ℕ => (i%p,i%q)
  have hm : Set.MapsTo F (range (p*q)) (↑(range p ×ˢ range q) : Set (ℕ × ℕ)) :=
    fun i _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),mem_range.mpr (Nat.mod_lt _ hq)⟩
  have hi : Set.InjOn F (range (p*q)) := by
    intro x hx y hy he
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have hs := surjOn_of_injOn_of_card_le F hm hi (by simp)
  have e : (∑ i ∈ range (p*q), f (i%p)*g (i%q)) =
      ∑ j ∈ range p ×ˢ range q, f j.1 * g j.2 := by
    refine sum_bij (fun i _ => F i) (fun i h => hm h) (fun i h j k => hi h k) ?_ (fun _ _ => rfl)
    intro j hj
    obtain ⟨i,hi,he⟩ := hs hj
    exact ⟨i,hi,he⟩
  unfold av
  rw [e,sum_product,Nat.cast_mul,div_mul_div_comm,sum_mul]
  simp only [mul_sum]

def cost (p i : ℕ) : ℝ := (p:ℝ)/(p-i : ℝ)
def leftTime (N p : ℕ) (s : State) := ∑ i ∈ Ico (K p s) N, cost p i
def pay (N p : ℕ) (s : State) (j : ℕ) : ℝ :=
  if K p s < N ∧ j ∉ res p s then cost p (K p s) else 0

lemma cost_bounds (hp : 2*N ≤ p) (hi : i < N) :
    1 ≤ cost p i ∧ cost p i ≤ 2 ∧ (i:ℝ)/p ≤ cost p i-1 ∧ cost p i-1 ≤ 2*(N:ℝ)/p := by
  have ha : (2:ℝ)*N ≤ p := by exact_mod_cast hp
  have hb : (i:ℝ) < N := by exact_mod_cast hi
  have ht : (0:ℝ) < p := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hx : (0:ℝ) < p-i := by linarith
  unfold cost
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> nlinarith [Nat.cast_nonneg (α:=ℝ) i]

lemma left_zero (h : N ≤ K p S) : leftTime N p S = 0 := by
  simp [leftTime,Ico_eq_empty_of_le h]
lemma left_nn (hp : 2*N ≤ p) (s) : 0 ≤ leftTime N p s :=
  sum_nonneg fun _ hi => zero_le_one.trans (cost_bounds hp (mem_Ico.mp hi).2).1
lemma left_step (N p : ℕ) (s : State) (i : ℕ) :
    leftTime N p (insert i s) = leftTime N p s - pay N p s (i%p) := by
  by_cases h : K p s < N
  · have hi : res p (insert i s) = insert (i%p) (res p s) := by simp [res]
    by_cases hm : i%p ∈ res p s
    · have e : K p (insert i s) = K p s := by rw [K,hi,insert_eq_of_mem hm]; rfl
      simp [leftTime,e,pay,hm]
    · have e : K p (insert i s) = K p s+1 := by rw [K,hi,card_insert_of_notMem hm]; rfl
      unfold leftTime
      rw [e,sum_eq_sum_Ico_succ_bot h]
      simp [pay,h,hm]
  · have hs := (le_of_not_gt h).trans (K_mono p (subset_insert i s))
    simp [left_zero hs,left_zero (le_of_not_gt h),pay,h]

lemma pay_av (hH : 0 < H) (hp : 0 < p) (hd : p ∣ H) (hb : 2*N ≤ p) (s) :
    av H (fun i => pay N p s (i%p)) = ind (K p s < N) := by
  by_cases h : K p s < N
  · have e : av H (fun i => ind (i%p ∈ res p s)) = (K p s:ℝ)/p := by
      rw [av_set hp,inter_eq_right.mpr (res_sub hp s)]
      have he : ∀ j ∈ res p s, w H p j = 1/(p:ℝ) := by
        intro j hj
        rw [wcount (mem_range.mp (res_sub hp s hj)),Nat.mod_eq_zero_of_dvd hd]
        have hm : (↑(H/p):ℝ)*p = H := by exact_mod_cast Nat.div_mul_cancel hd
        simp only [ind,not_lt_zero',ite_false,add_zero]
        field_simp
        linarith
      rw [sum_congr rfl he,sum_const,nsmul_eq_mul,K]
      ring
    have hi : (K p s:ℝ) < p := by exact_mod_cast (show K p s < p by omega)
    have ht := sub_pos.mpr hi
    calc
      _ = av H (fun i => cost p (K p s) * (1 - ind (i%p ∈ res p s))) := by
        apply av_congr; intro i _
        by_cases hm : i%p ∈ res p s <;> simp [pay,ind,h,hm]
      _ = _ := by
        rw [av_mul,av_sub,av_const hH,e]
        simp only [ind,if_pos h,cost]
        field_simp
  · simp [pay,h,ind,av_const hH]

lemma left_av (hH : 0 < H) (hp : 0 < p) (hd : p ∣ H) (hb : 2*N ≤ p) (s) :
    av H (fun i => leftTime N p (insert i s)) = leftTime N p s - ind (K p s < N) := by
  simp only [left_step,av_sub,av_const hH,pay_av hH hp hd hb]

end Delay

