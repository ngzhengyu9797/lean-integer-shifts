import Events
import Curves
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : Finset ℕ}

lemma tail_sq (s : Finset ℕ) (hb : 0 < b) (hs : ∀ i ∈ s, b ≤ i) :
    ∑ i ∈ s, 1/(i:ℝ)^2 ≤ 2/(b:ℝ) := by
  let f := fun i : ℕ => 2/(i:ℝ)
  let m := s.sup id + b
  have hm : b ≤ m := Nat.le_add_left _ _
  have hu : s ⊆ Ico b m := fun i hi => mem_Ico.mpr
    ⟨hs i hi, lt_of_le_of_lt (show i ≤ s.sup id from le_sup (f:=id) hi)
      (Nat.lt_add_of_pos_right hb)⟩
  calc
    _ ≤ ∑ i ∈ Ico b m, 1/(i:ℝ)^2 := sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)
    _ ≤ ∑ i ∈ Ico b m, (f i-f (i+1)) := by
      apply sum_le_sum
      intro i hi
      have hn := hb.trans_le (mem_Ico.mp hi).1
      have hi1 : (1:ℝ) ≤ i := by exact_mod_cast hn
      unfold f; push_cast; field_simp; linarith
    _ ≤ _ := by
      rw [sum_Ico_eq_sub _ hm,sum_range_sub',sum_range_sub']
      unfold f; simp; positivity

def rare (N H : ℕ) (s : State) := ∃ p : ℕ, N^4 < p ∧ p ≤ H ∧ K p s < N

lemma rare_le (hn : 2 ≤ N) (ht : N+2 ≤ t) (ht' : t ≤ 2*N) :
    P H t (rare N H) ≤ 1024/(N:ℝ)^2 := by
  have hN : 0 < N := by omega
  let s := Ico (N^4) (H+1)
  have hs (i) (hi : i ∈ s) : N^4 ≤ i := (mem_Ico.mp hi).1
  apply le_trans (P_union s (fun p s => K p s < N) (by
    rintro x ⟨p,hp,hx,hk⟩; exact ⟨p,mem_Ico.mpr ⟨hp.le,by omega⟩,hk⟩))
  calc
    _ ≤ ∑ i ∈ s, (512*(N:ℝ)^2) * (1/(i:ℝ)^2) := by
      apply sum_le_sum
      intro i hi
      have hi0 : 0 < i := lt_of_lt_of_le (by positivity : 0 < N^4) (hs i hi)
      apply le_trans (repeats hi0 (Nat.le_of_lt_succ (mem_Ico.mp hi).2) ht ht')
      have h : (N:ℝ)^4 ≤ i := by exact_mod_cast hs i hi
      field_simp
      nlinarith
    _ ≤ _ := by
      rw [← mul_sum]
      apply le_trans (mul_le_mul_of_nonneg_left (tail_sq s (by positivity : 0<N^4) hs) (by positivity))
      push_cast; field_simp; norm_num

lemma confined (hp : 0 < p) (d : State) (hd : d ⊆ range p) :
    P H t (fun s => res p s ⊆ d) ≤ (∑ j ∈ d, w H p j)^t := by
  let f := fun s => ind (res p s ⊆ d)
  let v := ∑ j ∈ d, w H p j
  suffices h : ∀ s, E H t s f ≤ v^t from h ∅
  induction t with
  | zero => intro s; rw [E,pow_zero]; exact ind_le (by norm_num) fun _ => le_rfl
  | succ t ih =>
    intro s
    rw [E]
    calc
      _ ≤ av H (fun i => v^t * ind (i%p ∈ d)) := by
        apply av_mono
        intro i _
        by_cases hi : i%p ∈ d
        · rw [show ind (i%p ∈ d) = 1 by simp [ind,hi],mul_one]
          exact ih _
        rw [show ind (i%p ∈ d) = 0 by simp [ind,hi],mul_zero]
        apply le_of_eq; apply E_hit
        intro x hx
        have hno : ¬ res p x ⊆ d := fun h => hi (h (mem_image_of_mem _ (hx (mem_insert_self i s))))
        simp [f,ind,hno]
      _ = _ := by rw [av_mul,av_set hp,inter_eq_right.mpr hd,pow_succ]

def tiny (N : ℕ) (s : State) := ∃ p : ℕ, 0 < p ∧ 4*p ≤ N ∧ 2*K p s ≤ p
lemma tiny_one (hp : 0 < p) (h : 4*p ≤ N) (hh : N ≤ H) :
    P H N (fun s => 2*K p s ≤ p) ≤ Real.exp (-(N:ℝ)/8) := by
  have hH : 0 < H := by omega
  let D := (range p).powerset.filter (fun d => 2*d.card ≤ p)
  have hu := P_union (H:=H) (t:=N) D (fun d s => res p s ⊆ d)
    (B:=fun s => 2*K p s ≤ p) (fun x hx => ⟨res p x,
        mem_filter.mpr ⟨mem_powerset.mpr (res_sub hp x),hx⟩,Subset.refl _⟩)
  have hc : D.card ≤ 2^p := by
    simpa using card_le_card (filter_subset (fun d => 2*d.card ≤ p) (range p).powerset)
  have h1 : 4*(p:ℝ) ≤ N := by exact_mod_cast h
  calc
    _ ≤ _ := hu
    _ ≤ ∑ _d ∈ D, (5/8:ℝ)^N := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd,hc⟩ := mem_filter.mp hd
      have hd' := mem_powerset.mp hd
      apply le_trans (confined hp d hd')
      apply pow_le_pow_left₀ (sum_nonneg fun _ _ => wnn _ _ _)
      have h2 : 2*(d.card:ℝ) ≤ p := by exact_mod_cast hc
      apply le_trans (sum_le_card_nsmul _ _ (5/(4*(p:ℝ))) ?_)
      · rw [nsmul_eq_mul]
        field_simp
        linarith
      · intro j hj
        rw [wcount (mem_range.mp (hd' hj)),div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : (↑(H/p):ℝ)*p ≤ H := by exact_mod_cast Nat.div_mul_le_self H p
        have h4 : (N:ℝ) ≤ H := by exact_mod_cast hh
        unfold ind; split <;> linarith
    _ ≤ Real.exp 1 ^ p * Real.exp (-(3:ℝ)/8) ^ N := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul _ (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(3:ℝ)/8)]) _)
        (by positivity) (by positivity)
      exact le_trans (by exact_mod_cast hc : (D.card:ℝ) ≤ 2^p)
        (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
    _ ≤ _ := by rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]; linarith

lemma tiny_le (hn : 2 ≤ N) (hh : N ≤ H) :
    P H N (tiny N) ≤ 4000/(N:ℝ)^2 := by
  have hN : 0 < N := by omega
  let s := (range N).filter (fun p => 0 < p ∧ 4*p ≤ N)
  apply le_trans (P_union s (fun p x => 2*K p x ≤ p) (by
    rintro x ⟨p,hp,h,hx⟩; exact ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,h⟩,hx⟩))
  apply le_trans (sum_le_card_nsmul _ _ (Real.exp (-(N:ℝ)/8))
    (fun p hp => tiny_one (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2 hh))
  rw [nsmul_eq_mul,neg_div,Real.exp_neg,← div_eq_mul_inv]
  have hc : s.card ≤ N := by simpa using card_le_card (filter_subset (fun p => 0<p ∧ 4*p ≤ N) (range N))
  apply le_trans (div_le_div_of_nonneg_right (show (s.card:ℝ) ≤ N by exact_mod_cast hc) (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := Real.pow_div_factorial_le_exp ((N:ℝ)/8) (by positivity) 3
  norm_num [Nat.factorial] at h
  nlinarith [Real.exp_pos ((N:ℝ)/8)]

end Delay
