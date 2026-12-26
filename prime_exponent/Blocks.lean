import Low
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : Finset ℕ}

def smallFail (N H : ℕ) (s : State) :=
  ∃ p : ℕ, 0 < p ∧ p ≤ H ∧ 2*K p s ≤ p ∧ 2*K p s < N

def fullFail (N H : ℕ) (s : State) :=
  ∃ p : ℕ, 2*N ≤ p ∧ p ≤ H ∧ K p s < N

def coarseC := bigC * 33^6 * 320^12
def blockC := 4000 + 4096 + 2 * coarseC
lemma bigC_pos : 0 < bigC := by unfold bigC; positivity
lemma coarseC_pos : 0 < coarseC := by have := bigC_pos; unfold coarseC; positivity
lemma blockC_pos : 0 < blockC := by have := coarseC_pos; unfold blockC; positivity

lemma mu_inc (hh : 0 < H) (p : ℕ) (ht : t ≤ u) : mu H p t ≤ mu H p u := by
  unfold mu
  apply sum_le_sum
  intro i _
  exact sub_le_sub_left (pow_le_pow_of_le_one (sub_nonneg.mpr (wle hh p i))
    (sub_le_self _ (wnn _ _ _)) ht) _

lemma coarse_one (hn : 2 ≤ N) (hp : N ≤ 4*p) (hh : p ≤ H)
    (ht : N ≤ t) (ht' : t ≤ 2*N) :
    P H t (fun x => 2*K p x ≤ min t p) ≤ coarseC/(N:ℝ)^6 := by
  have hN : 0 < N := by omega
  have hp0 : 0 < p := by omega
  have hH := hp0.trans_le hh
  have h := (mu_lower hp0 hh (min_le_right t p)).trans (mu_inc hH p (min_le_left t p))
  have hn' : (N:ℝ) ≤ 4*↑(min t p) := by exact_mod_cast (by omega : N ≤ 4 * min t p)
  have d := deviation (t:=t) hp0 hh ((N:ℝ)/320) (by positivity)
    (A:=fun x => 2*K p x ≤ min t p) (by
      intro s hs
      have hs' : 2*(K p s:ℝ) ≤ ↑(min t p) := by exact_mod_cast hs
      exact le_abs.mpr (Or.inr (by linarith only [hn',hs',h])))
  have v : 1+(t:ℝ)^2*(2/p) ≤ 33*N := by
    have h1 : (N:ℝ) ≤ 4*p := by exact_mod_cast hp
    have h2 : (t:ℝ) ≤ 2*N := by exact_mod_cast ht'
    have h3 : (1:ℝ) ≤ N := by exact_mod_cast hN
    have h4 : (t:ℝ)^2 ≤ 4*(N:ℝ)^2 := by nlinarith
    rw [← mul_div_assoc]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) N)]
  have d' := d.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) v 6) bigC_pos.le)
  rw [← le_div_iff₀ (by positivity)] at d'
  apply d'.trans
  unfold coarseC
  field_simp
  exact le_of_eq (by ring)

def coarse (N H t : ℕ) (s : State) :=
  ∃ p : ℕ, p ≤ N^4 ∧ N ≤ 4*p ∧ p ≤ H ∧ 2*K p s ≤ min t p

lemma coarse_le (hn : 2 ≤ N) (ht : N ≤ t) (ht' : t ≤ 2*N) :
    P H t (coarse N H t) ≤ 2*coarseC/(N:ℝ)^2 := by
  have hN : 0 < N := by omega
  let s := (range (N^4+1)).filter (fun p => N ≤ 4*p ∧ p ≤ H)
  have hc : s.card ≤ N^4+1 := by simpa using card_le_card (filter_subset (fun p => N ≤ 4*p ∧ p ≤ H) (range (N^4+1)))
  have hu : (s.card:ℝ) ≤ 2*(N:ℝ)^4 := by
    exact_mod_cast (show s.card ≤ 2*N^4 by have : 0 < N^4 := Nat.pow_pos hN; omega)
  apply le_trans (P_union s (fun p x => 2*K p x ≤ min t p) (by
    rintro x ⟨p,hp,ha,hb,hx⟩; exact ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),ha,hb⟩,hx⟩))
  apply le_trans (sum_le_card_nsmul _ _ (coarseC/(N:ℝ)^6)
    (fun i hi => coarse_one hn (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2 ht ht'))
  rw [nsmul_eq_mul]
  have := coarseC_pos
  apply le_trans (mul_le_mul_of_nonneg_right hu (by positivity))
  exact le_of_eq (by field_simp)

lemma block_small (hn : 4 ≤ N) (hh : N ≤ H) : P H N (smallFail N H) ≤ blockC/(N:ℝ)^2 := by
  have h2 : 2 ≤ N := by omega
  have h : ∀ x, smallFail N H x → tiny N x ∨ rare (N-2) H x ∨ coarse N H N x := by
    rintro x ⟨p,hp,hpH,h1,h2⟩
    by_cases a : 4*p ≤ N
    · exact Or.inl ⟨p,hp,a,h1⟩
    by_cases b : p ≤ N^4
    · exact Or.inr (Or.inr ⟨p,b,by omega,hpH,by omega⟩)
    have hb : (N-2)^4 ≤ N^4 := by gcongr; omega
    exact Or.inr (Or.inl ⟨p,by omega,hpH,by omega⟩)
  apply le_trans (P_mono h)
  apply le_trans (P_or _ _)
  apply le_trans (add_le_add (tiny_le h2 hh) (P_or _ _))
  have hr : P H N (rare (N-2) H) ≤ 4096/(N:ℝ)^2 := by
    apply le_trans (rare_le (by omega : 2 ≤ N-2) (by omega : N-2+2 ≤ N) (by omega))
    have hN : (4:ℝ) ≤ N := by exact_mod_cast hn
    rw [Nat.cast_sub h2,Nat.cast_ofNat]
    rw [div_le_div_iff₀ (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)]
    nlinarith
  apply le_trans (add_le_add le_rfl (add_le_add hr (coarse_le h2 le_rfl (by omega))))
  unfold blockC
  rw [← add_div,← add_div,← add_assoc]

lemma block_full (hn : 4 ≤ N) (H : ℕ) : P H (2*N) (fullFail N H) ≤ blockC/(N:ℝ)^2 := by
  have h2 : 2 ≤ N := by omega
  have h : ∀ x, fullFail N H x → rare N H x ∨ coarse N H (2*N) x := by
    rintro x ⟨p,hp,hpH,hk⟩
    by_cases b : p ≤ N^4
    · exact Or.inr ⟨p,b,by omega,hpH,by omega⟩
    exact Or.inl ⟨p,by omega,hpH,hk⟩
  apply le_trans (P_mono h)
  apply le_trans (P_or _ _)
  apply le_trans (add_le_add (rare_le h2 (by omega : N+2 ≤ 2*N) le_rfl)
    (coarse_le h2 (by omega : N ≤ 2*N) le_rfl))
  unfold blockC
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma block_sum (hH : 0 < H) (ht : 0 < t) {A : State → Prop}
    (h : ∀ x y, x ⊆ y → A y → A x) (hb : P H t A ≤ 1/2) (n : ℕ) :
    ∑ i ∈ range n, P H (t+i) A ≤ 2*(t:ℝ)*P H t A := by
  suffices hu : ∑ i ∈ range n, P H i A ≤ 2*(t:ℝ) by
    apply le_trans (sum_le_sum (s:=range n) fun i _ => P_dec (H:=H) (t:=t) (u:=i) h)
    rw [← mul_sum,mul_comm]
    exact mul_le_mul_of_nonneg_right hu (P_nn _ _ _)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have aux (k : ℕ) : ∑ i ∈ range k, P H i A ≤ (k:ℝ) := by
      simpa using sum_le_card_nsmul (range k) (fun i => P H i A) 1 (fun i _ => P_le hH i A)
    by_cases hn : n ≤ t
    · have : (n:ℝ) ≤ t := by exact_mod_cast hn
      linarith [aux n]
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (by omega : t ≤ n)
    have hu := ih m (by omega)
    rw [hm,sum_range_add]
    apply le_trans (add_le_add (aux t) (sum_le_sum (s:=range m) fun i _ =>
      P_dec (H:=H) (t:=t) (u:=i) h))
    rw [← mul_sum]
    linarith [mul_le_mul hb hu (sum_nonneg fun _ _ => P_nn _ _ _) (by norm_num)]

end Delay
