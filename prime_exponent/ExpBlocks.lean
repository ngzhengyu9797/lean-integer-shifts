import SummableTail
open Finset Real Filter
open scoped BigOperators Classical
noncomputable section
namespace Delay
variable {N H q p t k d m : ℕ} {R : ℕ → ℕ} {x y z g : ℝ}

lemma coarse_exp (hn : 12 ≤ N) (hp : N ≤ 4*p) (hh : p ≤ H)
    (ht : N ≤ t) (ht' : t ≤ 2*N) (hg : g ≤ (N:ℝ)/10^10) :
    P H t (fun s => 2*K p s ≤ min t p) * exp g ≤ 2 := by
  have hp0 : 0 < p := by omega
  have hH := hp0.trans_le hh
  have h := (mu_lower hp0 hh (min_le_right t p)).trans (mu_inc hH p (min_le_left t p))
  have hn' : (N:ℝ) ≤ 4*↑(min t p) := by exact_mod_cast (by omega : N ≤ 4 * min t p)
  let a : ℝ := 1/40000
  have d := exp_deviation (t:=t) hp0 hh (a:=a) (by unfold a; norm_num)
    (by unfold a; norm_num) (z:=(N:ℝ)/320) (A:=fun s => 2*K p s ≤ min t p) (by
      intro s hs
      have hs' : 2*(K p s:ℝ) ≤ ↑(min t p) := by exact_mod_cast hs
      exact le_abs.mpr (Or.inr (by linarith only [hs',hn',h])))
  have hv : (t:ℝ)^2*(2/p) ≤ 32*N := by
    have h1 : (N:ℝ) ≤ 4*p := by exact_mod_cast hp
    have h2 : (t:ℝ) ≤ 2*N := by exact_mod_cast ht'
    field_simp
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) t) h2 2,
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) N)]
  apply le_of_mul_le_mul_right _ (exp_pos (a^2*((t:ℝ)^2*(2/p))))
  rw [mul_assoc,← exp_add]
  apply le_trans _ d
  apply mul_le_mul_of_nonneg_left _ (P_nn _ _ _)
  rw [exp_le_exp]
  unfold a
  linarith [Nat.cast_nonneg (α:=ℝ) N]

def wide (N H t : ℕ) (s : State) :=
  ∃ p : ℕ, N ≤ 4*p ∧ p ≤ H ∧ 2*K p s ≤ min t p

lemma wide_exp (hn : 12 ≤ N) (ht : N ≤ t) (ht' : t ≤ 2*N)
    (hg : 0 ≤ g) (hg' : g ≤ (N:ℝ)/10^10) :
    P H t (wide N H t) * exp (2*g/3) ≤ 258*(N:ℝ)^2 := by
  apply many_tail (by omega : 0 < N) ht' hg
    ((range (H+1)).filter (fun i => N ≤ 4*i)) (fun i s => 2*K i s ≤ min t i)
  · rintro s ⟨p,hp,hh,h⟩
    exact ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,h⟩
  · intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    have := mem_range.mp hi
    omega
  · intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    exact coarse_exp hn hp (Nat.le_of_lt_succ (mem_range.mp hi)) ht ht' hg'
  · intro i _ s hs
    omega

lemma small_exp (hn : 12 ≤ N) (hh : N ≤ H) (hg : 0 ≤ g) (hg' : g ≤ (N:ℝ)/10^10) :
    P H N (smallFail N H) * exp (2*g/3) ≤ 259*(N:ℝ)^2 := by
  have h : ∀ s, smallFail N H s → tiny N s ∨ wide N H N s := by
    rintro s ⟨p,hp,hpH,h1,h2⟩
    rcases le_total (4*p) N with hl|hl
    · exact Or.inl ⟨p,hp,hl,h1⟩
    · exact Or.inr ⟨p,hl,hpH,by omega⟩
  let I := (range N).filter (fun p => 0 < p ∧ 4*p ≤ N)
  have ht : P H N (tiny N) * exp (2*g/3) ≤ (N:ℝ)^2 := by
    have hu : P H N (tiny N) ≤ ∑ p ∈ I, P H N (fun s => 2*K p s ≤ p) := by
      apply P_union
      rintro s ⟨p,hp,hp',hs⟩
      exact ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hp'⟩,hs⟩
    apply le_trans (mul_le_mul_of_nonneg_right hu (exp_pos _).le)
    rw [sum_mul]
    apply le_trans (sum_le_card_nsmul I _ 1 ?_)
    · rw [nsmul_eq_mul,mul_one]
      have hc : I.card ≤ N := by
        simpa using card_le_card (filter_subset (fun p => 0<p ∧ 4*p ≤ N) (range N))
      exact_mod_cast (hc.trans (Nat.le_self_pow (by decide : 2 ≠ 0) N))
    intro i hi
    obtain ⟨_,hp,hl⟩ := mem_filter.mp hi
    apply le_trans (mul_le_mul_of_nonneg_right (tiny_one hp hl hh) (exp_pos _).le)
    rw [← exp_add,exp_le_one_iff]
    linarith
  apply le_trans (mul_le_mul_of_nonneg_right ((P_mono h).trans (P_or _ _)) (exp_pos _).le)
  rw [add_mul]
  linarith only [ht,wide_exp (H:=H) hn le_rfl (by omega) hg hg']

lemma full_exp (hn : 12 ≤ N) (hg : 0 ≤ g) (hg' : g ≤ (N:ℝ)/10^10) :
    P H (2*N) (fullFail N H) * exp (2*g/3) ≤ 258*(N:ℝ)^2 := by
  have h : ∀ s, fullFail N H s → wide N H (2*N) s := by
    rintro s ⟨p,hp,hh,hk⟩
    exact ⟨p,by omega,hh,by omega⟩
  exact (mul_le_mul_of_nonneg_right (P_mono h) (exp_pos _).le).trans
    (wide_exp hn (by omega) le_rfl hg hg')

end Delay
