import Window
import Blocks
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : Finset ℕ}

-- Quota zero means that a modulus is not tested. The grid may be infinite.
structure Admissible (N q : ℕ) (R : ℕ → ℕ) : Prop where
  first : 2*N ≤ q
  required : R q = N
  cases : ∀ p, 0 < R p →
    (R p = N ∧ ∃ j, p=q+2*N*j) ∨
    (0 < p ∧ 2*R p ≤ N ∧ 2*R p ≤ p+1)

variable {R : ℕ → ℕ}
def done (R : ℕ → ℕ) (s : State) := ∀ p, R p ≤ K p s
def waiting (N q : ℕ) (R : ℕ → ℕ) (s : State) := N ≤ K q s ∧ ¬done R s
def lag (H N q : ℕ) (R : ℕ → ℕ) (t : ℕ) := P H t (waiting N q R)
def expectedDelay (H N q : ℕ) (R : ℕ → ℕ) := ∑' t, lag H N q R t

lemma P_local {A B : State → Prop} (h : ∀ s, s ⊆ range H → A s → B s) :
    P H t A ≤ P H t B := by
  have hu : P H t (fun s => ¬s ⊆ range H) = 0 := P_box (fun _ hs _ => not_not.mpr hs)
  apply le_trans _ ((P_or (fun s => ¬s ⊆ range H) B).trans (by rw [hu,zero_add]))
  exact P_mono fun s ha => or_iff_not_imp_left.mpr (fun h' => h s (not_not.mp h') ha)

lemma classify (hr : Admissible N q R) (hs : S ⊆ range H) (hw : waiting N q R S) :
    smallFail N H S ∨
    (∃ r : ℕ, 0 < r ∧ q+2*N*r ≤ H ∧ K (q+2*N*r) S < N) := by
  obtain ⟨hk,hf⟩ := hw
  unfold done at hf
  push Not at hf
  obtain ⟨p,hp⟩ := hf
  have hc := hr.cases p (by omega)
  have hh : p ≤ H := by
    by_contra! hl
    have h1 : R p ≤ N := by rcases hc with h|h <;> omega
    rw [K_small (hs.trans (range_mono hl.le))] at hp
    have := K_le q S
    omega
  rcases hc with ⟨e,j,rfl⟩|⟨h1,h2,h3⟩
  · have hj : j ≠ 0 := by rintro rfl; simp at e hp; omega
    exact Or.inr ⟨j,Nat.pos_of_ne_zero hj,hh,hp.trans_eq e⟩
  · exact Or.inl ⟨p,h1,hh,by omega,by omega⟩

lemma lag_middle (hr : Admissible N q R) :
    lag H N q R t ≤ P H t (smallFail N H) +
    (P H t (rare N H) + P H t (middle N H q)) := by
  apply le_trans _ (add_le_add le_rfl (P_or _ _))
  apply le_trans _ (P_or _ _)
  apply P_local
  intro s hs hw
  rcases classify hr hs hw with h|⟨r,hr',hh,hk⟩
  · exact Or.inl h
  right
  by_cases h : q+2*N*r ≤ N^4
  · exact Or.inr ⟨hw.1,r,hr',hh,h,hk⟩
  exact Or.inl ⟨_,lt_of_not_ge h,hh,hk⟩

lemma lag_end (hr : Admissible N q R) :
    lag H N q R t ≤ P H t (smallFail N H) + P H t (fullFail N H) := by
  apply le_trans _ (P_or _ _)
  apply P_local
  intro s hs hw
  rcases classify hr hs hw with h|⟨r,_,hh,hk⟩
  · exact Or.inl h
  exact Or.inr ⟨_,hr.first.trans (Nat.le_add_right _ _),hh,hk⟩

lemma small_anti (N H : ℕ) : ∀ x y : State, x ⊆ y → smallFail N H y → smallFail N H x := by
  rintro x y h ⟨p,hp,hh,h1,h2⟩
  have e : K p x ≤ K p y := K_mono p h
  exact ⟨p,hp,hh,by omega,by omega⟩

lemma full_anti (N H : ℕ) : ∀ x y : State, x ⊆ y → fullFail N H y → fullFail N H x := by
  rintro x y h ⟨p,hp,hh,h1⟩
  exact ⟨p,hp,hh,lt_of_le_of_lt (K_mono p h) h1⟩

lemma lag_before (ht : t < N) : lag H N q R t = 0 := by
  apply P_box
  rintro s _ hs ⟨hk,_⟩
  have := K_le q s
  omega

lemma middle_any (hn : 2 ≤ N) (hq : 2*N ≤ q) (H : ℕ)
    {L : ℝ} (hL : 1 ≤ L) (hN : (N:ℝ) ≤ L^3) :
    ∑ i ∈ range N, P H (N+i) (middle N H q) ≤ 1600*windowC*L := by
  by_cases hh : q ≤ H
  · exact middle_sum hn hq hh hL hN
  have he (t : ℕ) : P H t (middle N H q) = 0 := by
    apply P_box
    rintro s _ _ ⟨_,r,_,h,_⟩
    omega
  simp only [he,sum_const_zero]
  have hW : 0 < windowC := by linarith [window_one]
  have hl : 0 < L := by linarith
  positivity

lemma lag_front (hn : 4 ≤ N) (hh : N ≤ H) (hr : Admissible N q R)
    {L : ℝ} (hL : 1 ≤ L) (hN : (N:ℝ) ≤ L^3) :
    ∑ t ∈ range (2*N), lag H N q R t ≤
      2 + (blockC+1024) + 1600*windowC*L := by
  have hH : 0 < H := by omega
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h0 : 0 < N := by omega
  have hC : 0 < blockC := blockC_pos
  have h (i : ℕ) (hi : i ∈ range N) :
      lag H N q R (N+i) ≤ ind (i<2) + (blockC+1024)/(N:ℝ)^2 + P H (N+i) (middle N H q) := by
    have hs := (P_time hH (small_anti N H) (Nat.le_add_right N i)).trans (block_small hn hh)
    have ht : N+i ≤ 2*N := by have := mem_range.mp hi; omega
    have he : P H (N+i) (rare N H) ≤ ind (i<2) + 1024/(N:ℝ)^2 := by
      by_cases h : i<2
      · rw [show ind (i<2) = 1 by simp [ind,h]]
        exact (P_le hH _ _).trans (le_add_of_nonneg_right (by positivity))
      rw [show ind (i<2)=0 by simp [ind,h],zero_add]
      exact rare_le (by omega) (by omega) ht
    rw [add_div]
    exact (lag_middle hr).trans (by linarith only [hs,he])
  have hi : (∑ i ∈ range N, ind (i<2)) ≤ 2 := by
    have he : (range N).filter (fun i => i<2) = range 2 := by
      ext i; simp; omega
    calc
      _ = (((range N).filter (fun i => i<2)).card:ℝ) := by
        rw [← sum_boole]; apply sum_congr rfl
        intro i _
        by_cases h : i<2 <;> simp [ind,h]
      _ ≤ _ := by simp [he]
  rw [two_mul,sum_range_add,sum_eq_zero (s:=range N)
      (fun i h => lag_before (mem_range.mp h)),zero_add]
  apply le_trans (sum_le_sum h)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  apply add_le_add _ (middle_any (by omega) hr.first H hL hN)
  apply add_le_add hi
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ (N:ℝ)^2 by nlinarith)
    (show 0 ≤ blockC+1024 by positivity)]

lemma lag_late (hn : 4 ≤ N) (hh : N ≤ H) (hr : Admissible N q R)
    (hb : blockC/(N:ℝ)^2 ≤ 1/2) (n : ℕ) :
    ∑ i ∈ range n, lag H N q R (2*N+i) ≤ 6*blockC := by
  have h0 : 0 < N := by omega
  have hH : 0 < H := by omega
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hC := blockC_pos
  have hf := block_full hn H
  have hs := (P_time hH (small_anti N H) (by omega : N ≤ 2*N)).trans (block_small hn hh)
  have hu (A) (h : ∀ x y : State, x ⊆ y → A y → A x)
      (he : P H (2*N) A ≤ blockC/(N:ℝ)^2) :
      ∑ i ∈ range n, P H (2*N+i) A ≤ 3*blockC := by
    apply le_trans (block_sum hH (by omega : 0 < 2*N) h (he.trans hb) n)
    apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
    push_cast
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h4 : (4:ℝ) ≤ N := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_right
      (show 4*(N:ℝ) ≤ 3*(N:ℝ)^2 by nlinarith) hC.le]
  apply le_trans (sum_le_sum (s:=range n) (fun i _ => lag_end (t:=2*N+i) (H:=H) hr))
  rw [sum_add_distrib]
  linarith only [hu _ (small_anti N H) hs,hu _ (full_anti N H) hf]

def totalC : ℝ := 1026 + 7*blockC + 1600*windowC
lemma totalC_pos : 0 < totalC := by
  have := blockC_pos
  have := window_one
  unfold totalC
  linarith

lemma partial_bound (hn : 4 ≤ N) (hh : N ≤ H) (hr : Admissible N q R)
    (hb : blockC/(N:ℝ)^2 ≤ 1/2) (n : ℕ) :
    ∑ i ∈ range n, lag H N q R i ≤ totalC * (N:ℝ)^(1/3:ℝ) := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL := Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 1/3)
  have hN : (N:ℝ) ≤ ((N:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  have hC := blockC_pos
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_add_left n (2*N))) (fun i _ _ => P_nn H i (waiting N q R)))
  rw [sum_range_add]
  apply le_trans (add_le_add (lag_front hn hh hr hL hN) (lag_late hn hh hr hb n))
  unfold totalC
  nlinarith

open Filter
theorem cube_root_delay :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ H ≥ N, ∀ q R,
      Admissible N q R →
      Summable (lag H N q R) ∧
      0 ≤ expectedDelay H N q R ∧ expectedDelay H N q R ≤ C*(N:ℝ)^(1/3:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*blockC)
  refine ⟨totalC,totalC_pos,n+4,?_⟩
  intro N hN H hh q R hr
  have hf : 4 ≤ N := by omega
  have hb : blockC/(N:ℝ)^2 ≤ 1/2 := by
    have h1 : (4:ℝ) ≤ N := by exact_mod_cast hf
    have h2 : (n:ℝ) ≤ N := by exact_mod_cast (by omega : n ≤ N)
    rw [div_le_iff₀ (pow_pos (by linarith) 2)]
    nlinarith
  have h : ∀ t, 0 ≤ lag H N q R t := fun _ => P_nn _ _ _
  exact ⟨summable_of_sum_range_le h (partial_bound hf hh hr hb),
    tsum_nonneg h,Real.tsum_le_of_sum_range_le h (partial_bound hf hh hr hb)⟩

end Delay
