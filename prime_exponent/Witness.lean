import Scale
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : State}


/-- Explicit witnesses. The larger grid index keeps the bias small enough
for a fourth moment argument without a central limit theorem. -/
def unitScale (N : ℕ) := (N:ℝ)^(1/3:ℝ)/1000
def gridIndex (N : ℕ) := ⌈500000000*unitScale N⌉₊
def firstMod (N : ℕ) := 1+2*N*gridIndex N
def secondMod (N : ℕ) := firstMod N + 2*N
def boxSize (N : ℕ) := secondMod N * firstMod N
def twoQuota (N : ℕ) := gridQuota N {firstMod N,secondMod N} (fun _ => 0)

lemma scale_cube (N : ℕ) : (N:ℝ) = 10^9*unitScale N ^ 3 := by
  unfold unitScale
  rw [div_pow,← Real.rpow_mul_natCast (by positivity)]
  norm_num
  ring

lemma scale_one (hn : 10^9 ≤ N) : 1 ≤ unitScale N := by
  have ht : (10:ℝ)^9 ≤ N := by exact_mod_cast hn
  rw [scale_cube N] at ht
  by_contra! h
  have hx : 0 ≤ unitScale N := by unfold unitScale; positivity
  have := pow_lt_pow_left₀ h hx (by decide : (3:ℕ) ≠ 0)
  linarith

lemma index_pos (hn : 10^9 ≤ N) : 1 ≤ gridIndex N := by
  have hx := scale_one hn
  have hi : (1:ℝ) ≤ gridIndex N := le_trans (by linarith : (1:ℝ) ≤ 500000000*unitScale N)
    (Nat.le_ceil _)
  exact_mod_cast hi

lemma scale_witness (hn : 10^9 ≤ N) : Scale N (firstMod N) (unitScale N) := by
  let L := unitScale N
  have hl : 1 ≤ L := scale_one hn
  have hl0 : 0 < L := by linarith
  have he : (N:ℝ) = 10^9*L^3 := scale_cube N
  have hj : 500000000*L ≤ gridIndex N := Nat.le_ceil _
  have hu : (gridIndex N:ℝ) < 500000000*L+1 := Nat.ceil_lt_add_one (by positivity)
  have h1 : (N:ℝ) ≤ 2*gridIndex N*L^2 := by
    linarith only [he,mul_le_mul_of_nonneg_right hj (sq_nonneg L)]
  have h2 : 2*((gridIndex N:ℝ)+1)*L^2 ≤ 2*N := by
    have h3 : (gridIndex N:ℝ)+1 ≤ 1000000000*L := by linarith
    linarith only [he,mul_le_mul_of_nonneg_right h3 (sq_nonneg L)]
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hq : (firstMod N:ℝ) = 1 + 2*N*gridIndex N := by simp [firstMod]
  refine ⟨hl,he,?_,?_⟩
  · change (N:ℝ)^2 ≤ (firstMod N:ℝ)*L^2
    rw [hq]
    linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) N),sq_nonneg L]
  · change (firstMod N:ℝ)*L^2 ≤ 2*(N:ℝ)^2
    rw [hq]
    linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) N),
      mul_le_mul_of_nonneg_right hn' (sq_nonneg L),sq_nonneg L]

lemma witness_pair (hn : 10^9 ≤ N) : Pair N (secondMod N) (firstMod N) := by
  have hi := index_pos hn
  refine ⟨by omega,?_,Nat.le_add_right _ _,?_⟩
  · unfold firstMod; nlinarith
  · rw [Nat.coprime_comm,secondMod,Nat.coprime_self_add_right,firstMod,
      Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left _

lemma second_quota (N) : twoQuota N (secondMod N) = N := by simp [twoQuota,gridQuota]

lemma witness_quota (hn : 10^9 ≤ N) : Admissible N (firstMod N) (twoQuota N) := by
  refine ⟨(witness_pair hn).first,by simp [twoQuota,gridQuota],?_⟩
  intro p hp
  have h : p = firstMod N ∨ p = secondMod N := by
    by_contra hx
    simp [twoQuota,gridQuota,hx] at hp
  left
  rcases h with rfl | rfl
  · exact ⟨by simp [twoQuota,gridQuota],0,by simp⟩
  · exact ⟨second_quota N,1,by simp [secondMod]⟩

lemma box_large (hn : 10^9 ≤ N) : N ≤ boxSize N := by
  have h := witness_pair hn
  have := h.first
  exact le_trans (by omega : N ≤ firstMod N) (Nat.le_mul_of_pos_left _ h.hp)

end Delay

