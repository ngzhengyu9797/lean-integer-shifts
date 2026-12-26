import CubeRoot

open MeasureTheory
open scoped Classical
noncomputable section
namespace Delay

variable {N H : ℕ} {S : Set ℕ} {r : ℕ → ℕ}

/-- Full quota on S. Outside S, use r, with zero for omitted tests. -/
def gridQuota (N : ℕ) (S : Set ℕ) (r : ℕ → ℕ) (p : ℕ) : ℕ :=
  if p ∈ S then N else r p

/-- A nonempty selection of moduli on the original grid is admissible,
even when it is infinite and the least selected index is arbitrarily large. -/
lemma grid_admissible (hs : S.Nonempty)
    (hg : ∀ p ∈ S, ∃ j : ℕ, 1 ≤ j ∧ p = 1 + 2*N*j)
    (hr : ∀ p ∉ S, 0 < r p → 2 ≤ p ∧ 2*r p ≤ N ∧ 2*r p ≤ p+1) :
    Admissible N (sInf S) (gridQuota N S r) := by
  have hq := Nat.sInf_mem hs
  obtain ⟨i,hi,ei⟩ := hg _ hq
  refine ⟨by nlinarith,by simp [gridQuota,hq],?_⟩
  intro p hp
  by_cases h : p ∈ S
  · obtain ⟨j,_,ej⟩ := hg p h
    have le := Nat.sInf_le h
    have hm : 2*N*i ≤ 2*N*j := by omega
    left
    refine ⟨by simp [gridQuota,h],j-i,?_⟩
    rw [Nat.mul_sub]
    omega
  · simp only [gridQuota,if_neg h] at hp
    obtain ⟨h2,ha,hb⟩ := hr p h hp
    right
    rw [gridQuota,if_neg h]
    exact ⟨by omega,ha,hb⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → ℕ → Fin H}

/-- The mean-delay assertion for the original grid, with q chosen as its least
selected modulus. The interval is {a, ..., a+H-1}. -/
theorem grid_cube_root_theorem (hn : 10^25 ≤ N) (hh : N ≤ H)
    (hs : S.Nonempty)
    (hg : ∀ p ∈ S, ∃ j : ℕ, 1 ≤ j ∧ p = 1 + 2*N*j)
    (hr : ∀ p ∉ S, 0 < r p → 2 ≤ p ∧ 2*r p ≤ N ∧ 2*r p ≤ p+1)
    (hx : UniformStream μ X) (a : ℕ) :
    Integrable (extra X a N (sInf S) (gridQuota N S r)) μ ∧
    0 ≤ (∫ ω, extra X a N (sInf S) (gridQuota N S r) ω ∂μ) ∧
    (∫ ω, extra X a N (sInf S) (gridQuota N S r) ω ∂μ) ≤
      10^50*(N:ℝ)^(1/3:ℝ) :=
  (cube_root_theorem hn hh (grid_admissible hs hg hr) hx a).2

#print axioms grid_admissible
#print axioms grid_cube_root_theorem

end Delay
