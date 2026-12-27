import TransitionSwap
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Transition

/- Each residue occurs at most twice when H ≤ 2m. Count the lost residues by completed pairs. -/
open Endpoint SharpSum
variable {H N p q t d j x y r m k : ℕ} {S F : State} {a L : ℕ → ℕ} {b : ℝ}


/-- Completed pairs of distinct values at distance m, starting below j. -/
def pairs (m j : ℕ) (s : State) := (range j).filter fun i => i ∈ s ∧ m+i ∈ s

lemma step (m j : ℕ) (s : State) :
    ((pairs m (j+1) s).card:ℝ) = (pairs m j s).card +
      if {j,m+j} ⊆ s then (1:ℝ) else 0 := by
  have hn : j ∉ pairs m j s := by simp [pairs]
  rw [pairs,range_add_one,filter_insert]
  change ((if j ∈ s ∧ m+j ∈ s then insert j (pairs m j s) else pairs m j s).card:ℝ) = _
  by_cases he : j ∈ s ∧ m+j ∈ s <;>
    simp [he,card_insert_of_notMem hn,insert_subset_iff]

lemma no_new (hy : y ∈ S) (hx : j ≤ x) (hx' : x < m) :
    pairs m j (swap x y S) ⊆ pairs m j S := by
  intro i hi
  obtain ⟨hir,ha,hb⟩ := mem_filter.mp hi
  have := mem_range.mp hir
  exact mem_filter.mpr ⟨hir,back hy ha (by omega),back hy hb (by omega)⟩

lemma keep_old (hx : j ≤ x) (hx' : x < m) (hy : j ≤ y)
    (hy' : y < m ∨ m+j ≤ y) : pairs m j S ⊆ pairs m j (swap x y S) := by
  intro i hi
  obtain ⟨hir,ha,hb⟩ := mem_filter.mp hi
  have := mem_range.mp hir
  exact mem_filter.mpr ⟨hir,keep ha (by omega) (by omega),keep hb (by omega) (by omega)⟩

lemma no_new_right (hy : y ∈ S) (hx : m+j ≤ x) :
    pairs m j (swap x y S) ⊆ pairs m j S := by
  intro i hi
  obtain ⟨hir,ha,hb⟩ := mem_filter.mp hi
  have := mem_range.mp hir
  exact mem_filter.mpr ⟨hir,back hy ha (by omega),back hy hb (by omega)⟩

lemma residue_count (hm : m ≤ H) (hh : H ≤ 2*m) (hs : S ⊆ range H) :
    K m S + (pairs m (H-m) S).card = S.card := by
  let A := S ∩ range m
  let B := (range (H-m)).filter fun i => m+i ∈ S
  let C := B.image (fun i => m+i)
  have hu : S = A ∪ C := by
    ext i
    simp only [A,C,B,mem_union,mem_inter,mem_image,mem_filter,mem_range]
    constructor
    · intro hi
      have := mem_range.mp (hs hi)
      by_cases hl : i < m
      · exact Or.inl ⟨hi,hl⟩
      exact Or.inr ⟨i-m,⟨by omega,by rwa [show m+(i-m)=i by omega]⟩,by omega⟩
    rintro (⟨hi,_⟩|⟨j,⟨_,hj⟩,rfl⟩) <;> assumption
  have hd : Disjoint A C := by
    rw [disjoint_left]
    intro i hi hi'
    have := mem_range.mp (mem_inter.mp hi).2
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi'
    omega
  have hr : res m S = A ∪ B := by
    unfold res
    conv_lhs => rw [hu,image_union]
    congr 1
    · convert image_id (s:=A) using 1
      exact image_congr fun i hi => Nat.mod_eq_of_lt (mem_range.mp (mem_inter.mp hi).2)
    unfold C
    rw [image_image]
    convert image_id (s:=B) using 1
    apply image_congr
    intro i hi
    have := mem_range.mp (mem_filter.mp hi).1
    simp [Nat.mod_eq_of_lt (by omega : i < m)]
  have hp : pairs m (H-m) S = A ∩ B := by
    ext i
    simp only [pairs,A,B,mem_filter,mem_inter,mem_range]
    exact ⟨fun ⟨h1,h2,h3⟩ => ⟨⟨h2,by omega⟩,h1,h3⟩,fun ⟨⟨h2,_⟩,h1,h3⟩ => ⟨h1,h2,h3⟩⟩
  rw [K,hr,hp,card_union_add_card_inter]
  conv_rhs => rw [hu,card_union_of_disjoint hd]
  rw [show C.card = B.card from card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he)]

end Delay.Observation.Transition
