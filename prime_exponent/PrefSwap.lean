import PrefLimit
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Prefactor
open Endpoint SharpSum
variable {H N p q t m n d j k : ℕ} {S : State} {a : ℕ → ℕ} {A : State → Prop}
variable {x y z : ℕ} {F U : State} {b u v w : ℝ}

def ok (H q j : ℕ) (F : State) := ∀ i ∈ F, i < H ∧ free q j i
def linked (q j y z : ℕ) :=
  ∃ i, 0 < i ∧ i ≤ j ∧ ((y=i ∧ z=q+i) ∨ (y=q+i ∧ z=i))

lemma exchange (hf : ok H q j F) (hq : j < q) (hx : x < H)
    (hfx : free q j x) (hnx : x ∉ F) (hy : y < H) (hl : linked q j y z) :
    P H t (good N q j (insert y F)) + P H t (good N q j (insert z (insert x F))) =
      P H t (good N q j (insert x F)) := by
  obtain ⟨r,hr,hj,hp⟩ := hl
  have hx' := hfx r hr hj
  have hs := swap_draw (t:=t) (S:=∅) hx hy (fun s => ind (good N q j (insert y F) s))
  rw [image_empty] at hs
  rw [P,P,P,← hs,← E_add]
  congr 1
  funext s
  let T := s.image (Equiv.swap x y)
  have ms (i : ℕ) : i ∈ T ↔ Equiv.swap x y i ∈ s := by
    constructor
    · intro hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      simpa using ha
    exact fun hi => mem_image.mpr ⟨_,hi,by simp⟩
  have fixed (i : ℕ) (hi : i ≠ x) (hi' : i ≠ y) : i ∈ T ↔ i ∈ s := by
    rw [ms,Equiv.swap_apply_of_ne_of_ne hi hi']
  have hyx : y ∈ T ↔ x ∈ s := by rw [ms,Equiv.swap_apply_right]
  have sub : F ⊆ T ↔ F ⊆ s := by
    have h (i) (hi : i ∈ F) : i ∈ T ↔ i ∈ s := by
      have := (hf i hi).2 r hr hj
      exact fixed i (by rintro rfl; contradiction) (by omega)
    exact ⟨fun a i hi => (h i hi).mp (a hi),fun a i hi => (h i hi).mpr (a hi)⟩
  have hz : z ∈ T ↔ z ∈ s := fixed z (by omega) (by omega)
  have hm (i) (hi : 0 < i) (hi' : i ≤ j) (hne : i ≠ r) :
      (i ∈ T ↔ i ∈ s) ∧ (q+i ∈ T ↔ q+i ∈ s) := by
    have := hfx i hi hi'
    exact ⟨fixed i (by omega) (by omega),fixed _ (by omega) (by omega)⟩
  have hc : T.card = s.card := card_image_of_injective _ (Equiv.swap x y).injective
  have he : good N q j (insert y F) T ↔ good N q j (insert x F) s ∧ z ∉ s := by
    simp only [good,insert_subset_iff,sub,hyx,hc]
    constructor
    · rintro ⟨h1,⟨h2,h3⟩,h4⟩
      have h5 : z ∉ s := by
        intro ha
        have hy' := hyx.mpr h2
        have hz' := hz.mpr ha
        rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact h4 _ hr hj hy' hz'
        exact h4 _ hr hj hz' hy'
      refine ⟨⟨h1,⟨h2,h3⟩,?_⟩,h5⟩
      intro i hi hi' ha hb
      by_cases hr' : i=r
      · subst i
        rcases hp with ⟨_,rfl⟩|⟨_,rfl⟩
        · exact h5 hb
        exact h5 ha
      have hh := hm i hi hi' hr'
      exact h4 i hi hi' (hh.1.mpr ha) (hh.2.mpr hb)
    rintro ⟨⟨h1,h2,h3⟩,h4⟩
    refine ⟨h1,h2,?_⟩
    intro i hi hi' ha hb
    by_cases hr' : i=r
    · subst i
      apply h4
      apply hz.mp
      rcases hp with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact hb
      exact ha
    have hh := hm i hi hi' hr'
    exact h3 i hi hi' (hh.1.mp ha) (hh.2.mp hb)
  have he' : good N q j (insert z (insert x F)) s ↔ good N q j (insert x F) s ∧ z ∈ s := by
    simp only [good,insert_subset_iff]
    tauto
  change ind (good N q j (insert y F) T) + _ = _
  by_cases h : z ∈ s <;> simp [ind,he,he',h]

end Delay.Observation.Prefactor
