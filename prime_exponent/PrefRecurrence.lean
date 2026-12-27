import PrefSum
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Prefactor
open Endpoint SharpSum
variable {H N p q t m n d j k : ℕ} {S : State} {a : ℕ → ℕ} {A : State → Prop}
variable {x y z : ℕ} {F U : State} {b u v w : ℝ}

lemma fresh (hf : ok H q j F) (hx : x < H) (hfx : free q j x) :
    ok H q j (insert x F) := by
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact ⟨hx,hfx⟩
  exact hf i hi

lemma sub (hf : ok H q j F) : F ⊆ range H :=
  fun _ hi => mem_range.mpr (hf _ hi).1

def unused (H q j : ℕ) (F : State) := (range H \ F) \ band q j

lemma unused_iff : x ∈ unused H q j F ↔ x < H ∧ free q j x ∧ x ∉ F := by
  rw [unused,Finset.mem_sdiff,Finset.mem_sdiff,mem_range,in_band,not_not]
  tauto

lemma contained (hf : ok H q j F) (hh : q+j < H) : band q j ⊆ range H \ F := by
  intro y hy
  apply Finset.mem_sdiff.mpr
  refine ⟨mem_range.mpr ?_,fun he => in_band.mp hy (hf y he).2⟩
  rcases mem_union.mp hy with h|h
  · have := mem_Ico.mp h; omega
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have := mem_Ico.mp hi; omega

lemma unused_card (hf : ok H q j F) (hq : j < q) (hh : q+j < H) :
    ((unused H q j F).card:ℝ) = H-(F.card:ℝ)-2*j := by
  rw [unused,card_sdiff_of_subset (contained hf hh),Nat.cast_sub (card_le_card (contained hf hh)),
    card_sdiff_of_subset (sub hf),Nat.cast_sub (card_le_card (sub hf)),card_range,band_card hq]
  push_cast
  rfl

lemma recurrence (hf : ok H q j F) (hq : j < q) (hh : q+j < H)
    (hx : x ∈ unused H q j F) (hy : y ∈ unused H q j (insert x F)) :
    ((N:ℝ)-F.card)*P H t (good N q j F) =
    ((H:ℝ)-N+1)*P H t (good N q j (insert x F)) +
      ((H:ℝ)-F.card-1-2*j)*P H t (good N q j (insert y (insert x F))) := by
  obtain ⟨hx,hfx,hnx⟩ := unused_iff.mp hx
  obtain ⟨hy,hfy,hny⟩ := unused_iff.mp hy
  have hg := fresh hf hx hfx
  let G := insert x F
  let r := fun i => P H t (good N q j (insert i F))
  let s := fun i => P H t (good N q j (insert i G))
  have hc : (G.card:ℝ) = (F.card:ℝ)+1 := by rw [show G=insert x F from rfl,
    card_insert_of_notMem hnx,Nat.cast_add,Nat.cast_one]
  have hu : ∑ i ∈ unused H q j G, (r i + s i) =
      ((H:ℝ)-F.card-1-2*j)*(r x+s y) := by
    trans ∑ _i ∈ unused H q j G, (r x+s y)
    · apply sum_congr rfl
      intro i hi
      obtain ⟨hi,hfi,hni⟩ := unused_iff.mp hi
      have hn : i ∉ F := fun h => hni (mem_insert_of_mem h)
      exact congrArg₂ (· + ·)
        (le_antisymm (comparison hx hi hfx hn) (comparison hi hx hfi hnx))
        (le_antisymm (comparison hy hi hfy hni) (comparison hi hy hfi hny))
    rw [sum_const,nsmul_eq_mul,unused_card hg hq hh,card_insert_of_notMem hnx,Nat.cast_add,Nat.cast_one]
    ring
  have hr : ∑ i ∈ range H \ G, r i + r x = ((N:ℝ)-F.card)*P H t (good N q j F) := by
    have he : range H \ G = (range H \ F).erase x := by
      ext i
      rw [Finset.mem_sdiff,mem_erase,Finset.mem_sdiff,show G=insert x F from rfl,mem_insert]
      tauto
    rw [he,sum_erase_add _ _ (Finset.mem_sdiff.mpr ⟨mem_range.mpr hx,hnx⟩)]
    exact total hf
  have hs : ∑ i ∈ range H \ G, s i = ((N:ℝ)-G.card)*r x := total hg
  have hb : ∑ i ∈ band q j, (r i+s i) = 2*j*r x := band_sum hf hq hh hx hfx hnx
  have ha : ∑ i ∈ unused H q j G, (r i+s i) + ∑ i ∈ band q j, (r i+s i) =
      ∑ i ∈ range H \ G, (r i+s i) := sum_sdiff (contained hg hh)
  rw [hu,hb,sum_add_distrib,hs,hc] at ha
  change _ = ((H:ℝ)-N+1)*r x + ((H:ℝ)-F.card-1-2*j)*s y
  linarith only [ha,hr]

end Delay.Observation.Prefactor
