import PrefSwap
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Prefactor
open Endpoint SharpSum
variable {H N p q t m n d j k : ℕ} {S : State} {a : ℕ → ℕ} {A : State → Prop}
variable {x y z : ℕ} {F U : State} {b u v w : ℝ}

lemma total (_hf : ok H q j F) :
    ∑ y ∈ range H \ F, P H t (good N q j (insert y F)) =
      ((N:ℝ)-F.card)*P H t (good N q j F) := by
  rw [count_hits,P,← E_mul]
  apply local_eq (empty_subset _)
  intro s hs
  by_cases h : good N q j F s
  · have he : (range H \ F) ∩ s = s \ F := by
      ext a
      rw [mem_inter,Finset.mem_sdiff,Finset.mem_sdiff]
      exact ⟨fun u => ⟨u.2,u.1.2⟩,fun u => ⟨⟨hs u.1,u.2⟩,u.1⟩⟩
    rw [he,card_sdiff_of_subset h.2.1,Nat.cast_sub (card_le_card h.2.1),h.1]
  simp [ind,h]

def band (q j : ℕ) := Ico 1 (j+1) ∪ (Ico 1 (j+1)).image (fun i => q+i)

lemma in_band : x ∈ band q j ↔ ¬ free q j x := by
  simp only [band,mem_union,mem_Ico,mem_image,free]
  constructor
  · rintro (h|⟨i,hi,rfl⟩) hf
    · exact (hf x h.1 (by omega)).1 rfl
    exact (hf i hi.1 (by omega)).2 rfl
  contrapose!
  rintro ⟨h1,h2⟩ i hi hij
  exact ⟨by rintro rfl; omega,by intro he; exact h2 i ⟨hi,by omega⟩ he.symm⟩

lemma sum_band (hq : j < q) (f : ℕ → ℝ) :
    ∑ y ∈ band q j, f y = ∑ i ∈ Ico 1 (j+1), (f i + f (q+i)) := by
  have hd : Disjoint (Ico 1 (j+1)) ((Ico 1 (j+1)).image (fun i => q+i)) := by
    rw [disjoint_left]
    intro i hi hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    have := mem_Ico.mp hi
    omega
  rw [band,sum_union hd,sum_image (by intro a _ b _ he; exact Nat.add_left_cancel he),sum_add_distrib]

lemma band_card (hq : j < q) : (band q j).card = 2*j := by
  have he := sum_band hq (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,Nat.add_sub_cancel] at he
  exact_mod_cast (by linarith only [he] : ((band q j).card:ℝ) = 2*j)

lemma band_sum (hf : ok H q j F) (hq : j < q) (hh : q+j < H)
    (hx : x < H) (hfx : free q j x) (hnx : x ∉ F) :
    ∑ y ∈ band q j, (P H t (good N q j (insert y F)) +
      P H t (good N q j (insert y (insert x F)))) =
      2*j*P H t (good N q j (insert x F)) := by
  rw [sum_band hq]
  trans ∑ _i ∈ Ico 1 (j+1), 2*P H t (good N q j (insert x F))
  · apply sum_congr rfl
    intro i hi
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    have a := exchange (N:=N) (t:=t) hf hq hx hfx hnx (by omega : i < H)
      (z:=q+i) ⟨i,h1,by omega,Or.inl ⟨rfl,rfl⟩⟩
    have b := exchange (N:=N) (t:=t) hf hq hx hfx hnx (by omega : q+i < H)
      (z:=i) ⟨i,h1,by omega,Or.inr ⟨rfl,rfl⟩⟩
    linarith only [a,b]
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel]
  ring

end Delay.Observation.Prefactor
