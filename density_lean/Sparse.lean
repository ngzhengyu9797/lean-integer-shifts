import Boxes
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace ShiftDensity
variable {m N p H B q : ℕ} {r : ℕ → ℕ}

def Sparse (m p : ℕ) (x : Tuple m) := (univ.image (red p x)).card ≤ m-2

lemma sparse_period (m p : ℕ) : Period p (Sparse m p) := by
  intro x y h
  have he : red p x = red p y := funext h
  simp only [Sparse,he]

lemma too_few {x : Tuple m} (hr : r p < m) (h : ¬Good r p x) : Sparse m p x := by
  unfold Good at h
  unfold Sparse
  omega

lemma red_small {x : Tuple m} (hx : ∀ i, x i < p) : red p x = x :=
  funext fun i => Nat.mod_eq_of_lt (hx i)

-- Encode a sparse tuple by m labels and a table of at most m-2 values.
lemma sparse_count (hm : 2 ≤ m) (p : ℕ) :
    (sel p (Sparse m p)).card ≤ (m-2)^m * p^(m-2) := by
  let A := (univ : Finset (Fin m → Fin (m-2))) ×ˢ box (m-2) p
  have ha : A.card = (m-2)^m * p^(m-2) := by
    simp [A,card_product]
  rw [← ha]
  apply card_le_card_of_surjOn (fun z => z.2 ∘ z.1)
  intro x hx
  obtain ⟨hb,hs⟩ := inSel.mp hx
  unfold Sparse at hs
  rw [red_small hb] at hs
  let t := univ.image x
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=↥t) (β:=Fin (m-2))
    (by simpa [t] using hs)
  let val (i : Fin m) : ↥t := ⟨x i,mem_image_of_mem x (mem_univ i)⟩
  letI : Nonempty ↥t := ⟨val ⟨0,by omega⟩⟩
  let f := fun i => e (val i)
  let g := fun j => (Function.invFun e j).val
  refine ⟨(f,g),mem_product.mpr ⟨mem_univ _, inBox.mpr ?_⟩,?_⟩
  · intro j
    have hj : g j ∈ univ.image x := (Function.invFun e j).property
    obtain ⟨i,_,hi⟩ := mem_image.mp hj
    change g j < p
    rw [← hi]; exact hb i
  · funext i
    change (Function.invFun e (e (val i))).val = x i
    rw [Function.leftInverse_invFun e.injective (val i)]

def major (m p : ℕ) : ℝ := ((↑(m-2):ℝ)^m * 2^m) * (1 / (p:ℝ)^2)

lemma major_nonneg (m p : ℕ) : 0 ≤ major m p := by unfold major; positivity

lemma sum_major (m : ℕ) : Summable (major m) :=
  (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left _

lemma sparse_bound (hm : 2 ≤ m) (hp : 0<p) (hH : p ≤ H) :
    freq H (Sparse m p) ≤ major m p := by
  have hH' := hp.trans_le hH
  have ha : freq p (Sparse m p) ≤ (↑(m-2):ℝ)^m / (p:ℝ)^2 := by
    have he : (p:ℝ)^m = (p:ℝ)^(m-2) * (p:ℝ)^2 := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    calc
      _ ≤ ((↑(m-2):ℝ)^m * (p:ℝ)^(m-2)) / (p:ℝ)^m := by
        unfold freq
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast sparse_count hm p
      _ = _ := by rw [he]; field_simp
  have h2 : 1 + (p:ℝ) / H ≤ 2 := by
    have hl : (p:ℝ) / H ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hH)
    linarith
  calc
    _ ≤ _ := periodic_upper (sparse_period m p) hp hH'
    _ ≤ ((↑(m-2):ℝ)^m / (p:ℝ)^2) * 2^m := by
      apply mul_le_mul ha (pow_le_pow_left₀ (by positivity) h2 m) <;> positivity
    _ = _ := by unfold major; ring
end ShiftDensity
