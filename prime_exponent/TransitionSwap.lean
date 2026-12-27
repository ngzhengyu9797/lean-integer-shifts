import EndpointRate
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Transition

/- Compare inclusion probabilities after weighting the observed set and forcing some values. -/
open Endpoint SharpSum
variable {H N p q t d j x y r m k : ℕ} {S F : State} {a L : ℕ → ℕ} {b : ℝ}

variable {f : State → ℝ}

def swap (x y : ℕ) (s : State) := s.image (Equiv.swap x y)

lemma back (hy : y ∈ S) (h : j ∈ swap x y S) (hne : j ≠ x) : j ∈ S := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  rw [Equiv.swap_apply_def] at *
  split_ifs at * <;> first | assumption | contradiction

lemma keep (hj : j ∈ S) (hx : j ≠ x) (hy : j ≠ y) : j ∈ swap x y S :=
  mem_image.mpr ⟨j,hj,Equiv.swap_apply_of_ne_of_ne hx hy⟩

def mass (H t : ℕ) (f : State → ℝ) (F : State) :=
  E H t ∅ fun s => if F ⊆ s then f s else 0

lemma mass_nn (hf : ∀ s, 0 ≤ f s) : 0 ≤ mass H t f F :=
  E_nn fun s => by split <;> first | exact hf _ | exact le_rfl

lemma exchange (hx : x < H) (hy : y < H) (hf : ∀ s, 0 ≤ f s) (hF : y ∉ F)
    (h : ∀ s, y ∈ s → f s ≤ f (swap x y s)) :
    mass H t f (insert y F) ≤ mass H t f (insert x F) := by
  unfold mass
  have hs := swap_draw (t:=t) (S:=∅) hx hy (fun s => if insert x F ⊆ s then f s else 0)
  rw [image_empty] at hs
  rw [← hs]
  apply E_mono
  intro s
  by_cases he : insert y F ⊆ s
  · have hys := he (mem_insert_self _ _)
    have hxs : x ∈ swap x y s := mem_image.mpr ⟨y,hys,Equiv.swap_apply_right _ _⟩
    have hsub : insert x F ⊆ swap x y s := by
      refine insert_subset hxs ?_
      intro i hi
      by_cases hu : i = x
      · rwa [hu]
      exact keep (he (mem_insert_of_mem hi)) hu (by rintro rfl; contradiction)
    change (if insert y F ⊆ s then f s else 0) ≤
      if insert x F ⊆ swap x y s then f (swap x y s) else 0
    rw [if_pos he,if_pos hsub]
    exact h s hys
  rw [if_neg he]
  split <;> first | exact hf _ | exact le_rfl

lemma count (U : State) :
    ∑ i ∈ U, mass H t f (insert i F) =
      E H t ∅ (fun s => ((U ∩ s).card:ℝ) * (if F ⊆ s then f s else 0)) := by
  unfold mass
  rw [← E_sum U (fun s i => if insert i F ⊆ s then f s else 0)]
  congr 1
  funext s
  rw [← filter_mem_eq_inter,← sum_boole, sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [insert_subset_iff,hi]

lemma supported {g : State → ℝ} (hs : S ⊆ range H)
    (h : ∀ s, s ⊆ range H → f s ≤ g s) : E H t S f ≤ E H t S g := by
  induction t generalizing S with
  | zero => exact h S hs
  | succ _ ih => exact av_mono fun i hi => ih (insert_subset (mem_range.mpr hi) hs)

lemma lower (hx : x < H) (hc : F.card ≤ 2) (hf : ∀ s, 0 ≤ f s)
    (hn : ∀ s, f s ≠ 0 → N ≤ s.card)
    (he : ∀ y < H, ∀ s, y ∈ s → f s ≤ f (swap x y s)) :
    lo N H * mass H t f F ≤ mass H t f (insert x F) := by
  have hH : 0 < H := by omega
  let U := range H \ F
  rw [lo,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (H:ℝ)]
  calc
    _ ≤ ∑ i ∈ U, mass H t f (insert i F) := by
      rw [count,mass,← E_mul]
      apply supported (empty_subset _)
      intro s hs
      by_cases hz : f s = 0
      · simp [hz]
      have ht : s \ F ⊆ U ∩ s := fun i hi =>
        mem_inter.mpr ⟨mem_sdiff.mpr ⟨hs (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩,
          (mem_sdiff.mp hi).1⟩
      have hb : N ≤ (U ∩ s).card + 2 := by
        have := card_le_card ht
        have := le_card_sdiff F s
        have := hn s hz
        omega
      apply mul_le_mul_of_nonneg_right _ (by split <;> first | exact hf _ | exact le_rfl)
      rw [sub_le_iff_le_add]
      exact_mod_cast hb
    _ ≤ _ := by
      have hu : U.card ≤ H := (card_le_card sdiff_subset).trans (card_range _).le
      have ht := sum_le_card_nsmul U (fun i => mass H t f (insert i F))
        (mass H t f (insert x F)) (fun i h =>
          exchange hx (mem_range.mp (mem_sdiff.mp h).1) hf (mem_sdiff.mp h).2
            (he i (mem_range.mp (mem_sdiff.mp h).1)))
      rw [nsmul_eq_mul] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (mass_nn hf))

def cap (N q : ℕ) : ℝ := 4*(N:ℝ)/q

lemma upper (hq : 0 < q) (hh : q ≤ H) (hd : 2*d ≤ q) (hy : y < H) (hc : y ∉ F)
    (hf : ∀ s, 0 ≤ f s) (hn : ∀ s, f s ≠ 0 → s.card ≤ 2*N)
    (he : ∀ x, d ≤ x → x < q → ∀ s, y ∈ s → f s ≤ f (swap x y s)) :
    mass H t f (insert y F) ≤ cap N q * mass H t f F := by
  let U := Ico d q
  have hu : q ≤ 2*U.card := by unfold U; rw [Nat.card_Ico]; omega
  have ht : (U.card:ℝ)*mass H t f (insert y F) ≤ (2*(N:ℝ))*mass H t f F := by
    calc
      _ ≤ ∑ i ∈ U, mass H t f (insert i F) := by
        rw [← nsmul_eq_mul,← sum_const]
        apply sum_le_sum
        intro i hi
        obtain ⟨ha,hb⟩ := mem_Ico.mp hi
        exact exchange (by omega) hy hf hc (he i ha hb)
      _ ≤ _ := by
        rw [count,mass,← E_mul]
        apply E_mono
        intro s
        by_cases hz : f s = 0
        · simp [hz]
        apply mul_le_mul_of_nonneg_right _ (by split <;> first | exact hf _ | exact le_rfl)
        exact_mod_cast (card_le_card (inter_subset_right (s₁:=U) (s₂:=s))).trans (hn s hz)
  rw [cap,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have ha : (q:ℝ) ≤ 2*U.card := by exact_mod_cast hu
  linarith only [ht,mul_le_mul_of_nonneg_right ha (mass_nn (H:=H) (t:=t) (F:=insert y F) hf)]

end Delay.Observation.Transition
