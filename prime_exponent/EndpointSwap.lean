import BoundaryTransition
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Endpoint

/- Exchange two draw values. A point outside the forbidden pairs can replace any unforced point. -/
variable {H N p q t d j x y : ℕ} {S : State} {A : State → Prop}

variable {F : State}

def good (N q j : ℕ) (F S : State) : Prop :=
  S.card = N ∧ F ⊆ S ∧ ∀ i, 0 < i → i ≤ j → i ∈ S → q+i ∉ S

def free (q j x : ℕ) : Prop := ∀ i, 0 < i → i ≤ j → x ≠ i ∧ x ≠ q+i

lemma swap_draw (hx : x < H) (hy : y < H) (f : State → ℝ) :
    E H t S (fun s => f (s.image (Equiv.swap x y))) =
    E H t (S.image (Equiv.swap x y)) f := by
  have he (i : ℕ) (hi : i ∈ range H) : Equiv.swap x y i ∈ range H := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp_all only [mem_range]
  induction t generalizing S with
  | zero => rfl
  | succ t ih =>
    rw [E,E,av,av]
    congr 1
    apply sum_bij' (fun i _ => Equiv.swap x y i) (fun i _ => Equiv.swap x y i)
      he he (by simp) (by simp)
    intro i _
    rw [ih,image_insert]

lemma comparison (hx : x < H) (hy : y < H) (hf : free q j x) (hF : y ∉ F) :
    P H t (good N q j (insert y F)) ≤ P H t (good N q j (insert x F)) := by
  unfold P
  have h := swap_draw (t:=t) (S:=∅) hx hy (fun s => ind (good N q j (insert x F) s))
  rw [image_empty] at h
  rw [← h]
  apply E_mono
  intro s
  apply ind_le (ind_nn _)
  rintro ⟨hc,hs,hg⟩
  have hy' := hs (mem_insert_self _ _)
  have hx' : x ∈ s.image (Equiv.swap x y) :=
    mem_image.mpr ⟨y,hy',Equiv.swap_apply_right _ _⟩
  have back (z) (hz : z ∈ s.image (Equiv.swap x y)) (hne : x ≠ z) : z ∈ s := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [Equiv.swap_apply_def] at *
    split_ifs at * <;> first | assumption | contradiction
  have hnew : good N q j (insert x F) (s.image (Equiv.swap x y)) := by
    refine ⟨(card_image_of_injective _ (Equiv.swap x y).injective).trans hc,
      insert_subset hx' ?_,?_⟩
    · intro i hi
      by_cases hi' : i = x
      · rwa [hi']
      exact mem_image.mpr ⟨i,hs (mem_insert_of_mem hi),
        Equiv.swap_apply_of_ne_of_ne hi' (by rintro rfl; contradiction)⟩
    intro i hi hij hi' hq'
    exact hg i hi hij (back _ hi' (hf i hi hij).1) (back _ hq' (hf i hi hij).2)
  simp [ind,hnew]

lemma count_hits (U : State) :
    ∑ i ∈ U, P H t (good N q j (insert i F)) =
      E H t ∅ (fun s => ((U ∩ s).card:ℝ) * ind (good N q j F s)) := by
  unfold P
  rw [← E_sum U (fun s i => ind (good N q j (insert i F) s))]
  congr 1
  funext s
  rw [← filter_mem_eq_inter,← sum_boole, sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [good,ind,insert_subset_iff,hi]

def lo (N H : ℕ) := ((N:ℝ)-2)/H
def hi (N q d : ℕ) := (N:ℝ)/((q:ℝ)-d-1)

lemma lower_hit (hx : x < H) (hf : free q j x) (hc : F.card ≤ 2) :
    lo N H * P H t (good N q j F) ≤ P H t (good N q j (insert x F)) := by
  have hH : 0 < H := by omega
  let U := range H \ F
  rw [lo,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (H:ℝ)]
  calc
    _ ≤ ∑ i ∈ U, P H t (good N q j (insert i F)) := by
      rw [count_hits,P,← E_mul]
      have step (n : ℕ) (s : State) (hs : s ⊆ range H) :
          E H n s (fun z => ((N:ℝ)-2)*ind (good N q j F z)) ≤
          E H n s (fun z => ((U ∩ z).card:ℝ)*ind (good N q j F z)) := by
        induction n generalizing s with
        | succ n ih => exact av_mono fun i hi' => ih _ (insert_subset (mem_range.mpr hi') hs)
        | zero =>
          rw [E,E]
          by_cases h : good N q j F s
          · have ht : s \ F ⊆ U ∩ s := fun i hi' =>
              mem_inter.mpr ⟨mem_sdiff.mpr ⟨hs (mem_sdiff.mp hi').1,(mem_sdiff.mp hi').2⟩,
                (mem_sdiff.mp hi').1⟩
            have hb : N ≤ (U ∩ s).card + 2 := by
              have := card_le_card ht
              have := le_card_sdiff F s
              have := h.1
              omega
            apply mul_le_mul_of_nonneg_right _ (ind_nn _)
            rw [sub_le_iff_le_add]
            exact_mod_cast hb
          simp [ind,h]
      exact step _ _ (empty_subset _)
    _ ≤ _ := by
      have hu : U.card ≤ H := (card_le_card sdiff_subset).trans (card_range H).le
      have hsum := sum_le_card_nsmul U (fun i => P H t (good N q j (insert i F)))
        (P H t (good N q j (insert x F))) (fun i h =>
          comparison hx (mem_range.mp (mem_sdiff.mp h).1) hf (mem_sdiff.mp h).2)
      rw [nsmul_eq_mul] at hsum
      exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (P_nn _ _ _))

lemma upper_hit (hd : d+1 < q) (hj : j ≤ d) (hq : q ≤ H) (hx : x < H) (hxF : x ∉ F) :
    P H t (good N q j (insert x F)) ≤ hi N q d * P H t (good N q j F) := by
  let U := Ico (d+1) q
  have hcard : (U.card:ℝ) = (q:ℝ)-d-1 := by
    rw [show U.card = q-(d+1) from Nat.card_Ico _ _,Nat.cast_sub hd.le]
    push_cast
    ring
  have hp : 0 < (q:ℝ)-d-1 := by
    have h : (d:ℝ)+1 < q := by exact_mod_cast hd
    linarith
  rw [hi,div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm _ ((q:ℝ)-d-1),← hcard]
  calc
    _ ≤ ∑ i ∈ U, P H t (good N q j (insert i F)) := by
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i hi'
      obtain ⟨ha,hb⟩ := mem_Ico.mp hi'
      exact comparison (by omega) hx (fun z _ hz => by constructor <;> omega) hxF
    _ ≤ _ := by
      rw [count_hits,P,← E_mul]
      apply E_mono
      intro s
      by_cases h : good N q j F s
      · apply mul_le_mul_of_nonneg_right _ (ind_nn _)
        exact_mod_cast (card_le_card (inter_subset_right (s₁:=U) (s₂:=s))).trans h.1.le
      simp [ind,h]

end Delay.Observation.Endpoint
