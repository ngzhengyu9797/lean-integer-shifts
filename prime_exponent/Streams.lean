import Paths
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : Finset ℕ}
open Filter Topology MeasureTheory
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → ℕ → Fin H} {R : ℕ → ℕ}

def takeWord (X : Ω → ℕ → Fin H) (t : ℕ) (ω : Ω) : Draws H t := fun i => X ω i.val

-- Every word of length t has mass H^(-t), including the empty word.
structure UniformStream (μ : Measure Ω) (X : Ω → ℕ → Fin H) : Prop where
  measurable : ∀ t, Measurable (takeWord X t)
  uniform : ∀ t (v : Draws H t), μ.real {ω | takeWord X t ω = v} = 1/(H:ℝ)^t

def entries (v : Draws H t) := univ.image (fun i => (v i).val)
def seen (X : Ω → ℕ → Fin H) (t : ℕ) (ω : Ω) := entries (takeWord X t ω)

lemma entries_step (v : Draws H (t+1)) :
    entries v = insert (v 0).val (entries (fun i : Fin t => v i.succ)) := by
  ext a
  simp only [entries,mem_insert,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    cases i using Fin.cases with
    | zero => exact Or.inl hi.symm
    | succ j => exact Or.inr ⟨j,hi⟩
  · rintro (h|⟨i,hi⟩)
    · exact ⟨0,h.symm⟩
    · exact ⟨i.succ,hi⟩

lemma mean_entries (s : State) (f : State → ℝ) :
    mean H t (fun v => f (s ∪ entries v)) = E H t s f := by
  induction t generalizing s with
  | zero => simp [mean,E,entries]
  | succ t ih =>
    rw [mean_step _ (fun i v => f (insert i s ∪ entries v)) (by
      intro v; rw [entries_step]; simp)]
    simp only [ih,E]

lemma event_meas (hx : UniformStream μ X) (A : State → Prop) (t : ℕ) :
    MeasurableSet {ω | A (seen X t ω)} :=
  (hx.measurable t) (Set.to_countable {v : Draws H t | A (entries v)}).measurableSet

lemma event_prob (hx : UniformStream μ X) (A : State → Prop) (t : ℕ) :
    μ.real {ω | A (seen X t ω)} = P H t A := by
  let f := fun v : Draws H t => ind (A (entries v))
  have he : mean H t f = P H t A := by
    simpa [f,P] using mean_entries (H:=H) (t:=t) ∅ (fun s => ind (A s))
  have hs : ({ω | A (seen X t ω)} : Set Ω).indicator (1 : Ω → ℝ) =
      fun ω => f (takeWord X t ω) := by
    funext ω
    by_cases h : A (seen X t ω) <;> simp [Set.indicator,f,ind,seen] at h ⊢
  rw [← integral_indicator_one (event_meas hx A t),hs,← he,
    ← integral_map (hx.measurable t).aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype f Integrable.of_finite,mean,sum_div]
  apply sum_congr rfl
  intro i _
  have hw : (Measure.map (takeWord X t) μ).real {i} = 1/(H:ℝ)^t := by
    rw [measureReal_def,Measure.map_apply (hx.measurable t) (measurableSet_singleton _)]
    exact hx.uniform t i
  rw [hw,smul_eq_mul]; ring

lemma seen_mono (X : Ω → ℕ → Fin H) (ω : Ω) (h : t ≤ u) : seen X t ω ⊆ seen X u ω := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp (show i ∈ entries (takeWord X t ω) from hi)
  exact mem_image.mpr ⟨⟨j.val,lt_of_lt_of_le j.isLt h⟩,mem_univ _,rfl⟩

lemma miss (j : Fin H) (t : ℕ) : P H t (fun s => j.val ∉ s) ≤ (1-1/(H:ℝ))^t := by
  have hH : 0 < H := Nat.zero_lt_of_lt j.isLt
  have h1 : P H 1 (fun s => j.val ∉ s) = 1-1/(H:ℝ) := by
    have he : (fun i : ℕ => ind (j.val ∉ insert i (∅ : State))) =
        fun i => 1 - if i=j.val then (1:ℝ) else 0 := by
      funext i
      by_cases h : i=j.val
      · subst i; simp [ind]
      · simp [ind,h,Ne.symm h]
    simp only [P,E,he,av_sub,av_const hH]
    simp [av,mem_range.mpr j.isLt]
  induction t with
  | zero => simp [P,E,ind]
  | succ t ih =>
    rw [pow_succ,← h1]
    rw [← h1] at ih
    exact (P_dec (A:=fun s => j.val ∉ s) (fun _ _ h hy hx => hy (h hx))).trans
      (mul_le_mul_of_nonneg_right ih (P_nn _ _ _))

lemma almost_seen (hx : UniformStream μ X) :
    ∀ᵐ ω ∂μ, ∃ t, range H ⊆ seen X t ω := by
  have h1 : ∀ᵐ ω ∂μ, ∀ j : Fin H, ∃ t, j.val ∈ seen X t ω := by
    rw [ae_all_iff]
    intro j
    have hH : (1:ℝ) ≤ H := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
    have h0 : (0:ℝ) < H := by linarith
    rw [ae_iff,← measureReal_eq_zero_iff]
    apply le_antisymm _ measureReal_nonneg
    apply ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1-1/H by rw [sub_nonneg,div_le_iff₀ h0]; linarith)
      (by exact sub_lt_self _ (by positivity)))
    apply Eventually.of_forall
    intro n
    apply le_trans _ (miss j n)
    rw [← event_prob hx]
    exact measureReal_mono (fun ω h he => h ⟨n,he⟩)
  filter_upwards [h1] with ω hω
  choose m hm using hω
  refine ⟨univ.sup m,?_⟩
  intro j hj
  let x : Fin H := ⟨j,mem_range.mp hj⟩
  exact seen_mono X ω (le_sup (f:=m) (mem_univ x)) (hm x)

end Delay
