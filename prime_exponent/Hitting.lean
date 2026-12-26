import Streams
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

lemma all_done (hr : Admissible N q R) (hh : N ≤ H) (hs : range H ⊆ S) : done R S := by
  intro p
  by_cases h : 0 < R p
  · have h1 : R p ≤ N ∧ R p ≤ p := by
      rcases hr.cases p h with ⟨he,j,hj⟩|⟨_,ha,hb⟩
      · have := hr.first
        omega
      · omega
    have h2 := range_mono (h1.1.trans hh)
    have h3 : K p (range (R p)) = R p := by rw [K_small (range_mono h1.2),card_range]
    exact h3.symm.le.trans (K_mono p (h2.trans hs))
  · omega

-- The value on a path with no hit is immaterial, since those paths form a null set.
def first (X : Ω → ℕ → Fin H) (a : ℕ) (A : State → Prop) (ω : Ω) :=
  sInf {t | A (shift a (seen X t ω))}

def jointTime (X : Ω → ℕ → Fin H) (a : ℕ) (R : ℕ → ℕ) := first X a (done R)
def singleTime (X : Ω → ℕ → Fin H) (a N q : ℕ) := first X a (fun s => N ≤ K q s)

def extra (X : Ω → ℕ → Fin H) (a N q : ℕ) (R : ℕ → ℕ) (ω : Ω) : ℝ :=
  (jointTime X a R ω:ℝ) - singleTime X a N q ω

lemma hits (hx : UniformStream μ X) (hr : Admissible N q R) (hh : N ≤ H) (a : ℕ) :
    ∀ᵐ ω ∂μ, done R (shift a (seen X (jointTime X a R ω) ω)) ∧
      N ≤ K q (shift a (seen X (singleTime X a N q ω) ω)) ∧
      singleTime X a N q ω ≤ jointTime X a R ω := by
  filter_upwards [almost_seen hx] with ω hω
  obtain ⟨t,ht⟩ := hω
  have h : done R (shift a (seen X t ω)) := by
    simpa only [done,shift_K] using all_done hr hh ht
  have hu : done R (shift a (seen X (jointTime X a R ω) ω)) :=
    Nat.sInf_mem (s:={n | done R (shift a (seen X n ω))}) ⟨t,h⟩
  have hq : N ≤ K q (shift a (seen X (jointTime X a R ω) ω)) := hr.required ▸ hu q
  let s := {n | N ≤ K q (shift a (seen X n ω))}
  have he : jointTime X a R ω ∈ s := hq
  exact ⟨hu,Nat.sInf_mem (s:=s) ⟨_,he⟩,Nat.sInf_le he⟩

def tick (X : Ω → ℕ → Fin H) (N q : ℕ) (R : ℕ → ℕ) (n : ℕ) : Ω → ℝ≥0∞ :=
  {ω | waiting N q R (seen X n ω)}.indicator 1

lemma tick_meas (hx : UniformStream μ X) (N q R n) : Measurable (tick X N q R n) :=
  measurable_const.indicator (event_meas hx _ _)

lemma tick_integral (hx : UniformStream μ X) (N q R n) :
    ∫⁻ ω, tick X N q R n ω ∂μ = ENNReal.ofReal (lag H N q R n) := by
  rw [tick,lintegral_indicator (event_meas hx _ _),lag,← event_prob hx,measureReal_def]
  simp

lemma extra_ae (hx : UniformStream μ X) (hr : Admissible N q R) (hh : N ≤ H) (a : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ extra X a N q R ω ∧
      ENNReal.ofReal (extra X a N q R ω) = ∑' n, tick X N q R n ω := by
  filter_upwards [hits hx hr hh a] with ω he
  obtain ⟨hj,hs,hl⟩ := he
  have h1 (n) : N ≤ K q (seen X n ω) ↔ singleTime X a N q ω ≤ n := by
    constructor
    · intro h
      apply Nat.sInf_le (s:={i | N ≤ K q (shift a (seen X i ω))})
      exact h.trans_eq (shift_K q a (seen X n ω)).symm
    · intro h
      rw [shift_K] at hs
      exact hs.trans (K_mono q (seen_mono X ω h))
  have h2 (n) : done R (seen X n ω) ↔ jointTime X a R ω ≤ n := by
    constructor
    · intro h
      apply Nat.sInf_le (s:={i | done R (shift a (seen X i ω))})
      exact fun p => (h p).trans_eq (shift_K p a _).symm
    · intro h p
      have hp := hj p
      rw [shift_K] at hp
      exact hp.trans (K_mono p (seen_mono X ω h))
  let s := Ico (singleTime X a N q ω) (jointTime X a R ω)
  have he (n) : waiting N q R (seen X n ω) ↔ n ∈ s := by
    simp only [waiting,h1,h2,s,mem_Ico,not_le]
  have hv (n) : tick X N q R n ω = if n ∈ s then 1 else 0 := by
    by_cases hn : n ∈ s <;> simp [tick,Set.indicator,he,hn]
  constructor
  · exact sub_nonneg.mpr (by exact_mod_cast hl)
  rw [tsum_eq_sum (s:=s) (fun i hi => by rw [hv,if_neg hi])]
  rw [sum_congr rfl (show ∀ i ∈ s, tick X N q R i ω = 1 from fun i hi => by rw [hv,if_pos hi])]
  simp only [sum_const,nsmul_eq_mul,mul_one,s,Nat.card_Ico,extra,← Nat.cast_sub hl,ENNReal.ofReal_natCast]

theorem expected_integral (hx : UniformStream μ X) (hr : Admissible N q R)
    (hh : N ≤ H) (a : ℕ) (h : Summable (lag H N q R)) :
    Integrable (extra X a N q R) μ ∧
    (∫ ω, extra X a N q R ω ∂μ) = expectedDelay H N q R := by
  have he := extra_ae hx hr hh a
  have hnn : 0 ≤ᵐ[μ] extra X a N q R := he.mono fun _ h => h.1
  have hm : AEStronglyMeasurable (extra X a N q R) μ := by
    have hh' : Measurable fun ω => ∑' i, tick X N q R i ω :=
      Measurable.ennreal_tsum (fun i => tick_meas hx _ _ _ i)
    apply hh'.ennreal_toReal.aestronglyMeasurable.congr
    filter_upwards [he] with ω hω
    exact (congrArg ENNReal.toReal hω.2.symm).trans (ENNReal.toReal_ofReal hω.1)
  have hl : (∫⁻ ω, ENNReal.ofReal (extra X a N q R ω) ∂μ) =
      ENNReal.ofReal (expectedDelay H N q R) := by
    apply Eq.trans (lintegral_congr_ae (he.mono fun _ h => h.2))
    rw [lintegral_tsum (fun i => (tick_meas hx N q R i).aemeasurable),
       expectedDelay, ENNReal.ofReal_tsum_of_nonneg (f:=lag H N q R) (fun i => P_nn _ _ _) h]
    exact tsum_congr (fun n => tick_integral hx N q R n)
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩,?_⟩
  · rw [hl]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hm,hl,ENNReal.toReal_ofReal]
    exact tsum_nonneg fun _ => P_nn _ _ _

end Delay
