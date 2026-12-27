import RootRatios
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}


lemma limit_rate (h : Regime a) (hp : ∀ᶠ i in atTop, secondPrime (a i) < L (a i))
    (hu : 1 ≤ u) (ht : Tendsto (fun i => lengthRatio (a i) (L (a i))) atTop (𝓝 u)) :
    Tendsto (fun i => pairRate (a i) (L (a i))) atTop (𝓝 1) := by
  rcases hu.eq_or_lt with he|he
  · subst u
    have hw : Window a (L ∘ a) := ⟨h,hp,ht⟩
    apply (transition hw).congr'
    filter_upwards [hp,hw.room] with i hi hr
    unfold pairRate normalized
    rw [short_id hi hr.2.2]
    rfl
  by_contra hn
  obtain ⟨s,hs,hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨φ,hφ,hbad⟩ := frequently_iff_seq_forall.mp hf
  obtain ⟨w,_,ψ,hψ,hw⟩ := isCompact_Icc.tendsto_subseq
    (fun j => Ratio.weight_bounds (Ratio.cellIndex u) (a (φ j)) (L (a (φ j))))
  have hidx := hφ.comp hψ.tendsto_atTop
  have hl : Ratio.Limits (a ∘ (φ ∘ ψ)) L (Ratio.cellIndex u) u w :=
    ⟨Ratio.regime_comp h hidx,Ratio.cell_at he,ht.comp hidx,hw⟩
  obtain ⟨j,hj⟩ := ((cell_rate hl).eventually hs).exists
  exact hbad (ψ j) hj

lemma global_rate (h : Regime a) (hp : ∀ᶠ i in atTop, secondPrime (a i) < L (a i)) :
    Tendsto (fun i => pairRate (a i) (L (a i))) atTop (𝓝 1) := by
  by_contra hn
  obtain ⟨s,hs,hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨φ,hφ,hbad⟩ := frequently_iff_seq_forall.mp hf
  let f := fun i => lengthRatio (a (φ i)) (L (a (φ i)))
  by_cases ht : Tendsto f atTop atTop
  · have hl : Long (a ∘ φ) L := ⟨Ratio.regime_comp h hφ,ht⟩
    obtain ⟨j,hj⟩ := ((long_rate hl).eventually hs).exists
    exact hbad j hj
  rw [tendsto_atTop] at ht
  push Not at ht
  obtain ⟨b,hb⟩ := ht
  obtain ⟨ψ,hψ,hb'⟩ := frequently_iff_seq_forall.mp (hb.and_eventually (hφ.eventually hp))
  have hr (j : ℕ) : f (ψ j) ∈ Set.Icc 1 b := by
    have hh := (second_spec _).2.1.trans (hb' j).2
    have hq := (least_spec (a (φ (ψ j)))).1.pos
    exact ⟨(one_le_div (by positivity)).mpr (by exact_mod_cast hh.le),le_of_lt (hb' j).1⟩
  obtain ⟨u,hu,χ,hχ,ht'⟩ := isCompact_Icc.tendsto_subseq hr
  have hidx := hφ.comp (hψ.comp hχ.tendsto_atTop)
  have hl := limit_rate (L:=L) (Ratio.regime_comp h hidx) (hidx.eventually hp) hu.1 ht'
  obtain ⟨j,hj⟩ := (hl.eventually hs).exists
  exact hbad (ψ (χ j)) hj

/-- The pair-count law for arbitrary sequences of integer lengths strictly above p.
Repeated exponents are allowed, and H/q need not have a limit. -/
theorem pair_count_law (h : Regime a) (hp : ∀ᶠ i in atTop, secondPrime (a i) < L i) :
    Tendsto (fun i => pairRate (a i) (L i)) atTop (𝓝 1) := by
  by_contra hn
  obtain ⟨s,hs,hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨φ,hφ,hbad⟩ := frequently_iff_seq_forall.mp hf
  obtain ⟨ψ,hψ,hinc⟩ := strictMono_subseq_of_tendsto_atTop (h.grow.comp hφ)
  let H := Function.extend (a ∘ φ ∘ ψ) (L ∘ φ ∘ ψ) (fun _ => 0)
  have he (i : ℕ) : H ((a ∘ φ ∘ ψ) i) = L (φ (ψ i)) :=
    hinc.injective.extend_apply (L ∘ φ ∘ ψ) (fun _ => 0) i
  have hidx := hφ.comp hψ.tendsto_atTop
  have hp' : ∀ᶠ i in atTop, secondPrime ((a ∘ φ ∘ ψ) i) < H ((a ∘ φ ∘ ψ) i) := by
    filter_upwards [hidx.eventually hp] with i hi
    rw [he]
    exact hi
  obtain ⟨j,hj⟩ := ((global_rate (Ratio.regime_comp h hidx) hp').eventually hs).exists
  rw [he] at hj
  exact hbad (ψ j) hj

end Delay.Observation.RootLaw
