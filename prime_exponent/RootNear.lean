import RootOffset
import RatioLaw
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}


lemma Window.comp (h : Window a L) {φ : ℕ → ℕ} (hf : Tendsto φ atTop atTop) :
    Window (a ∘ φ) (L ∘ φ) :=
  ⟨Ratio.regime_comp h.toRegime hf,hf.eventually h.past,h.ratioH.comp hf⟩

/-- No convergence of the offset in prime gaps is needed. -/
theorem transition (h : Window a L) :
    Tendsto (fun i => normalized (a i) (L i)) atTop (𝓝 1) := by
  by_contra hn
  obtain ⟨s,hs,hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨φ,hφ,hbad⟩ := frequently_iff_seq_forall.mp hf
  let f := fun i => relative (a (φ i)) (L (φ i)-secondPrime (a (φ i)))
  have hw := h.comp hφ
  by_cases ht : Tendsto f atTop (𝓝 0)
  · obtain ⟨j,hj⟩ := ((tiny hw ht).eventually hs).exists
    exact hbad j hj
  have hu : ¬∀ b : ℝ, 0 < b → ∀ᶠ i in atTop, f i < b := by
    intro hu
    apply ht
    exact tendsto_order.mpr ⟨fun _ hb => Eventually.of_forall fun _ =>
      lt_of_lt_of_le hb (by unfold f relative; positivity),hu⟩
  push Not at hu
  obtain ⟨b,hb,hf'⟩ := hu
  obtain ⟨ψ,hψ,hb'⟩ := frequently_iff_seq_forall.mp
    (show ∃ᶠ i in atTop, b ≤ f i from hf')
  have hw' := hw.comp hψ
  have ht' := hw'.bounded (by positivity : 0 < √(1+1/b))
    (hw'.past.mono fun i hi => shape_bound hi hb (hb' i))
  obtain ⟨j,hj⟩ := (ht'.eventually hs).exists
  exact hbad (ψ j) hj

end Delay.Observation.RootLaw

#print axioms Delay.Observation.RootLaw.mono
#print axioms Delay.Observation.RootLaw.plus
#print axioms Delay.Observation.RootLaw.scale
#print axioms Delay.Observation.RootLaw.insert_avg
#print axioms Delay.Observation.RootLaw.const
#print axioms Delay.Observation.RootLaw.combine
#print axioms Delay.Observation.RootLaw.fresh
#print axioms Delay.Observation.RootLaw.both
#print axioms Delay.Observation.RootLaw.eq_point
#print axioms Delay.Observation.RootLaw.decompose
#print axioms Delay.Observation.RootLaw.level_mass
#print axioms Delay.Observation.RootLaw.point_bound
#print axioms Delay.Observation.RootLaw.draw_lower
#print axioms Delay.Observation.RootLaw.level_avg
#print axioms Delay.Observation.RootLaw.bin_step
#print axioms Delay.Observation.RootLaw.mode
#print axioms Delay.Observation.RootLaw.point_mode
#print axioms Delay.Observation.RootLaw.bin_floor
#print axioms Delay.Observation.RootLaw.increasing
#print axioms Delay.Observation.RootLaw.added
#print axioms Delay.Observation.RootLaw.single
#print axioms Delay.Observation.RootLaw.marginal
#print axioms Delay.Observation.RootLaw.untouched
#print axioms Delay.Observation.RootLaw.two_new
#print axioms Delay.Observation.RootLaw.mg_nn
#print axioms Delay.Observation.RootLaw.force
#print axioms Delay.Observation.RootLaw.neg_exact
#print axioms Delay.Observation.RootLaw.pos_step
#print axioms Delay.Observation.RootLaw.sandwich
#print axioms Delay.Observation.RootLaw.mg_upper
#print axioms Delay.Observation.RootLaw.range_cover
#print axioms Delay.Observation.RootLaw.subset_upper
#print axioms Delay.Observation.RootLaw.contest_upper
#print axioms Delay.Observation.RootLaw.log_floor
#print axioms Delay.Observation.RootLaw.lower_mg
#print axioms Delay.Observation.RootLaw.base_eq
#print axioms Delay.Observation.RootLaw.base_gt
#print axioms Delay.Observation.RootLaw.cost_eq
#print axioms Delay.Observation.RootLaw.effect
#print axioms Delay.Observation.RootLaw.moved_lower
#print axioms Delay.Observation.RootLaw.tilt_split
#print axioms Delay.Observation.RootLaw.win
#print axioms Delay.Observation.RootLaw.parts
#print axioms Delay.Observation.RootLaw.active_cover
#print axioms Delay.Observation.RootLaw.res_active
#print axioms Delay.Observation.RootLaw.active_step
#print axioms Delay.Observation.RootLaw.active_mgf
#print axioms Delay.Observation.RootLaw.centered
#print axioms Delay.Observation.RootLaw.cut
#print axioms Delay.Observation.RootLaw.stable
#print axioms Delay.Observation.RootLaw.pass
#print axioms Delay.Observation.RootLaw.fill
#print axioms Delay.Observation.RootLaw.linked
#print axioms Delay.Observation.RootLaw.join
#print axioms Delay.Observation.RootLaw.cutoff
#print axioms Delay.Observation.RootLaw.trim
#print axioms Delay.Observation.RootLaw.quota_lower
#print axioms Delay.Observation.RootLaw.center
#print axioms Delay.Observation.RootLaw.lower_delay
#print axioms Delay.Observation.RootLaw.energy_bounds
#print axioms Delay.Observation.RootLaw.upper_delay
#print axioms Delay.Observation.RootLaw.logs
#print axioms Delay.Observation.RootLaw.choose_loss
#print axioms Delay.Observation.RootLaw.Window.density
#print axioms Delay.Observation.RootLaw.Window.fraction
#print axioms Delay.Observation.RootLaw.Window.room
#print axioms Delay.Observation.RootLaw.Window.control
#print axioms Delay.Observation.RootLaw.Window.grows
#print axioms Delay.Observation.RootLaw.Window.negligible
#print axioms Delay.Observation.RootLaw.Window.estimates
#print axioms Delay.Observation.RootLaw.Window.bounded
#print axioms Delay.Observation.RootLaw.offset_id
#print axioms Delay.Observation.RootLaw.tiny
#print axioms Delay.Observation.RootLaw.shape_bound
#print axioms Delay.Observation.RootLaw.Window.comp
#print axioms Delay.Observation.RootLaw.transition
