import LengthUpper
open Real Filter Topology
noncomputable section
namespace Delay.Observation
open SharpSum Profile
variable {a H : ℕ → ℕ} {η ε : ℝ}

/-- Near-optimal delay rules out every fixed improvement in the profile bound. -/
theorem tight_tilt (r : Regime a) (hh : ∀ᶠ i in atTop, 2^(a i) ≤ H (a i))
    (ho : Optimal a H) (he : 0 < η) (he' : η ≤ 1/100) :
    ∀ᶠ i in atTop, secondPrime (a i) ≤ H (a i) ∧
      tilt (lengthRatio (a i) (H (a i))) (primeRatio (a i)) < 1/16+η := by
  unfold Optimal at ho
  filter_upwards [hh,r.grow.eventually eventually_large,
    profile_upper r (half_pos he) (show (0:ℝ) ≤ 1/16+η by positivity) (by linarith),
    ho.eventually (Ioo_mem_nhds (show (0:ℝ) < 1/16 by norm_num)
      (show (1:ℝ)/16 < 1/16+η/2 by linarith))] with i hL hi hu hr
  have hp : 0 < primeMean (a i) (H (a i)) := by
    have hn : 0 ≤ primeMean (a i) (H (a i)) := (finite_and_limit hi.2 hL (prime_admissible hi.1) 0).2.2.2.1
    apply lt_of_le_of_ne hn
    intro hz
    have hpos := hr.1
    change 0 < -log (primeMean (a i) (H (a i))) / decayScale (a i) at hpos
    rw [← hz,log_zero,neg_zero,zero_div] at hpos
    exact lt_irrefl _ hpos
  by_contra h
  have hb := hu _ hL (fun hfit => le_of_not_gt fun ht => h ⟨hfit,ht⟩)
  have hl := log_of_upper (SharpSum.scale_pos _) hp hb
  linarith only [hl,hr.2]

theorem optimal_shape (r : Regime a) (hh : ∀ᶠ i in atTop, 2^(a i) ≤ H (a i))
    (ho : Optimal a H) : Shape a H := by
  have h (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in atTop, |lengthRatio (a i) (H (a i))-2| < ε ∧
        |overrun (a i) (H (a i))-0| < ε := by
    let η := min (ε/42) (1/100)
    have hη : 0 < η := by unfold η; positivity
    have hε : 42*η ≤ ε := by linarith only [show η ≤ ε/42 from min_le_left _ _]
    filter_upwards [tight_tilt r hh ho hη (min_le_right _ _),
      r.delta_zero.eventually (Iio_mem_nhds hη)] with i ht hd
    have hu : primeRatio (a i) ≤ lengthRatio (a i) (H (a i)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast ht.1) (by positivity)
    have hm := rigidity (ratio_gt _) hu (show primeRatio (a i)-1 < η from hd)
      (min_le_right _ _) ht.2
    rw [sub_zero,abs_of_nonneg (show 0 ≤ overrun (a i) (H (a i)) from excess_nn (ratio_gt _) _)]
    exact ⟨hm.1.trans_le hε,hm.2.trans_le hε⟩
  constructor <;> rw [Metric.tendsto_nhds] <;> intro ε he <;>
    filter_upwards [h ε he] with i hi <;> rw [Real.dist_eq]
  · exact hi.1
  · exact hi.2

end Delay.Observation
