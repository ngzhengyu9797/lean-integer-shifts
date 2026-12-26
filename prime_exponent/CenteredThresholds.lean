import ThresholdGap
open Real Filter Topology
noncomputable section
namespace Delay.Observation
open SharpSum

/-- Normalized threshold for reaching the quota at a given modulus m. -/
def threshold (k H m : ℕ) :=
  ((quota k:ℝ) - mu H m (tick k H)) / width k

def Thresholds (a H : ℕ → ℕ) (h : ℝ) : Prop :=
  Tendsto (fun i => threshold (a i) (H (a i)) (leastPrime (a i))) atTop (𝓝 h) ∧
  Tendsto (fun i => threshold (a i) (H (a i)) (secondPrime (a i))) atTop (𝓝 (-h))

lemma threshold_eq (k H : ℕ) :
    threshold k H (leastPrime k) = meanGap k H/2 - (mid k H - quota k)/width k ∧
    threshold k H (secondPrime k) = -meanGap k H/2 - (mid k H - quota k)/width k := by
  unfold threshold meanGap mid midpoint
  constructor <;> ring

variable {a H : ℕ → ℕ} {b h z η : ℝ}

theorem centered_limits (r : Regime a) (hh : Fits a H)
    (hf : Tendsto (fun i => factor (a i) (H (a i))) atTop (𝓝 b)) :
    Thresholds a H (b/4) := by
  have hg := r.gap_limit hh hf
  have he := r.overshoot_limit hh
  constructor
  · have ht := (hg.div_const 2).sub he
    rw [show b/2/2-0=b/4 by ring] at ht
    exact ht.congr' (Eventually.of_forall fun _ => (threshold_eq _ _).1.symm)
  · have ht := (hg.neg.div_const 2).sub he
    rw [show -(b/2)/2-0=-(b/4) by ring] at ht
    exact ht.congr' (Eventually.of_forall fun _ => (threshold_eq _ _).2.symm)

theorem short_thresholds (r : Regime a) : Thresholds a shortLength (1/8) := by
  have hf : Tendsto (fun i => factor (a i) (shortLength (a i))) atTop (𝓝 (1/2)) :=
    tendsto_const_nhds.congr' (r.fits_short.mono fun _ hh => (short_factor hh).symm)
  convert centered_limits r r.fits_short hf using 1
  norm_num

theorem product_thresholds (r : Regime a) : Thresholds a productLength (1/4) := by
  have hf : Tendsto (fun i => factor (a i) (productLength (a i))) atTop (𝓝 1) := by
    simp only [product_factor]
    simpa only [inv_one] using r.ratio.inv₀ (by norm_num)
  exact centered_limits r (fits_product a) hf

/-- Centered count in units of δ S, evaluated at the deterministic crossing. -/
def centeredCount (k H m : ℕ) (s : State) :=
  ((K m s:ℝ) - mu H m (tick k H)) / width k

def box (k H : ℕ) (z η : ℝ) (s : State) :=
  |centeredCount k H (leastPrime k) s - z| < η ∧
  |centeredCount k H (secondPrime k) s + z| < η

def boxProb (k H : ℕ) (z η : ℝ) := P H (tick k H) (box k H z η)

/-- The strict margin ensures that p really fails even at integer cutoffs. -/
lemma box_waiting {k L : ℕ} (h1 : threshold k L (leastPrime k) < z-η)
    (h2 : -z+η < threshold k L (secondPrime k)) {s : State} (hs : box k L z η s) :
    waiting (quota k) (leastPrime k) (primeQuota k) s := by
  have hq : threshold k L (leastPrime k) < centeredCount k L (leastPrime k) s := by
    linarith only [h1,(abs_lt.mp hs.1).1]
  have hp : centeredCount k L (secondPrime k) s < threshold k L (secondPrime k) := by
    linarith only [h2,(abs_lt.mp hs.2).2]
  unfold threshold centeredCount at hq hp
  rw [div_lt_div_iff_of_pos_right (width_pos _),sub_lt_sub_iff_right] at hq hp
  refine ⟨by exact_mod_cast hq.le, ?_⟩
  intro hd
  have he := hd (secondPrime k)
  rw [split_quota (second_spec k).1] at he
  exact (not_lt_of_ge he) (by exact_mod_cast hp)

/-- A lower bound for a fixed box probability transfers directly to the
full delay across all primes. This does not assume independence of the tests. -/
theorem box_delay (r : Regime a) (hh : Fits a H) (ht : Thresholds a H h)
    (hm : h < z-η) :
    ∀ᶠ i in atTop, boxProb (a i) (H (a i)) z η ≤ primeMean (a i) (H (a i)) := by
  filter_upwards [r.grow.eventually eventually_large,hh,ht.1.eventually (Iio_mem_nhds hm),
    ht.2.eventually (Ioi_mem_nhds (show -z+η < -h by linarith))] with i hi hH h1 h2
  have hN : 2^(a i) ≤ H (a i) := by
    have := split_big (least_spec (a i))
    have := (second_spec (a i)).2.1
    omega
  have hs := (finite_and_limit hi.2 hN (prime_admissible hi.1) 0).2.2.1
  apply le_trans _ (hs.le_tsum (tick (a i) (H (a i))) (fun _ _ => P_nn _ _ _))
  exact P_mono fun _ hx => box_waiting h1 h2 hx

theorem two_lengths (r : Regime a) :
    Thresholds a shortLength (1/8) ∧ Thresholds a productLength (1/4) ∧
    (∀ z η : ℝ, 0 < η → 1/8 < z-η →
      ∀ᶠ i in atTop, boxProb (a i) (shortLength (a i)) z η ≤
        primeMean (a i) (shortLength (a i))) ∧
    (∀ z η : ℝ, 0 < η → 1/4 < z-η →
      ∀ᶠ i in atTop, boxProb (a i) (productLength (a i)) z η ≤
        primeMean (a i) (productLength (a i))) :=
  ⟨short_thresholds r,product_thresholds r,
    fun _ _ _ hm => box_delay r r.fits_short (short_thresholds r) hm,
    fun _ _ _ hm => box_delay r (fits_product a) (product_thresholds r) hm⟩

end Delay.Observation
#print axioms Delay.Observation.increment
#print axioms Delay.Observation.loss_bound
#print axioms Delay.Observation.exists_crossing
#print axioms Delay.Observation.crossing_spec
#print axioms Delay.Observation.delta_pos
#print axioms Delay.Observation.width_pos
#print axioms Delay.Observation.tick_spec
#print axioms Delay.Observation.Regime.delta_zero
#print axioms Delay.Observation.Regime.fits_short
#print axioms Delay.Observation.Regime.sparse
#print axioms Delay.Observation.Regime.scale_grows
#print axioms Delay.Observation.Regime.width_grows
#print axioms Delay.Observation.Regime.tick_limit
#print axioms Delay.Observation.Regime.overshoot_limit
#print axioms Delay.Observation.short_factor
#print axioms Delay.Observation.product_factor
#print axioms Delay.Observation.pair_identity
#print axioms Delay.Observation.squeeze_gap
#print axioms Delay.Observation.Regime.pair_limit
#print axioms Delay.Observation.Regime.gap_limit
#print axioms Delay.Observation.threshold_eq
#print axioms Delay.Observation.centered_limits
#print axioms Delay.Observation.short_thresholds
#print axioms Delay.Observation.product_thresholds
#print axioms Delay.Observation.box_waiting
#print axioms Delay.Observation.box_delay
#print axioms Delay.Observation.two_lengths
