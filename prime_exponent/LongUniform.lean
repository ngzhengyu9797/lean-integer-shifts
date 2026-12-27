import LongRate
open Real Filter Topology
noncomputable section
namespace Delay.Observation
open SharpSum
variable {a : ℕ → ℕ} {ε : ℝ}

/-- A cutoff M imposes all four scale requirements at once. -/
structure LongRange (M k L : ℕ) : Prop where
  large : M ≤ k
  gap : primeGap k ≤ 1/(M:ℝ)
  deep : height k / decayScale k ≤ 1/(M:ℝ)
  length : (M:ℝ) ≤ lengthRatio k L

lemma range_regime {b : ℕ → ℕ} (hh : ∀ i, LongRange (i+1) (a i) (b i)) :
    Regime a := by
  have ha : Tendsto a atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun i => (Nat.le_succ i).trans (hh i).large) tendsto_id
  have hn : Tendsto (fun i : ℕ => 1/(↑(i+1:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (f:=id) (fun i => Nat.le_succ i) tendsto_id))
  have hd : Tendsto (fun i => primeGap (a i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hn
      (Eventually.of_forall fun i => (delta_pos _).le)
      (Eventually.of_forall fun i => (hh i).gap)
  refine ⟨ha,?_,?_⟩
  · simpa [primeGap,relGap] using hd.add_const 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hn _
    (Eventually.of_forall fun i => (hh i).deep)
  filter_upwards [ha.eventually height_pos] with i hi
  exact div_nonneg hi.le (SharpSum.scale_pos _).le

/-- A counterexample at every cutoff would give a violating sequence.
Pass to strictly increasing exponents so that the length is a function of k. -/
theorem uniform_of_long (P : ℕ → ℕ → Prop)
    (hp : ∀ a H, Long a H → ∀ᶠ i in atTop, P (a i) (H (a i))) :
    ∃ M : ℕ, 0 < M ∧ ∀ k L, LongRange M k L → P k L := by
  by_contra! hn
  have hbad (i : ℕ) : ∃ k L, LongRange (i+1) k L ∧ ¬ P k L :=
    hn (i+1) (Nat.succ_pos i)
  choose a b hpair using hbad
  have hh := fun i => (hpair i).1
  have r := range_regime hh
  obtain ⟨φ,hφ,hinc⟩ := strictMono_subseq_of_tendsto_atTop r.grow
  let H := Function.extend (a ∘ φ) (b ∘ φ) (fun _ => 0)
  have he (i : ℕ) : H ((a ∘ φ) i) = b (φ i) :=
    hinc.injective.extend_apply (b ∘ φ) (fun _ => 0) i
  have hlen : Tendsto (fun i => lengthRatio (a i) (b i)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R:=ℝ))
    intro i
    exact (Nat.cast_le.mpr (Nat.le_succ i)).trans (hh i).length
  have hlong : Long (a ∘ φ) H := by
    refine ⟨Ratio.regime_comp r hφ.tendsto_atTop,?_⟩
    apply (hlen.comp hφ.tendsto_atTop).congr'
    filter_upwards with i
    rw [he]
    rfl
  obtain ⟨i,hi⟩ := (hp _ _ hlong).exists
  rw [he] at hi
  exact (hpair (φ i)).2 hi

/-- For each error tolerance one cutoff works for all eligible pairs k,L.
This is an existence result and gives no numerical value for the cutoff. -/
theorem uniform_long (he : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ k L, LongRange M k L →
      exp (-(1/8+ε)*decayScale k) ≤ primeMean k L ∧
      primeMean k L ≤ exp (-(1/8-ε)*decayScale k) :=
  uniform_of_long (fun k L => exp (-(1/8+ε)*decayScale k) ≤ primeMean k L ∧
    primeMean k L ≤ exp (-(1/8-ε)*decayScale k)) (fun _ _ h => h.sandwich he)

theorem all_long_lengths (r : Regime a) (he : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ i in atTop, ∀ L : ℕ, M*leastPrime (a i) ≤ L →
      exp (-(1/8+ε)*decayScale (a i)) ≤ primeMean (a i) L ∧
      primeMean (a i) L ≤ exp (-(1/8-ε)*decayScale (a i)) := by
  obtain ⟨M,hM,hbound⟩ := uniform_long he
  have hM' : (0:ℝ) < 1/M := by positivity
  refine ⟨M,hM,?_⟩
  filter_upwards [r.grow.eventually (eventually_ge_atTop M),
    r.delta_zero.eventually (Iio_mem_nhds hM'),r.scale.eventually (Iio_mem_nhds hM')]
    with i hk hd hg
  intro L hL
  have hq := (least_spec (a i)).1.pos
  apply hbound
  exact ⟨hk,le_of_lt hd,le_of_lt hg,(le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hL)⟩

/-- Allow an arbitrary independently indexed sequence of lengths, even
when an exponent is visited more than once with different lengths. -/
theorem long_interval_rate (r : Regime a) {L : ℕ → ℕ}
    (hu : Tendsto (fun i => (L i:ℝ)/leastPrime (a i)) atTop atTop) :
    Tendsto (fun i => -log (primeMean (a i) (L i)) / decayScale (a i))
      atTop (𝓝 (1/8)) := by
  apply rate_squeeze (fun i => SharpSum.scale_pos (a i))
  intro ε he
  obtain ⟨M,_,hh⟩ := all_long_lengths r he
  filter_upwards [hh,hu.eventually (eventually_ge_atTop (M:ℝ))] with i hb hl
  have hq := (least_spec (a i)).1.pos
  apply hb
  exact_mod_cast (le_div_iff₀ (by positivity : (0:ℝ) < leastPrime (a i))).mp hl

end Delay.Observation

#print axioms Delay.Profile.mass_gap_upper
#print axioms Delay.Profile.floor_pair
#print axioms Delay.Profile.contrast_bounds
#print axioms Delay.Profile.tilt_contrast
#print axioms Delay.Observation.mass_sandwich
#print axioms Delay.Observation.both_bound
#print axioms Delay.Observation.Long.fits
#print axioms Delay.Observation.Long.mass_lim
#print axioms Delay.Observation.Long.contrast_lim
#print axioms Delay.Observation.Long.tilt_lim
#print axioms Delay.Observation.long_collisions
#print axioms Delay.Observation.Long.both_lim
#print axioms Delay.Observation.Long.inputs
#print axioms Delay.Observation.Long.moments
#print axioms Delay.Observation.Long.upper
#print axioms Delay.Observation.Long.lower
#print axioms Delay.Observation.Long.sandwich
#print axioms Delay.Observation.Long.rate
#print axioms Delay.Observation.unbounded_interval
#print axioms Delay.Observation.range_regime
#print axioms Delay.Observation.uniform_of_long
#print axioms Delay.Observation.uniform_long
#print axioms Delay.Observation.all_long_lengths
#print axioms Delay.Observation.long_interval_rate
