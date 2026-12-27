import RatioLower
open Real Filter Topology
noncomputable section
namespace Delay.Observation.Ratio
open SharpSum
variable {a H : ℕ → ℕ} {n : ℕ} {u z : ℝ}

def normalizedLog (k L : ℕ) := -log (primeMean k L) / decayScale k

def cellIndex (u : ℝ) := ⌈u⌉₊ - 1

lemma cell_at (hu : 1 < u) : Cell (cellIndex u) u := by
  have hh : 1 < ⌈u⌉₊ := Nat.lt_ceil.mpr (by simpa using hu)
  have hn : cellIndex u + 1 = ⌈u⌉₊ := by unfold cellIndex; omega
  have he : (cellIndex u:ℝ) + 1 = ⌈u⌉₊ := by exact_mod_cast hn
  exact ⟨by omega,Nat.lt_ceil.mp (by omega),he.symm ▸ Nat.le_ceil u⟩

lemma regime_comp (r : Regime a) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Regime (a ∘ φ) :=
  ⟨r.grow.comp hφ,r.ratio.comp hφ,r.scale.comp hφ⟩

/-- Compactness removes the need to assume convergence of the clipped
offset. Each subsequence admits a further subsequence of vanishing error. -/
theorem tracking (r : Regime a) (g : Cell n u)
    (hu : Tendsto (fun i => lengthRatio (a i) (H (a i))) atTop (𝓝 u)) :
    Tendsto (fun i => normalizedLog (a i) (H (a i)) -
      exponent n u (weightAt n (a i) (H (a i)))) atTop (𝓝 0) := by
  by_contra hn
  obtain ⟨s,hs,hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨φ,hφ,hbad⟩ := frequently_iff_seq_forall.mp hf
  obtain ⟨w,_,ψ,hψ,hw⟩ := isCompact_Icc.tendsto_subseq
    (fun j => weight_bounds n (a (φ j)) (H (a (φ j))))
  have hidx := hφ.comp hψ.tendsto_atTop
  have h : Limits (a ∘ (φ ∘ ψ)) H n u w :=
    ⟨regime_comp r hidx,g,hu.comp hidx,hw⟩
  have hv := (h.weight.pow 2).div_const (4*u^2*((n:ℝ)*u-tri n))
  have hz := h.rate.sub hv
  change Tendsto _ _ (𝓝 (exponent n u w - exponent n u w)) at hz
  rw [sub_self] at hz
  obtain ⟨j,hj⟩ := (hz.eventually hs).exists
  exact hbad (ψ j) hj

/-- The formula applies to every finite limiting ratio strictly above one. -/
theorem all_ratios (r : Regime a) (h1 : 1 < u)
    (hu : Tendsto (fun i => (H (a i):ℝ)/leastPrime (a i)) atTop (𝓝 u)) :
    Tendsto (fun i => normalizedLog (a i) (H (a i)) -
      exponent (cellIndex u) u (weightAt (cellIndex u) (a i) (H (a i))))
      atTop (𝓝 0) :=
  tracking r (cell_at h1) hu

theorem interior (r : Regime a) (hn : 1 ≤ n) (hl : (n:ℝ) < u) (hh : u < (n:ℝ)+1)
    (hu : Tendsto (fun i => lengthRatio (a i) (H (a i))) atTop (𝓝 u)) :
    Tendsto (fun i => normalizedLog (a i) (H (a i))) atTop
      (𝓝 (exponent n u (tri n))) := by
  have hw : Tendsto (fun i => weightAt n (a i) (H (a i))) atTop (𝓝 (tri n)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hu.eventually (Iio_mem_nhds hh)] with i hi
    have hs : shift n (a i) (H (a i)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt hi)) (delta_pos _).le
    rw [weightAt,clip,max_eq_right hs,min_eq_left (by positivity : (0:ℝ) ≤ (n:ℝ)+1),add_zero]
  exact (show Limits a H n u (tri n) from ⟨r,⟨hn,hl,hh.le⟩,hu,hw⟩).rate

def displacement (m k L : ℕ) :=
  ((L:ℝ)-m*leastPrime k)/((secondPrime k:ℝ)-leastPrime k)

lemma shift_eq (n k L : ℕ) : shift n k L = displacement (n+1) k L := by
  have hq := (least_spec k).1.pos
  have hp : (0:ℝ) < (secondPrime k:ℝ)-leastPrime k :=
    sub_pos.mpr (by exact_mod_cast (second_spec k).2.1)
  unfold shift displacement lengthRatio primeGap relGap
  push_cast
  field_simp

theorem integer_offset (r : Regime a) (hn : 1 ≤ n)
    (hx : Tendsto (fun i => displacement (n+1) (a i) (H (a i))) atTop (𝓝 z)) :
    Tendsto (fun i => normalizedLog (a i) (H (a i))) atTop
      (𝓝 (exponent n ((n:ℝ)+1) (tri n+clip n z))) := by
  have hs : Tendsto (fun i => shift n (a i) (H (a i))) atTop (𝓝 z) := by
    simpa only [shift_eq] using hx
  have hw := (((hs.max (tendsto_const_nhds (x:=(0:ℝ)))).min
    (tendsto_const_nhds (x:=((n:ℝ)+1)))).const_add (tri n))
  have ht := (r.delta_zero.mul hs).const_add ((n:ℝ)+1)
  rw [zero_mul,add_zero] at ht
  have hu : Tendsto (fun i => lengthRatio (a i) (H (a i))) atTop (𝓝 ((n:ℝ)+1)) := by
    apply ht.congr'
    filter_upwards with i
    rw [shift,mul_div_cancel₀ _ (delta_pos _).ne',add_sub_cancel]
  exact (show Limits a H n ((n:ℝ)+1) (tri n+clip n z) from
    ⟨r,⟨hn,by linarith,le_rfl⟩,hu,hw⟩).rate

end Delay.Observation.Ratio
