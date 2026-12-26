import CrossingLimit
open Real Filter Topology
noncomputable section
namespace Delay.Observation
open SharpSum Relative

/-- The collision difference in units of δ/q. -/
def factor (k H : ℕ) :=
  Relative.moment H (leastPrime k) (secondPrime k) 1 * leastPrime k / primeGap k

def pairSize (k H : ℕ) :=
  mainTerm H (leastPrime k) (secondPrime k) (tick k H) / width k

def meanGap (k H : ℕ) :=
  (mu H (secondPrime k) (tick k H) - mu H (leastPrime k) (tick k H)) / width k

lemma short_factor {k : ℕ} (hh : secondPrime k ≤ shortLength k) :
    factor k (shortLength k) = 1/2 := by
  have hq := (least_spec k).1.pos
  have hp := (second_spec k).1.1.pos
  have hlt := (second_spec k).2.1
  let c : Joint.Model := ⟨shortLength k,leastPrime k,secondPrime k,0,0,hq,hlt.le,hh⟩
  have hr : 1 < (c.d:ℝ)/c.q := (one_lt_div (by exact_mod_cast hq : (0:ℝ) < c.q)).mpr
    (by exact_mod_cast hlt)
  have hr2 : (c.d:ℝ)/c.q ≤ 2 := (div_le_iff₀ (by exact_mod_cast hq : (0:ℝ) < c.q)).mpr
    (by exact_mod_cast hh)
  have hq0 : 0 < c.q := hq
  have hu : (c.H:ℝ)/c.q = 2 := by
    change (↑(2*c.q:ℕ):ℝ)/c.q = 2
    push_cast
    field_simp
  obtain ⟨ha,hb⟩ := Profile.mass_two hr hr2
  change Relative.moment c.H c.q c.d 1 * c.q / ((c.d:ℝ)/c.q-1) = 1/2
  rw [c.pair_diff,c.collision_profile hq0 (c.hd.trans c.hh),c.collision_profile hp hh,
    hu,div_self (by positivity : (c.q:ℝ) ≠ 0),ha,hb,
    div_eq_iff (sub_pos.mpr hr).ne']
  field_simp
  ring

lemma product_factor (k : ℕ) :
    factor k (productLength k) = ((secondPrime k:ℝ)/leastPrime k)⁻¹ := by
  have hq := (least_spec k).1.pos
  have hp := (second_spec k).1.1.pos
  have hlt := (second_spec k).2.1
  let c : Joint.Model := ⟨productLength k,leastPrime k,secondPrime k,0,0,hq,hlt.le,
    Nat.le_mul_of_pos_right _ hq⟩
  have hq0 : 0 < c.q := hq
  have hp0 : 0 < c.d := hp
  change Relative.moment c.H c.q c.d 1 * c.q / ((c.d:ℝ)/c.q-1) = ((c.d:ℝ)/c.q)⁻¹
  rw [c.pair_diff,c.collision_multiple hq0 (c.hd.trans c.hh) (dvd_mul_left _ _),
    c.collision_multiple hp0 c.hh (dvd_mul_right _ _),div_eq_iff (show (c.d:ℝ)/c.q-1 ≠ 0 from (c.gap_pos hlt).ne')]
  field_simp

lemma pair_identity (k H : ℕ) :
    pairSize k H = ((tick k H:ℝ)/quota k) *
      ((tick k H:ℝ)/quota k - 1/quota k) / 2 * factor k H := by
  have hn : 0 < quota k := by unfold quota; positivity
  have hq := (least_spec k).1.pos
  have hd := delta_pos k
  unfold pairSize mainTerm width factor
  rw [Joint.Model.choose_pair]
  field_simp

lemma squeeze_gap {k H : ℕ} (hh : secondPrime k ≤ H) :
    (1-4*((tick k H:ℝ)/leastPrime k)/3)*pairSize k H ≤ meanGap k H ∧
    meanGap k H ≤ pairSize k H := by
  have hq := (least_spec k).1.pos
  have hp := (second_spec k).2.1.le
  let t := tick k H
  obtain ⟨hl,hu⟩ := relative_gap hq hp hh t
  have hm : 0 ≤ mainTerm H (leastPrime k) (secondPrime k) t :=
    mul_nonneg (Nat.cast_nonneg _) (moment_nn hq hp hh 1)
  have he : 4*(↑(t-2:ℕ):ℝ)/(3*leastPrime k) ≤ 4*((t:ℝ)/leastPrime k)/3 := by
    have ht : (↑(t-2:ℕ):ℝ) ≤ t := by exact_mod_cast Nat.sub_le _ _
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht
      (by norm_num : (0:ℝ) ≤ 4)) (by positivity))
    exact le_of_eq (by ring)
  unfold meanGap pairSize
  rw [← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right (by
    change (1-4*((t:ℝ)/leastPrime k)/3)*mainTerm H (leastPrime k) (secondPrime k) t ≤
      mu H (secondPrime k) t - mu H (leastPrime k) t
    linarith only [hu,mul_le_mul_of_nonneg_right he hm]) (width_pos k).le,
    div_le_div_of_nonneg_right (sub_nonneg.mp hl) (width_pos k).le⟩

namespace Regime
variable {a H : ℕ → ℕ} {b : ℝ} (r : Regime a)
include r

lemma pair_limit (hh : Fits a H)
    (hf : Tendsto (fun i => factor (a i) (H (a i))) atTop (𝓝 b)) :
    Tendsto (fun i => pairSize (a i) (H (a i))) atTop (𝓝 (b/2)) := by
  have ht := r.tick_limit hh
  have h := ((ht.mul (ht.sub r.inv_quota)).div_const 2).mul hf
  rw [show (1:ℝ)*(1-0)/2*b=b/2 by ring] at h
  simp only [pair_identity]
  exact h

theorem gap_limit (hh : Fits a H)
    (hf : Tendsto (fun i => factor (a i) (H (a i))) atTop (𝓝 b)) :
    Tendsto (fun i => meanGap (a i) (H (a i))) atTop (𝓝 (b/2)) := by
  have hp := r.pair_limit hh hf
  have ht : Tendsto (fun i => (tick (a i) (H (a i)):ℝ)/leastPrime (a i)) atTop (𝓝 0) := by
    have h := (r.tick_limit hh).mul r.sparse
    rw [one_mul] at h
    apply h.congr'
    filter_upwards with i
    have hn : 0 < quota (a i) := by unfold quota; positivity
    field_simp
  have hl := ((tendsto_const_nhds (x:=(1:ℝ))).sub ((ht.const_mul 4).div_const 3)).mul hp
  simp only [mul_zero,zero_div,sub_zero,one_mul] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hp
    (hh.mono fun _ h => (squeeze_gap h).1) (hh.mono fun _ h => (squeeze_gap h).2)

end Regime
end Delay.Observation
