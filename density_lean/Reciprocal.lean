import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

noncomputable section
open Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
namespace ShiftDensity

def recip (q n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ZMod q) = 1 then (n:ℝ)⁻¹ else 0

lemma recip_nonneg (q n : ℕ) : 0 ≤ recip q n := by
  unfold recip; split <;> positivity

-- Remove the logarithmic weight in the Dirichlet L-series estimate.
theorem recip_diverges (q : ℕ) [NeZero q] : ¬ Summable (recip q) := by
  intro hs
  let a : ZMod q := 1
  let v := residueClass a
  let f (x : ℝ) (n : ℕ) := (x-1) * (v n / (n:ℝ)^x)
  let g (n : ℕ) := recip q n + (if n.Prime then 0 else v n) / (n:ℝ)
  have hg : Summable g := hs.add (summable_residueClass_non_primes_div a)
  have dom : ∀ᶠ x in 𝓝[>] (1:ℝ), ∀ n : ℕ, ‖f x n‖ ≤ g n := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with x hx hx2
    change 1 < x at hx
    change x < 2 at hx2
    intro n
    have hv : 0 ≤ v n := residueClass_nonneg a n
    have hx' : 0 ≤ x-1 := by linarith
    unfold f g
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases hn : n.Prime
    · rw [if_pos hn, zero_div, add_zero]
      by_cases he : (n : ZMod q) = 1
      · have ev : v n = Real.log n := by
          simp [v, residueClass, a, he, vonMangoldt_apply_prime hn]
        have hp : 0 < (n:ℝ) := by exact_mod_cast hn.pos
        have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp (x-1))
        rw [Real.log_rpow hp] at hlog
        rw [ev, recip, if_pos ⟨hn,he⟩, ← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos hp x)]
        rw [Real.rpow_sub hp, Real.rpow_one, div_eq_inv_mul] at hlog
        linarith
      · have ev : v n = 0 := by simp [v, residueClass, a, he]
        rw [ev, zero_div, mul_zero]; exact recip_nonneg _ _
    · rw [if_neg hn]
      by_cases hn0 : n = 0
      · subst n; simp [v, recip]
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      calc
        _ ≤ 1 * (v n / (n:ℝ)^x) := by gcongr; linarith
        _ ≤ v n / (n:ℝ) := by
          rw [one_mul]; gcongr
          exact Real.self_le_rpow_of_one_le hn1 hx.le
        _ ≤ _ := le_add_of_nonneg_left (recip_nonneg _ _)
  have ht : Tendsto (fun x => ∑' n, f x n) (𝓝[>] (1:ℝ)) (𝓝 0) := by
    have point : ∀ n : ℕ, Tendsto (fun x => f x n) (𝓝[>] (1:ℝ)) (𝓝 0) := by
      intro n
      by_cases hn : n = 0
      · subst n; simp [f,v]
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
      have hc : ContinuousAt (fun x => f x n) 1 := by
        unfold f
        fun_prop (disch := positivity)
      simpa [f] using hc.continuousWithinAt (s := Set.Ioi 1) |>.tendsto
    simpa using (tendsto_tsum_of_dominated_convergence (g := fun _ => (0:ℝ)) hg point dom)
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound (show IsUnit a from isUnit_one)
  have h₀ : Tendsto (fun x : ℝ => (x-1)*C + ∑' n, f x n) (𝓝[>] 1) (𝓝 0) := by
    simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const (1:ℝ)).mul_const C).add ht
  have hle : (q.totient:ℝ)⁻¹ ≤ 0 := by
    apply ge_of_tendsto h₀
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with x hx hx2
    change 1 < x at hx
    have h := hC (x:=x) ⟨hx,le_of_lt hx2⟩
    unfold f v
    rw [tsum_mul_left, ← mul_add]
    rw [mul_comm]
    exact (div_le_iff₀ (by linarith : 0 < x-1)).mp (by linarith)
  exact (inv_pos.mpr (show (0:ℝ) < q.totient by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))).not_ge hle
end ShiftDensity
