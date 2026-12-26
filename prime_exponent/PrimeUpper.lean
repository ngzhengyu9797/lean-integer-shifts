import EarlyDelay
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r k : ℕ} {S : State}


open Filter MeasureTheory Topology

def rootN (N : ℕ) := (N:ℝ)^(1/3:ℝ)
def relSize (N q : ℕ) := 80*(q:ℝ)/(rootN N)^4
def primeMean (k H : ℕ) := expectedDelay H (2^k) (leastPrime k) (primeQuota k)

lemma root_one (hn : 1 ≤ N) : 1 ≤ rootN N :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
lemma root_cube (N : ℕ) : (N:ℝ) = rootN N ^ 3 := by
  unfold rootN
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem refined_upper {R : ℕ → ℕ} (hn : 10^25 ≤ N) (hh : N ≤ H)
    (hr : Admissible N q R) :
    expectedDelay H N q R ≤ 10^50 * (1 + rootN N * relSize N q ^ 16) := by
  have hl := root_one (N:=N) (by omega)
  have hq := hr.first
  have hx : 0 ≤ rootN N * relSize N q ^ 16 := by positivity
  by_cases hu : relSize N q ≤ 1
  · have h := early_scale (Y:=relSize N q) hl (root_cube N) (q:=q) (by omega) rfl hu
    apply le_trans (early_delay hn hh hr h.1)
    apply le_trans (add_le_add le_rfl h.2)
    have ha : 1026 + 7*blockC ≤ (10:ℝ)^50 := by
      have hc := constants.2
      unfold totalC at hc
      linarith only [hc,window_one]
    have hb : 1600*windowC ≤ (10:ℝ)^50 := by
      have hc := constants.2
      unfold totalC at hc
      linarith only [hc,blockC_pos]
    linarith only [ha,mul_le_mul_of_nonneg_right hb hx]
  · apply le_trans (finite_and_limit hn hh hr 0).2.2.2.2
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    change rootN N ≤ _
    have he := one_le_pow₀ (le_of_not_ge hu) (n:=16)
    nlinarith

theorem prime_refined_upper (hk : 0 < k) (hn : 10^25 ≤ 2^k) (hh : 2^k ≤ H) :
    primeMean k H ≤ 10^50 * (1 + rootN (2^k) * relSize (2^k) (leastPrime k) ^ 16) :=
  refined_upper hn hh (prime_admissible hk)

/-- Along any subsequence of exponents, a first prime of size o(N^(4/3))
forces o(N^(1/3)) mean delay, even for varying interval lengths. -/
theorem subcritical {K A : ℕ → ℕ}
    (hk : Tendsto K atTop atTop)
    (hh : ∀ᶠ i in atTop, 2^(K i) ≤ A i)
    (hu : Tendsto (fun i => relSize (2^(K i)) (leastPrime (K i))) atTop (𝓝 0)) :
    Tendsto (fun i => primeMean (K i) (A i) / rootN (2^(K i))) atTop (𝓝 0) := by
  have hn : Tendsto (fun i => 2^(K i)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide)).comp hk
  have hl : Tendsto (fun i => rootN (2^(K i))) atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).comp
      (tendsto_natCast_atTop_atTop.comp hn)
  have ht := ((tendsto_inv_atTop_zero.comp hl).add (hu.pow 16)).const_mul ((10:ℝ)^50)
  simp only [zero_pow (by decide : (16:ℕ) ≠ 0),add_zero,mul_zero] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [hh,hn.eventually (eventually_ge_atTop (10^25)),hk.eventually
      (eventually_gt_atTop 0)] with i hi hni hki
    exact div_nonneg (finite_and_limit hni hi (prime_admissible hki) 0).2.2.2.1
      (zero_le_one.trans (root_one (by omega)))
  · filter_upwards [hh,hn.eventually (eventually_ge_atTop (10^25)),hk.eventually
      (eventually_gt_atTop 0)] with i hi hni hki
    have hi0 : 0 < rootN (2^(K i)) := zero_lt_one.trans_le (root_one (by omega))
    apply le_trans (div_le_div_of_nonneg_right (prime_refined_upper hki hni hi) hi0.le)
    exact le_of_eq (by simp only [Function.comp_apply]; field_simp)

end Delay

