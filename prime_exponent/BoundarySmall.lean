import BoundaryWitness
open Real Finset Filter Topology
noncomputable section
namespace Delay.Observation.Boundary
open SharpSum
variable {k H N : ℕ}

/-- At H ≤ p no later full-quota modulus can be behind q. -/
lemma lag_small (hk : 0 < k) (hH : H ≤ secondPrime k) (t : ℕ) :
    lag H (2^k) (leastPrime k) (primeQuota k) t ≤ P H t (smallFail (2^k) H) := by
  apply P_local
  intro s hs hw
  rcases classify_full (prime_admissible hk) hs hw with h|⟨j,hj,hl,he,hm⟩
  · exact h
  have hp := (second_spec k).2.2 _ (quota_split hk he)
    (Nat.lt_add_of_pos_right (by positivity))
  rw [K_small (hs.trans (range_mono (hH.trans hp)))] at hm
  exact False.elim ((not_lt_of_ge (hw.1.trans (K_le _ _))) hm)

/-- The small-quota contribution has an exponential bound on the N scale. -/
lemma small_total (hk : 0 < k) (hn : 10^25 ≤ 2^k) (hh : 2^k ≤ H)
    (hH : H ≤ secondPrime k) :
    primeMean k H ≤ 2*((2^k:ℕ):ℝ)*P H (2^k) (smallFail (2^k) H) := by
  have hn0 : 0 < 2^k := by positivity
  have hb := (block_small (large_N hn).1 hh).trans (large_N hn).2
  apply Real.tsum_le_of_sum_range_le (f:=lag H (2^k) (leastPrime k) (primeQuota k)) (fun _ => P_nn _ _ _)
  intro n
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_add_left n (2^k))) (f:=lag H (2^k) (leastPrime k) (primeQuota k)) (fun _ _ _ => P_nn _ _ _))
  rw [sum_range_add,sum_eq_zero (s:=range (2^k))
    (fun i hi => lag_before (mem_range.mp hi)),zero_add]
  apply le_trans _ (block_sum (hn0.trans_le hh) hn0 (small_anti _ _) hb n)
  exact sum_le_sum fun _ _ => lag_small hk hH _

lemma log_margin (hn : 10^25 ≤ N) :
    4*log (N:ℝ) ≤ (1/(3*10^10))/2*N := by
  have hn' : (10:ℝ)^25 ≤ N := by exact_mod_cast hn
  have h0 : (0:ℝ) < N := by linarith
  have h1 := log_le_sub_one_of_pos (sqrt_pos_of_pos h0)
  rw [log_sqrt h0.le] at h1
  have h2 : (10:ℝ)^12 ≤ √(N:ℝ) := by
    rw [le_sqrt (by positivity) h0.le]
    linarith
  linarith only [h1,mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (N:ℝ)),
    Real.sq_sqrt h0.le,Real.sqrt_nonneg (N:ℝ)]

theorem small_upper (hk : 0 < k) (hn : 10^25 ≤ 2^k) (hh : 2^k ≤ H)
    (hH : H ≤ secondPrime k) :
    primeMean k H ≤ exp (-(1/(3*10^10))*((2^k:ℕ):ℝ)) := by
  let n : ℝ := ((2^k:ℕ):ℝ)
  have hn0 : 0 < n := by unfold n; positivity
  let c : ℝ := 1/(3*10^10)
  let b := 2*(n/10^10)/3
  have h := small_exp (by omega : 12 ≤ 2^k) hh (by positivity : 0 ≤ n/10^10) le_rfl
  have hx : primeMean k H ≤ 2587*n^3*exp (-b) := by
    apply (small_total hk hn hh hH).trans
    apply le_of_mul_le_mul_right _ (exp_pos b)
    rw [mul_assoc (2587*n^3),← exp_add,neg_add_cancel,exp_zero,mul_one,mul_assoc]
    apply (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*n by positivity)).trans
    change 2*n*(259*n^2) ≤ 2587*n^3
    linarith only [show 0 ≤ n^3 by positivity]
  have he := absorb_cube hn n (β:=2*c) (r:=b) (log_margin hn)
    (by change (2*c-c/2)*n ≤ b; unfold c b; linarith)
  rw [show 2*c-1/(3*10^10)=c by unfold c; ring] at he
  exact hx.trans he

theorem linear_scale (hk : 2 ≤ k) (hn : 10^25 ≤ 2^k)
    (hh : 16*2^k ≤ H) (hp : H ≤ secondPrime k) (hq : H ≤ 2*leastPrime k) :
    (1/16:ℝ)^(2^k:ℕ) ≤ primeMean k H ∧
    ((2^k:ℕ):ℝ)/(3*10^10) ≤ -log (primeMean k H) ∧
    -log (primeMean k H) ≤ ((2^k:ℕ):ℝ)*log 16 := by
  have hl := witness hk hn hh hq
  have h0 : 0 < primeMean k H := lt_of_lt_of_le (by positivity) hl
  have hu := log_le_log h0 (small_upper (by omega) hn (by omega) hp)
  have hh' := log_le_log (by positivity) hl
  rw [log_exp] at hu
  rw [log_pow,log_div (by norm_num) (by norm_num),log_one] at hh'
  exact ⟨hl,by linarith only [hu],by linarith only [hh']⟩

end Delay.Observation.Boundary
