import EndpointEvent
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Endpoint

/- Sum over all observation times. The small quotas have an exponentially small contribution. -/
variable {H N p q t d j x y : ℕ} {S : State} {A : State → Prop}

open SharpSum
variable {k : ℕ}

lemma small_cost (hn : 10^25 ≤ N) (hh : N ≤ H) :
    2*(N:ℝ)*P H N (smallFail N H) ≤ exp (-(1/(3*10^10))*(N:ℝ)) := by
  let n := (N:ℝ)
  have hn0 : 0 < n := by unfold n; positivity
  let c : ℝ := 1/(3*10^10)
  let b := 2*(n/10^10)/3
  have h := small_exp (by omega : 12 ≤ N) hh (by positivity : 0 ≤ n/10^10) le_rfl
  have hx : 2*n*P H N (smallFail N H) ≤ 2587*n^3*exp (-b) := by
    apply le_of_mul_le_mul_right _ (exp_pos b)
    rw [mul_assoc (2587*n^3),← exp_add,neg_add_cancel,exp_zero,mul_one,mul_assoc]
    apply (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*n by positivity)).trans
    change 2*n*(259*n^2) ≤ 2587*n^3
    linarith only [show 0 ≤ n^3 by positivity]
  have he := absorb_cube hn n (β:=2*c) (r:=b) (Boundary.log_margin hn)
    (by change (2*c-c/2)*n ≤ b; unfold c b; linarith)
  rw [show 2*c-1/(3*10^10)=c by unfold c; ring] at he
  exact hx.trans he

lemma lag_upper (hk : 0 < k) (h : Room H (quota k) (leastPrime k) d)
    (hp : secondPrime k = leastPrime k + d) (t : ℕ) :
    lag H (quota k) (leastPrime k) (primeQuota k) t ≤ P H t (smallFail (quota k) H) +
      (1-lo (quota k) H ^ 2)^(d-1) * P H t (level (quota k)) := by
  have hd := h.gap
  have hs := h.size
  apply le_trans _ (add_le_add le_rfl (survival h (by omega : d-1 < d)).2)
  apply le_trans _ (P_or _ _)
  apply P_local
  intro s hsub hw
  rcases classify_full (prime_admissible hk) hsub hw with hl|⟨j,hj,_,he,hm⟩
  · exact Or.inl hl
  have hb := (second_spec k).2.2 _ (quota_split hk he)
    (Nat.lt_add_of_pos_right (by positivity))
  by_cases hz : H ≤ leastPrime k + 2 * 2^k * j
  · rw [K_small (hsub.trans (range_mono hz))] at hm
    exact False.elim ((not_lt_of_ge (hw.1.trans (K_le _ _))) hm)
  exact Or.inr (at_level (least_spec k).1.pos (by omega) hsub hw.1 hm _)

theorem finite_upper (hk : 0 < k) (hn : 10^25 ≤ quota k)
    (h : Room H (quota k) (leastPrime k) d) (hp : secondPrime k = leastPrime k + d) :
    primeMean k H ≤ exp (-(1/(3*10^10))*(quota k:ℝ)) +
      2*(1-lo (quota k) H ^ 2)^(d-1) := by
  let N := quota k
  let f := lag H N (leastPrime k) (primeQuota k)
  have hsize := h.size
  have hspace := h.space
  have hh : 2*(N+1) ≤ H := by unfold N; omega
  have hN : 0 < N := by unfold N quota; positivity
  have hNH : N ≤ H := by omega
  have hb := (block_small (large_N hn).1 hNH).trans (large_N hn).2
  have h0 := h.rates.1
  have h1 := h.rates.2.1
  have hpos : 0 ≤ 1-lo N H ^ 2 := by unfold N; nlinarith
  apply Real.tsum_le_of_sum_range_le (f:=f) (fun _ => P_nn _ _ _)
  intro n
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_add_left n N)) (f:=f) (fun _ _ _ => P_nn _ _ _))
  rw [sum_range_add,sum_eq_zero (s:=range N)
    (fun i hi' => lag_before (mem_range.mp hi')),zero_add]
  apply le_trans (sum_le_sum (s:=range n) fun i _ => lag_upper hk h hp (N+i))
  rw [sum_add_distrib,← mul_sum]
  apply add_le_add ((block_sum (hN.trans_le hNH) hN (small_anti _ _) hb n).trans (small_cost hn hNH))
  have hv := (visits hn hh).1 (N+n)
  rw [sum_range_add] at hv
  rw [mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hpos _)
  exact (le_add_of_nonneg_left (sum_nonneg fun _ _ => P_nn _ _ _)).trans hv

theorem finite_lower (hk : 0 < k) (hn : 10^25 ≤ quota k)
    (h : Room H (quota k) (leastPrime k) d) (hp : secondPrime k = leastPrime k + d) :
    lo (quota k) H ^ 2 / 4 * (1-hi (quota k) (leastPrime k) d ^ 2)^(d-1) ≤
      primeMean k H := by
  let N := quota k
  have hs := h.size
  have hq := h.space
  have hh : 2*(N+1) ≤ H := by unfold N; omega
  have hsum := (finite_and_limit hn (show quota k ≤ H by omega)
    (prime_admissible hk) 0).2.2.1
  have hp' := split_quota (second_spec k).1
  have hstep (t : ℕ) := (event_prob (t:=t) h hp).trans (P_local (B:=waiting N (leastPrime k)
    (primeQuota k)) (fun _ hsub he => event_lag h hp hp' hsub he))
  apply le_trans _ (hsum.sum_le_tsum (range (2*(N+1))) (fun _ _ => P_nn _ _ _))
  apply le_trans _ (sum_le_sum fun i _ => hstep i)
  rw [← mul_sum,← mul_sum]
  have hu := h.rates.2.2
  have hpos : 0 ≤ 1-hi (quota k) (leastPrime k) d ^ 2 := by nlinarith [hu.1,hu.2]
  have ht := mul_le_mul_of_nonneg_left (visits hn hh).2
    (show 0 ≤ lo (quota k) H ^ 2 / 2 * (1-hi (quota k) (leastPrime k) d ^ 2)^(d-1)
      by positivity)
  rw [← mul_assoc]
  exact le_trans (by apply le_of_eq; ring) ht

end Delay.Observation.Endpoint
