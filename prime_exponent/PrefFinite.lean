import PrefVisits
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Prefactor
open Endpoint SharpSum
variable {H N p q t m n d j k : ℕ} {S : State} {a : ℕ → ℕ} {A : State → Prop}

lemma necessary (h : Room H N q d) (hp : p=q+d) (hs : S ⊆ range H)
    (hw : N ≤ K q S) (hl : K p S < N) : event N q p d S := by
  have ⟨hz,hd,_,hq⟩ := h
  have hq0 : 0 < q := by omega
  have ha := at_level hq0 (by omega : H=p+1) hs hw hl d
  have hn := ha.1
  have he := Transition.residue_count (by omega : p ≤ H) (by omega) hs
  have hc : 0 < (Transition.pairs p (H-p) S).card := by omega
  obtain ⟨i,hi⟩ := card_pos.mp hc
  obtain ⟨hi',h1,h2⟩ := mem_filter.mp hi
  have := mem_range.mp hi'
  have hi0 : i=0 := by omega
  subst i
  rw [Nat.add_zero] at h2
  have hinj : Set.InjOn (fun i => i%q) (S : Set ℕ) :=
    card_image_iff.mp ((K_le q S).antisymm (hn.le.trans hw))
  refine ⟨⟨hn,insert_subset h1 (singleton_subset_iff.mpr h2),ha.2.2⟩,?_,?_⟩
  · intro hx
    have : 0=q := hinj h1 hx (by simp)
    omega
  intro hx
  have : d=p := hinj hx h2 (by simp [hp])
  omega

def exactPart (k H : ℕ) :=
  share H (quota k) (event (quota k) (leastPrime k) (secondPrime k) (gap k)) * hold H (quota k)

def tailCap (N : ℕ) := exp (-(1/(3*10^10))*(N:ℝ))

lemma at_time (hk : 0 < k) (h : Room H (quota k) (leastPrime k) (gap k)) (t : ℕ) :
    lag H (quota k) (leastPrime k) (primeQuota k) t ≤ P H t (smallFail (quota k) H) +
      P H t (event (quota k) (leastPrime k) (secondPrime k) (gap k)) := by
  have hp := Endpoint.split k
  have hz := h.size
  apply le_trans _ (P_or _ _)
  apply P_local
  intro s hsub hw
  rcases classify_full (prime_admissible hk) hsub hw with hl|⟨j,hj,_,he,hm⟩
  · exact Or.inl hl
  have hb := (second_spec k).2.2 _ (quota_split hk he)
    (Nat.lt_add_of_pos_right (by positivity))
  by_cases hu : H ≤ leastPrime k + 2 * 2^k * j
  · rw [K_small (hsub.trans (range_mono hu))] at hm
    exact False.elim ((not_lt_of_ge (hw.1.trans (K_le _ _))) hm)
  rw [show leastPrime k + 2 * 2^k * j = secondPrime k by omega] at hm
  exact Or.inr (necessary h hp hsub hw.1 hm)

theorem finite (hk : 0 < k) (hn : 10^25 ≤ quota k)
    (h : Room H (quota k) (leastPrime k) (gap k)) :
    exactPart k H ≤ primeMean k H ∧ primeMean k H ≤ tailCap (quota k)+exactPart k H := by
  let N := quota k
  let f := lag H N (leastPrime k) (primeQuota k)
  let A := event N (leastPrime k) (secondPrime k) (gap k)
  have hsize := h.size
  have hspace := h.space
  have hh : 2*(N+1) ≤ H := by unfold N; omega
  have hN : 0 < N := by unfold N quota; positivity
  have hNH : N ≤ H := by omega
  have hb := (block_small (large_N hn).1 hNH).trans (large_N hn).2
  have ht : Tendsto (fun m => ∑ i ∈ range m, P H i A) atTop (𝓝 (exactPart k H)) :=
    share_limit hn hh (fun _ ha => ha.1.1)
  have sm : Summable f := (finite_and_limit hn hNH (prime_admissible hk) 0).2.2.1
  have hd : Tendsto (fun m => ∑ i ∈ range m, f i) atTop (𝓝 (primeMean k H)) :=
    sm.hasSum.tendsto_sum_nat
  constructor
  · apply le_of_tendsto_of_tendsto' ht hd
    intro m
    apply sum_le_sum
    intro i _
    exact P_local fun _ hs he => event_lag h (Endpoint.split k)
      (split_quota (second_spec k).1) hs he
  apply le_of_tendsto_of_tendsto' hd ((ht.comp (tendsto_add_atTop_nat N)).const_add (tailCap N))
  intro m
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_add_right m N)) (f:=f) (fun _ _ _ => P_nn _ _ _))
  change _ ≤ tailCap N + ∑ i ∈ range (m+N), P H i A
  rw [Nat.add_comm m N,sum_range_add,sum_range_add,sum_eq_zero (s:=range N)
    (f:=f) (fun i hi => lag_before (mem_range.mp hi)),zero_add]
  apply le_trans (sum_le_sum (s:=range m) fun i _ => at_time hk h (N+i))
  rw [sum_add_distrib]
  exact add_le_add ((block_sum (hN.trans_le hNH) hN (small_anti _ _) hb m).trans
    (small_cost hn hNH)) (le_add_of_nonneg_left (sum_nonneg fun _ _ => P_nn _ _ _))


end Delay.Observation.Prefactor
