import BoundaryRate
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Boundary
variable {k H N p q t : ℕ} {S : State} {R : ℕ → ℕ}

/-- Fraction of the alphabet guaranteed to give a new q-class before
the quota is reached, using just representatives in [0,q). -/
def fraction (H N q : ℕ) := ((q:ℝ)-N)/H

lemma fraction_pos (hh : q ≤ H) (hn : N < q) : 0 < fraction H N q :=
  div_pos (sub_pos.mpr (by exact_mod_cast hn)) (by exact_mod_cast (show 0 < H by omega))

lemma fill (hh : q ≤ H) (hn : N < q) (hp : R p = N)
    (hs : K q S + t = N) (hl : K p S + t < N) :
    fraction H N q ^ t ≤ E H t S (fun s => ind (waiting N q R s)) := by
  have hH : 0 < H := by omega
  have hf := fraction_pos hh hn
  induction t generalizing S with
  | zero =>
    have hw : waiting N q R S := by
      refine ⟨by omega,fun hd => ?_⟩
      have := hd p
      omega
    simp [E,ind,hw]
  | succ t ih =>
    let A := range q \ res q S
    have hcard : q ≤ A.card+N := by
      have h := le_card_sdiff (res q S) (range q)
      rw [card_range] at h
      unfold K at hs
      unfold A
      omega
    have hcard' : (q:ℝ) ≤ (A.card:ℝ)+N := by exact_mod_cast hcard
    have hsub : A ⊆ range H := sdiff_subset.trans (range_mono hh)
    rw [E,av,le_div_iff₀ (by positivity)]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => E_nn (S:=insert i S) (fun _ => ind_nn _)))
    apply le_trans _ (sum_le_sum (s:=A) (f:=fun _ => fraction H N q ^ t) ?_)
    · rw [sum_const,nsmul_eq_mul,pow_succ,mul_assoc]
      have he : fraction H N q * H = (q:ℝ)-N := div_mul_cancel₀ _ (by positivity)
      rw [he,mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith only [hcard']) (by positivity)
    intro i hi
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hi
    apply ih
    · unfold res at hout
      rw [K,res,image_insert,Nat.mod_eq_of_lt (mem_range.mp hin),card_insert_of_notMem hout]
      unfold K res at hs
      omega
    have hle : K p (insert i S) ≤ K p S + 1 := by
      rw [K,K,res,image_insert]
      exact card_insert_le _ _
    omega

lemma take_letter (i : ℕ) (hi : i < H) (f : State → ℝ) (hf : ∀ s, 0 ≤ f s) :
    (1/(H:ℝ)) * E H t (insert i S) f ≤ E H (t+1) S f := by
  rw [E,av,one_div,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact single_le_sum (f:=fun j => E H t (insert j S) f)
    (fun _ _ => E_nn hf) (mem_range.mpr hi)

/-- Start with 0,p. They coincide modulo p and differ modulo q. -/
lemma pair_path (hh : p < H) (hq : q < p) (hne : ¬q ∣ p) (hn : N < q)
    (hn2 : 2 ≤ N) (hp : R p = N) :
    (1/(H:ℝ))^2 * fraction H N q ^ N ≤ lag H N q R N := by
  have hH : 0 < H := by omega
  have hf := fraction_pos (hq.trans hh).le hn
  have hf' : fraction H N q ≤ 1 := by
    unfold fraction
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) N,show (q:ℝ) < H by exact_mod_cast hq.trans hh]
  have he : K q {p,0} = 2 := by
    have hx : p%q ≠ 0 := fun e => hne (Nat.dvd_of_mod_eq_zero e)
    simp [K,res,hx]
  have he' : K p {p,0} = 1 := by simp [K,res]
  have hfill := fill (q:=q) (H:=H) (S:={p,0}) (t:=N-2) (by omega) hn hp
    (by omega) (by omega)
  let f := fun s => ind (waiting N q R s)
  have h1 := take_letter (t:=N-2+1) (S:=∅) 0 hH f (fun _ => ind_nn _)
  have h2 := take_letter (t:=N-2) (S:={0}) p hh f (fun _ => ind_nn _)
  rw [show N-2+1+1=N by omega] at h1
  apply le_trans _ h1
  rw [pow_two,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ h2
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one hf.le hf' (show N-2 ≤ N by omega)).trans hfill) (by positivity)

theorem pair_lower (hk : 0 < k) (hn : 10^25 ≤ 2^k) (hh : secondPrime k < H) :
    (1/(H:ℝ))^2 * fraction H (quota k) (leastPrime k) ^ (quota k) ≤ primeMean k H := by
  obtain ⟨hp,hl,_⟩ := second_spec k
  have hq := (least_spec k).1
  have hnq : 2^k < leastPrime k := by have := split_big (least_spec k); omega
  have hne : ¬leastPrime k ∣ secondPrime k :=
    hq.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq hp.1).mpr hl.ne)
  have hs := (finite_and_limit hn (show 2^k ≤ H by omega) (prime_admissible hk) 0).2.2.1
  exact (pair_path hh hl hne hnq (by omega) (split_quota hp)).trans
    (hs.le_tsum (2^k) (fun _ _ => P_nn _ _ _))

end Delay.Observation.Boundary
