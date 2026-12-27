import LongUniform
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Boundary
variable {k H N q t : ℕ} {S : State}

lemma three_power (j : ℕ) :
    ∃ a : ℕ, 3^(2^(j+1)) = 1+2^(j+3)*a := by
  induction j with
  | zero => exact ⟨1,by norm_num⟩
  | succ j ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a+2^(j+2)*a^2,?_⟩
    rw [pow_succ 2 (j+1),pow_mul,ha]
    rw [show j.succ+3=j+4 by omega]
    ring

lemma quota_three (hk : 2 ≤ k) : 2 ≤ primeQuota k 3 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2+j=j+2 by omega]
  have he : 3^(2^(j+1)) ≡ 1 [MOD 2^(j+3)] := by
    obtain ⟨a,ha⟩ := three_power j
    rw [ha]
    simp [Nat.ModEq,Nat.add_mod]
  let d := orderOf ((3:ℕ) : ZMod (2^(j+3)))
  have hd : d ∣ 2^(j+1) := by
    apply orderOf_dvd_of_pow_eq_one
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  have hd0 := Nat.pos_of_dvd_of_pos hd (by positivity)
  rw [primeQuota,if_pos Nat.prime_three,if_neg (by decide : (3:ℕ) ≠ 2)]
  change 2 ≤ 2^(j+2) / d
  rw [Nat.le_div_iff_mul_le hd0,pow_succ 2 (j+1),mul_comm 2]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) hd)

def pool (H : ℕ) := (range (H/8)).image (fun i => 3*i)

lemma pool_card (H : ℕ) : (pool H).card = H/8 := by
  rw [pool,card_image_of_injective _ (by intro i j h; change 3*i=3*j at h; omega),card_range]

lemma pool_small (hq : H ≤ 2*q) : pool H ⊆ range q := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [mem_range] at hj ⊢
  omega

lemma pool_three (hs : S ⊆ pool H) : K 3 S ≤ 1 := by
  have h : res 3 S ⊆ {0} := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp (hs hi)
    simp
  exact (card_le_card h).trans_eq (card_singleton _)

/-- Draw distinct multiples of three from a subset contained in [0,q).
At every step at least H/16 letters are still available. -/
lemma pool_path (hn : 0 < N) (hh : 16*N ≤ H)
    (f : State → ℝ) (hf : ∀ s, 0 ≤ f s)
    (hgood : ∀ s ⊆ pool H, s.card = N → 1 ≤ f s)
    (hs : S ⊆ pool H) (ht : S.card+t = N) :
    (1/16:ℝ)^t ≤ E H t S f := by
  induction t generalizing S with
  | zero =>
    rw [E,pow_zero]
    exact hgood S hs (by omega)
  | succ t ih =>
    have hH : 0 < H := by omega
    have hc : H ≤ 16*(pool H \ S).card := by
      have h := le_card_sdiff S (pool H)
      rw [pool_card] at h
      omega
    have hc' : (H:ℝ) ≤ 16*((pool H \ S).card:ℝ) := by exact_mod_cast hc
    rw [E,av,le_div_iff₀ (by positivity)]
    have hsub : pool H \ S ⊆ range H :=
      sdiff_subset.trans (pool_small (by omega))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => E_nn (S:=insert i S) hf))
    apply le_trans _ (sum_le_sum (s:=pool H \ S) (f:=fun _ => (1/16:ℝ)^t) ?_)
    · rw [sum_const,nsmul_eq_mul,pow_succ]
      linarith only [mul_le_mul_of_nonneg_left hc' (show 0 ≤ (1/16:ℝ)^t by positivity)]
    intro i hi
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hi
    exact ih (insert_subset hin hs) (by rw [card_insert_of_notMem hout]; omega)

theorem witness (hk : 2 ≤ k) (hn : 10^25 ≤ 2^k)
    (hh : 16*2^k ≤ H) (hq : H ≤ 2*leastPrime k) :
    (1/16:ℝ)^(2^k:ℕ) ≤ primeMean k H := by
  have hs := (finite_and_limit hn (show 2^k ≤ H by omega)
    (prime_admissible (by omega)) 0).2.2.1
  apply le_trans _ (hs.le_tsum (2^k) (fun _ _ => P_nn _ _ _))
  apply pool_path (N:=2^k) (by positivity) hh _ (fun _ => ind_nn _) _
    (empty_subset _) (by simp)
  intro s hs' hc
  have hw : waiting (2^k) (leastPrime k) (primeQuota k) s := by
    refine ⟨by rw [K_small (hs'.trans (pool_small hq)),hc],?_⟩
    intro hd
    have := (hd 3).trans (pool_three hs')
    have := quota_three hk
    omega
  simp [ind,hw]

end Delay.Observation.Boundary
