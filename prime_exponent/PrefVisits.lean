import RootRate
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Prefactor
open Endpoint SharpSum
variable {H N p q t m n d j k : ℕ} {S : State} {a : ℕ → ℕ} {A : State → Prop}

/-- Proportion of N-subsets of the interval satisfying A. -/
def share (H N : ℕ) (A : State → Prop) : ℝ :=
  (((powersetCard N (range H)).filter A).card:ℝ) / H.choose N

lemma share_nn (H N : ℕ) (A : State → Prop) : 0 ≤ share H N A := by
  unfold share; positivity

lemma uniform (hn : N ≤ H) (ha : ∀ s, A s → s.card = N) (t : ℕ) :
    P H t A = share H N A * P H t (level N) := by
  have hc : 0 < (H.choose N:ℝ) := by exact_mod_cast Nat.choose_pos hn
  rw [RootLaw.level_mass hn,share,← mul_assoc,div_mul_cancel₀ _ hc.ne',P,RootLaw.decompose]
  simp only [ind,mul_ite,mul_one,mul_zero,← sum_filter]
  have he : (range H).powerset.filter A = (powersetCard N (range H)).filter A := by
    ext s
    simp only [mem_filter,mem_powerset,mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.1,ha _ h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [he,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun s hs => by rw [ha s (mem_filter.mp hs).2]

lemma eventually_beyond (hn : 10^25 ≤ N) (hh : 2*(N+1) ≤ H) :
    Tendsto (fun i => P H i (beyond N)) atTop (𝓝 1) := by
  have hH : 0 < H := by omega
  have hN := large_N (by omega : 10^25 ≤ N+1)
  have hb := (block_full hN.1 H).trans hN.2
  let f := fun i => P H i (fullFail (N+1) H)
  have hs : Summable f := by
    apply summable_of_sum_range_le (fun i => P_nn _ _ _)
      (c:= (∑ i ∈ range (2*(N+1)), f i) + 2*((2*(N+1):ℕ):ℝ)*f (2*(N+1)))
    intro m
    apply le_trans (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.le_add_left m (2*(N+1)))) (f:=f) (fun _ _ _ => P_nn _ _ _))
    rw [sum_range_add]
    exact add_le_add le_rfl (block_sum hH (by omega) (full_anti _ _) hb m)
  have hl := hs.tendsto_atTop_zero.const_sub 1
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds _ (fun i => P_le hH i _)
  intro i
  rw [sub_le_iff_le_add]
  change 1 ≤ P H i (beyond N) + P H i (fullFail (N+1) H)
  rw [P,P,← E_add]
  apply le_trans (E_const hH 1).ge
  apply E_mono
  intro s
  by_cases h : beyond N s
  · simpa [ind,h] using ind_nn (fullFail (N+1) H s)
  have hf : fullFail (N+1) H s := ⟨H,hh,le_rfl,
    (K_le H s).trans_lt (Nat.lt_succ_of_le (not_lt.mp h))⟩
  simp [ind,hf,h]

def hold (H N : ℕ) := 1 / (1-(N:ℝ)/H)

lemma level_limit (hn : 10^25 ≤ N) (hh : 2*(N+1) ≤ H) :
    Tendsto (fun m => ∑ i ∈ range m, P H i (level N)) atTop (𝓝 (hold H N)) := by
  have hH : 0 < H := by omega
  have he : 0 < 1-(N:ℝ)/H :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : N < H)))
  apply ((eventually_beyond hn hh).div_const (1-(N:ℝ)/H)).congr'
  filter_upwards with i
  rw [← occupation hH,mul_div_cancel_left₀ _ he.ne']

lemma share_limit (hn : 10^25 ≤ N) (hh : 2*(N+1) ≤ H)
    (ha : ∀ s, A s → s.card = N) :
    Tendsto (fun m => ∑ i ∈ range m, P H i A) atTop (𝓝 (share H N A * hold H N)) := by
  apply ((level_limit hn hh).const_mul (share H N A)).congr'
  filter_upwards with i
  simp only [uniform (by omega : N ≤ H) ha,mul_sum]

end Delay.Observation.Prefactor
