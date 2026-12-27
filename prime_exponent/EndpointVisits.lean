import EndpointSwap
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Endpoint

/- Count visits to the level of N distinct integers, including draws that repeat a value. -/
variable {H N p q t d j x y : ℕ} {S : State} {A : State → Prop}


def level (N : ℕ) (s : State) := s.card = N
def beyond (N : ℕ) (s : State) := N < s.card

lemma level_step (hH : 0 < H) (hs : S ⊆ range H) :
    E H 1 S (fun s => ind (beyond N s)) =
      ind (beyond N S) + (1-(N:ℝ)/H)*ind (level N S) := by
  rw [E]
  simp only [E]
  rcases lt_trichotomy S.card N with hl|he|hg
  · have h (i : ℕ) : ¬beyond N (insert i S) := by
      unfold beyond
      have := card_insert_le i S
      omega
    simp [ind,level,beyond,show ¬N < S.card by omega,hl.ne,av_const hH,
      show ∀ i, ¬N < (insert i S).card from h]
  · have h (i : ℕ) : ind (beyond N (insert i S)) = 1-ind (i ∈ S) := by
      by_cases hi : i ∈ S
      · simp [ind,hi,beyond,he]
      simp [ind,hi,beyond,card_insert_of_notMem hi,he]
    simp only [h,av_sub,av_const hH]
    have hav : av H (fun i => ind (i ∈ S)) = (N:ℝ)/H := by
      simp only [av,ind]
      have hh := sum_boole (R:=ℝ) (fun i => i ∈ S) (range H)
      rw [filter_mem_eq_inter,inter_eq_right.mpr hs,he] at hh
      refine congrArg (fun a : ℝ => a / H) (Eq.trans ?_ hh)
      apply sum_congr rfl
      intro i _
      by_cases hmem : i ∈ S <;> simp [hmem]
    rw [hav]
    simp [ind,beyond,level,he]
  · have h (i : ℕ) : N < (insert i S).card := hg.trans_le (card_le_card (subset_insert i S))
    simp [ind,beyond,h,hg,level,hg.ne',av_const hH]

lemma local_eq {f g : State → ℝ} (hs : S ⊆ range H)
    (h : ∀ s, s ⊆ range H → f s = g s) : E H t S f = E H t S g := by
  induction t generalizing S with
  | zero => exact h S hs
  | succ _ ih => exact av_congr fun i hi => ih (insert_subset (mem_range.mpr hi) hs)

lemma occupation (hH : 0 < H) (m : ℕ) :
    (1-(N:ℝ)/H) * ∑ i ∈ range m, P H i (level N) = P H m (beyond N) := by
  have step (i : ℕ) : P H (i+1) (beyond N) - P H i (beyond N) =
      (1-(N:ℝ)/H) * P H i (level N) := by
    rw [sub_eq_iff_eq_add',P,P,P,E_time,← E_mul,← E_add]
    exact local_eq (empty_subset _) fun s hs => level_step hH hs
  rw [mul_sum,← sum_congr rfl (fun i (_ : i ∈ range m) => step i),sum_range_sub (fun i => P H i (beyond N))]
  simp [P,E,ind,beyond]

lemma visits (hn : 10^25 ≤ N) (hh : 2*(N+1) ≤ H) :
    (∀ m, ∑ i ∈ range m, P H i (level N) ≤ 2) ∧
    1/2 ≤ ∑ i ∈ range (2*(N+1)), P H i (level N) := by
  have hH : 0 < H := by omega
  constructor
  · intro m
    have h := P_le hH m (beyond N)
    rw [← occupation hH] at h
    have hb : 1/2 ≤ 1-(N:ℝ)/H := by
      have he : (2:ℝ)*N ≤ H := by exact_mod_cast (show 2*N ≤ H by omega)
      rw [le_sub_comm,div_le_iff₀ (by positivity)]
      linarith
    have ha : 0 ≤ ∑ i ∈ range m, P H i (level N) := sum_nonneg fun _ _ => P_nn _ _ _
    linarith only [h,mul_le_mul_of_nonneg_right hb ha]
  have hN := large_N (by omega : 10^25 ≤ N+1)
  have hb := (block_full hN.1 H).trans hN.2
  have he : 1 ≤ P H (2*(N+1)) (beyond N) + P H (2*(N+1)) (fullFail (N+1) H) := by
    rw [P,P,← E_add]
    apply le_trans (E_const hH 1).ge
    apply E_mono
    intro s
    by_cases h : beyond N s
    · simpa [ind,h] using ind_nn (fullFail (N+1) H s)
    have hf : fullFail (N+1) H s := ⟨H,hh,le_rfl,
      (K_le H s).trans_lt (Nat.lt_succ_of_le (not_lt.mp h))⟩
    simp [ind,hf,h]
  rw [← occupation hH] at he
  have ha : 0 ≤ ∑ i ∈ range (2*(N+1)), P H i (level N) := sum_nonneg fun _ _ => P_nn _ _ _
  linarith only [hb,he,mul_nonneg (show 0 ≤ (N:ℝ)/H by positivity) ha]

end Delay.Observation.Endpoint
