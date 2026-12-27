import RootSelect
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}

def point (H : ℕ) : ℕ → ℕ → ℝ
  | 0, n => if n=0 then 1 else 0
  | t+1,n => n * ((point H t n + point H t (n-1))/H)

lemma eq_point (hs : S ⊆ range H) :
    P H t (fun s => s=S) = point H t S.card := by
  induction t generalizing S with
  | zero => simp [P,E,ind,point,eq_comm]
  | succ t ih =>
    rw [P,E_time]
    simp only [E,av]
    have he (s : State) : (∑ i ∈ range H, ind (insert i s = S)) =
        ∑ i ∈ S, (ind (s=S)+ind (s=S.erase i)) := by
      rw [← sum_subset hs (f:=fun i => ind (insert i s = S)) (by
        intro i _ hi
        have : insert i s ≠ S := fun h => hi (h ▸ mem_insert_self _ _)
        simp [ind,this])]
      apply sum_congr rfl
      intro i hi
      by_cases h : i ∈ s
      · have hh : s ≠ S.erase i := by intro e; rw [e] at h; simp at h
        simp [ind,insert_eq_of_mem h,hh]
      have hh : s ≠ S := by rintro rfl; contradiction
      have hx : insert i s = S ↔ s = S.erase i :=
        ⟨fun e => by rw [← e,erase_insert h],fun e => by rw [e,insert_erase hi]⟩
      simp [ind,hh,hx]
    have hu : (fun s : State => (∑ i ∈ range H, ind (insert i s = S))/(H:ℝ)) =
        fun s => ∑ i ∈ S, (1/(H:ℝ))*(ind (s=S)+ind (s=S.erase i)) := by
      funext s
      rw [he,sum_div]
      simp [one_div,inv_mul_eq_div]
    rw [hu,E_sum S (fun s i => (1/(H:ℝ))*(ind (s=S)+ind (s=S.erase i))),point]
    simp only [P] at ih
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    rw [E_mul,E_add,ih hs,ih ((erase_subset i S).trans hs),card_erase_of_mem hi,
      one_div,inv_mul_eq_div]

lemma decompose (H t : ℕ) (f : State → ℝ) :
    E H t ∅ f = ∑ s ∈ (range H).powerset, point H t s.card * f s := by
  have he (s : State) (hs : s ⊆ range H) :
      f s = ∑ u ∈ (range H).powerset, f u * ind (s=u) := by
    simp [ind,hs]
  rw [Endpoint.local_eq (empty_subset _) he,E_sum _ (fun s u => f u * ind (s=u))]
  apply sum_congr rfl
  intro s hs
  rw [E_mul,← eq_point (mem_powerset.mp hs),P,mul_comm]

lemma level_mass (hn : n ≤ H) (t : ℕ) :
    P H t (level n) = (H.choose n:ℝ)*point H t n := by
  rw [P,decompose,sum_powerset]
  rw [sum_eq_single_of_mem n (mem_range.mpr (by rw [card_range]; omega))]
  · trans ∑ _s ∈ powersetCard n (range H), point H t n
    · apply sum_congr rfl
      intro s hs
      simp [level,ind,(mem_powersetCard.mp hs).2]
    rw [sum_const,nsmul_eq_mul,card_powersetCard,card_range]
  intro i _ hi
  apply sum_eq_zero
  intro s hs
  simp [level,ind,(mem_powersetCard.mp hs).2,hi]

lemma point_bound (hH : 0 < H) (hn : n ≤ H) (t : ℕ) :
    (H.choose n:ℝ)*point H t n ≤ 1 := by
  rw [← level_mass hn]
  exact P_le hH _ _

lemma draw_lower (hn : 10^25 ≤ N) (hh : 4*N+2 ≤ H)
    (h : ∀ s : State, s ⊆ range H → 0 ≤ f s)
    (hb : ∀ s : State, s ⊆ range H → f s ≠ 0 → N ≤ s.card ∧ s.card ≤ 2*N)
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    avg (range H) x f ≤ 2 * ∑ t ∈ range (4*N+2), E H t ∅ f := by
  simp only [avg,decompose]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro s hs
  have hu := mem_powerset.mp hs
  rw [← sum_mul,← mul_assoc]
  by_cases hf : f s = 0
  · simp [hf]
  apply mul_le_mul_of_nonneg_right _ (h s hu)
  obtain ⟨h1,h2⟩ := hb s hu hf
  have hsH : s.card ≤ H := by omega
  have hv := (visits (hn.trans h1) (by omega : 2*(s.card+1) ≤ H)).2
  have he := hv.trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega :
    2*(s.card+1) ≤ 4*N+2)) (fun _ _ _ => P_nn _ _ _))
  simp only [level_mass hsH,← mul_sum] at he
  have hp : 0 < (H.choose s.card:ℝ) := by exact_mod_cast Nat.choose_pos hsH
  apply le_of_mul_le_mul_left _ hp
  have hh' : (H.choose s.card:ℝ) * prob (range H).card s.card x ≤ 1 := by
    have hc := const (range H) x 1
    rw [avg,sum_powerset] at hc
    have ht := single_le_sum (s:=range ((range H).card+1))
      (f:=fun n => ∑ u ∈ powersetCard n (range H), prob (range H).card u.card x * (1:ℝ))
      (fun i _ => sum_nonneg fun _ _ => by
        have := hx.1
        have := sub_nonneg.mpr hx.2
        unfold prob; positivity) (mem_range.mpr (show s.card < (range H).card+1 by simpa using hsH))
    dsimp only at ht
    rw [hc,sum_powersetCard s.card (range H) (fun n => prob (range H).card n x * (1:ℝ)),
      nsmul_eq_mul,mul_one,card_range] at ht
    simpa only [card_range] using ht
  linarith only [he,hh']

end Delay.Observation.RootLaw
