import EndpointVisits
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Endpoint

/- Expose the forbidden interior pairs one at a time, keeping the conditioning explicit. -/
variable {H N p q t d j x y : ℕ} {S : State} {A : State → Prop}

structure Room (H N q d : ℕ) : Prop where
  size : H = q+d+1
  gap : 0 < d
  large : 4 ≤ N
  space : 8*N+d+1 ≤ q

lemma Room.rates (h : Room H N q d) :
    0 < lo N H ∧ lo N H ≤ 1 ∧ 0 < hi N q d ∧ hi N q d ≤ 1/8 := by
  obtain ⟨rfl,hd,hn,hq⟩ := h
  have h1 : 4 ≤ (N:ℝ) := by exact_mod_cast hn
  have h2 : 8*(N:ℝ)+d+1 ≤ q := by exact_mod_cast hq
  have h3 : 0 < (q:ℝ)-d-1 := by linarith
  have h4 : 0 < (N:ℝ)-2 := by linarith
  unfold lo hi
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_,by positivity,
    (div_le_iff₀ h3).mpr (by linarith)⟩
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) d]

lemma two_hits (h : Room H N q d) (hj : j ≤ d)
    (hx : x < H) (hy : y < H) (hne : x ≠ y) (fx : free q j x) (fy : free q j y) :
    lo N H ^ 2 * P H t (good N q j ∅) ≤ P H t (good N q j {x,y}) ∧
    P H t (good N q j {x,y}) ≤ hi N q d ^ 2 * P H t (good N q j ∅) := by
  obtain ⟨hl,_,hu,_⟩ := h.rates
  obtain ⟨hs,_,hn,hq⟩ := h
  simp only [sq,mul_assoc]
  constructor
  · exact (mul_le_mul_of_nonneg_left (lower_hit hy fy (by simp)) hl.le).trans
      (lower_hit hx fx (by simp))
  exact (upper_hit (q:=q) (F:={y}) (by omega) hj (by omega) hx (by simp [hne])).trans
    (mul_le_mul_of_nonneg_left (upper_hit (q:=q) (F:=∅) (by omega) hj (by omega) hy (by simp)) hu.le)

lemma remove_pair (H N q j t : ℕ) :
    P H t (good N q (j+1) ∅) =
      P H t (good N q j ∅) - P H t (good N q j {j+1,q+(j+1)}) := by
  rw [eq_sub_iff_add_eq,P,P,P,← E_add]
  congr 1
  funext s
  have e : good N q (j+1) ∅ s ↔ good N q j ∅ s ∧ ¬ (j+1 ∈ s ∧ q+(j+1) ∈ s) := by
    refine ⟨fun ⟨hc,hf,hg⟩ => ⟨⟨hc,hf,fun i hi hi' => hg i hi (by omega)⟩,
      fun hh => hg _ (by omega) le_rfl hh.1 hh.2⟩,?_⟩
    rintro ⟨⟨hc,hf,hg⟩,hp⟩
    refine ⟨hc,hf,fun i hi hi' => ?_⟩
    by_cases he : i = j+1
    · subst i
      exact fun ha hb => hp ⟨ha,hb⟩
    exact hg i hi (by omega)
  have e' : good N q j {j+1,q+(j+1)} s ↔ good N q j ∅ s ∧ (j+1 ∈ s ∧ q+(j+1) ∈ s) := by
    simp only [good,insert_subset_iff,singleton_subset_iff,empty_subset]
    tauto
  by_cases hh : j+1 ∈ s ∧ q+(j+1) ∈ s <;> simp [ind,e,e',hh]

lemma survival (h : Room H N q d) (hj : j < d) :
    (1-hi N q d ^ 2)^j * P H t (level N) ≤ P H t (good N q j ∅) ∧
    P H t (good N q j ∅) ≤ (1-lo N H ^ 2)^j * P H t (level N) := by
  induction j with
  | zero =>
    have e : good N q 0 ∅ = level N := by
      funext s
      simp [good,level]
      intros; omega
    simp [e]
  | succ j ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    obtain ⟨hl,hl',hu,hu'⟩ := h.rates
    have hs := h.size
    have hn := h.large
    have hq := h.space
    have pair := two_hits (t:=t) (x:=j+1) (y:=q+(j+1)) h (by omega : j ≤ d)
      (by omega) (by omega) (by omega) (fun i _ _ => by constructor <;> omega)
      (fun i _ _ => by constructor <;> omega)
    have ha' := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1-hi N q d ^ 2 by nlinarith)
    have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-lo N H ^ 2 by nlinarith)
    rw [remove_pair,pow_succ _ j,pow_succ _ j]
    constructor <;> linarith only [ha',hb',pair.1,pair.2]

end Delay.Observation.Endpoint
