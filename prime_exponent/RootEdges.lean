import RootBinomial
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}


def diff (q A p B : ℕ) (s : State) : ℝ :=
  ((pairs p B s).card:ℝ)-(pairs q A s).card
def wt (q A p B : ℕ) (z : ℝ) (s : State) := exp (log z * diff q A p B s)
def mg (U : State) (x : ℝ) (q A p B : ℕ) (z : ℝ) := avg U x (wt q A p B z)

lemma increasing (h : S ⊆ T) : pairs m j S ⊆ pairs m j T := by
  intro i hi
  obtain ⟨ha,hb,hc⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨ha,h hb,h hc⟩

lemma added (hj : j ≤ m) (i : ℕ) (s : State) :
    (pairs m j (insert i s)).card ≤ (pairs m j s).card + 1 := by
  apply le_trans _ (card_insert_le (if i < m then i else i-m) (pairs m j s))
  apply card_le_card
  intro a ha
  obtain ⟨hr,hl,hu⟩ := mem_filter.mp ha
  have := mem_range.mp hr
  simp only [mem_insert] at hl hu
  rw [mem_insert]
  by_cases he : a = i ∨ m+a = i
  · exact Or.inl (by split <;> omega)
  exact Or.inr (mem_filter.mpr ⟨hr,hl.resolve_left (by tauto),hu.resolve_left (by tauto)⟩)

lemma single (hz : 1 ≤ z) (hj : B ≤ p) (i : ℕ) (s : State) :
    wt q A p B z (insert i s) ≤ z*wt q A p B z s := by
  have hp : 0 < z := by linarith
  have h1 : ((pairs p B (insert i s)).card:ℝ) ≤ (pairs p B s).card + 1 :=
    by exact_mod_cast added hj i s
  have h2 : ((pairs q A s).card:ℝ) ≤ (pairs q A (insert i s)).card :=
    by exact_mod_cast card_le_card (increasing (subset_insert i s))
  unfold wt
  conv_rhs => lhs; rw [← exp_log hp]
  rw [← exp_add,exp_le_exp]
  unfold diff
  linarith only [mul_le_mul_of_nonneg_left h1 (log_nonneg hz),
    mul_le_mul_of_nonneg_left h2 (log_nonneg hz)]

lemma marginal (hx : x ∈ Set.Icc (0:ℝ) 1) (hz : 1 ≤ z)
    (hj : B ≤ p) (i : ℕ) :
    avg U x (fun s => ind (i ∈ s)*wt q A p B z s) ≤ x*(z*mg U x q A p B z) := by
  by_cases hi : i ∈ U
  · have he : (fun s : State => ind (i ∈ s)*wt q A p B z s)
        = (fun s => if i ∈ s then wt q A p B z s else 0) := by
      funext s; by_cases h : i ∈ s <;> simp [ind,h]
    rw [he,fresh hi,mg,← scale U x z]
    exact mul_le_mul_of_nonneg_left (mono hx fun s _ => single (q:=q) (A:=A) hz hj i s) hx.1
  have hm : 0 ≤ mg U x q A p B z := by
    rw [mg,← const U x 0]
    exact mono hx fun _ _ => (exp_pos _).le
  have := hx.1
  have hz0 : 0 < z := by linarith
  apply le_trans _ (show 0 ≤ x*(z*mg U x q A p B z) by positivity)
  rw [← const U x 0]
  apply mono hx
  intro s hs
  simp [ind,show i ∉ s from fun h => hi (hs h)]

lemma untouched (hj : j < m) (s : State) :
    pairs m j (insert j (insert (m+j) s)) = pairs m j s := by
  apply Subset.antisymm _ (increasing ((subset_insert _ _).trans (subset_insert _ _)))
  intro i hi
  obtain ⟨hr,hl,hu⟩ := mem_filter.mp hi
  have := mem_range.mp hr
  simp only [mem_insert] at hl hu
  exact mem_filter.mpr ⟨hr,hl.resolve_left (by omega) |>.resolve_left (by omega),
    hu.resolve_left (by omega) |>.resolve_left (by omega)⟩

lemma two_new (hq : A ≤ q) (hp : q < p) (hj : j < A) (s : State) :
    ((pairs q A (insert j (insert (p+j) s))).card:ℝ) ≤ (pairs q A s).card +
      (ind (q+j ∈ s)+ind (p+j-q ∈ s)) := by
  let a : State := if q+j ∈ s then {j} else ∅
  let b : State := if p+j-q ∈ s then {p+j-q} else ∅
  have hsub : pairs q A (insert j (insert (p+j) s)) ⊆ pairs q A s ∪ (a ∪ b) := by
    intro i hi
    obtain ⟨hr,hl,hu⟩ := mem_filter.mp hi
    have := mem_range.mp hr
    simp only [mem_insert] at hl hu
    rw [mem_union,mem_union]
    by_cases h : i=j
    · subst i
      have he : q+j ∈ s := (hu.resolve_left (by omega)).resolve_left (by omega)
      exact Or.inr (Or.inl (by simp [a,he]))
    have hi' := (hl.resolve_left h).resolve_left (by omega)
    by_cases h' : q+i=p+j
    · have he : p+j-q=i := by omega
      exact Or.inr (Or.inr (by simp [b,he,hi']))
    exact Or.inl (mem_filter.mpr ⟨hr,hi',(hu.resolve_left (by omega)).resolve_left h'⟩)
  have he := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le a b) _))
  have ha : (a.card:ℝ) = ind (q+j ∈ s) := by by_cases h : q+j ∈ s <;> simp [a,ind,h]
  have hb : (b.card:ℝ) = ind (p+j-q ∈ s) := by by_cases h : p+j-q ∈ s <;> simp [b,ind,h]
  rw [← ha,← hb]
  exact_mod_cast he

end Delay.Observation.RootLaw
