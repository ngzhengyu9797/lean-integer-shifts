import TransitionRate
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}

def prob (n j : ℕ) (x : ℝ) := x^j * (1-x)^(n-j)
def avg (U : State) (x : ℝ) (f : State → ℝ) :=
  ∑ s ∈ U.powerset, prob U.card s.card x * f s

lemma mono (hx : x ∈ Set.Icc (0:ℝ) 1) (h : ∀ s, s ⊆ U → f s ≤ g s) :
    avg U x f ≤ avg U x g := by
  have h0 := hx.1
  have h1 := sub_nonneg.mpr hx.2
  exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (h s (mem_powerset.mp hs))
    (by unfold prob; positivity)

lemma plus (U : State) (x : ℝ) (f g : State → ℝ) :
    avg U x (fun s => f s+g s) = avg U x f + avg U x g := by
  simp only [avg,mul_add,sum_add_distrib]

lemma scale (U : State) (x c : ℝ) (f : State → ℝ) :
    avg U x (fun s => c*f s) = c*avg U x f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma insert_avg (hi : i ∉ U) (x : ℝ) (f : State → ℝ) :
    avg (insert i U) x f = (1-x)*avg U x f + x*avg U x (fun s => f (insert i s)) := by
  unfold avg
  rw [sum_powerset_insert hi,mul_sum,mul_sum,card_insert_of_notMem hi]
  congr 1
  · apply sum_congr rfl
    intro s hs
    have := card_le_card (mem_powerset.mp hs)
    rw [prob,prob,show U.card+1-s.card = U.card-s.card+1 by omega,pow_succ]
    ring
  apply sum_congr rfl
  intro s hs
  rw [card_insert_of_notMem (show i ∉ s from fun h => hi (mem_powerset.mp hs h)),
    prob,prob,Nat.add_sub_add_right,pow_succ]
  ring

lemma const (U : State) (x c : ℝ) : avg U x (fun _ => c) = c := by
  induction U using Finset.induction_on with
  | empty => simp [avg,prob]
  | @insert i s hi ih => rw [insert_avg hi,ih]; ring

lemma combine (h : Disjoint S T) (x : ℝ) (f : State → ℝ) :
    avg (S ∪ T) x f = avg T x (fun t => avg S x (fun s => f (s ∪ t))) := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp [avg,prob]
  | @insert i t hi ih =>
    have h1 : i ∉ S := fun he => disjoint_left.mp h he (mem_insert_self _ _)
    have h2 := disjoint_of_subset_right (subset_insert i t) h
    rw [union_insert,insert_avg (show i ∉ S ∪ t by simp [hi,h1]),insert_avg hi,ih h2,ih h2]
    simp only [union_insert]

lemma fresh (hi : i ∈ U) (x : ℝ) (f : State → ℝ) :
    avg U x (fun s => if i ∈ s then f s else 0) =
      x * avg U x (fun s => f (insert i s)) := by
  have e : U = insert i (U.erase i) := (insert_erase hi).symm
  conv_lhs => rw [e,insert_avg (notMem_erase _ _)]
  conv_rhs => rw [e,insert_avg (notMem_erase _ _)]
  have hz : avg (U.erase i) x (fun s => if i ∈ s then f s else 0) = 0 := by
    unfold avg
    exact sum_eq_zero fun s hs => by
      simp only [if_neg (show i ∉ s from fun h => notMem_erase _ _ (mem_powerset.mp hs h)),mul_zero]
  rw [hz]
  simp only [mem_insert_self,if_true,insert_idem]
  ring

lemma both (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j) (x : ℝ) (f : State → ℝ) :
    avg U x (fun s => if {i,j} ⊆ s then f s else 0) =
      x^2*avg U x (fun s => f (insert i (insert j s))) := by
  have he (s : State) : (if {i,j} ⊆ s then f s else 0) =
      if i ∈ s then (if j ∈ s then f s else 0) else 0 := by
    simp [insert_subset_iff,ite_and]
  simp only [he]
  rw [fresh hi x (fun s => if j ∈ s then f s else 0)]
  simp only [mem_insert,hne.symm,false_or]
  rw [fresh hj x (fun s => f (insert i s)),sq,mul_assoc]

end Delay.Observation.RootLaw
