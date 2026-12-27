import TransitionCount
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Transition

/- Insert the negative q weights first. Moving an endpoint to the middle cannot increase the q count. -/
open Endpoint SharpSum
variable {H N p q t d j x y r m k : ℕ} {S F : State} {a L : ℕ → ℕ} {b : ℝ}


def weight (N q d m j : ℕ) (b : ℝ) (s : State) :=
  if N ≤ s.card ∧ s.card ≤ 2*N then
    exp (b*((pairs m j s).card - ((pairs q d s).card:ℝ))) else 0

def moment (H t N q d m j : ℕ) (b : ℝ) :=
  mass H t (weight N q d m j b) ∅

lemma nonneg (s : State) : 0 ≤ weight N q d m j b s := by
  unfold weight
  split <;> positivity

lemma band (s : State) (h : weight N q d m j b s ≠ 0) :
    N ≤ s.card ∧ s.card ≤ 2*N := by
  by_contra he
  simp [weight,he] at h

lemma moved (hb : 0 ≤ b) (ha : pairs q d (swap x y S) ⊆ pairs q d S)
    (hc : pairs m j S ⊆ pairs m j (swap x y S)) :
    weight N q d m j b S ≤ weight N q d m j b (swap x y S) := by
  have he : (swap x y S).card = S.card := card_image_of_injective _ (Equiv.swap x y).injective
  unfold weight
  rw [he]
  split
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub (by exact_mod_cast card_le_card hc) (by exact_mod_cast card_le_card ha)) hb)
  exact le_rfl

lemma negative_pair (hb : 0 ≤ b) (hj : j < q) (hh : q+j < H) (hn : 4 ≤ N) :
    lo N H ^ 2 * moment H t N q j m 0 b ≤ mass H t (weight N q j m 0 b) {j,q+j} := by
  have hm (x y : ℕ) (hx : x = j ∨ x = q+j) (s : State) (hy : y ∈ s) :
      weight N q j m 0 b s ≤ weight N q j m 0 b (swap x y s) := by
    apply moved hb
    · rcases hx with rfl|rfl
      · exact no_new hy le_rfl hj
      exact no_new_right hy le_rfl
    simp [pairs]
  have hl : 0 ≤ lo N H := by
    have hn' : (4:ℝ) ≤ N := by exact_mod_cast hn
    exact div_nonneg (by linarith) (by positivity)
  rw [sq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (lower (F:=∅) hh (by simp) nonneg (fun s h => (band s h).1)
      (fun y _ => hm _ y (Or.inr rfl))) hl).trans
    (lower (F:={q+j}) (by omega) (by simp) nonneg (fun s h => (band s h).1)
      (fun y _ => hm _ y (Or.inl rfl)))

lemma positive_pair (hb : 0 ≤ b) (hq : 0 < q) (hh : q ≤ H) (hd : 2*d ≤ q)
    (hm : q ≤ m) (hj : j < d) (hu : m+j < H) :
    mass H t (weight N q d m j b) {j,m+j} ≤ cap N q ^ 2 * moment H t N q d m j b := by
  have he (y : ℕ) (hy : y = j ∨ y = m+j) (x : ℕ) (hx : d ≤ x) (hx' : x < q)
      (s : State) (hys : y ∈ s) :
      weight N q d m j b s ≤ weight N q d m j b (swap x y s) :=
    moved hb (no_new hys hx hx') (keep_old (by omega) (by omega) (by omega) (by omega))
  have hc : 0 ≤ cap N q := by unfold cap; positivity
  rw [sq,mul_assoc]
  exact (upper (F:={m+j}) hq hh hd (by omega : j < H) (by simp; omega) nonneg
    (fun s h => (band s h).2) (he _ (Or.inl rfl))).trans
      (mul_le_mul_of_nonneg_left (upper (F:=∅) hq hh hd hu (by simp) nonneg
        (fun s h => (band s h).2) (he _ (Or.inr rfl))) hc)

lemma increment (f g : State → ℝ) (F : State) (v : ℝ)
    (h : ∀ s, g s = f s + (exp v-1)*(if F ⊆ s then f s else 0)) :
    mass H t g ∅ = mass H t f ∅ + (exp v-1)*mass H t f F := by
  simp only [mass,empty_subset,if_true]
  rw [← E_mul,← E_add]
  exact congrArg (E H t ∅) (funext h)

lemma negative_step (H t N q j m : ℕ) (b : ℝ) :
    moment H t N q (j+1) m 0 b = moment H t N q j m 0 b +
      (exp (-b)-1)*mass H t (weight N q j m 0 b) {j,q+j} := by
  apply increment
  intro s
  unfold weight
  rw [step]
  by_cases he : {j,q+j} ⊆ s
  · simp only [he,if_true]
    split
    · rw [show ∀ u v : ℝ, b*(u-(v+1)) = b*(u-v)+ -b by intros; ring,exp_add]
      ring
    ring
  simp [he]

lemma positive_step (H t N q d m j : ℕ) (b : ℝ) :
    moment H t N q d m (j+1) b = moment H t N q d m j b +
      (exp b-1)*mass H t (weight N q d m j b) {j,m+j} := by
  apply increment
  intro s
  unfold weight
  rw [step]
  by_cases he : {j,m+j} ⊆ s
  · simp only [he,if_true]
    split
    · rw [show ∀ u v : ℝ, b*(u+1-v) = b*(u-v)+b by intros; ring,exp_add]
      ring
    ring
  simp [he]

end Delay.Observation.Transition
