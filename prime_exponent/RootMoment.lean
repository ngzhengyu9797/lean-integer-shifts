import RootEdges
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}


def cover (U : State) (q A : ℕ) := ∀ i < A, i ∈ U ∧ q+i ∈ U

lemma mg_nn (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ mg U x q A p B z := by
  rw [mg,← const U x 0]
  exact mono hx fun _ _ => (exp_pos _).le

lemma force (hx : x ∈ Set.Icc (0:ℝ) 1) (hz : 1 ≤ z)
    (hq : A ≤ q) (hp : q < p) (hj : j < A) :
    (1-2*x*z*(z-1))*mg U x q A p j z ≤
    avg U x (fun s => wt q A p j z (insert j (insert (p+j) s))) ∧
    avg U x (fun s => wt q A p j z (insert j (insert (p+j) s))) ≤ mg U x q A p j z := by
  have hl := log_nonneg hz
  have hz' : 0 < z := by linarith
  let f := wt q A p j z
  have iden (s) : f (insert j (insert (p+j) s)) =
      exp (log z * (((pairs q A s).card:ℝ) - (pairs q A (insert j (insert (p+j) s))).card))* f s := by
    unfold f wt diff
    rw [untouched (by omega : j < p),← exp_add]
    congr 1
    ring
  constructor
  · let g (i : ℕ) (s : State) := ind (i ∈ s)*f s
    have h : avg U x (fun s => f s + (1-z)*(g (q+j) s + g (p+j-q) s)) ≤
        avg U x (fun s => f (insert j (insert (p+j) s))) := by
      apply mono hx
      intro s _
      rw [iden]
      have he := mul_le_mul_of_nonneg_left (two_new hq hp hj s) hl
      have hm := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos hz')
        (add_nonneg (ind_nn (q+j ∈ s)) (ind_nn (p+j-q ∈ s)))
      have ho : 1 + (1-z)*(ind (q+j ∈ s)+ind (p+j-q ∈ s)) ≤
          exp (log z * (((pairs q A s).card:ℝ) - (pairs q A (insert j (insert (p+j) s))).card)) :=
        le_trans (by linarith only [he,hm]) (add_one_le_exp _)
      unfold g
      linarith only [mul_le_mul_of_nonneg_right ho (show 0 ≤ f s from (exp_pos _).le)]
    rw [plus,scale,plus] at h
    apply le_trans _ h
    have h1 := marginal (q:=q) (A:=A) (U:=U) hx hz (by omega : j ≤ p) (q+j)
    have h2 := marginal (q:=q) (A:=A) (U:=U) hx hz (by omega : j ≤ p) (p+j-q)
    unfold g f mg at *
    linarith only [mul_le_mul_of_nonpos_left (add_le_add h1 h2) (sub_nonpos.mpr hz)]
  apply mono hx
  intro s _
  change f _ ≤ f s
  rw [iden]
  have he : ((pairs q A s).card:ℝ) ≤ (pairs q A (insert j (insert (p+j) s))).card := by
    exact_mod_cast card_le_card (increasing ((subset_insert _ _).trans (subset_insert _ _)))
  exact mul_le_of_le_one_left (exp_pos _).le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr he)))

def minus (x z : ℝ) := x^2*(1/z-1)
def add (x z : ℝ) := x^2*(z-1)
def reduced (x z : ℝ) := add x z*(1-2*x*z*(z-1))

lemma neg_exact (hc : cover U q A) (hq : A ≤ q) (hz : 0 < z) :
    mg U x q A p 0 z = (1+minus x z)^A := by
  induction A with
  | zero =>
    have h : wt q 0 p 0 z = fun _ => 1 := by funext s; simp [wt,diff,pairs]
    rw [mg,h,const,pow_zero]
  | succ j ih =>
    have he (s : State) : wt q (j+1) p 0 z s = wt q j p 0 z s +
        (1/z-1)*(if {j,q+j} ⊆ s then wt q j p 0 z s else 0) := by
      unfold wt diff
      rw [step]
      by_cases hs : {j,q+j} ⊆ s
      · simp only [hs,if_true]
        rw [show ∀ a b : ℝ, log z*(a-(b+1)) = log z*(a-b)+ -log z by intros; ring,
          exp_add,exp_neg,exp_log hz]
        ring
      simp [hs]
    have hf (s : State) : wt q j p 0 z (insert j (insert (q+j) s)) = wt q j p 0 z s := by
      unfold wt diff
      rw [untouched (by omega : j < q)]
      simp [pairs]
    have ht := ih (fun i hi => hc i (by omega)) (by omega)
    unfold mg at *
    obtain ⟨h1,h2⟩ := hc j (by omega)
    rw [funext he,plus,scale,both h1 h2 (by omega)]
    simp only [hf,ht]
    rw [pow_succ,minus]
    ring

lemma pos_step (hc : j ∈ U) (he : p+j ∈ U) (hp : 0 < p) (hz : 0 < z) :
    mg U x q A p (j+1) z = mg U x q A p j z +
      add x z * avg U x (fun s => wt q A p j z (insert j (insert (p+j) s))) := by
  have h (s : State) : wt q A p (j+1) z s = wt q A p j z s +
        (z-1)*(if {j,p+j} ⊆ s then wt q A p j z s else 0) := by
    unfold wt diff
    rw [step]
    by_cases hs : {j,p+j} ⊆ s
    · simp only [hs,if_true]
      rw [show ∀ a b : ℝ, log z*(a+1-b) = log z*(a-b)+log z by intros; ring,
        exp_add,exp_log hz]
      ring
    simp [hs]
  unfold mg
  rw [funext h,plus,scale,both hc he (by omega),add]
  ring

lemma sandwich (hx : x ∈ Set.Icc (0:ℝ) 1) (hz : 1 ≤ z) (hr : 0 ≤ reduced x z)
    (h1 : cover U q A) (h2 : cover U p B) (hq : A ≤ q) (hp : q < p) (hb : B ≤ A) :
    (1+minus x z)^A*(1+reduced x z)^B ≤ mg U x q A p B z ∧
    mg U x q A p B z ≤ (1+minus x z)^A*(1+add x z)^B := by
  have hz' : 0 < z := by linarith
  have ha : 0 ≤ add x z := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hz)
  induction B with
  | zero => simp [neg_exact h1 hq hz']
  | succ j ih =>
    obtain ⟨hl,hu⟩ := ih (fun i hi => h2 i (by omega)) (by omega)
    obtain ⟨hl',hu'⟩ := force (U:=U) hx hz hq hp (by omega : j < A)
    obtain ⟨h3,h4⟩ := h2 j (by omega)
    rw [pos_step h3 h4 (by omega) hz',pow_succ _ j,pow_succ _ j,← mul_assoc,← mul_assoc]
    constructor
    · apply (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 1+reduced x z)).trans
      rw [reduced]
      linarith only [mul_le_mul_of_nonneg_left hl' ha]
    apply le_trans _ (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1+add x z))
    linarith only [mul_le_mul_of_nonneg_left hu' ha]

end Delay.Observation.RootLaw
