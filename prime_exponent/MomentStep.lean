import Increment
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : State}


def avg (H t : ℕ) (f : State → ℝ) := E H t ∅ f
def nextAv (H : ℕ) (f : State → ℝ) (s : State) := av H (fun i => f (insert i s))
lemma avg_next (H t f) : avg H (t+1) f = avg H t (nextAv H f) := by
  unfold avg; rw [E_time]; rfl

lemma avg_le {f g : State → ℝ} (h : ∀ s : State, s.card ≤ t → f s ≤ g s) :
    avg H t f ≤ avg H t g := by
  suffices he : ∀ n s, s.card+n ≤ t → E H n s f ≤ E H n s g from he _ ∅ (by simp)
  intro n
  induction n with
  | zero => intro s hs; exact h s (by omega)
  | succ n ih =>
    intro s hs
    apply av_mono
    intro i _
    apply ih
    have := card_insert_le i s
    omega

lemma avg_add (H t f g) : avg H t (fun s => f s + g s) = avg H t f + avg H t g := E_add _ _
lemma avg_const (hh : 0 < H) (t c) : avg H t (fun _ => c) = c := E_const hh _
lemma avg_mul (H t c f) : avg H t (fun s => c * f s) = c * avg H t f := E_mul _ _

def moment (N p q t k : ℕ) := avg (p*q) t (fun s => diff N p q s ^ k)
def rate (N q : ℕ) := 4*(N:ℝ)/q
lemma rate_nn (N q) : 0 ≤ rate N q := by unfold rate; positivity

lemma square_step (h : Pair N p q) (hs : S.card < N) :
    nextAv (p*q) (fun s => diff N p q s ^ 2) S = diff N p q S ^ 2 + varStep N p q S := by
  let d := diff N p q S
  let x := inc N p q S
  calc
    _ = av (p*q) (fun i => d^2 + (2*d)*x i + x i ^ 2) := by
      apply av_congr; intro i _
      dsimp [x,d]
      rw [diff_step]; ring
    _ = _ := by
      rw [av_add,av_add,av_const h.hh,av_mul,show av (p*q) x = 0 from (inc_stats h hs).1]
      simp [varStep,x,d]

lemma quartic {x : ℝ} (d : ℝ) (hx : x^2 ≤ 4) :
    (d+x)^4 ≤ d^4 + (4*d^3)*x + (8*d^2+12)*x^2 := by
  nlinarith only [sq_nonneg (d*x-x^2), mul_le_mul_of_nonneg_right hx (sq_nonneg x)]

lemma fourth_step (h : Pair N p q) (hs : S.card < N) :
    nextAv (p*q) (fun s => diff N p q s ^ 4) S ≤
      diff N p q S ^ 4 + rate N q * (8 * diff N p q S ^ 2 + 12) := by
  let d := diff N p q S
  let x := inc N p q S
  obtain ⟨h0,_,h2,hi⟩ := inc_stats h hs
  calc
    _ ≤ av (p*q) (fun i => d^4 + (4*d^3)*x i + (8*d^2+12)*x i ^ 2) := by
      apply av_mono; intro i _
      dsimp [x,d]
      rw [diff_step]; exact quartic _ (hi i)
    _ = d^4 + varStep N p q S * (8*d^2+12) := by
      rw [av_add,av_add,av_const h.hh,av_mul,av_mul,show av (p*q) x = 0 from h0]
      change d^4 + 4*d^3*0 + (8*d^2+12)*varStep N p q S = _
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right h2 (by positivity))

lemma avg_diff (h : Pair N p q) (ht : t ≤ N) :
    avg (p*q) t (diff N p q) = diff N p q ∅ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [avg_next,← ih (by omega)]
    have he (s : State) (hs : s.card ≤ t) :
        nextAv (p*q) (diff N p q) s = diff N p q s := by
      simp only [nextAv,diff_step,av_add,av_const h.hh,(inc_stats h (show s.card < N by omega)).1,add_zero]
    exact le_antisymm (avg_le fun s hs => (he s hs).le) (avg_le fun s hs => (he s hs).ge)

lemma avg_occ (h : Pair N p q) (ht : t ≤ N) :
    (t:ℝ)/2 ≤ avg (p*q) t (fun s => (K q s:ℝ)) := by
  induction t with
  | zero => simp [avg,E,K,res]
  | succ t ih =>
    rw [avg_next]
    have ha : avg (p*q) t (fun s => (K q s:ℝ) + 1/2) ≤
        avg (p*q) t (nextAv (p*q) (fun s => (K q s:ℝ))) :=
      avg_le fun s hs => occ_growth h (by omega)
    rw [avg_add,avg_const h.hh] at ha
    push_cast
    linarith [ih (by omega)]

end Delay

