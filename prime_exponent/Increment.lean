import Coupons
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : State}


structure Pair (N p q : ℕ) : Prop where
  pos : 0 < N
  first : 2*N ≤ q
  order : q ≤ p
  cop : p.Coprime q

lemma Pair.hq (h : Pair N p q) : 0 < q := by have := h.pos; have := h.first; omega
lemma Pair.hp (h : Pair N p q) : 0 < p := h.hq.trans_le h.order
lemma Pair.hh (h : Pair N p q) : 0 < p*q := Nat.mul_pos h.hp h.hq
lemma Pair.big (h : Pair N p q) : 2*N ≤ p := h.first.trans h.order

def diff (N p q : ℕ) (s : State) := leftTime N p s - leftTime N q s
def inc (N p q : ℕ) (s : State) (i : ℕ) := pay N q s (i%q) - pay N p s (i%p)
def varStep (N p q : ℕ) (s : State) := av (p*q) (fun i => inc N p q s i ^ 2)

lemma diff_step (N p q s i) : diff N p q (insert i s) = diff N p q s + inc N p q s i := by
  unfold diff inc; rw [left_step,left_step]; ring

lemma pay_one (hp : 0 < p) (hb : 2*N ≤ p) (hs : K p S < N) : av p (pay N p S) = 1 := by
  refine Eq.trans (av_congr (g:=fun i => pay N p S (i%p)) ?_) ?_
  · intro i hi; simp [Nat.mod_eq_of_lt hi]
  · rw [pay_av hp hp dvd_rfl hb]; simp [ind,hs]

lemma sq_pay (hH : 0 < H) (hp : 0 < p) (hd : p ∣ H) (hb : 2*N ≤ p) (hs : K p S < N) :
    av H (fun i => pay N p S (i%p)^2) = cost p (K p S) := by
  calc
    _ = av H (fun i => cost p (K p S) * pay N p S (i%p)) := by
      apply av_congr; intro i _
      unfold pay; split <;> ring
    _ = _ := by rw [av_mul,pay_av hH hp hd hb]; simp [ind,hs]

lemma pay_range (hb : 2*N ≤ p) (hs : K p S < N) (i : ℕ) :
    0 ≤ pay N p S i ∧ pay N p S i ≤ 2 := by
  unfold pay
  have := cost_bounds hb hs
  split <;> constructor <;> linarith

lemma inc_stats (h : Pair N p q) (hs : S.card < N) :
    av (p*q) (inc N p q S) = 0 ∧
    (K q S:ℝ)/q ≤ varStep N p q S ∧
    varStep N p q S ≤ 4*(N:ℝ)/q ∧
    ∀ i, inc N p q S i ^ 2 ≤ 4 := by
  have hp := (K_le p S).trans_lt hs
  have hq := (K_le q S).trans_lt hs
  have he : varStep N p q S = cost p (K p S) + cost q (K q S) - 2 := by
    calc
      _ = av (p*q) (fun i => (pay N p S (i%p)^2 + pay N q S (i%q)^2) -
        2 * (pay N p S (i%p)*pay N q S (i%q))) := by
          apply av_congr; intro i _; unfold inc; ring
      _ = _ := by
        rw [av_sub,av_add,av_mul,sq_pay h.hh h.hp (dvd_mul_right p q) h.big hp,
          sq_pay h.hh h.hq (dvd_mul_left q p) h.first hq,av_crt h.hp h.hq h.cop,
          pay_one h.hp h.big hp,pay_one h.hq h.first hq]
        ring
  have a := cost_bounds h.big hp
  have b := cost_bounds h.first hq
  refine ⟨?_,by linarith,?_,?_⟩
  · unfold inc
    rw [av_sub,pay_av h.hh h.hq (dvd_mul_left q p) h.first,pay_av h.hh h.hp (dvd_mul_right p q) h.big]
    simp [ind,hp,hq]
  · have ho : 2*(N:ℝ)/p ≤ 2*(N:ℝ)/q := by
      have := h.hq
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast h.order)
    rw [show 4*(N:ℝ)/q = 2*(2*(N:ℝ)/q) by ring]
    linarith
  · intro i
    unfold inc
    have ha := pay_range h.big hp (i%p)
    have hb := pay_range h.first hq (i%q)
    set d := pay N q S (i%q) - pay N p S (i%p)
    nlinarith [mul_nonneg (show 0 ≤ 2-d by linarith) (show 0 ≤ 2+d by linarith)]

lemma occ_growth (h : Pair N p q) (hs : S.card < N) :
    (K q S:ℝ) + 1/2 ≤ av (p*q) (fun i => (K q (insert i S):ℝ)) := by
  have hq := (K_le q S).trans_lt hs
  have he : av (p*q) (fun i => (K q S:ℝ) + (1/2:ℝ)*pay N q S (i%q)) = (K q S:ℝ)+1/2 := by
    rw [av_add,av_const h.hh,av_mul,pay_av h.hh h.hq (dvd_mul_left q p) h.first]
    simp [ind,hq]
  rw [← he]
  apply av_mono
  intro i _
  have hi : res q (insert i S) = insert (i%q) (res q S) := by simp [res]
  by_cases hm : i%q ∈ res q S
  · have e : K q (insert i S) = K q S := by rw [K,hi,insert_eq_of_mem hm]; rfl
    simp [pay,hm,e]
  · have e : K q (insert i S) = K q S+1 := by rw [K,hi,card_insert_of_notMem hm]; rfl
    rw [e,Nat.cast_add,Nat.cast_one]
    linarith [(pay_range h.first hq (i%q)).2]

end Delay

