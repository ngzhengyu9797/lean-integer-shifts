import Sampling
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : Finset ℕ}

def w (H p r : ℕ) : ℝ := av H (fun i => ind (i%p=r))

lemma wnn (H p r) : 0 ≤ w H p r :=
  div_nonneg (sum_nonneg fun _ _ => ind_nn _) (by positivity)
lemma wle (h : 0 < H) (p r) : w H p r ≤ 1 :=
  (av_mono (fun _ _ => ind_le (by norm_num : (0:ℝ) ≤ 1) fun _ => le_rfl)).trans (av_const h 1).le

lemma av_res (hp : 0 < p) (f : ℕ → ℝ) :
    av H (fun i => f (i%p)) = ∑ j ∈ range p, f j * w H p j := by
  calc
    _ = av H (fun i => ∑ j ∈ range p, f j * ind (i%p=j)) := by
      apply av_congr; intro i _
      simp [ind,mem_range.mpr (Nat.mod_lt i hp)]
    _ = _ := by rw [av_sum]; simp only [av_mul,w]

lemma wsum (h : 0 < H) (hp : 0 < p) : ∑ j ∈ range p, w H p j = 1 := by
  simpa [av_const h] using (av_res (H:=H) hp (fun _ => 1)).symm

lemma wcount (hr : r < p) :
    w H p r = ((↑(H/p):ℝ) + ind (r < H%p)) / H := by
  let d := H/p + if r < H%p then 1 else 0
  let a := (range H).filter fun i => i%p=r
  have hd (i : ℕ) : i < d ↔ r + p*i < H := by
    have e := Nat.mod_add_div H p
    have b := Nat.mod_lt H (by omega : 0<p)
    have aux (j k : ℕ) (h : j < k) : p*j+p ≤ p*k := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left p h
    unfold d
    rcases lt_trichotomy i (H/p) with hi|hi|hi
    · have := aux _ _ hi; split <;> omega
    · subst i; split <;> omega
    · have := aux _ _ hi; split <;> omega
  have ha : a.card = (range d).card := by
    symm
    apply card_bij (fun i _ => r+p*i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_range.mpr ((hd _).mp (mem_range.mp hi)),
        by simp [Nat.mod_eq_of_lt hr]⟩
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0<p) (Nat.add_left_cancel he)
    · intro i hi
      obtain ⟨hb,he⟩ := mem_filter.mp hi
      have eq : r+p*(i/p)=i := by rw [← he,Nat.mod_add_div]
      exact ⟨i/p,mem_range.mpr ((hd _).mpr (eq.symm ▸ mem_range.mp hb)),eq⟩
  rw [card_range] at ha
  have hh : (∑ i ∈ range H, ind (i%p=r)) = (a.card:ℝ) := by
    unfold a
    rw [← sum_boole]
    apply sum_congr rfl
    intro i _
    by_cases h : i%p=r <;> simp [ind,h]
  rw [w,av,hh,ha]
  by_cases hx : r < H%p <;> simp [d,ind,hx]

lemma wupper (hp : 0 < p) (h : p ≤ H) (hr : r < p) : w H p r ≤ 2 / p := by
  have hH := hp.trans_le h
  rw [wcount hr,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : (↑(H/p):ℝ) * p ≤ H := by exact_mod_cast Nat.div_mul_le_self H p
  have hl : (p:ℝ) ≤ H := by exact_mod_cast h
  unfold ind; split <;> nlinarith

def mu (H p t : ℕ) := ∑ j ∈ range p, (1 - (1-w H p j)^t)
def score (H p t : ℕ) (s : State) :=
  ∑ j ∈ range p, (1 - (1-w H p j)^t + (1-w H p j)^t * ind (j ∈ res p s))
lemma score_empty (H p t) : score H p t ∅ = mu H p t := by simp [score,res,ind,mu]
lemma score_zero (hp : 0 < p) (H s) : score H p 0 s = (K p s:ℝ) := by
  simp [score,ind,K,inter_eq_right.mpr (res_sub hp s)]

def gain (H p t : ℕ) (s : State) (j : ℕ) :=
  if j ∈ res p s then (0:ℝ) else (1-w H p j)^t

lemma score_step (hp : 0 < p) (H t s i) :
    score H p t (insert i s) = score H p t s + gain H p t s (i%p) := by
  have he : res p (insert i s) = insert (i%p) (res p s) := by simp [res]
  have hi := mem_range.mpr (Nat.mod_lt i hp)
  have hsum : gain H p t s (i%p) =
      ∑ j ∈ range p, if i%p=j then gain H p t s j else 0 := by simp [hi]
  unfold score
  rw [hsum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [he]
  by_cases hj : i%p=j
  · subst j
    by_cases hm : i%p ∈ res p s <;> simp [ind,gain,hm]
  · simp [ind,hj,Ne.symm hj]

lemma score_center (hp : 0 < p) (H t s) :
    score H p (t+1) s = score H p t s + av H (fun i => gain H p t s (i%p)) := by
  rw [av_res hp,score,score,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j ∈ res p s <;> simp [gain,ind,h,pow_succ]; ring

end Delay
