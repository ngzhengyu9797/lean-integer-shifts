import PrefPotential
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Prefactor
open Endpoint SharpSum
variable {H N p q t m n d j k : ℕ} {S : State} {a : ℕ → ℕ} {A : State → Prop}
variable {x y z : ℕ} {F U : State} {b u v w : ℝ}

def saddle (H N j : ℕ) :=
  exp (phi H N j (root H N j) - phi H N 0 ((N:ℝ)/H))

def stay (H N j : ℕ) := 1-root H N j^2
def slack (H j : ℕ) := (j:ℝ)*(4/H)

lemma initial (h : Room H N q d) : saddle H N 0 = 1 := by
  obtain ⟨hr,_,_,he⟩ := root_spec h (Nat.zero_le d)
  have hh : 0 < H := by have := h.size; omega
  have hz : root H N 0=(N:ℝ)/H := by
    rw [eq_div_iff (by positivity)]
    apply mul_right_cancel₀ (show 1+root H N 0 ≠ 0 by positivity)
    rw [Nat.cast_zero] at he
    linarith only [he]
  rw [saddle,hz,sub_self,exp_zero]

lemma stay_bounds (h : Room H N q d) (hj : j ≤ d) :
    0 < stay H N j ∧ stay H N j ≤ 1 := by
  obtain ⟨hr,_,ht,_⟩ := root_spec h hj
  unfold stay
  constructor <;> nlinarith

lemma cost_step (h : Room H N q d) (hj : j < d) :
    stay H N (j+1)*saddle H N j ≤ saddle H N (j+1) ∧
    saddle H N (j+1) ≤ stay H N j*saddle H N j := by
  have ⟨hs,_,_,hq⟩ := h
  obtain ⟨hr,_,ht,he⟩ := root_spec h hj.le
  obtain ⟨hr',_,ht',he'⟩ := root_spec h (show j+1 ≤ d from hj)
  have h1 := tangent hr (by linarith) hr' (by linarith) (by omega) he
  have h2 := tangent hr' (by linarith) hr (by linarith) (by omega) he'
  have hid (x : ℝ) : phi H N (j+1) x = log (1-x^2) + phi H N j x := by
    rw [phi,phi,Nat.cast_add,Nat.cast_one]
    ring
  rw [hid,hid] at h2
  have h3 := (stay_bounds h hj.le).1
  have h4 := (stay_bounds h hj).1
  rw [saddle,saddle,← exp_log h4,← exp_add,← exp_log h3,← exp_add,
    exp_le_exp,exp_le_exp,hid]
  unfold stay
  constructor <;> linarith only [h1,h2]

lemma iterate (h : Room H N q d) (hj : j < d) :
    exp (-slack H j)*saddle H N j*P H t (level N) ≤ P H t (good N q j ∅) ∧
    stay H N j*P H t (good N q j ∅) ≤ exp (slack H j)*saddle H N j*P H t (level N) := by
  induction j with
  | zero =>
    have h0 : good N q 0 ∅ = level N := by
      funext s
      simp [good,level]; intros; omega
    simp only [h0,initial h,slack,Nat.cast_zero,zero_mul,neg_zero,exp_zero,one_mul]
    exact ⟨le_rfl,mul_le_of_le_one_left (P_nn _ _ _) (stay_bounds h (Nat.zero_le d)).2⟩
  | succ j ih =>
    obtain ⟨hl,hu⟩ := ih (by omega)
    obtain ⟨ha,hb⟩ := step (t:=t) h (by omega : j < d)
    obtain ⟨hc,hd⟩ := cost_step h (by omega : j < d)
    have h1 := (stay_bounds h (by omega : j ≤ d)).1
    have h2 := (stay_bounds h hj.le).1
    have hp := P_nn H t (level N)
    have hs : slack H (j+1) = 4/(H:ℝ)+slack H j := by
      rw [slack,slack,Nat.cast_add,Nat.cast_one]; ring
    rw [hs,neg_add,exp_add,exp_add]
    constructor
    · apply le_trans _ ha
      have he := mul_le_mul_of_nonneg_right hd hp
      apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl h1.le)
        (exp_pos (-(4/(H:ℝ)))).le)
      unfold stay at *
      linarith only [mul_le_mul_of_nonneg_left he
        (mul_pos (exp_pos (-(4/(H:ℝ)))) (exp_pos (-slack H j))).le]
    apply le_trans (mul_le_mul_of_nonneg_left hb h2.le)
    have he := mul_le_mul_of_nonneg_right hc hp
    unfold stay at *
    linarith only [mul_le_mul_of_nonneg_left hu (mul_pos h2 (exp_pos (4/(H:ℝ)))).le,
      mul_le_mul_of_nonneg_left he (mul_pos (exp_pos (4/(H:ℝ))) (exp_pos (slack H j))).le]


end Delay.Observation.Prefactor
