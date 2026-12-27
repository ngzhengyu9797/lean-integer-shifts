import PrefError
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Prefactor
open Endpoint SharpSum
variable {H N p q t m n d j k : ℕ} {S : State} {a : ℕ → ℕ} {A : State → Prop}
variable {x y z : ℕ} {F U : State} {b u v w : ℝ}

lemma ratio_step {h r P X Y : ℝ} (hh : 8 ≤ h) (hr : 0 < r) (hu : r ≤ 1/4)
    (hp : 0 ≤ P) (hx : X ≤ 1/8*P)
    (h1 : h*|X-r*P| ≤ 4*P) (h2 : h*|Y-r*X| ≤ 8*X) :
    exp (-(4/h))*((1-r^2)*P) ≤ P-Y ∧ P-Y ≤ exp (4/h)*((1-r^2)*P) := by
  have hh' : 0 < h := by linarith
  have hb := mul_le_mul_of_nonneg_left (abs_add_le (Y-r*X) (r*(X-r*P))) hh'.le
  rw [show Y-r*X+r*(X-r*P) = Y-r^2*P by ring,abs_mul,abs_of_pos hr] at hb
  have he : h*|Y-r^2*P| ≤ 2*P := by
    linarith only [hb,h2,hx,mul_le_mul_of_nonneg_left h1 hr.le,
      mul_le_mul_of_nonneg_right hu hp]
  have hl := (mul_le_mul_of_nonneg_left (le_abs_self (Y-r^2*P)) hh'.le).trans he
  have ht := (mul_le_mul_of_nonneg_left (neg_le_abs (Y-r^2*P)) hh'.le).trans he
  have ha : P/2 ≤ (1-r^2)*P := by
    linarith only [hp,mul_le_mul_of_nonneg_right (show r^2 ≤ 1/4 by nlinarith) hp]
  have hc : P/2 ≤ P-Y := by
    have hd : Y-r^2*P ≤ P/4 := by
      apply le_of_mul_le_mul_left _ hh'
      linarith only [hl,mul_le_mul_of_nonneg_right hh hp]
    linarith only [hd,mul_le_mul_of_nonneg_right (show r^2 ≤ 1/4 by nlinarith) hp]
  have aux (u v : ℝ) (hv : P/2 ≤ v) (he' : h*(u-v) ≤ 2*P) : u ≤ exp (4/h)*v := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp (4/h)) (by linarith : 0 ≤ v))
    rw [add_mul,one_mul,div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ hh']
    linarith
  constructor
  · rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    exact aux _ _ hc (by linarith only [hl])
  exact aux _ _ ha (by linarith only [ht])

lemma step (h : Room H N q d) (hj : j < d) :
    let Q := P H t (good N q j ∅)
    let R := P H t (good N q (j+1) ∅)
    let b := 1-root H N j ^ 2
    exp (-(4/(H:ℝ)))*(b*Q) ≤ R ∧ R ≤ exp (4/(H:ℝ))*(b*Q) := by
  have ⟨hs,_,hn,hq⟩ := h
  let x := q+(j+1)
  let y := j+1
  have hx : x ∈ unused H q j ∅ := by
    rw [unused_iff]
    unfold x
    exact ⟨by omega,fun _ _ _ => by constructor <;> omega,by simp⟩
  have hy : y ∈ unused H q j {x} := by
    rw [unused_iff]
    unfold x y
    exact ⟨by omega,fun _ _ _ => by constructor <;> omega,by simp; omega⟩
  have hf : ok H q j ∅ := by simp [ok]
  obtain ⟨hx',fx,_⟩ := unused_iff.mp hx
  have h1 := one_error (t:=t) h hj.le hf hx
  have h2 := one_error (t:=t) h hj.le (fresh hf hx' fx) hy
  norm_num only [show (insert x (∅:State)).card = 1 by simp,card_empty,card_singleton,Nat.cast_zero,Nat.cast_one,zero_add,one_mul,mul_one] at h1 h2
  have hu := (upper_hit (t:=t) (N:=N) (q:=q) (F:=∅) (by omega : d+1 < q) hj.le
    (by omega : q ≤ H) hx' (by simp)).trans (mul_le_mul_of_nonneg_right h.rates.2.2.2 (P_nn _ _ _))
  have ⟨hr,_,hr',_⟩ := root_spec h hj.le
  dsimp only
  rw [remove_pair]
  exact ratio_step (by exact_mod_cast (by omega : 8 ≤ H)) hr hr' (P_nn _ _ _) hu h1 h2

end Delay.Observation.Prefactor
