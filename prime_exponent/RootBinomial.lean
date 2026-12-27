import RootUniform
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}

def bin (n j : ℕ) (x : ℝ) := (n.choose j:ℝ) * prob n j x

lemma level_avg (U : State) (x : ℝ) (m : ℕ) :
    avg U x (fun s => ind (s.card=m)) = bin U.card m x := by
  unfold avg
  simp only [ind,mul_ite,mul_one,mul_zero]
  rw [← sum_filter]
  trans ∑ s ∈ powersetCard m U, prob U.card s.card x
  · apply sum_congr _ (fun _ _ => rfl)
    ext; simp
  rw [sum_powersetCard m U (fun n => prob U.card n x),nsmul_eq_mul,bin]

lemma bin_step (hi : i < n) (x : ℝ) :
    bin n (i+1) x * ((i:ℝ)+1)*(1-x) = bin n i x*((n:ℝ)-i)*x := by
  have he := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq n i)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sub hi.le] at he
  unfold bin prob
  rw [pow_succ x,show n-i=n-(i+1)+1 by omega,pow_succ (1-x)]
  linear_combination (x^i*(1-x)^(n-(i+1))*x*(1-x))*he

lemma mode (hk : 0 < k) (hn : k < n) :
    1 ≤ ((n:ℝ)+1)*bin n k ((k:ℝ)/n) := by
  let y := (k:ℝ)/n
  have hn0 : 0 < n := by omega
  have hy : 0 < y := by unfold y; positivity
  have hu : 0 < 1-y := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast hn))
  have hid : (n:ℝ)*y = k := mul_div_cancel₀ _ (by positivity)
  have nn (i) : 0 ≤ bin n i y := by unfold bin prob; positivity
  have hb (i) (hi : i ≤ n) : bin n i y ≤ bin n k y := by
    rcases le_total i k with h|h
    · induction h using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ i hi' ih =>
        apply le_trans _ (ih (by omega))
        apply le_of_mul_le_mul_right _ (show 0 < ((i:ℝ)+1)*(1-y) by positivity)
        rw [← mul_assoc,← mul_assoc,bin_step (by omega : i < n),mul_assoc (bin n i y),mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (nn _)
        linarith only [hid,hy,show (i:ℝ)+1 ≤ k by exact_mod_cast hi']
    induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi' ih =>
      apply le_trans _ (ih (by omega))
      apply le_of_mul_le_mul_right _ (show 0 < ((i:ℝ)+1)*(1-y) by positivity)
      rw [← mul_assoc,← mul_assoc,bin_step (by omega : i < n),mul_assoc,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (nn _)
      linarith only [hid,hu,show (k:ℝ) ≤ i by exact_mod_cast hi']
  have he := const (range n) y 1
  rw [avg,sum_powerset,card_range] at he
  simp only [mul_one] at he
  have ht : ∑ i ∈ range (n+1), bin n i y = 1 := by
    rw [← he]
    apply sum_congr rfl
    intro i _
    rw [sum_powersetCard i (range n) (fun j => prob n j y),nsmul_eq_mul,card_range,bin]
  have hs := sum_le_card_nsmul (range (n+1)) (fun i => bin n i y) (bin n k y)
    (fun i hi => hb _ (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [ht,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one] at hs
  exact hs

lemma point_mode (hk : 0 < k) (hn : k < n) (t : ℕ) :
    point n t k ≤ ((n:ℝ)+1) * prob n k ((k:ℝ)/n) := by
  apply le_of_mul_le_mul_left _ (show 0 < (n.choose k:ℝ) by exact_mod_cast Nat.choose_pos hn.le)
  apply (point_bound (hk.trans hn) hn.le t).trans
  rw [mul_left_comm]
  exact mode hk hn

lemma bin_floor (hk : 0 < k) (hn : k < n) (hx : 0 < x) (hx' : x < 1) :
    exp (-(((k:ℝ)-n*x)^2/(n*x*(1-x)))) ≤ ((n:ℝ)+1)*bin n k x := by
  have hn0 : 0 < n := by omega
  have h1 := sub_pos.mpr hx'
  have h2 : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hn.le
  have h3 : 0 < (k:ℝ)/n := by positivity
  have h4 : 0 < 1-(k:ℝ)/n := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast hn))
  apply (log_le_log_iff (by positivity) (by unfold bin prob; positivity)).mp
  have hm := log_le_log (by norm_num) (mode hk hn)
  rw [log_one] at hm
  unfold bin prob at *
  rw [log_exp]
  rw [log_mul (by positivity) (by positivity),log_mul h2.ne' (by positivity)] at hm ⊢
  have ha := log_le_sub_one_of_pos (div_pos h3 hx)
  have hb := log_le_sub_one_of_pos (div_pos h4 h1)
  rw [log_div h3.ne' hx.ne'] at ha
  rw [log_div h4.ne' h1.ne'] at hb
  have he : (k:ℝ)*((k:ℝ)/n/x-1) + ((n:ℝ)-k)*((1-(k:ℝ)/n)/(1-x)-1) =
      ((k:ℝ)-n*x)^2/(n*x*(1-x)) := by field_simp; ring
  rw [← he]
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_sub hn.le] at hm ⊢
  linarith only [hm,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (show (k:ℝ) ≤ n by exact_mod_cast hn.le))]

end Delay.Observation.RootLaw
