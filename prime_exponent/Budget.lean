import GapTail
open Real
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r k : ℕ} {S : State}
variable {L W D A B x y z v a : ℝ}


structure Trial (N : ℕ) (L W D : ℝ) : Prop where
  hd : 1 ≤ D
  hw : 1 ≤ W
  hL : L = D*W
  hn : (N:ℝ) = L^3
  hl : (bandSize D)^2 < L
  cut : noiseC*D^9 ≤ W^3

def toll (N : ℕ) (W : ℝ) (r : ℕ) := W^2/(N:ℝ)^3 + W^2/(r:ℝ)^2

variable {d : ℕ}
lemma test_budget (c : Trial N L W D) (hn : 2 ≤ N) (hq : 2*N ≤ q)
    (hp : q+2*N ≤ p) (hqd : q ≤ d) (hh : d ≤ H)
    (ht : t ≤ 2*N) (hr : 0 < r) (hx : W ≤ x) (hxz : x ≤ z)
    (hed : edge N q p z) (hg : ((N:ℝ)/d)^2*(N*r)/6400 ≤ z)
    (hrp : q+2*N*r ≤ p) (hno : ¬ Qualified N q p L (bandSize D))
    {A : State → Prop} (h : ∀ s, A s → z ≤ |(K d s:ℝ) - mu H d t|) :
    P H t A * x^2 ≤ toll N W r := by
  have hw := c.hw
  have hd : 0 < d := by omega
  have hd' : (0:ℝ) < d := by positivity
  let U := (N:ℝ)^2 / d
  have he : P H t A*z^12 ≤ bigC*(1+8*U)^6 := by
    apply le_trans (deviation hd hh z (by linarith) h)
    have hb := bcpos
    have ht' : (t:ℝ) ≤ 2*N := by exact_mod_cast ht
    have hv : (t:ℝ)^2*(2/d) ≤ 8*U := by
      unfold U
      field_simp
      nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) t) ht' 2]
    gcongr
  have hm : U^2*r ≤ 6400*N*z := by
    unfold U
    have ha := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) N)
    field_simp at ha ⊢
    linarith only [ha]
  by_contra! hh'
  have ht' := hh'.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) hxz 2) (P_nn H t A))
  have ha : W^2/(N:ℝ)^3 < P H t A*z^2 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) ht'
  have hb : W^2/(r:ℝ)^2 < P H t A*z^2 :=
    lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) ht'
  obtain ⟨hz,hu⟩ := detect_raw c.hd c.hw (c.hL ▸ c.hn) c.cut
    (by exact_mod_cast hr : (1:ℝ) ≤ r) (hx.trans hxz) (P_nn H t A)
    (by unfold U; positivity) he ha hb hm
  have band := geometry c.hd c.hw c.hL c.hn c.hl hq hp hqd hed hz hu
  apply hno
  refine ⟨band,?_⟩
  let F := bandSize D
  have hf : 1 ≤ F := (band_large c.hd).1
  have hf0 : 0 < F := by linarith
  have hw0 : 0 < W := by linarith
  have hL : 0 < L := by rw [c.hL]; have := c.hd; positivity
  have hn' : (0:ℝ) < N := by positivity
  have hgap : (p:ℝ) ≤ q + F*N := band.gap
  have hsmall : F*N < q := by
    apply lt_of_mul_lt_mul_left _ hf0.le
    have hlo : L^4 ≤ F*q := band.lo
    have hl : F^2 < L := c.hl
    rw [c.hn]
    linarith only [mul_lt_mul_of_pos_right hl (pow_pos hL 3),hlo]
  have htai := gap_tail (by omega : 0 < q) hqd hh ht (by omega : q ≤ p)
    (by linarith only [hgap,hsmall]) hed h
  have hr' : (r:ℝ) ≤ F := by
    have h1 : (q:ℝ)+2*N*r ≤ p := by exact_mod_cast hrp
    apply le_of_mul_le_mul_right _ hn'
    linarith only [h1,hgap,mul_nonneg hn'.le (Nat.cast_nonneg (α:=ℝ) r)]
  have hz' : z ≤ F*W := by
    have h1 : 12800*detectC D ≤ F := (band_large c.hd).2.2
    exact hz.trans (mul_le_mul_of_nonneg_right (by linarith) hw0.le)
  have low : 1 ≤ P H t A * F^4 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hw0)
    rw [one_mul]
    have hr0 : (0:ℝ) < r := by positivity
    apply le_trans ((div_lt_iff₀ (sq_pos_of_pos hr0)).mp hb).le
    calc
      _ ≤ P H t A * (F*W)^2 * F^2 := by have := P_nn H t A; gcongr; linarith
      _ = _ := by ring
  have hb' : exp (gapCost N q p / 10^10) ≤ 2*F^4 := by
    linarith only [mul_le_mul_of_nonneg_right htai (show 0 ≤ F^4 by positivity),
      mul_le_mul_of_nonneg_right low (exp_pos (gapCost N q p / 10^10)).le]
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,div_le_iff₀ (by norm_num)] at hb'
  change _ ≤ _ * log (2*F^4)
  linarith only [hb']

lemma toll_sum (hn : 2 ≤ N) (s : Finset ℕ)
    (hs : ∀ r ∈ s, 0 < r ∧ r ≤ N^3) :
    ∑ r ∈ s, toll N W r ≤ windowC*W^2 := by
  have hc : s.card ≤ N^3 := by
    have hi : s ⊆ Ico 1 (N^3+1) := fun r hr =>
      mem_Ico.mpr ⟨(hs r hr).1,Nat.lt_succ_of_le (hs r hr).2⟩
    simpa using card_le_card hi
  have ht : 3 ≤ windowC := by
    have hb : 1 ≤ bigC := by
      unfold bigC
      norm_num [Nat.factorial]
      linarith [Real.add_one_le_exp 1]
    have := cpos
    unfold windowC
    nlinarith [show 0 < C^3 by positivity]
  have h0 : 0 < N := by omega
  have he : ∑ r ∈ s, W^2/(r:ℝ)^2 ≤ W^2*2 := by
    simpa only [← mul_div_assoc,mul_one] using
      (show ∑ i ∈ s, W^2*(1/(i:ℝ)^2) ≤ W^2*2 by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (inv_sum s (fun i hi => (hs i hi).1)) (sq_nonneg W))
  unfold toll
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have h1 : (s.card:ℝ)*(W^2/(N:ℝ)^3) ≤ W^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (sq_nonneg W)
  linarith only [h1,he,mul_le_mul_of_nonneg_right ht (sq_nonneg W)]

end Delay

