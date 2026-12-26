import Events
import Gap
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : Finset ℕ}

def C : ℝ := 500000
def unitCost (N : ℕ) (x r : ℝ) :=
  bigC * 64 * (1/x^10 + ((C*N)^3/x^7) * (1/r^2))

lemma cpos : 0 < C := by unfold C; norm_num
lemma bcpos : 0 < bigC := by unfold bigC; positivity

lemma core {a v n x z r : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (hn : 0 ≤ n)
    (hx : 0 < x) (hxz : x ≤ z) (hr : 1 ≤ r)
    (h : a*z^12 ≤ bigC*(1+v)^6) (hb : v^2*r ≤ C*n*z) :
    a*x^2 ≤ bigC*64*(1/x^10 + ((C*n)^3/x^7)*(1/r^2)) := by
  have hn' := cpos
  have h0 := bcpos
  have r0 : 0 < r := by linarith
  have hz : 0 < z := hx.trans_le hxz
  have hpart : (1+v)^6 ≤ 64*(1+v^6) := by
    by_cases h1 : v ≤ 1
    · have h2 : (1+v)^6 ≤ (2:ℝ)^6 := pow_le_pow_left₀ (by positivity) (by linarith) _
      linarith [show 0 ≤ v^6 by positivity]
    · have h2 : (1+v)^6 ≤ (2*v)^6 := pow_le_pow_left₀ (by positivity) (by linarith) _
      linarith
  have hpow : v^6*r^2 ≤ (C*n*z)^3 := by
    have h1 := pow_le_pow_left₀ (by positivity) hb 3
    have h2 : r^2 ≤ r^3 := by nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr)]
    linarith only [h1,mul_le_mul_of_nonneg_left h2 (show 0 ≤ v^6 by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxz 2) ha)
  have h3 : a*z^2 ≤ bigC*64*((1+v^6)/z^10) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [h,mul_le_mul_of_nonneg_left hpart h0.le]
  apply h3.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_div]
  apply add_le_add
  · gcongr
  · calc
      _ ≤ (C*n)^3/z^7 * (1/r^2) := by field_simp; linarith only [hpow]
      _ ≤ _ := by gcongr

lemma unit_bound (hp : 0<p) (hh : p ≤ H) (ht : t ≤ 2*N)
    (hr : 0 < r) {x z : ℝ} (hx : 0 < x) (hxz : x ≤ z)
    (hg : ((N:ℝ)/p)^2 * (N*r) /6400 ≤ z)
    {A : State → Prop} (h : ∀ s, A s → z ≤ |(K p s:ℝ) - mu H p t|) :
    P H t A*x^2 ≤ unitCost N x r := by
  have d := deviation hp hh z (hx.trans_le hxz) h
  apply core (P_nn H t A) (by positivity) (by positivity) hx hxz
    (by exact_mod_cast hr : (1:ℝ) ≤ r) d
  have he : (t:ℝ) ≤ 2*N := by exact_mod_cast ht
  have h1 : ((t:ℝ)^2*(2/p))^2*(r:ℝ) ≤ ((2*(N:ℝ))^2*(2/p))^2*(r:ℝ) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) (by positivity)) _) (by positivity)
  apply h1.trans
  unfold C
  have h2 := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) N)
  rw [div_pow] at h2
  rw [mul_div_assoc] at h2
  apply le_trans _ (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 500000) |>.trans
    (le_of_eq (by ring : (500000:ℝ)*(N*z) = 500000*N*z)))
  field_simp
  nlinarith [show (0:ℝ) ≤ (N:ℝ)^4*r by positivity]

def price (N : ℕ) (x : ℝ) :=
  bigC*64*((N:ℝ)^4/x^10 + ((C*N)^3/x^7)*2)
lemma unit_sum {s : Finset ℕ} (hs : ∀ i ∈ s, 0 < i ∧ i ≤ N^4) {x : ℝ} (hx : 0 < x) :
    ∑ i ∈ s, unitCost N x i ≤ price N x := by
  have hc : s.card ≤ N^4 := by
    have h : s ⊆ Ico 1 (N^4+1) := fun i hi =>
      mem_Ico.mpr ⟨(hs i hi).1,Nat.lt_succ_of_le (hs i hi).2⟩
    simpa using card_le_card h
  have h1 := cpos
  have h2 := bcpos
  unfold unitCost price
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  · exact mul_le_mul_of_nonneg_left (inv_sum s (fun i hi => (hs i hi).1)) (by positivity)

def barrier (N q : ℕ) := ((N:ℝ)/q)^2 * N /6400

lemma gap_base (hn : 2 ≤ N) (hq : 2*N ≤ q) (hh : q+2*N ≤ H)
    (ht : N ≤ t) (ht' : t ≤ 2*N) :
    2*barrier N q ≤ mu H (q+2*N) t - mu H q t := by
  apply le_trans _ (mu_gap hn hq (by omega : q ≤ q+2*N) hh ht ht')
  have hq0 : 0<q := by omega
  have hd : (N:ℝ)/(2*q) ≤ (N:ℝ)/(q+2*N) := by
    have h : 2*(N:ℝ) ≤ q := by exact_mod_cast hq
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  unfold barrier
  push_cast
  rw [add_sub_cancel_left]
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) (Nat.cast_nonneg (α:=ℝ) N)
  rw [show ((N:ℝ)/(2*q))^2 = ((N:ℝ)/q)^2/4 by ring] at this
  linarith only [this]

lemma gap_late (hn : 2 ≤ N) (hq : 2*N ≤ q) (hr : 0 < r) (he : p=q+2*N*r) (hh : p ≤ H)
    (ht : N ≤ t) (ht' : t ≤ 2*N) (hl : (N:ℝ)-mu H q t ≤ barrier N q) :
    |mu H q t-N| ≤ mu H p t-N ∧
    ((N:ℝ)/p)^2*(N*r)/6400 ≤ mu H p t-N := by
  have hp : q+2*N ≤ p := by nlinarith
  have h1 := gap_base hn hq (hp.trans hh) ht ht'
  have h2 := mu_gap hn (by omega : 2*N ≤ q+2*N) hp hh ht ht'
  have h3 : (↑(q+2*N):ℝ) ≤ p := by exact_mod_cast hp
  have h4 := mul_nonneg (sub_nonneg.mpr h3) (sq_nonneg ((N:ℝ)/p))
  have h5 := mu_gap hn hq (by omega : q ≤ p) hh ht ht'
  have h6 : (p:ℝ)-q=2*N*r := by rw [he]; push_cast; ring
  rw [h6] at h5
  have hb : 0 ≤ barrier N q := by unfold barrier; positivity
  have hg : 0 ≤ ((N:ℝ)/p)^2*(N*r) := by positivity
  constructor
  · apply abs_le.mpr; constructor <;> linarith
  · linarith

end Delay
