import Detect
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r k : ℕ} {S : State}
variable {L W D A B x y z v a : ℝ}


variable {F Q : ℝ} {d : ℕ}
def maxSize (D : ℝ) := sizeC D*D^2
def bandSize (D : ℝ) := 12800*detectC D*(maxSize D)^2

lemma max_one (hd : 1 ≤ D) : 1 ≤ maxSize D :=
  one_le_mul_of_one_le_of_one_le (size_one D) (one_le_pow₀ hd)

lemma band_large (hd : 1 ≤ D) :
    1 ≤ bandSize D ∧ maxSize D ≤ bandSize D ∧ 12800*detectC D ≤ bandSize D := by
  have ht := detect_one hd
  have hm := max_one hd
  have hx : maxSize D ≤ (maxSize D)^2 := by nlinarith
  unfold bandSize
  constructor
  · exact one_le_mul_of_one_le_of_one_le (by linarith) (hm.trans hx)
  constructor
  · nlinarith only [hx,mul_le_mul_of_nonneg_right (show 1 ≤ 12800*detectC D by linarith)
      (sq_nonneg (maxSize D))]
  · exact le_mul_of_one_le_right (by linarith) (hm.trans hx)

def edge (N q p : ℕ) (z : ℝ) : Prop :=
  min ((p:ℝ)-q) q * (N:ℝ)^2 ≤ 12800*z*q^2

lemma edge_of_gap (hn : 2 ≤ N) (hq : 2*N ≤ q) (hp : q ≤ p) (hh : p ≤ H)
    (ht : N ≤ t) (ht' : t ≤ 2*N) (hz : mu H p t - mu H q t ≤ 2*z) :
    edge N q p z := by
  let m := min p (2*q)
  have h1 : q ≤ m := by unfold m; omega
  have h2 : m ≤ p := min_le_left _ _
  have h3 := mu_gap hn hq h1 (h2.trans hh) ht ht'
  have h4 := mu_gap hn (hq.trans h1) h2 hh ht ht'
  have h5 : (m:ℝ) ≤ p := by exact_mod_cast h2
  have h6 : (m:ℝ) ≤ 2*q := by exact_mod_cast (show m ≤ 2*q from min_le_right _ _)
  have h7 : (q:ℝ) ≤ m := by exact_mod_cast h1
  have hm : 0 < m := by omega
  have e : min ((p:ℝ)-q) q = (m:ℝ)-q := by
    unfold m; push_cast; rw [← min_sub_sub_right,show 2*(q:ℝ)-q = q by ring]
  unfold edge
  rw [e]
  have he := mul_nonneg (sub_nonneg.mpr h5) (sq_nonneg ((N:ℝ)/p))
  have hs : ((m:ℝ)-q)*((N:ℝ)/m)^2 ≤ 3200*z := by linarith only [h3,h4,hz,he]
  have hz0 : 0 ≤ z := by nlinarith only [hs,mul_nonneg (sub_nonneg.mpr h7) (sq_nonneg ((N:ℝ)/m))]
  field_simp at hs
  linarith only [hs,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) m) h6 2) hz0]

lemma geometry (hd : 1 ≤ D) (hw : 1 ≤ W) (hL : L = D*W) (hn : (N:ℝ) = L^3)
    (hl : (bandSize D)^2 < L)
    (hq : 2*N ≤ q) (hp : q+2*N ≤ p) (hqd : q ≤ d)
    (hg : edge N q p z)
    (hz : z ≤ detectC D * W) (hu : W^2 ≤ sizeC D * ((N:ℝ)^2/d)) :
    Band N q p L (bandSize D) := by
  have hw0 : 0 < W := by linarith
  have hlw : W ≤ L := by rw [hL]; nlinarith
  have hl0 : 0 < L := by linarith
  have hn0 : (0:ℝ) < N := by rw [hn]; positivity
  have hq' : 2*(N:ℝ) ≤ q := by exact_mod_cast hq
  have hp' : (q:ℝ)+2*N ≤ p := by exact_mod_cast hp
  have hd' : (q:ℝ) ≤ d := by exact_mod_cast hqd
  have hd0 : (0:ℝ) < d := by linarith
  have hq0 : (0:ℝ) < q := by linarith
  obtain ⟨h1,h2,h3⟩ := band_large hd
  have h4 := detect_one hd
  have h5 := max_one hd
  have hqmax : (q:ℝ) ≤ maxSize D * L^4 := by
    apply hd'.trans
    rw [← mul_div_assoc,le_div_iff₀ hd0,hn] at hu
    apply le_of_mul_le_mul_left _ (show 0 < W^2 by positivity)
    apply le_trans hu
    unfold maxSize; rw [hL]; exact le_of_eq (by ring)
  have hx : min ((p:ℝ)-q) q * (N:ℝ)^2 ≤ 12800*detectC D*L*q^2 := by
    apply le_trans hg
    have he := hz.trans (mul_le_mul_of_nonneg_left hlw (by linarith))
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (q:ℝ))]
  have hlo : L^4 ≤ bandSize D*q := by
    have he : (N:ℝ) ≤ min ((p:ℝ)-q) q := le_min (by linarith) (by linarith)
    have ht := (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans hx
    rw [hn] at ht
    have hv : L^8 ≤ 12800*detectC D*q^2 := by
      apply le_of_mul_le_mul_left _ hl0
      linarith only [ht]
    have hf : 12800*detectC D ≤ (bandSize D)^2 := by nlinarith
    nlinarith only [hv,mul_le_mul_of_nonneg_right hf (sq_nonneg (q:ℝ)),
      show 0 < bandSize D*q by positivity]
  have hgap : min ((p:ℝ)-q) q ≤ bandSize D*N := by
    apply le_of_mul_le_mul_right _ (pow_pos hn0 2)
    apply hx.trans
    rw [hn,bandSize]
    have h := pow_le_pow_left₀ hq0.le hqmax 2
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 12800*detectC D*L by positivity)]
  have hlt : bandSize D*N < q := by
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ bandSize D)
    rw [hn]
    linarith only [mul_lt_mul_of_pos_right hl (pow_pos hl0 3),hlo]
  exact ⟨hlo,hqmax.trans (mul_le_mul_of_nonneg_right h2 (by positivity)),
    by rcases min_le_iff.mp hgap with h|h <;> linarith⟩

end Delay

