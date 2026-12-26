import SummableTail
open Finset Real Filter
open scoped BigOperators Classical
noncomputable section
namespace Delay
variable {N H q p t k d m : ℕ} {R : ℕ → ℕ} {x y z g : ℝ}

structure Separated (N q m : ℕ) : Prop where
  large : 10^25 ≤ N
  first : 2*N ≤ q
  lo : q ≤ m
  hi : m ≤ 2*q
  sep : 8 * log (N:ℝ) ≤ gapCost N q m / 10^10

def speed (N q m : ℕ) := gapCost N q m / 10^10

namespace Separated
variable (c : Separated N q m)
include c

lemma big : 12 ≤ N := by have := c.large; omega
lemma qpos : 0 < q := by have := c.first; have := c.big; omega
lemma cap : (m:ℝ) - q ≤ q := by
  have : (m:ℝ) ≤ 2*q := by exact_mod_cast c.hi
  linarith

lemma high : 8 ≤ speed N q m := by
  have hn : (12:ℝ) ≤ N := by exact_mod_cast c.big
  have hl : 1 ≤ log (N:ℝ) := by
    rw [← exp_le_exp,exp_log (by linarith)]
    linarith [exp_one_lt_d9]
  exact le_trans (by linarith : (8:ℝ) ≤ 8*log (N:ℝ)) c.sep

lemma low : speed N q m ≤ (N:ℝ)/10^10 := by
  have hq := c.qpos
  have h1 : (q:ℝ) ≤ m := by exact_mod_cast c.lo
  have h2 : ((m:ℝ)-q)/q ≤ 1 := (div_le_one (by positivity)).mpr c.cap
  have h3 : 0 ≤ ((m:ℝ)-q)/q := div_nonneg (by linarith) (by positivity)
  have h4 : (N:ℝ) ≤ q := by exact_mod_cast (show N ≤ q by have := c.first; omega)
  unfold speed gapCost
  gcongr
  apply le_trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ h3 h2))
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α:=ℝ) N]

lemma edge_large (h : edge N q m z) : 6 ≤ z := by
  have hq := c.qpos
  have h1 : (q:ℝ) ≤ m := by exact_mod_cast c.lo
  unfold edge at h
  rw [min_eq_left c.cap] at h
  have h2 : gapCost N q m ≤ 12800*z := by
    unfold gapCost
    field_simp
    have h3 := mul_le_mul_of_nonneg_right c.cap
      (mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (N:ℝ)))
    linarith only [h3,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) q)]
  have hh := c.high
  unfold speed at hh
  linarith

lemma dev (ht : t ≤ 2*N) (hd : q ≤ d) (hh : d ≤ H) (he : edge N q m z)
    {A : State → Prop} (ha : ∀ s, A s → z ≤ |(K d s:ℝ) - mu H d t|) :
    P H t A * exp (speed N q m) ≤ 2 :=
  gap_tail c.qpos hd hh ht c.lo c.cap he ha

lemma mean_gap (hh : m ≤ H) (ht : N ≤ t) (ht' : t ≤ 2*N) :
    edge N q m ((mu H m t - mu H q t)/2) :=
  edge_of_gap (by have := c.big; omega) c.first c.lo hh ht ht' (by linarith)

end Separated

end Delay
