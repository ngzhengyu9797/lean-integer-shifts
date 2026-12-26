import Geometry
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
open Real
variable {H N p q t r k d : ℕ}
variable {L W D F x y z a : ℝ}

/-- Squared separation in units of the occupancy variance. -/
def gapCost (N q p : ℕ) := (((p:ℝ)-q)/q)^2 * ((N:ℝ)^2/q)

def Qualified (N q p : ℕ) (L F : ℝ) :=
  Band N q p L F ∧ gapCost N q p ≤ 10^10 * log (2*F^4)

lemma gap_mono (N : ℕ) (h : q ≤ p) (h' : p ≤ d) :
    gapCost N q p ≤ gapCost N q d := by
  have : (q:ℝ) ≤ p := by exact_mod_cast h
  unfold gapCost
  gcongr
  exact div_nonneg (sub_nonneg.mpr this) (by positivity)

lemma exp_deviation (hd : 0 < d) (hh : d ≤ H) (ha : 0 ≤ a) (ha' : a ≤ 1)
    {A : State → Prop} (he : ∀ s, A s → z ≤ |(K d s:ℝ) - mu H d t|) :
    P H t A * exp (a*z) ≤ 2 * exp (a^2*((t:ℝ)^2*(2/d))) := by
  let F := fun (b : ℝ) (s : State) => exp (-(b*mu H d t))*exp (b*K d s)
  have hb : |a| ≤ 1 := by rwa [abs_of_nonneg ha]
  have bd (b : ℝ) (h : |b| ≤ 1) (e : b^2 = a^2) :
      E H t ∅ (F b) ≤ exp (a^2*((t:ℝ)^2*(2/d))) := by
    unfold F
    rw [E_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (mgf (S:=∅) (t:=t) hd hh b h t (by simp))
      (exp_pos _).le)
    rw [← exp_add,exp_le_exp,score_empty,e]
    exact le_of_eq (by ring)
  rw [mul_comm,P,← E_mul]
  apply le_trans _ (show E H t ∅ (fun s => F a s + F (-a) s) ≤ 2 * exp (a^2*((t:ℝ)^2*(2/d))) by
    rw [E_add]
    linarith [bd a hb rfl,bd (-a) (by simpa using hb) (by ring)])
  apply E_mono
  intro s
  by_cases hs : A s
  · simp only [ind,if_pos hs,mul_one,F,← exp_add]
    rcases le_abs.mp (he s hs) with h|h
    · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      rw [exp_le_exp]; linarith [mul_le_mul_of_nonneg_left h ha]
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [exp_le_exp]; linarith [mul_le_mul_of_nonneg_left h ha]
  · simp only [ind,if_neg hs,mul_zero,F]; positivity

lemma gap_tail (hq : 0 < q) (hqd : q ≤ d) (hh : d ≤ H) (ht : t ≤ 2*N)
    (hp : q ≤ p) (hp' : (p:ℝ)-q ≤ q) (hed : edge N q p z)
    {A : State → Prop} (he : ∀ s, A s → z ≤ |(K d s:ℝ) - mu H d t|) :
    P H t A * exp (gapCost N q p / 10^10) ≤ 2 := by
  let u := ((p:ℝ)-q)/q
  let V := (N:ℝ)^2/q
  have hq' : (0:ℝ) < q := by positivity
  have hd := hq.trans_le hqd
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hp)) hq'.le
  have hu1 : u ≤ 1 := (div_le_one hq').mpr hp'
  have h1 : u*V ≤ 12800*z := by
    unfold edge at hed
    rw [min_eq_left hp'] at hed
    unfold u V
    field_simp
    linarith only [hed]
  have h2 : (t:ℝ)^2*(2/d) ≤ 8*V := by
    have ht' : (t:ℝ) ≤ 2*N := by exact_mod_cast ht
    calc
      _ ≤ (2*(N:ℝ))^2*(2/q) := by gcongr
      _ = _ := by unfold V; ring
  let b := u/256000
  let v := b^2*((t:ℝ)^2*(2/d))
  have h3 : gapCost N q p / 10^10 + v ≤ b*z := by
    change u^2*V / 10^10 + _ ≤ _
    unfold v b
    linarith only [mul_le_mul_of_nonneg_left h1 hu,
      mul_le_mul_of_nonneg_left h2 (sq_nonneg u),
      mul_nonneg (sq_nonneg u) (show 0 ≤ V by unfold V; positivity)]
  apply le_of_mul_le_mul_right _ (exp_pos v)
  rw [mul_assoc,← exp_add]
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h3) (P_nn _ _ _)).trans
    (exp_deviation hd hh (by unfold b; positivity) (by unfold b; linarith) he)

end Delay
