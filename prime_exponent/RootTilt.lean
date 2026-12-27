import RootCost
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}


lemma tilt_split (hz : 1 < z) (hm : z ≤ M) (he : 0 < ε) (he' : ε ≤ 1)
    (J u : ℝ) :
    exp (log (move z ε)*u) ≤ exp (log z*u) +
      exp (-(4*ε^2*J))*exp (log (move z (2*ε))*u) +
      exp (32*M*ε*J)*ind (0 < u) := by
  let w := move z ε
  let v := move z (2*ε)
  have hw : z ≤ w := by unfold w move; nlinarith
  have hv : w ≤ v := by unfold w v move; nlinarith
  have hv0 : 0 < v := by linarith
  have hw0 : 0 < w := by linarith
  by_cases h : 0 < u
  · simp only [ind,if_pos h,mul_one]
    by_cases ht : log w*u ≤ 32*M*ε*J
    · exact (exp_le_exp.mpr ht).trans (le_add_of_nonneg_left (by positivity))
    have hb : ε*log w ≤ 8*M*(log v-log w) := by
      have h1 := log_le_sub_one_of_pos (div_pos hw0 hv0)
      rw [log_div hw0.ne' hv0.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 hv0.le
      rw [sub_mul,sub_mul,div_mul_cancel₀ _ hv0.ne'] at h2
      have h3 : v ≤ 3*M := by unfold v move; nlinarith
      have h4 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr (log_le_log hw0 hv))
      have h5 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hw0) he.le
      have h6 : w-1 ≤ 2*(z-1) := by unfold w move; nlinarith
      have h7 : v-w = ε*(z-1) := by unfold w v move; ring
      linarith only [h2,h4,h5,h7,mul_le_mul_of_nonneg_left h6 he.le,
        mul_nonneg (show 0 ≤ M by linarith) (sub_nonneg.mpr (log_le_log hw0 hv))]
    apply le_trans _ (le_add_of_nonneg_right (exp_pos _).le)
    apply le_trans _ (le_add_of_nonneg_left (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    change log w*u ≤ _ + log v*u
    apply le_of_mul_le_mul_left _ (show 0 < 8*M by linarith)
    linarith only [mul_le_mul_of_nonneg_right hb h.le,
      mul_le_mul_of_nonneg_left (not_le.mp ht).le he.le]
  simp only [ind,if_neg h,mul_zero,add_zero]
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_right (log_le_log (by linarith) hw) (not_lt.mp h))

lemma win (hx : 0 < x) (hx' : x ≤ 1) (hm : base A B ≤ M) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : 1000*M^2*x ≤ ε^2) (h1 : cover U q A) (h2 : cover U p B)
    (hq : A ≤ q) (hp : q < p) (hb : 0 < B) (ha : B < A)
    (hl : 2 ≤ ε^2/(4*M)*cost A B x) :
    exp (-(1+32*M*ε)*cost A B x) ≤ avg U x (fun s => ind (0 < diff q A p B s)) := by
  let z := base A B
  let J := cost A B x
  have hz : 1 < z := base_gt hb ha
  have hj : 0 ≤ J := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h0 := mg_upper ⟨hx.le,hx'⟩ hz.le h1 h2 hq hp ha.le
  have hzero : exponent A B x z = -J := by simpa [move] using effect hb ha (le_refl (0:ℝ)) x
  rw [hzero] at h0
  have hv : 1 ≤ move z (2*ε) := by unfold move; nlinarith
  have h3 := mg_upper ⟨hx.le,hx'⟩ hv h1 h2 hq hp ha.le
  rw [effect hb ha (by positivity : 0 ≤ 2*ε)] at h3
  have h4 : exp (-(4*ε^2*J))*mg U x q A p B (move z (2*ε)) ≤ exp (-J) := by
    apply (mul_le_mul_of_nonneg_left h3 (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    have h5 := div_le_self (show 0 ≤ (2*ε)^2*J by positivity) hv
    change _ + (-J + (2*ε)^2*J/move z (2*ε)) ≤ -J
    linarith only [h5]
  have ht : mg U x q A p B (move z ε) ≤ mg U x q A p B z +
      exp (-(4*ε^2*J))*mg U x q A p B (move z (2*ε)) +
      exp (32*M*ε*J)*avg U x (fun s => ind (0 < diff q A p B s)) := by
    unfold mg
    rw [← scale,← scale,← plus,← plus]
    exact mono ⟨hx.le,hx'⟩ fun s _ => tilt_split hz hm he he' J _
  have hlo := moved_lower hx hz hm he he' hs h1 h2 hq hp hb ha
  have h6 : 3*exp (-J) ≤ mg U x q A p B (move z ε) := by
    apply le_trans _ hlo
    rw [exp_add,mul_comm 3]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [hl,add_one_le_exp (ε^2/(4*M)*cost A B x)]) (exp_pos _).le
  apply le_of_mul_le_mul_left _ (exp_pos (32*M*ε*J))
  change exp (32*M*ε*J)*exp (-(1+32*M*ε)*J) ≤ _
  rw [← exp_add,show 32*M*ε*J + -(1+32*M*ε)*J = -J by ring]
  linarith only [ht,h6,h4,h0]

end Delay.Observation.RootLaw
