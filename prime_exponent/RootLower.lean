import RootFill
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}


def loss (M ε : ℝ) := (1+32*M*ε+4*ε^2)*(1+ε)^2

lemma quota_lower (hq : A ≤ q) (hp : q < p) (he : p+B=q+A)
    (hx : 0 < x) (hx' : x ≤ 1/2) (hn : 0 < N) (hn' : 2*N ≤ q-A)
    (hc : ((q-A:ℕ):ℝ)*x + A*hit x = N)
    (hu : (N:ℝ)/2 ≤ ((q-A:ℕ):ℝ)*x)
    (hb : 0 < B) (ha : B < A) (hm : base A B ≤ M) (hε : 0 < ε)
    (hε' : ε ≤ 1) (hsmall : 32*M*ε ≤ 1) (hs : 1000*M^2*x ≤ ε^2)
    (hs' : 512*A*x ≤ ε^2*N) (hj : 1 ≤ cost A B x)
    (hl : 2 ≤ ε^2/(4*M)*cost A B x) :
    exp (-(1+32*M*ε+4*ε^2)*cost A B x) ≤ 2*(((q-A:ℕ):ℝ)+1)*
      avg (range (q+A)) x (fun s => ind (lagAt N q p s)) := by
  have hc1 := active_cover (q:=q) (A:=A) le_rfl rfl
  have hc2 := active_cover hp.le he
  have hx1 : x ≤ 1 := by linarith
  have hw := win hx hx1 hm hε hε' hs hc1 hc2 hq hp hb ha hl
  have hN : (0:ℝ) < N := by positivity
  have hu' : cost A B x ≤ A*x := by
    have h1 := sqrt_le_sqrt (show (B:ℝ) ≤ A by exact_mod_cast ha.le)
    have h2 : profile A B ≤ A := by
      unfold profile
      exact (pow_le_pow_left₀ (sub_nonneg.mpr h1) (sub_le_self _ (sqrt_nonneg _)) 2).trans_eq
        (sq_sqrt (by positivity))
    rw [cost,mul_comm]
    exact mul_le_mul h2 (by nlinarith) (sq_nonneg _) (by positivity)
  obtain ⟨v,w,hv,hv',hvw,hd,hwh,he'⟩ := cutoff hN (by linarith : 0 < cost A B x) hε hε' hx hu' hs'
  have ht := trim hj hsmall hw (cut hq ⟨hx.le,hx1⟩ hv hv' hvw hd)
  have hf := join hq hp he hx hx' hn hn' hc hu hwh
  rw [show 4*w^2/N=4*(w^2/N) by ring,he'] at hf
  rw [show -(1+32*M*ε+4*ε^2)*cost A B x =
    -(4*(ε^2*cost A B x)) + -(1+32*M*ε)*cost A B x by ring,exp_add]
  linarith only [mul_le_mul_of_nonneg_left ht (exp_pos (-(4*(ε^2*cost A B x)))).le,hf]

lemma center (hH : 0 < (H:ℝ)) (hn : 0 < (N:ℝ)) (hN : 4*(N:ℝ) ≤ H)
    (ha : 4*(A:ℝ) ≤ H) :
    ∃ x : ℝ, (N:ℝ)/H ≤ x ∧ x ≤ 2*N/H ∧ H*x-A*x^2=N := by
  let f (t : ℝ) := H*t-A*t^2
  have hl : (N:ℝ)/H ≤ 2*N/H := div_le_div_of_nonneg_right (by linarith) hH.le
  have hh : 2*(N:ℝ)/H ≤ 1 := (div_le_one hH).mpr (by linarith)
  have hx : 0 ≤ 2*(N:ℝ)/H := by positivity
  have h1 : f ((N:ℝ)/H) ≤ N := by
    unfold f; rw [mul_div_cancel₀ _ hH.ne']; exact sub_le_self _ (by positivity)
  have h2 : (N:ℝ) ≤ f (2*N/H) := by
    have he := mul_le_mul (show (A:ℝ) ≤ H/2 by linarith)
      (show (2*(N:ℝ)/H)^2 ≤ 2*N/H by nlinarith) (sq_nonneg _) (by positivity)
    unfold f
    rw [mul_div_cancel₀ _ hH.ne']
    rw [show (H:ℝ)/2*(2*N/H)=N by field_simp] at he
    linarith
  obtain ⟨x,hx',he⟩ := intermediate_value_Icc hl
    (show Continuous f by unfold f; fun_prop).continuousOn (show (N:ℝ) ∈ Set.Icc _ _ from ⟨h1,h2⟩)
  exact ⟨x,hx'.1,hx'.2,he⟩

end Delay.Observation.RootLaw
