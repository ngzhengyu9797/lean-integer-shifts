import RootLower
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}


theorem lower_delay (hn : 10^25 ≤ quota k) (hH : H = leastPrime k + A)
    (hp : H = secondPrime k+B) (hb : 0 < B) (ha : 4*A ≤ H)
    (hN : 8*quota k+4 ≤ H) (hm : base A B ≤ M)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hsmall : 32*M*ε ≤ 1)
    (hs : 2000*M^2*((quota k:ℝ)/H) ≤ ε^2)
    (hs' : 1024*((A:ℝ)/H) ≤ ε^2)
    (hj : 1 ≤ energy (quota k) H (leastPrime k) (secondPrime k))
    (hl : 2 ≤ ε^2/(4*M)*energy (quota k) H (leastPrime k) (secondPrime k)) :
    exp (-loss M ε * energy (quota k) H (leastPrime k) (secondPrime k)) ≤
      4*((H:ℝ)+1)*primeMean k H := by
  let N := quota k
  let q := leastPrime k
  let p := secondPrime k
  have hqp : q < p := (second_spec k).2.1
  have he : p+B=q+A := hp.symm.trans hH
  have heq : H=q+A := hH
  have hba : B < A := by omega
  have hM : 0 < M := lt_trans zero_lt_one ((base_gt hb hba).trans_le hm)
  have h0 : 0 < (H:ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hn0 : 0 < (N:ℝ) := by unfold N quota; positivity
  have ha' : 4*(A:ℝ) ≤ H := by exact_mod_cast ha
  have hn4 : 4*(N:ℝ) ≤ H := by exact_mod_cast (by unfold N; omega : 4*N ≤ H)
  obtain ⟨x,hx,hx',hc⟩ := center h0 hn0 hn4 ha'
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hx1 : x ≤ 1/2 := hx'.trans ((div_le_iff₀ h0).mpr (by linarith))
  have he' : ((q-A:ℕ):ℝ) = H-2*(A:ℝ) := by
    rw [Nat.cast_sub (by omega : A ≤ q),heq,Nat.cast_add]; ring
  have h1 : ((q-A:ℕ):ℝ)*x + A*hit x = N := by rw [he',hit]; linarith only [hc]
  have h2 : (N:ℝ)/2 ≤ ((q-A:ℕ):ℝ)*x := by
    rw [he']
    linarith only [mul_le_mul_of_nonneg_right ha' hx0.le,(div_le_iff₀ h0).mp hx]
  have h3 : 1000*M^2*x ≤ ε^2 := by
    apply (mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ 1000*M^2)).trans
    convert hs using 1
    unfold N; ring
  have h4 : 512*A*x ≤ ε^2*N := by
    apply (mul_le_mul_of_nonneg_left hx' (show 0 ≤ 512*(A:ℝ) by positivity)).trans
    convert mul_le_mul_of_nonneg_right hs' hn0.le using 1
    ring
  have h5 : x ≤ (1+ε)*(N/H:ℝ) := by
    have h6 : (A:ℝ)*x ≤ ε*N := by
      linarith only [h4,mul_le_mul_of_nonneg_right (show ε^2 ≤ ε by nlinarith) hn0.le,
        mul_pos hε hn0]
    rw [← mul_div_assoc,le_div_iff₀ h0]
    linarith only [hc,h6,mul_le_mul_of_nonneg_left
      (show x^2 ≤ x by nlinarith) (Nat.cast_nonneg (α:=ℝ) A)]
  have hid : energy (quota k) H (leastPrime k) (secondPrime k) = cost A B (N/H) := by
    rw [energy,show H-leastPrime k=A by omega,show H-secondPrime k=B by omega]; rfl
  have h6 : cost A B (N/H) ≤ cost A B x :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx 2) (sq_nonneg _)
  rw [hid] at hj hl ⊢
  have h7 := quota_lower (by omega : A ≤ q) hqp he hx0 hx1 (by unfold N quota; positivity : 0 < N)
    (by unfold N q; omega) h1 h2 hb hba hm hε hε' hsmall h3 h4 (hj.trans h6)
    (hl.trans (mul_le_mul_of_nonneg_left h6 (by positivity)))
  rw [← heq] at h7
  have h8 := linked hn (by omega : 4*quota k+2 ≤ H) (by omega) (by omega) ⟨hx0.le,by linarith⟩
  refine le_trans ?_ ((h7.trans (mul_le_mul_of_nonneg_left h8 (by positivity))).trans ?_)
  · apply exp_le_exp.mpr
    have ht : cost A B x ≤ (1+ε)^2 * cost A B (N/H) := by
      unfold cost; rw [← mul_assoc,← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0.le h5 2) (sq_nonneg _)
    rw [loss]
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 1+32*M*ε+4*ε^2 by positivity)]
  have hh : 0 ≤ primeMean k H := by
    have hu : 0 ≤ 2*primeMean k H := by
      apply le_trans _ h8
      rw [← const (range H) x 0]
      exact mono ⟨hx0.le,by linarith⟩ fun s _ => ind_nn _
    linarith
  linarith only [mul_le_mul_of_nonneg_right
    (show ((q-A:ℕ):ℝ) ≤ H by exact_mod_cast (by omega : q-A ≤ H)) hh]

end Delay.Observation.RootLaw
