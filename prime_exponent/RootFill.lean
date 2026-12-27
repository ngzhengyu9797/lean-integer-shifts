import RootQuota
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}


lemma linked (hn : 10^25 ≤ quota k) (hH : 4*quota k+2 ≤ H) (hq : H ≤ 2*leastPrime k)
    (hp : secondPrime k < H) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    avg (range H) x (fun s => ind (lagAt (quota k) (leastPrime k) (secondPrime k) s)) ≤
      2*primeMean k H := by
  have hk : 0 < k := by
    by_contra! h
    have : k=0 := by omega
    subst k; norm_num [quota] at hn
  have hs := (finite_and_limit hn (by omega : quota k ≤ H) (prime_admissible hk) 0).2.2.1
  have h1 := (second_spec k).2.1
  apply le_trans (draw_lower hn hH (fun _ _ => ind_nn _) _ hx)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ (hs.sum_le_tsum (range (4*quota k+2)) (fun _ _ => P_nn _ _ _))
    apply sum_le_sum
    intro t _
    apply P_mono
    rintro s ⟨ha,hb⟩
    exact ⟨ha.ge,fun h => (not_le.mpr hb) ((split_quota (second_spec k).1).ge.trans
      (h (secondPrime k)))⟩
  intro s hsub he
  have hh : lagAt (quota k) (leastPrime k) (secondPrime k) s := by
    by_contra hh; simp [ind,hh] at he
  obtain ⟨ha,hb⟩ := hh
  have hr := residue_count hp.le (by omega) hsub
  have hm : pairs (secondPrime k) (H-secondPrime k) s ⊆ res (secondPrime k) s := by
    intro i hi
    obtain ⟨hir,hi',_⟩ := mem_filter.mp hi
    have := mem_range.mp hir
    exact mem_image.mpr ⟨i,hi',Nat.mod_eq_of_lt (by omega)⟩
  have : (pairs (secondPrime k) (H-secondPrime k) s).card ≤ K (secondPrime k) s := card_le_card hm
  have := K_le (leastPrime k) s
  omega

lemma join (hq : A ≤ q) (hp : q < p) (he : p+B=q+A)
    (hx : 0 < x) (hx' : x ≤ 1/2) (hn : 0 < N) (hn' : 2*N ≤ q-A)
    (hc : ((q-A:ℕ):ℝ)*x + A*hit x = N)
    (hu : (N:ℝ)/2 ≤ ((q-A:ℕ):ℝ)*x) (hw : w ≤ (N:ℝ)/4) :
    exp (-(4*w^2/N))*avg (active q A) x (fun s => ind (close q A p B x w s)) ≤
    (((q-A:ℕ):ℝ)+1)*avg (range (q+A)) x (fun s => ind (lagAt N q p s)) := by
  rw [← (parts q A).1,combine (parts q A).2,← scale,← scale]
  apply mono ⟨hx.le,by linarith⟩
  intro s hs
  by_cases hz : close q A p B x w s
  · simpa only [ind,if_pos hz,mul_one] using
      fill hq hp he hx hx' hn hn' hc hu hw hs hz
  rw [show ind (close q A p B x w s) = 0 by simp [ind,hz],mul_zero]
  apply mul_nonneg (by positivity)
  rw [← const (Ico A q) x 0]
  exact mono ⟨hx.le,by linarith⟩ fun _ _ => ind_nn _

lemma cutoff (hN : 0 < (N:ℝ)) (hj : 0 < J) (he : 0 < ε) (he' : ε ≤ 1)
    (hx : 0 < x) (ha : J ≤ A*x) (hb : 512*A*x ≤ ε^2*N) :
    ∃ v w : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ v*w = 8*J ∧ 4*A*x*v^2 ≤ J ∧
      w ≤ (N:ℝ)/4 ∧ w^2/N=ε^2*J := by
  let s := √(J/N)
  have hs : 0 < s := by unfold s; positivity
  have hsq : s^2*N = J := by
    rw [show s^2=J/N from sq_sqrt (by positivity),div_mul_cancel₀ _ hN.ne']
  have hu : 8*s ≤ ε := by
    have ht : (8*s)^2 ≤ ε^2 := by
      apply le_of_mul_le_mul_right _ hN
      linarith only [ha,hb,hsq,hj]
    nlinarith
  refine ⟨8*s/ε,ε*s*N,by positivity,(div_le_one he).mpr hu,?_,?_,?_,?_⟩
  · field_simp
    linarith only [hsq]
  · rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),← hsq]
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg s),
      show 0 ≤ (A:ℝ)*x*s^2 by positivity]
  · rw [mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_right hu hN.le,
      mul_le_mul_of_nonneg_right he' (show 0 ≤ s*N by positivity)]
  rw [div_eq_iff hN.ne',← hsq]
  ring

lemma trim (hj : 1 ≤ J) (hm : 32*M*ε ≤ 1)
    (hw : exp (-(1+32*M*ε)*J) ≤ u) (hc : u ≤ v+2*exp (-7*J)) :
    exp (-(1+32*M*ε)*J) ≤ 2*v := by
  have he : 4*exp (-7*J) ≤ exp (-(1+32*M*ε)*J) := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (show 4 ≤ exp 3 by linarith [add_one_le_exp 3]) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    nlinarith
  linarith

end Delay.Observation.RootLaw
