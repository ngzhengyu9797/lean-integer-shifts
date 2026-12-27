import RootActive
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}


def close (q A p B : ℕ) (x w : ℝ) (s : State) :=
  0 < diff q A p B s ∧ |dev q A x s| ≤ w

lemma cut (hq : A ≤ q) (hx : x ∈ Set.Icc (0:ℝ) 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hc : v*w = 8*J) (hd : 4*A*x*v^2 ≤ J) :
    avg (active q A) x (fun s => ind (0 < diff q A p B s)) ≤
      avg (active q A) x (fun s => ind (close q A p B x w s)) + 2*exp (-7*J) := by
  let f (v : ℝ) (s : State) := exp (v*dev q A x s)
  have h (u : ℝ) (hu : |u| ≤ 1) (he : u^2=v^2) :
      exp (-(v*w))*avg (active q A) x (f u) ≤ exp (-7*J) := by
    apply (mul_le_mul_of_nonneg_left (centered hq hx hu) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp,he]; linarith
  have hh := h v (by rwa [abs_of_nonneg hv]) rfl
  have hl := h (-v) (by rwa [abs_neg,abs_of_nonneg hv]) (neg_sq v)
  rw [two_mul]
  apply le_trans _ (add_le_add le_rfl (add_le_add hh hl))
  rw [← scale,← scale,← plus,← plus]
  apply mono hx
  intro s _
  have hu : 0 < exp (-(v*w)) * f v s := mul_pos (exp_pos _) (exp_pos _)
  have hd' : 0 < exp (-(v*w)) * f (-v) s := mul_pos (exp_pos _) (exp_pos _)
  apply ind_le (add_nonneg (ind_nn _) (add_pos hu hd').le)
  intro hs
  by_cases hb : |dev q A x s| ≤ w
  · rw [show ind (close q A p B x w s) = 1 by simp [ind,close,hs,hb]]
    exact le_add_of_nonneg_right (add_pos hu hd').le
  apply le_trans _ (le_add_of_nonneg_left (ind_nn _))
  rcases lt_abs.mp (not_le.mp hb) with h'|h'
  · apply le_trans _ (le_add_of_nonneg_right hd'.le)
    unfold f; rw [← exp_add,one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left h'.le hv]
  apply le_trans _ (le_add_of_nonneg_left hu.le)
  unfold f; rw [← exp_add,one_le_exp_iff]
  linarith only [mul_le_mul_of_nonneg_left h'.le hv]

lemma stable (_hq : A ≤ q) (hm : q ≤ m) (he : m+B=q+A)
    (ht : T ⊆ Ico A q) :
    pairs m B (T ∪ S) = pairs m B S := by
  apply Subset.antisymm _ (increasing subset_union_right)
  intro i hi
  obtain ⟨hir,hl,hu⟩ := mem_filter.mp hi
  have := mem_range.mp hir
  apply mem_filter.mpr
  refine ⟨hir,(mem_union.mp hl).resolve_left ?_,(mem_union.mp hu).resolve_left ?_⟩ <;>
    intro h <;> have := mem_Ico.mp (ht h) <;> omega

lemma pass (hq : A ≤ q) (hp : q < p) (he : p+B=q+A)
    (hs : S ⊆ active q A) (ht : T ⊆ Ico A q)
    (hk : T.card=N-K q S) (hle : K q S ≤ N) (hz : 0 < diff q A p B S) :
    K q (T ∪ S) = N ∧ K p (T ∪ S) < N := by
  have hd := Disjoint.mono ht hs (parts q A).2
  have huv : T ∪ S ⊆ range (q+A) := (union_subset_union ht hs).trans (parts q A).1.le
  have hq' := residue_count (by omega : q ≤ q+A) (by omega) huv
  have hp' := residue_count (by omega : p ≤ q+A) (by omega) huv
  have hu := residue_count (by omega : q ≤ q+A) (by omega) (subset_union_right.trans huv)
  rw [show q+A-q=A by omega,stable hq le_rfl rfl ht,card_union_of_disjoint hd] at hq'
  rw [show q+A-p=B by omega,stable hq hp.le he ht,card_union_of_disjoint hd] at hp'
  rw [show q+A-q=A by omega] at hu
  have : (pairs q A S).card < (pairs p B S).card := by exact_mod_cast sub_pos.mp hz
  omega

def lagAt (N q p : ℕ) (s : State) := K q s = N ∧ K p s < N

lemma fill (hq : A ≤ q) (hp : q < p) (he : p+B=q+A)
    (hx : 0 < x) (hx' : x ≤ 1/2) (hn : 0 < N) (hn' : 2*N ≤ q-A)
    (hc : ((q-A:ℕ):ℝ)*x + A*hit x = N)
    (hu : (N:ℝ)/2 ≤ ((q-A:ℕ):ℝ)*x) (hw : w ≤ (N:ℝ)/4)
    (hs : S ⊆ active q A) (hz : close q A p B x w S) :
    exp (-(4*w^2/N)) ≤ (((q-A:ℕ):ℝ)+1)*
      avg (Ico A q) x (fun t => ind (lagAt N q p (t ∪ S))) := by
  have hN : (0:ℝ) < N := by positivity
  obtain ⟨h1,h2⟩ := abs_le.mp hz.2
  unfold dev at h1 h2
  have hk : K q S < N := by exact_mod_cast (show (K q S:ℝ) < N by linarith)
  have ha : 0 < N-K q S := by omega
  have hb : N-K q S < q-A := by omega
  have hu' : (N:ℝ)/4 ≤ ((q-A:ℕ):ℝ)*x*(1-x) := by nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (show bin (q-A) (N-K q S) x ≤
    avg (Ico A q) x (fun t => ind (lagAt N q p (t ∪ S))) from ?_) (by positivity))
  · apply le_trans _ (bin_floor ha hb hx (by linarith))
    rw [exp_le_exp,neg_le_neg_iff,Nat.cast_sub hk.le,
      div_le_div_iff₀ (by linarith) hN]
    have h3 : ((N:ℝ)-K q S - (q-A:ℕ)*x)^2 ≤ w^2 := by
      rw [show (N:ℝ)-K q S - (q-A:ℕ)*x = A*hit x - K q S by linarith]
      nlinarith [mul_nonneg (show 0 ≤ w+(A*hit x - K q S) by linarith)
        (show 0 ≤ w-(A*hit x - K q S) by linarith)]
    linarith only [mul_le_mul_of_nonneg_right h3 hN.le,mul_le_mul_of_nonneg_left hu' (sq_nonneg w)]
  have h := level_avg (Ico A q) x (N-K q S)
  rw [Nat.card_Ico] at h
  rw [← h]
  apply mono ⟨hx.le,by linarith⟩
  intro t ht
  exact ind_le (ind_nn _) fun he' => by
    have := pass hq hp he hs ht he' hk.le hz.1
    simp [lagAt,ind,this]

end Delay.Observation.RootLaw
