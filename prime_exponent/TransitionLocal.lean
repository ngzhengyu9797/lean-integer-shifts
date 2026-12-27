import TransitionMoment
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Transition

/- Bound one competitor by an exponential moment, retaining the dependence of the two counts. -/
open Endpoint SharpSum
variable {H N p q t d j x y r m k : ℕ} {S F : State} {a L : ℕ → ℕ} {b : ℝ}


def negCost (N H : ℕ) (b : ℝ) := (1-exp (-b))*lo N H ^ 2
def posCost (N q : ℕ) (b : ℝ) := (exp b-1)*cap N q ^ 2

lemma negative_bound (hb : 0 ≤ b) (hn : 4 ≤ N) (hq : 0 < q)
    (hd : d ≤ q) (hh : q+d ≤ H) :
    moment H t N q d m 0 b ≤ exp (-((d:ℝ)*negCost N H b)) := by
  induction d with
  | zero =>
    have hH : 0 < H := by omega
    simp only [moment,mass,empty_subset,if_true,Nat.cast_zero,zero_mul,neg_zero,exp_zero]
    apply le_trans _ (E_const (t:=t) (S:=∅) hH 1).le
    apply E_mono
    intro s
    simp [weight,pairs]
    split <;> norm_num
  | succ j ih =>
    have ht := ih (by omega) (by omega)
    have hp := negative_pair (t:=t) (m:=m) hb (by omega : j < q) (by omega : q+j < H) hn
    have he := mul_le_mul_of_nonpos_left hp
      (show exp (-b)-1 ≤ 0 from sub_nonpos.mpr (exp_le_one_iff.mpr (by linarith)))
    rw [negative_step,Nat.cast_succ,add_mul,one_mul,neg_add,exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right ht (exp_pos _).le)
    have ha := mul_le_mul_of_nonneg_left (add_one_le_exp (-negCost N H b))
      (show 0 ≤ moment H t N q j m 0 b from mass_nn nonneg)
    unfold negCost at *
    linarith only [ha,he]

lemma joint_bound (hb : 0 ≤ b) (hn : 4 ≤ N) (hq : 0 < q)
    (hd : 2*d ≤ q) (hh : q+d = H) (hm : q ≤ m) (hj : m+j ≤ H) :
    moment H t N q d m j b ≤ exp (-((d:ℝ)*negCost N H b)+(j:ℝ)*posCost N q b) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact negative_bound hb hn hq (by omega) hh.le
  | succ j ih =>
    have ht := ih (by omega)
    have hp := positive_pair (t:=t) (N:=N) hb hq (by omega) hd hm (by omega : j < d)
      (by omega : m+j < H)
    have he := mul_le_mul_of_nonneg_left hp
      (sub_nonneg.mpr (one_le_exp_iff.mpr hb))
    rw [positive_step,Nat.cast_succ,add_mul,one_mul,← add_assoc,exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right ht (exp_pos _).le)
    have ha := mul_le_mul_of_nonneg_left (add_one_le_exp (posCost N q b))
      (show 0 ≤ moment H t N q d m j b from mass_nn nonneg)
    unfold posCost at *
    linarith only [ha,he]

lemma contest (hb : 0 ≤ b) (hH : H ≤ 2*q) (hq : q ≤ m) (hm : m ≤ H) :
    P H t (fun s => N ≤ K q s ∧ K m s < N) ≤ moment H t N q (H-q) m (H-m) b := by
  simp only [P,moment,mass,empty_subset,if_true]
  apply supported (empty_subset _)
  intro s hs
  apply ind_le (nonneg s)
  rintro ⟨ha,hc⟩
  have h1 := residue_count (by omega : q ≤ H) hH hs
  have h2 := residue_count hm (by omega) hs
  have hsub : pairs m (H-m) s ⊆ res m s := by
    intro i hi
    obtain ⟨hir,hi',_⟩ := mem_filter.mp hi
    have := mem_range.mp hir
    exact mem_image.mpr ⟨i,hi',Nat.mod_eq_of_lt (by omega)⟩
  have h3 : (pairs m (H-m) s).card ≤ K m s := card_le_card hsub
  rw [weight,if_pos (by omega)]
  exact one_le_exp_iff.mpr (mul_nonneg hb (sub_nonneg.mpr (by exact_mod_cast
    (show (pairs q (H-q) s).card ≤ (pairs m (H-m) s).card by omega))))

theorem local_bound (hb : 0 ≤ b) (hn : 4 ≤ N) (hq : 0 < q)
    (hp : q < p) (hh : p ≤ H) (hd : 2*(H-q) ≤ q) :
    localBound H N q p (((H-q:ℕ):ℝ)*negCost N H b - ((H-p:ℕ):ℝ)*posCost N q b) := by
  intro t _ _ m hm
  obtain ⟨_,hpm,hmh⟩ := mem_filter.mp hm
  apply (contest hb (by omega : H ≤ 2*q) (by omega : q ≤ m) hmh).trans
  apply (joint_bound hb hn hq hd (by omega) (by omega : q ≤ m) (by omega : m+(H-m) ≤ H)).trans
  rw [neg_sub,sub_eq_add_neg,add_comm]
  apply exp_le_exp.mpr
  have hpos : 0 ≤ posCost N q b :=
    mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr hb)) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right
    (show ((H-m:ℕ):ℝ) ≤ (H-p:ℕ) by exact_mod_cast (show H-m ≤ H-p by omega)) hpos]

end Delay.Observation.Transition
