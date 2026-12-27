import RootMoment
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}

def exponent (A B : ℕ) (x z : ℝ) := A * minus x z + B * add x z

lemma mg_upper (hx : x ∈ Set.Icc (0:ℝ) 1) (hz : 1 ≤ z)
    (h1 : cover U q A) (h2 : cover U p B) (hq : A ≤ q) (hp : q < p) (hb : B ≤ A) :
    mg U x q A p B z ≤ exp (exponent A B x z) := by
  have hz' : 0 < z := by linarith
  have ha : 0 ≤ add x z := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hz)
  induction B with
  | zero =>
    have hn : 0 ≤ 1+minus x z := by
      unfold minus
      nlinarith [hx.1,hx.2,mul_nonneg (sq_nonneg x) (show 0 ≤ 1/z by positivity)]
    rw [neg_exact h1 hq hz',exponent,Nat.cast_zero,zero_mul,add_zero,exp_nat_mul]
    exact pow_le_pow_left₀ hn ((add_comm _ _).le.trans (add_one_le_exp _)) _
  | succ j ih =>
    have hu := ih (fun i hi => h2 i (by omega)) (by omega)
    have ht := (force (U:=U) hx hz hq hp (by omega : j < A)).2
    obtain ⟨h3,h4⟩ := h2 j (by omega)
    have he : exponent A (j+1) x z = exponent A j x z + add x z := by
      unfold exponent; rw [Nat.cast_succ]; ring
    rw [pos_step h3 h4 (by omega) hz',he,exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right hu (exp_pos _).le)
    have ht' := mul_le_mul_of_nonneg_left (add_one_le_exp (add x z))
      (mg_nn (U:=U) (q:=q) (A:=A) (p:=p) (B:=j) (z:=z) hx)
    linarith only [ht',mul_le_mul_of_nonneg_left ht ha]

def energy (N H q p : ℕ) :=
  ((N:ℝ)/H)^2*profile ((H-q:ℕ):ℝ) ((H-p:ℕ):ℝ)

lemma range_cover (hm : m ≤ H) : cover (range H) m (H-m) :=
  fun i hi => ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩

lemma subset_upper (hq : q < p) (hp : p < H) (hh : H ≤ 2*q) (hm : p ≤ m) (hm' : m ≤ H)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hn : (N:ℝ)/H ≤ x) :
    avg (range H) x (fun s => ind (N ≤ K q s ∧ K m s < N)) ≤ exp (-energy N H q p) := by
  have h1 : 0 < ((H-p:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < H-p)
  have h2 : ((H-p:ℕ):ℝ) < (H-q:ℕ) := by exact_mod_cast (by omega : H-p < H-q)
  obtain ⟨z,hz,he⟩ := (best_tilt h1 h2).1
  refine le_trans ?_ ((mg_upper hx hz.le (range_cover (by omega : q ≤ H)) (range_cover hm')
    (by omega) (by omega) (by omega)).trans ?_)
  · apply mono hx
    intro s hs
    apply ind_le (exp_pos _).le
    rintro ⟨hu,hv⟩
    have := residue_count (by omega : q ≤ H) hh hs
    have := residue_count hm' (by omega) hs
    apply one_le_exp_iff.mpr
    exact mul_nonneg (log_nonneg hz.le) (sub_nonneg.mpr (by exact_mod_cast
      (show (pairs q (H-q) s).card ≤ (pairs m (H-m) s).card by omega)))
  apply exp_le_exp.mpr
  have ha := mul_le_mul_of_nonneg_right (show ((H-m:ℕ):ℝ) ≤ (H-p:ℕ) by
    exact_mod_cast (by omega : H-m ≤ H-p)) (show 0 ≤ add x z from
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hz.le))
  apply (add_le_add le_rfl ha).trans
  rw [energy]
  apply le_trans _ (neg_le_neg (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hn 2) (show 0 ≤ profile ((H-q:ℕ):ℝ) ((H-p:ℕ):ℝ)
      from sq_nonneg _)))
  rw [he,minus,add]
  exact le_of_eq (by ring)

lemma contest_upper (hn : 0 < N) (hN : 2*N < H) (hq : q < p) (hp : p < H)
    (hh : H ≤ 2*q) (hm : p ≤ m) (hm' : m ≤ H) (ht : t ≤ 2*N) :
    P H t (fun s => N ≤ K q s ∧ K m s < N) ≤
      ((H:ℝ)+1)^2 * exp (-energy N H q p) := by
  let f := fun s => ind (N ≤ K q s ∧ K m s < N)
  have hH : 0 < H := by omega
  have ht' : P H t (fun s => N ≤ K q s ∧ K m s < N) =
      E H t ∅ (fun s => if s.card ≤ 2*N then f s else 0) := by
    have aux (j) (s : State) (hs : s.card+j ≤ 2*N) :
        E H j s f = E H j s (fun u => if u.card ≤ 2*N then f u else 0) := by
      induction j generalizing s with
      | zero => simp [E,show s.card ≤ 2*N by omega]
      | succ j ih => exact av_congr fun i _ => ih _ (by have := card_insert_le i s; omega)
    exact aux _ _ (by simpa)
  rw [ht',decompose,sum_powerset,card_range]
  let c := ((H:ℝ)+1) * exp (-energy N H q p)
  apply (sum_le_card_nsmul _ _ c ?_).trans
  · rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,sq,mul_assoc]
  intro n _
  by_cases hb : N ≤ n ∧ n ≤ 2*N
  · let y : ℝ := (n:ℝ)/H
    have hy : y ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by unfold y; positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : n ≤ H))⟩
    have hu := subset_upper hq hp hh hm hm' hy
      (div_le_div_of_nonneg_right (by exact_mod_cast hb.1 : (N:ℝ) ≤ n) (by positivity))
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (H:ℝ)+1))
    rw [avg,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show powersetCard n (range H) ⊆
      (range H).powerset from fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1) ?_)
    · apply sum_le_sum
      intro s hs
      simp only [(mem_powersetCard.mp hs).2,hb.2,if_true,card_range,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (point_mode (hn.trans_le hb.1) (by omega : n < H) t) (ind_nn _)
    intro s _ _
    have := hy.1
    have := sub_nonneg.mpr hy.2
    exact mul_nonneg (by positivity) (mul_nonneg (by unfold prob; positivity) (ind_nn _))
  rw [sum_eq_zero]
  · unfold c; positivity
  intro s hs
  have := (mem_powersetCard.mp hs).2
  by_cases hu : s.card ≤ 2*N
  · have h : ¬N ≤ K q s := by have := K_le q s; omega
    simp [f,ind,h]
  simp [hu]

end Delay.Observation.RootLaw
