import RootTilt
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}

def active (q A : ℕ) := range A ∪ Ico q (q+A)
def hit (x : ℝ) := 2*x-x^2

lemma parts (q A : ℕ) :
    Ico A q ∪ active q A = range (q+A) ∧ Disjoint (Ico A q) (active q A) := by
  constructor
  · ext i
    simp only [active,mem_union,mem_Ico,mem_range]
    omega
  rw [disjoint_left]
  intro i hi hi'
  simp only [active,mem_union,mem_Ico,mem_range] at *
  omega

lemma active_cover (hp : q ≤ p) (he : p+B = q+A) : cover (active q A) p B := by
  intro i hi
  simp only [active,mem_union,mem_Ico,mem_range]
  omega

lemma res_active (hq : A ≤ q) (hs : S ⊆ active q A) : res q S ⊆ range A := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rcases mem_union.mp (hs hj) with h|h
  · rwa [Nat.mod_eq_of_lt ((mem_range.mp h).trans_le hq)]
  obtain ⟨hl,hu⟩ := mem_Ico.mp h
  rw [Nat.mod_eq_sub_mod hl,Nat.mod_eq_of_lt (by omega : j-q < q)]
  exact mem_range.mpr (by omega)

lemma active_step (hj : j < q) (x v : ℝ) :
    avg (active q (j+1)) x (fun s => exp (v*(K q s:ℝ))) =
      (1+hit x*(exp v-1))*avg (active q j) x (fun s => exp (v*(K q s:ℝ))) := by
  have he : active q (j+1) = insert j (insert (q+j) (active q j)) := by
    ext i; simp only [mem_insert,active,mem_Ico,mem_union,mem_range]; omega
  have h1 : j ∉ insert (q+j) (active q j) := by
    simp only [mem_insert,active,mem_Ico,mem_union,mem_range]; omega
  have h2 : q+j ∉ active q j := by simp [active]
  have ha (s : State) (hs : s ⊆ active q j) : j ∉ res q s :=
    fun h => (Nat.lt_irrefl j) (mem_range.mp (res_active hj.le hs h))
  have step' (s : State) (hs : s ⊆ active q j) (i : ℕ) (hi : i%q=j) :
      exp (v*(K q (insert i s):ℝ)) = exp v * exp (v*(K q s:ℝ)) := by
    rw [K,res,image_insert,hi,show s.image (fun i => i%q) = res q s from rfl,
      card_insert_of_notMem (ha s hs),Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm,exp_add]
    rfl
  have heq {f g : State → ℝ} (h : ∀ s, s ⊆ active q j → f s = g s) :
      avg (active q j) x f = avg (active q j) x g :=
    sum_congr rfl fun s hs => congrArg (_ * ·) (h s (mem_powerset.mp hs))
  have h3 (s : State) : K q (insert j (insert (q+j) s)) = K q (insert j s) := by
    simp [K,res,Nat.mod_eq_of_lt hj]
  rw [he,insert_avg h1,insert_avg h2,insert_avg h2]
  simp only [h3]
  rw [heq (fun s hs => step' s hs (q+j) (by simp [Nat.mod_eq_of_lt hj])),
    heq (fun s hs => step' s hs j (Nat.mod_eq_of_lt hj)),scale]
  unfold hit
  ring

lemma active_mgf (hq : A ≤ q) (x v : ℝ) :
    avg (active q A) x (fun s => exp (v*(K q s:ℝ))) = (1+hit x*(exp v-1))^A := by
  induction A with
  | zero => simp [active,avg,prob,K,res]
  | succ j ih => rw [active_step hq,ih (by omega),pow_succ,mul_comm]

def dev (q A : ℕ) (x : ℝ) (s : State) := (K q s:ℝ) - A*hit x

lemma centered (hq : A ≤ q) (hx : x ∈ Set.Icc (0:ℝ) 1) (hv : |v| ≤ 1) :
    avg (active q A) x (fun s => exp (v*dev q A x s)) ≤ exp (4*A*x*v^2) := by
  have hc : 0 ≤ hit x := by unfold hit; nlinarith [hx.1,hx.2]
  have hd : hit x ≤ 1 := by unfold hit; nlinarith [sq_nonneg (1-x)]
  have hf := exp_bound hv (n:=2) (by decide)
  norm_num [sum_range_succ,abs_sq] at hf
  have hb : exp v-1 ≤ v+2*v^2 := by linarith [le_abs_self (exp v-(1+v)),sq_nonneg v]
  have hn : 0 ≤ 1+hit x*(exp v-1) := by nlinarith [mul_nonneg hc (exp_pos v).le]
  have ht := add_one_le_exp (hit x*(exp v-1))
  have h (s : State) : exp (v*dev q A x s) = exp (-(v*(A*hit x)))*exp (v*(K q s:ℝ)) := by
    rw [dev,← exp_add]; congr 1; ring
  simp only [h]
  rw [scale,active_mgf hq]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn
    ((add_comm _ _).le.trans ht) A) (exp_pos _).le)
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  have he : hit x*(exp v-1) ≤ hit x*v+4*x*v^2 := by
    linarith only [mul_le_mul_of_nonneg_left hb hc,
      mul_le_mul_of_nonneg_right (show hit x ≤ 2*x by unfold hit; nlinarith) (sq_nonneg v)]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) A)]

end Delay.Observation.RootLaw
