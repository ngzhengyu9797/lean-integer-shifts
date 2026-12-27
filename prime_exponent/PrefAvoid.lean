import PrefScale
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Prefactor
open Endpoint SharpSum
variable {H N p q t m n d j k : ℕ} {S : State} {a : ℕ → ℕ} {A : State → Prop}
variable {x y z : ℕ} {F U : State} {b u v w : ℝ}


theorem avoidance (h : Room H N q d) (hn : 10^25 ≤ N) (hj : j < d) :
    exp (-slack H j) ≤ share H N (good N q j ∅)/saddle H N j ∧
    share H N (good N q j ∅)/saddle H N j ≤ exp (slack H j)/stay H N j := by
  have hh : 2*(N+1) ≤ H := by have := h.size; have := h.space; omega
  have hH : 0 < H := by omega
  have hp : 0 < hold H N := one_div_pos.mpr
    (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : N < H))))
  have ht := share_limit (A:=good N q j ∅) hn hh (fun _ ha => ha.1)
  have hl := level_limit hn hh
  have hs : 0 < saddle H N j := exp_pos _
  have hu := (stay_bounds h hj.le).1
  rw [le_div_iff₀ hs,div_le_div_iff₀ hs hu,mul_comm _ (stay H N j)]
  constructor
  · apply le_of_mul_le_mul_right _ hp
    apply le_of_tendsto_of_tendsto' (hl.const_mul _) ht
    intro i
    rw [mul_sum]
    exact sum_le_sum fun _ _ => (iterate h hj).1
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc (stay H N j)]
  apply le_of_tendsto_of_tendsto' (ht.const_mul _) (hl.const_mul _)
  intro i
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun _ _ => (iterate h hj).2

def count (k : ℕ) := gap k-1
def core (k : ℕ) := saddle (size k) (quota k) (count k)
def approximation (k : ℕ) := density k ^ 2 * core k

lemma small_terms (r : Regime a) :
    Tendsto (fun i => slack (size (a i)) (count (a i))) atTop (𝓝 0) ∧
    Tendsto (fun i => stay (size (a i)) (quota (a i)) (count (a i))) atTop (𝓝 1) := by
  have hd := r.delta_zero.const_mul 4
  have hu := r.sparse.const_mul 2
  rw [mul_zero] at hd hu
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    · exact Eventually.of_forall fun _ => by unfold slack; positivity
    filter_upwards [room r] with i hi
    let k := a i
    have hs : leastPrime k ≤ size k := by have he := hi.size; unfold k; omega
    have hq := (least_spec k).1.pos
    change slack (size k) (count k) ≤ 4*primeGap k
    have he : primeGap k = (gap k:ℝ)/leastPrime k := by
      rw [primeGap,relGap,Endpoint.split,Nat.cast_add,add_div,div_self (by positivity)]; ring
    rw [he,slack,show (count k:ℝ)*(4/size k) = 4*((count k:ℝ)/size k) by ring]
    exact mul_le_mul_of_nonneg_left
      (div_le_div₀ (by positivity) (show (count k:ℝ) ≤ gap k by unfold count; exact_mod_cast Nat.sub_le _ _)
        (by positivity) (by exact_mod_cast hs)) (by norm_num)
  have hr : Tendsto (fun i => root (size (a i)) (quota (a i)) (count (a i)))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact (room r).mono fun i hi => (root_spec hi (Nat.sub_le _ 1)).1.le
    filter_upwards [room r] with i hi
    have hh := hi.size
    have hq := (least_spec (a i)).1.pos
    apply (root_spec hi (Nat.sub_le _ 1)).2.1.trans
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (by exact_mod_cast (by omega : leastPrime (a i) ≤ size (a i)))) (by norm_num)
  simpa [stay] using (hr.pow 2).const_sub 1

lemma clear_limit (r : Regime a) :
    Tendsto (fun i => probClear (a i)/core (a i)) atTop (𝓝 1) := by
  obtain ⟨hl,hu⟩ := small_terms r
  have ha := (Real.continuous_exp.tendsto _).comp hl.neg
  have hb := ((Real.continuous_exp.tendsto _).comp hl).div hu one_ne_zero
  rw [neg_zero,exp_zero] at ha
  rw [exp_zero,div_one] at hb
  have ht := ((room r).and (r.grow.eventually eventually_large)).mono
    fun i hi => avoidance hi.1 hi.2.2 (show count (a i)<gap (a i) by
      have := hi.1.gap; unfold count; omega)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb
    (ht.mono fun _ hi => hi.1) (ht.mono fun _ hi => hi.2)

end Delay.Observation.Prefactor
