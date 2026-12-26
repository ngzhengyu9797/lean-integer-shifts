import PrimeDecay
import SingleCompetitor
open Finset Real
open scoped Classical
noncomputable section
namespace Delay.SharpSum
variable {N H q p t : ℕ} {R : ℕ → ℕ} {r : ℝ}

/-- Exponent available from the simultaneous bound for moduli at least 2q. -/
def farRate (N q : ℕ) := 2*speed N q (2*q)/3

lemma speed_eq (N : ℕ) (hq : 0 < q) :
    speed N q (2*q) = ((N:ℝ)^2/q)/10^10 := by
  unfold speed gapCost
  push_cast
  rw [show (2*(q:ℝ)-q)/q = 1 by rw [show 2*(q:ℝ)-q = q by ring,div_self (by positivity)]]
  ring

lemma count_bound (h : Separated N q (2*q)) : (q:ℝ) ≤ (N:ℝ)^2 := by
  have hq := h.qpos
  have hs := h.high
  rw [speed_eq N hq] at hs
  have hx : 1 ≤ (N:ℝ)^2/q := by linarith only [hs]
  exact (one_le_div (by positivity)).mp hx

/-- Only moduli below 2q are charged individually. -/
def nearSet (H q p : ℕ) := (range (2*q)).filter fun d => p ≤ d ∧ d ≤ H

def nearEvent (H N q p : ℕ) (s : State) :=
  ∃ d ∈ nearSet H q p, N ≤ K q s ∧ K d s < N

def localBound (H N q p : ℕ) (r : ℝ) :=
  ∀ t, N ≤ t → t ≤ 2*N → ∀ d ∈ nearSet H q p,
    P H t (fun s => N ≤ K q s ∧ K d s < N) ≤ exp (-r)

lemma near_sum (h : Separated N q (2*q)) (hb : localBound H N q p r)
    (ht : N ≤ t) (ht' : t ≤ 2*N) :
    P H t (nearEvent H N q p) * exp r ≤ 2*(N:ℝ)^2 := by
  have hc : (nearSet H q p).card ≤ 2*q :=
    (card_filter_le _ _).trans_eq (card_range _)
  have hu := P_union (t:=t) (H:=H) (nearSet H q p)
    (fun d s => N ≤ K q s ∧ K d s < N) (B:=nearEvent H N q p) (fun _ hx => hx)
  apply (mul_le_mul_of_nonneg_right hu (exp_pos r).le).trans
  rw [sum_mul]
  apply le_trans (sum_le_card_nsmul _ _ (1:ℝ) ?_)
  · rw [nsmul_eq_mul,mul_one]
    exact le_trans (by exact_mod_cast hc : ((nearSet H q p).card:ℝ) ≤ 2*q)
      (mul_le_mul_of_nonneg_left (count_bound h) (by norm_num))
  intro d hd
  exact (mul_le_mul_of_nonneg_right (hb t ht ht' d hd) (exp_pos r).le).trans_eq
    (by rw [← exp_add,neg_add_cancel,exp_zero])

lemma lag_cover (h : Separated N q (2*q)) (hr : Admissible N q R) (hm : nextAt N q p R)
    (H t : ℕ) :
    lag H N q R t ≤ P H t (smallFail N H) +
      (P H t (after N H q (2*q)) + P H t (nearEvent H N q p)) := by
  apply le_trans _ (add_le_add le_rfl (P_or _ _))
  apply le_trans _ (P_or _ _)
  apply P_local
  intro s hs hw
  rcases classify_full hr hs hw with hf|⟨j,hj,hH,hR,hK⟩
  · exact Or.inl hf
  right
  rcases le_or_gt (2*q) (q+2*N*j) with hd|hd
  · exact Or.inl ⟨hw.1,_,hd,hH,hK⟩
  have hn := h.big
  exact Or.inr ⟨_,mem_filter.mpr ⟨mem_range.mpr hd,hm _ (by nlinarith) hR,hH⟩,hw.1,hK⟩

lemma lag_bound (h : Separated N q (2*q)) (hr : Admissible N q R) (hm : nextAt N q p R)
    (hh : N ≤ H) (hb : localBound H N q p r) (hf : r ≤ farRate N q)
    (ht : N ≤ t) (ht' : t ≤ 2*N) :
    lag H N q R t * exp r ≤ 519*(N:ℝ)^2 := by
  have hn := h.big
  have hH : 0 < H := by omega
  have hg : 0 ≤ speed N q (2*q) := by linarith only [h.high]
  have he := exp_le_exp.mpr hf
  have hs := (mul_le_mul (P_time hH (small_anti N H) ht) he
    (exp_pos _).le (P_nn _ _ _)).trans (small_exp hn hh hg h.low)
  have ha := (mul_le_mul_of_nonneg_left he (P_nn H t (after N H q (2*q)))).trans
    (after_bound h ht ht')
  apply (mul_le_mul_of_nonneg_right (lag_cover h hr hm H t) (exp_pos _).le).trans
  rw [add_mul,add_mul]
  exact (add_le_add hs (add_le_add ha (near_sum h hb ht ht'))).trans_eq (by ring)

lemma time_sum (h : Separated N q (2*q)) (hr : Admissible N q R) (hm : nextAt N q p R)
    (hh : N ≤ H) (hb : localBound H N q p r) (hf : r ≤ farRate N q) :
    (∑ t ∈ range (2*N), lag H N q R t) * exp r ≤ 519*(N:ℝ)^3 := by
  rw [two_mul,sum_range_add,sum_eq_zero (s:=range N)
      (fun i hi => lag_before (mem_range.mp hi)),zero_add,sum_mul]
  apply le_trans (sum_le_card_nsmul _ _ (519*(N:ℝ)^2) ?_)
  · rw [nsmul_eq_mul,card_range]; exact le_of_eq (by ring)
  intro i hi
  exact lag_bound h hr hm hh hb hf (Nat.le_add_right N i) (by have := mem_range.mp hi; omega)

/-- Combine all moduli and all observation times, with no dependence on H
in the prefactor. The late-time bound uses independent blocks of 2N draws. -/
theorem all_times (h : Separated N q (2*q)) (hr : Admissible N q R) (hm : nextAt N q p R)
    (hh : N ≤ H) (hb : localBound H N q p r) (hf : r ≤ farRate N q) :
    expectedDelay H N q R ≤ 2587*(N:ℝ)^3 * exp (-r) := by
  apply Real.tsum_le_of_sum_range_le (fun _ => P_nn _ _ _)
  intro n
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_add_left n (2*N))) (fun _ _ _ => P_nn _ _ _))
  rw [sum_range_add]
  apply le_of_mul_le_mul_right _ (exp_pos r)
  rw [add_mul,mul_assoc _ (exp (-r)),← exp_add,neg_add_cancel,exp_zero,mul_one]
  have hn : 0 ≤ ∑ i ∈ range n, lag H N q R (2*N+i) := sum_nonneg fun _ _ => P_nn _ _ _
  have hl := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hf) hn).trans (scaled_late h hr hh n)
  exact (add_le_add (time_sum h hr hm hh hb hf) hl).trans_eq (by ring)

lemma coprime_near (hq : q.Prime) {d : ℕ} (hl : q < d) (hu : d < 2*q) :
    q.Coprime d := by
  apply hq.coprime_iff_not_dvd.mpr
  rintro ⟨a,rfl⟩
  have ha : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> simp at hl
  exact (not_le.mpr hu) (by rw [mul_comm 2]; exact Nat.mul_le_mul_left q ha)

/-- Transfer a bound on a single comparison to the full sampling model.
The two real parameters of the model do not enter the event. -/
lemma local_of_single (hq : q.Prime) (hp : q < p)
    (hs : ∀ (c : Joint.Model) (t : ℕ), c.H = H → c.q = q → p ≤ c.d →
      c.q.Coprime c.d → N ≤ t → t ≤ 2*N → c.behind N t ≤ exp (-r)) :
    localBound H N q p r := by
  intro t ht ht' d hd
  obtain ⟨hu,hl,hH⟩ := mem_filter.mp hd
  let c : Joint.Model := ⟨H,q,d,0,0,hq.pos,hp.le.trans hl,hH⟩
  exact hs c t rfl rfl hl (coprime_near hq (hp.trans_le hl) (mem_range.mp hu)) ht ht'

lemma scale_eq (c : Joint.Model) (N p : ℕ) :
    c.scaleAt N p = gapCost N c.q p := by
  have hq := c.hq
  unfold Joint.Model.scaleAt Joint.Model.gapRatio gapCost
  field_simp

end Delay.SharpSum
