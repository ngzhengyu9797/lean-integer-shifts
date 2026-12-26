import CompetitorSum
open Real Filter Topology
noncomputable section
namespace Delay.SharpSum
variable {N H q p k : ℕ} {R : ℕ → ℕ} {β r ε : ℝ}

def relGap (q p : ℕ) : ℝ := (p:ℝ)/q - 1

def nearRate (N q p : ℕ) (β : ℝ) : ℝ :=
  Joint.Model.rate β (relGap q p) (1/N) (N/q) * gapCost N q p

def totalRate (N q p : ℕ) (β : ℝ) := min (nearRate N q p β) (farRate N q)

def valid (H q p : ℕ) (β : ℝ) :=
  β = 1/16 ∨ (β = 1/8 ∧ q ∣ H ∧ p ∣ H)

/-- The common exponent works for every candidate below 2q. -/
lemma local_rate (hq : q.Prime) (hp : q < p) (hn : 0 < N) (hv : valid H q p β) :
    localBound H N q p (totalRate N q p β) := by
  apply local_of_single hq hp
  intro c t hH he hd hc ht ht'
  apply le_trans _ (exp_le_exp.mpr (neg_le_neg (min_le_left (nearRate N q p β) (farRate N q))))
  have eq : -nearRate N q p β = -c.coefficient N p β * c.scaleAt N p := by
    rw [scale_eq,Joint.Model.coefficient,Joint.Model.gapRatio,he,neg_mul]
    rfl
  rw [eq]
  have hcp : c.q < p := he.trans_lt hp
  rcases hv with h|⟨h,h1,h2⟩
  · rw [h]; exact c.single_competitor hcp hd hc hn ht ht'
  rw [h]
  exact c.single_multiple hcp hd hc hn ht ht' (by rwa [he,hH]) (by rwa [hH])

/-- Explicit finite estimate with both the near and distant exponents. -/
theorem delay_envelope (h : Separated N q (2*q)) (hq : q.Prime) (hp : q < p)
    (hr : Admissible N q R) (hm : nextAt N q p R) (hh : N ≤ H) (hv : valid H q p β) :
    expectedDelay H N q R ≤ 2587*(N:ℝ)^3 * exp (-totalRate N q p β) :=
  all_times h hr hm hh (local_rate hq hp (by have := h.big; omega) hv) (min_le_right _ _)

lemma separated_far (hn : 10^25 ≤ 2^k) (hg : Deep k) :
    Separated (2^k) (leastPrime k) (2*leastPrime k) := by
  have h := prime_separation hn hg
  exact ⟨hn,h.first,by omega,le_rfl,h.sep.trans (div_le_div_of_nonneg_right
    (gap_mono _ h.lo h.hi) (by norm_num))⟩

theorem prime_envelope (hk : 0 < k) (hn : 10^25 ≤ 2^k) (hg : Deep k)
    (hh : 2^k ≤ H) (hv : valid H (leastPrime k) (secondPrime k) β) :
    primeMean k H ≤ 2587*((2^k:ℕ):ℝ)^3 *
      exp (-totalRate (2^k) (leastPrime k) (secondPrime k) β) := by
  obtain ⟨_,hp,hp'⟩ := second_spec k
  exact delay_envelope (separated_far hn hg) (least_spec k).1 hp (prime_admissible hk)
    (fun d hd he => hp' d (quota_split hk he) hd) hh hv

lemma scale_pos (k : ℕ) : 0 < decayScale k := by
  have hq := (least_spec k).1.pos
  apply lt_of_lt_of_le _ (grid_floor k)
  positivity

lemma gap_eq (N : ℕ) (hq : 0 < q) (p : ℕ) :
    gapCost N q p = (relGap q p)^2 * ((N:ℝ)^2/q) := by
  unfold gapCost relGap
  rw [sub_div,div_self (by positivity : (q:ℝ) ≠ 0)]

/-- The distant tail eventually permits even the whole exponent G. -/
lemma distant_dominates (N : ℕ) (hq : 0 < q)
    (hd : (relGap q p)^2 ≤ 1/(2*10^10)) :
    gapCost N q p ≤ farRate N q := by
  rw [gap_eq N hq,farRate,speed_eq N hq]
  have hh := mul_le_mul_of_nonneg_right hd (show 0 ≤ (N:ℝ)^2/q by positivity)
  linarith only [hh,show 0 ≤ (N:ℝ)^2/q by positivity]

lemma absorb_cube (hn : 10^25 ≤ N) (g : ℝ)
    (hs : 4*log (N:ℝ) ≤ ε/2*g) (hr : (β-ε/2)*g ≤ r) :
    2587*(N:ℝ)^3*exp (-r) ≤ exp (-(β-ε)*g) := by
  have hn' : (10:ℝ)^25 ≤ N := by exact_mod_cast hn
  have h0 : (0:ℝ) < N := by linarith
  have hl := log_le_log (by norm_num : (0:ℝ) < 2587)
    (by linarith only [hn'] : (2587:ℝ) ≤ N)
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (exp_pos _).ne',
    log_exp,log_mul (by norm_num) (by positivity),log_pow]
  norm_num
  linarith only [hs,hr,hl]

end Delay.SharpSum
