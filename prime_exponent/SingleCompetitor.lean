import OneRate
open Real Filter Topology
noncomputable section
namespace Delay.Joint.Model
variable (c : Model) {p N t : ℕ} {β : ℝ}

/-- The finite coefficient multiplying N²δ²/q. -/
def coefficient (N p : ℕ) (β : ℝ) := rate β (c.gapRatio p) (1/N) (N/c.q)
def scaleAt (N p : ℕ) := (N:ℝ)^2 * c.gapRatio p^2 / c.q

/-- The first test has passed and a later full-quota test has failed. -/
def behind (N t : ℕ) :=
  P c.H t (fun s => N ≤ K c.q s ∧ K c.d s < N)

lemma scale_nn (N p : ℕ) : 0 ≤ c.scaleAt N p := by unfold scaleAt; positivity

lemma rate_small (hp : c.q < p) (hb : 0 ≤ β) (hb' : β ≤ 1/8)
    (hr : 0 < c.coefficient N p β) : 4*N ≤ c.q := by
  have hq := c.hq
  have hd := c.gap_pos hp
  unfold coefficient rate at hr
  have h : (N:ℝ)/c.q ≤ 1/4 := by
    linarith only [hr,hb',hd,show 0 ≤ β*(1/N) by positivity,
      show 0 ≤ exp (3*c.gapRatio p)*((N:ℝ)/c.q) by positivity]
  rw [div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : 4*(N:ℝ) ≤ c.q)

theorem uniform_bound (hp : c.q < p) (hc : c.q.Coprime c.d)
    (hn : 0 < N) (ht : N ≤ t) (ht' : t ≤ 2*N)
    (hb : 0 ≤ β) (hb' : β ≤ 1/8)
    (hg : 2/(c.q:ℝ) * c.gapRatio p^2 * (β - c.gapRatio p/2) ≤ c.gainAt p) :
    P c.H t (fun s => K c.d s < K c.q s) ≤
      exp (-c.coefficient N p β * c.scaleAt N p) := by
  rcases le_or_gt (c.coefficient N p β) 0 with hr|hr
  · exact (P_le c.pos t _).trans (one_le_exp_iff.mpr
      (mul_nonneg (neg_nonneg.mpr hr) (c.scale_nn _ _)))
  have hq := c.rate_small hp hb hb' hr
  have hx := c.gap_pos hp
  apply (c.markov_step (div_nonneg hx.le (by norm_num : (0:ℝ) ≤ 2)) t).trans
  apply (log_le_iff_le_exp ((c.reweight _).Z_pos t)).mp
  apply (c.exponent_bound hp hc hb' hg (show 2*t ≤ c.q by omega)).trans
  apply (rate_arithmetic (by exact_mod_cast hn : 0 < (N:ℝ)) (by exact_mod_cast ht : (N:ℝ) ≤ t)
    (by exact_mod_cast (hn.trans_le ht) : (1:ℝ) ≤ t)
    (by exact_mod_cast ht') (by exact_mod_cast c.hq : (0:ℝ) < c.q) hb hx.le).trans
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hr.le)
  unfold scaleAt
  gcongr

lemma behind_le (N t : ℕ) :
    c.behind N t ≤ P c.H t (fun s => K c.d s < K c.q s) :=
  P_mono fun _ h => h.2.trans_le h.1

/-- Single-competitor bound for any common interval, q < p ≤ d ≤ H. -/
theorem single_competitor (hp : c.q < p) (hd : p ≤ c.d) (hc : c.q.Coprime c.d)
    (hn : 0 < N) (ht : N ≤ t) (ht' : t ≤ 2*N) :
    c.behind N t ≤ exp (-c.coefficient N p (1/16) * c.scaleAt N p) :=
  (c.behind_le N t).trans (c.uniform_bound hp hc hn ht ht' (by norm_num)
    (by norm_num) (c.interval_gain hp hd))

/-- Stronger coefficient whenever H is a common multiple of q and p. -/
theorem single_multiple (hp : c.q < p) (hd : p ≤ c.d) (hc : c.q.Coprime c.d)
    (hn : 0 < N) (ht : N ≤ t) (ht' : t ≤ 2*N)
    (hqH : c.q ∣ c.H) (hpH : p ∣ c.H) :
    c.behind N t ≤ exp (-c.coefficient N p (1/8) * c.scaleAt N p) :=
  (c.behind_le N t).trans (c.uniform_bound hp hc hn ht ht' (by norm_num)
    (by norm_num) (c.multiple_gain hp hd hqH hpH))

/-- The index after which the bounds hold does not depend on the interval H,
the competing modulus d, or the observation time in [N,2N]. -/
theorem eventual_single {n q r : ℕ → ℕ}
    (hn : Tendsto n atTop atTop)
    (hq : ∀ᶠ i in atTop, 0 < q i ∧ q i + 2*n i ≤ r i)
    (hr : Tendsto (fun i => (r i:ℝ) / q i) atTop (𝓝 1))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (m : Model) (j : ℕ),
      m.q = q i → r i ≤ m.d → m.q.Coprime m.d → n i ≤ j → j ≤ 2*n i →
      m.behind (n i) j ≤ exp (-(1/16-ε) * m.scaleAt (n i) (r i)) ∧
      (m.q ∣ m.H → r i ∣ m.H →
       m.behind (n i) j ≤ exp (-(1/8-ε) * m.scaleAt (n i) (r i))) := by
  let δ := fun i => (r i:ℝ)/q i - 1
  have hd : Tendsto δ atTop (𝓝 0) := by simpa [δ] using hr.sub_const 1
  have hu : Tendsto (fun i => 1/(n i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have hv : Tendsto (fun i => (n i:ℝ)/q i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    · exact Eventually.of_forall fun i => by positivity
    filter_upwards [hq] with i hi
    have hiq := hi.1
    have hi' : (n i:ℝ) + q i ≤ r i := by exact_mod_cast (by omega : n i + q i ≤ r i)
    unfold δ
    rw [le_sub_iff_add_le,div_add_one (by positivity : (q i:ℝ) ≠ 0)]
    exact (div_le_div_of_nonneg_right hi' (by positivity))
  have hupp (b : ℝ) := (rate_limit b hd hu hv).eventually
    (Ioi_mem_nhds (show b-ε < b by linarith))
  filter_upwards [hq,hn.eventually (eventually_gt_atTop 0),hupp (1/16),hupp (1/8)]
    with i hi hni h16 h8
  intro m j hmq hmd hcop hj hj'
  have hp : m.q < r i := by omega
  have h16' : 1/16-ε ≤ m.coefficient (n i) (r i) (1/16) := by
    unfold coefficient gapRatio
    rw [hmq]
    exact le_of_lt h16
  have h8' : 1/8-ε ≤ m.coefficient (n i) (r i) (1/8) := by
    unfold coefficient gapRatio
    rw [hmq]
    exact le_of_lt h8
  constructor
  · exact (m.single_competitor hp hmd hcop hni hj hj').trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h16') (m.scale_nn _ _)))
  intro h1 h2
  exact (m.single_multiple hp hmd hcop hni hj hj' h1 h2).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h8') (m.scale_nn _ _)))

#print axioms collision_anti
#print axioms diagonal
#print axioms collision_profile
#print axioms interval_gain
#print axioms multiple_gain
#print axioms markov_step
#print axioms pair_log_bound
#print axioms moment_step
#print axioms gap_error
#print axioms logZ_bound
#print axioms rate_limit
#print axioms exponent_bound
#print axioms rate_arithmetic
#print axioms uniform_bound
#print axioms single_competitor
#print axioms single_multiple
#print axioms eventual_single

end Delay.Joint.Model
