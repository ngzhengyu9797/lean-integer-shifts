import IntervalRigidity
open Real Filter Topology
noncomputable section
namespace Delay
open Profile

namespace SharpSum
variable {N H q p k : ℕ} {β : ℝ}

/-- Use the actual interval profile for the comparison with the second prime.
When H < p the near set is empty. -/
lemma profile_local (hq : q.Prime) (hp : q < p) (hn : 0 < N)
    (hb : 0 ≤ β) (hb' : β ≤ 1/8)
    (htilt : p ≤ H → β ≤ tilt ((H:ℝ)/q) ((p:ℝ)/q)) :
    localBound H N q p (totalRate N q p β) := by
  apply local_of_single hq hp
  intro c t hH he hd hc ht ht'
  apply le_trans _ (exp_le_exp.mpr (neg_le_neg (min_le_left (nearRate N q p β) (farRate N q))))
  have eq : -nearRate N q p β = -c.coefficient N p β * c.scaleAt N p := by
    rw [scale_eq,Joint.Model.coefficient,Joint.Model.gapRatio,he,neg_mul]
    rfl
  rw [eq]
  have hcp : c.q < p := he.trans_lt hp
  apply (c.behind_le N t).trans
  apply c.uniform_bound hcp hc hn ht ht' hb hb'
  have hpH := hd.trans c.hh
  have hq0 := c.hq
  have hg : 0 < (p:ℝ)/c.q - 1 := c.gap_pos hcp
  have ht0 := htilt (hpH.trans_eq hH)
  rw [← hH,← he,tilt,le_div_iff₀ (sq_pos_of_pos hg)] at ht0
  have h1 := mul_le_mul_of_nonneg_left ht0 (show (0:ℝ) ≤ 2/c.q by positivity)
  have h2 := mul_nonneg (show (0:ℝ) ≤ 2/c.q by positivity) (pow_nonneg hg.le 3)
  apply le_trans _ (c.gain_ge hcp hd)
  rw [c.collision_profile hq0 (c.hd.trans c.hh),c.collision_profile (hq0.trans hcp) hpH,
    div_self (by positivity : (c.q:ℝ) ≠ 0)]
  unfold Joint.Model.gapRatio
  linarith only [h1,h2]

end SharpSum
namespace Observation
open SharpSum

def lengthRatio (k L : ℕ) := (L:ℝ)/leastPrime k
def primeRatio (k : ℕ) := (secondPrime k:ℝ)/leastPrime k
def overrun (k L : ℕ) := Profile.excess (lengthRatio k L) (primeRatio k)

def Shape (a H : ℕ → ℕ) :=
  Tendsto (fun i => lengthRatio (a i) (H (a i))) atTop (𝓝 2) ∧
  Tendsto (fun i => overrun (a i) (H (a i))) atTop (𝓝 0)

def Optimal (a H : ℕ → ℕ) :=
  Tendsto (fun i => -log (primeMean (a i) (H (a i))) / decayScale (a i)) atTop (𝓝 (1/16))

variable {a H : ℕ → ℕ} {β ε : ℝ} {k L : ℕ}

lemma ratio_gt (k : ℕ) : 1 < primeRatio k := sub_pos.mp (delta_pos k)

lemma profile_envelope (hk : 0 < k) (hn : 10^25 ≤ 2^k) (hg : Deep k)
    (hh : 2^k ≤ L) (hb : 0 ≤ β) (hb' : β ≤ 1/8)
    (ht : secondPrime k ≤ L → β ≤ tilt (lengthRatio k L) (primeRatio k)) :
    primeMean k L ≤ 2587*((2^k:ℕ):ℝ)^3 *
      exp (-totalRate (2^k) (leastPrime k) (secondPrime k) β) := by
  obtain ⟨_,hp,hp'⟩ := second_spec k
  exact all_times (separated_far hn hg) (prime_admissible hk)
    (fun d hd he => hp' d (quota_split hk he) hd) hh
    (profile_local (least_spec k).1 hp (by omega) hb hb' ht) (min_le_right _ _)

theorem profile_upper (r : Regime a) (he : 0 < ε) (hb : 0 ≤ β) (hb' : β ≤ 1/8) :
    ∀ᶠ i in atTop, ∀ L, 2^(a i) ≤ L →
      (secondPrime (a i) ≤ L → β ≤ tilt (lengthRatio (a i) L) (primeRatio (a i))) →
      primeMean (a i) L ≤ exp (-(β-ε)*decayScale (a i)) := by
  filter_upwards [r.grow.eventually eventually_large, eventually_deep r.scale,
    eventually_absorb he r.scale, eventually_rate r.grow r.delta_zero he
      (show β ≤ 1 by linarith)] with i hi h1 h2 h3
  intro L hh ht
  exact (profile_envelope hi.1 hi.2 h1 hh hb hb' ht).trans (absorb_cube hi.2 _ h2 h3)

end Observation
end Delay
