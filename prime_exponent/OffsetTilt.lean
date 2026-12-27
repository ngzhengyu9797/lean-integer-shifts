import OffsetProfile
open Real
noncomputable section
namespace Delay.Joint.Model
variable (c : Model) {t N : ℕ} {β d : ℝ}

/-- A free positive tilt parameter d, so the comparison need not use
the physical prime gap as its tilt. -/
def tiltedGain (d : ℝ) :=
  d/2 * (c.collision c.q - c.collision c.d) -
  (d/2)^2 * (c.collision c.q - 1/(c.H:ℝ))

lemma free_log (hd : 0 < d) (hc : c.q.Coprime c.d) (t : ℕ) :
    log ((c.reweight (d/2)).Z t) ≤
      (t.choose 2:ℝ) * (-c.tiltedGain d +
        (2*t/(c.q:ℝ)) * (d/2) * (c.collision c.q - c.collision c.d)) +
      128 * exp (3*d) * d^2 * (t:ℝ)^3 / (c.q:ℝ)^2 := by
  have hx : 0 ≤ d/2 := by positivity
  have h := c.moment_step hx hc t
  rw [logMGF_eq,centered,tilt_mean,show 2*(d/2)=d by ring] at h
  unfold tiltedGain
  linarith only [h,c.gap_error hx t]

lemma free_exponent (hd : 0 < d) (hc : c.q.Coprime c.d) (hb : β ≤ 1/8)
    (hg : 2*(d^2/c.q) * (β-d/2) ≤ c.tiltedGain d)
    (ht : 2*t ≤ c.q) :
    log ((c.reweight (d/2)).Z t) ≤
      -(d^2/c.q)*t*(t-1)*(β-d/2-t/c.q) +
      128 * exp (3*d) * d^2 * (t:ℝ)^3 / (c.q:ℝ)^2 := by
  have hq := c.hq
  have hη : 2*(t:ℝ)/c.q ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast ht
  have hB : (d/2)^2 * (c.collision c.q - 1/(c.H:ℝ)) ≤ (d^2/c.q)/2 := by
    have h : c.collision c.q - 1/(c.H:ℝ) ≤ 2/c.q :=
      (sub_le_self _ (by positivity)).trans c.collision_upper
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg (d/2))).trans_eq (by ring)
  unfold tiltedGain at hg
  have h := absorb_relative (by positivity : 0 ≤ d^2/c.q) hb hd.le (by positivity) hη hg hB
  apply (c.free_log hd hc t).trans
  apply add_le_add _ le_rfl
  convert mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (t.choose 2)) using 1
  · unfold tiltedGain
    ring
  · rw [choose_pair]
    ring

theorem free_bound (hd : 0 < d) (hc : c.q.Coprime c.d)
    (hn : 0 < N) (ht : N ≤ t) (ht' : t ≤ 2*N) (hq : 4*N ≤ c.q)
    (hb : 0 ≤ β) (hb' : β ≤ 1/8)
    (hg : 2*(d^2/c.q) * β ≤ c.tiltedGain d)
    (hr : 0 ≤ rate β d (1/N) (N/c.q)) :
    c.behind N t ≤ exp (-rate β d (1/N) (N/c.q) * ((N:ℝ)^2*d^2/c.q)) := by
  apply (c.behind_le N t).trans
  apply (c.markov_step (show 0 ≤ d/2 by positivity) t).trans
  apply (log_le_iff_le_exp ((c.reweight _).Z_pos t)).mp
  have hg' := (mul_le_mul_of_nonneg_left (sub_le_self β (show 0 ≤ d/2 by positivity))
    (show 0 ≤ 2*(d^2/c.q) by positivity)).trans hg
  apply (c.free_exponent hd hc hb' hg' (show 2*t ≤ c.q by omega)).trans
  apply (rate_arithmetic (by exact_mod_cast hn : 0 < (N:ℝ)) (by exact_mod_cast ht : (N:ℝ) ≤ t)
    (by exact_mod_cast (hn.trans_le ht) : (1:ℝ) ≤ t)
    (by exact_mod_cast ht') (by exact_mod_cast c.hq : (0:ℝ) < c.q) hb hd.le).trans
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hr)
  gcongr

end Delay.Joint.Model
