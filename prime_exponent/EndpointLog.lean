import EndpointBounds
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Endpoint

/- Convert the finite probability bounds to additive bounds for the negative logarithm. -/
variable {H N p q t d j x y : ℕ} {S : State} {A : State → Prop}

open SharpSum
variable {k : ℕ} {l u z n : ℝ}

lemma no_pair_log (hu : 0 < u) (hu' : u ≤ 1/8) :
    -log (1-u^2) ≤ u^2/(1-u^2) := by
  have hp : 0 < 1-u^2 := by nlinarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  apply h.trans
  apply le_of_eq
  field_simp
  ring

lemma cost_lower (hd : 0 < d) (hl : 0 < l) (hl' : l < 1) (hz : 0 < z)
    (h : z ≤ exp (-(1/(3*10^10))*n) + 2*(1-l^2)^(d-1))
    (hs : (d:ℝ)*l^2 ≤ (1/(3*10^10))*n) :
    (d:ℝ)*l^2 - (1+log 3) ≤ -log z := by
  have hp : 0 < 1-l^2 := by nlinarith
  have ht := log_le_sub_one_of_pos hp
  have hb : z ≤ 3*exp (-((d:ℝ)*l^2)+1) := by
    have h1 : exp (-(1/(3*10^10))*n) ≤ exp (-((d:ℝ)*l^2)+1) :=
      exp_le_exp.mpr (by linarith)
    have h2 : (1-l^2)^(d-1) ≤ exp (-((d:ℝ)*l^2)+1) := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow,log_exp]
      have ha := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (d-1))
      rw [Nat.cast_sub hd,Nat.cast_one] at ha ⊢
      nlinarith only [ha,hl,hl']
    linarith only [h,h1,h2]
  have hh := log_le_log hz hb
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hh
  linarith only [hh]

lemma cost_upper (hd : 0 < d) (hl : 0 < l) (hu : 0 < u) (hu' : u ≤ 1/8)
    (hn : 4 ≤ n) (hb : 1/n^3 ≤ l)
    (h : l^2 / 4 * (1-u^2)^(d-1) ≤ z) :
    0 < z ∧ -log z ≤ 7*log n + (d:ℝ)*u^2/(1-u^2) := by
  have hp : 0 < 1-u^2 := by nlinarith
  have hn0 : 0 < n := by linarith
  have he := log_le_log (by positivity) hb
  rw [log_div one_ne_zero (by positivity),log_one,log_pow] at he
  have ha := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_div (by positivity) (by norm_num),
    log_pow,log_pow] at ha
  have ht := mul_le_mul_of_nonneg_left (no_pair_log hu hu') (Nat.cast_nonneg (α:=ℝ) (d-1))
  rw [Nat.cast_sub hd,Nat.cast_one] at ht ha
  norm_num only [Nat.cast_ofNat] at he ha
  rw [mul_div_assoc]
  refine ⟨lt_of_lt_of_le (by positivity) h,?_⟩
  linarith only [ht,ha,he,log_le_log (by norm_num) hn,
    show 0 ≤ u^2/(1-u^2) by positivity]

lemma squeeze_cost (hk : 0 < k) (hn : 10^25 ≤ quota k) (hg : Deep k)
    (h : Room H (quota k) (leastPrime k) d) (hp : secondPrime k = leastPrime k + d)
    (hs : (d:ℝ)*lo (quota k) H ^ 2 ≤ (1/(3*10^10))*(quota k:ℝ)) :
    let l := lo (quota k) H
    let u := hi (quota k) (leastPrime k) d
    0 < primeMean k H ∧
    (d:ℝ)*l^2-(1+log 3) ≤ -log (primeMean k H) ∧
    -log (primeMean k H) ≤ 7*height k+(d:ℝ)*u^2/(1-u^2) := by
  have ⟨hl,_,hu,hu'⟩ := h.rates
  have hsize := h.size
  have hq := h.space
  have hn4 : 4 ≤ (quota k:ℝ) := by exact_mod_cast h.large
  have hn0 : 0 < (quota k:ℝ) := by linarith
  have hH : 0 < H := by omega
  have hc : (H:ℝ) ≤ 2*leastPrime k := by exact_mod_cast (show H ≤ 2*leastPrime k by omega)
  have he : (H:ℝ) ≤ (quota k:ℝ)^3 := by
    have hb := count_bound (separated_far hn hg)
    rw [pow_succ,mul_comm]
    apply hc.trans
    exact mul_le_mul (by linarith only [hn4]) hb (by positivity) hn0.le
  have hb : 1/(quota k:ℝ)^3 ≤ lo (quota k) H := by
    unfold lo
    exact (one_div_le_one_div_of_le (by positivity) he).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hl' : lo (quota k) H < 1 := by
    rw [lo,div_lt_one (by positivity)]
    have hnh : (quota k:ℝ) ≤ H := by exact_mod_cast (show quota k ≤ H by omega)
    linarith
  have ht := cost_upper h.gap hl hu hu' hn4 hb (finite_lower hk hn h hp)
  exact ⟨ht.1,cost_lower h.gap hl hl' ht.1 (finite_upper hk hn h hp) hs,ht.2⟩

end Delay.Observation.Endpoint
