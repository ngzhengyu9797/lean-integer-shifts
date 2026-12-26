import OneTilt
open Real Filter Topology
noncomputable section
namespace Delay.Joint.Model

/-- The explicit coefficient of N²δ²/q. Here u = 1/N and v = N/q. -/
def rate (β δ u v : ℝ) := β - (δ/2 + β*u + (2+256*exp (3*δ))*v)

theorem rate_limit {ι : Type*} {l : Filter ι} {δ u v : ι → ℝ}
    (β : ℝ) (hd : Tendsto δ l (𝓝 0)) (hu : Tendsto u l (𝓝 0))
    (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun i => rate β (δ i) (u i) (v i)) l (𝓝 β) := by
  unfold rate
  have hc (z : ℝ) : Tendsto (fun _ : ι => z) l (𝓝 z) := tendsto_const_nhds
  simpa [Function.comp_def] using (hc β).sub (((hd.div_const 2).add ((hc β).mul hu)).add
    (((hc 2).add ((hc 256).mul ((Real.continuous_exp.tendsto _).comp ((hc 3).mul hd)))).mul hv))

/-- Absorb the relative error before using the lower bound on the gain.
This is uniform even for competitors much larger than the second modulus. -/
lemma absorb_relative {δ β η S A B : ℝ} (hs : 0 ≤ S) (hb : β ≤ 1/8)
    (hd : 0 ≤ δ) (he : 0 ≤ η) (he' : η ≤ 1)
    (h : 2*S*(β-δ/2) ≤ A-B) (hB : B ≤ S/2) :
    -(A-B) + η*A ≤ -2*S*(β-δ/2-η/2) := by
  have h1 := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr he')
  have h2 := mul_le_mul_of_nonneg_left hB he
  have h3 := mul_le_mul_of_nonneg_left (show 2*(β-δ/2) ≤ 1/2 by linarith)
    (mul_nonneg he hs)
  linarith only [h1,h2,h3]

variable (c : Model) {p t N : ℕ} {β : ℝ}

lemma exponent_bound (hp : c.q < p) (hc : c.q.Coprime c.d) (hb : β ≤ 1/8)
    (hg : 2/(c.q:ℝ) * c.gapRatio p^2 * (β - c.gapRatio p/2) ≤ c.gainAt p)
    (ht : 2*t ≤ c.q) :
    let δ := c.gapRatio p
    log ((c.reweight (δ/2)).Z t) ≤
      -(δ^2/c.q)*t*(t-1)*(β-δ/2-t/c.q) +
      128 * exp (3*δ) * δ^2 * (t:ℝ)^3 / (c.q:ℝ)^2 := by
  intro δ
  have hq := c.hq
  have hη : 2*(t:ℝ)/c.q ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast ht
  have hB : (δ/2)^2 * (c.collision c.q - 1/(c.H:ℝ)) ≤ (δ^2/c.q)/2 := by
    have h : c.collision c.q - 1/(c.H:ℝ) ≤ 2/c.q :=
      (sub_le_self _ (by positivity)).trans c.collision_upper
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg (δ/2))).trans_eq (by ring)
  rw [show 2/(c.q:ℝ) * c.gapRatio p^2 = 2 * (δ^2/c.q) by change _ * δ^2 = _; ring] at hg
  unfold gainAt at hg
  have h := absorb_relative (by positivity : 0 ≤ δ^2/c.q) hb (c.gap_pos hp).le
    (by positivity) hη hg hB
  apply (c.logZ_bound hp hc t).trans
  apply add_le_add _ le_rfl
  convert mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (t.choose 2)) using 1
  · unfold gainAt
    ring
  · rw [choose_pair]
    change -(δ^2/c.q)*t*(t-1)*(β-δ/2-t/c.q) =
      _ * (-2*(δ^2/c.q)*(β-δ/2-2*t/c.q/2))
    ring

lemma rate_arithmetic {n t q β δ : ℝ} (hn : 0 < n) (ht : n ≤ t) (ht1 : 1 ≤ t)
    (ht2 : t ≤ 2*n) (hq : 0 < q) (hb : 0 ≤ β) (hd : 0 ≤ δ) :
    -(δ^2/q)*t*(t-1)*(β-δ/2-t/q) + 128 * exp (3*δ) * δ^2 * t^3 / q^2 ≤
      -rate β δ (1/n) (n/q) * (t^2*δ^2/q) := by
  have ht0 := hn.trans_le ht
  have h1 : t*β ≤ t^2 * (β*(1/n)) := by
    have hh := mul_le_mul_of_nonneg_right ht (show 0 ≤ t*β by positivity)
    field_simp
    nlinarith
  have h2 : t*(t-1)*(δ/2+t/q) ≤ t^2*(δ/2+2*(n/q)) := by
    have h : t/q ≤ 2*(n/q) := by rw [← mul_div_assoc]; gcongr
    exact mul_le_mul (by nlinarith) (by linarith) (by positivity) (sq_nonneg _)
  have h3 : 128*exp (3*δ)*(t/q) ≤ 256*exp (3*δ)*(n/q) := by
    have h : t/q ≤ 2*(n/q) := by rw [← mul_div_assoc]; gcongr
    linarith only [mul_le_mul_of_nonneg_left h (exp_pos (3*δ)).le]
  have h4 : -t*(t-1)*(β-δ/2-t/q) + 128*exp (3*δ)*(t/q)*t^2 ≤
      -rate β δ (1/n) (n/q)*t^2 := by
    unfold rate
    linarith only [h1,h2,mul_le_mul_of_nonneg_right h3 (sq_nonneg t)]
  convert mul_le_mul_of_nonneg_right h4 (show 0 ≤ δ^2/q by positivity) using 1 <;> ring

end Delay.Joint.Model
