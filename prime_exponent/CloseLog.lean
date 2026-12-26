import CloseUpper
open Real Filter Topology
noncomputable section
namespace Delay.SharpSum
variable {a : ℕ → ℕ} {k : ℕ} {x g b : ℝ}

def productLength (k : ℕ) := secondPrime k * leastPrime k

lemma product_long (k : ℕ) : 2^k ≤ productLength k := by
  have hq := split_big (least_spec k)
  exact (by omega : 2^k ≤ leastPrime k).trans (Nat.le_mul_of_pos_left _ (second_spec k).1.1.pos)

/-- Retain the earlier, coarse product-length lower bound to justify taking
real logarithms and to rule out an unbounded normalized liminf. -/
lemma product_lower (hk : 0 < k) (hn : 10^25 ≤ 2^k) (hg : Deep k) :
    exp (-(10^9 * decayScale k)) / secondPrime k ≤ primeMean k (productLength k) := by
  obtain ⟨hp,hl,_⟩ := second_spec k
  have hs := (finite_and_limit hn (product_long k) (prime_admissible hk) 0).2.2.1
  have hx := (prime_separation hn hg).high
  unfold speed at hx
  exact decay_lower (prime_pair k hp hl) (split_quota hp) (by omega) hs (by linarith only [hx])

lemma log_control (hn : 10^25 ≤ 2^k) (hg : Deep k) (hd : primeGap k ≤ 1)
    (hx : exp (-(10^9 * decayScale k)) / secondPrime k ≤ x) :
    0 < x ∧ -log x / decayScale k ≤ 2*10^9 := by
  have hp := (second_spec k).1.1.pos
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hq := (least_spec k).1.pos
  have hu : (secondPrime k:ℝ) ≤ 2*leastPrime k := by
    unfold primeGap relGap at hd
    exact (div_le_iff₀ (by positivity)).mp (by linarith)
  have hn' : (10:ℝ)^25 ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hn
  have hc := count_bound (separated_far hn hg)
  have h3 : (secondPrime k:ℝ) ≤ ((2^k:ℕ):ℝ)^3 := by
    rw [pow_succ]
    exact hu.trans (by rw [mul_comm]; gcongr; linarith)
  have hl := log_le_log (by positivity) h3
  rw [log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hu' := log_le_log (by positivity) hx
  rw [log_div (exp_pos _).ne' (by positivity),log_exp] at hu'
  have hg0 := scale_pos k
  unfold Deep at hg
  refine ⟨hx0,(div_le_iff₀ hg0).mpr ?_⟩
  linarith only [hl,hu',hg,hg0]

lemma log_of_upper (hg : 0 < g) (hx : 0 < x) (hu : x ≤ exp (-b*g)) :
    b ≤ -log x / g := by
  have ht := log_le_log hx hu
  rw [log_exp] at ht
  exact (le_div_iff₀ hg).mpr (by linarith)

lemma liminf_from_upper {f G : ℕ → ℝ} (hG : ∀ i, 0 < G i)
    (hc : ∀ᶠ i in atTop, 0 < f i ∧ -log (f i) / G i ≤ 2*10^9)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, f i ≤ exp (-(b-ε)*G i)) :
    b ≤ liminf (fun i => -log (f i) / G i) atTop := by
  have hb := isBoundedUnder_of_eventually_le
    (show ∀ᶠ i in atTop, -log (f i) / G i ≤ 2*10^9 from hc.mono fun _ h => h.2)
  apply le_of_forall_pos_lt_add
  intro ε he
  have hl := le_liminf_of_le (u:=fun i => -log (f i)/G i) hb.isCoboundedUnder_ge
    ((hc.and (hu _ (half_pos he))).mono fun i h => log_of_upper (hG i) h.1.1 h.2)
  linarith

/-- The lower side of both proposed normalized log limits. -/
theorem close_liminf (ha : Tendsto a atTop atTop)
    (hr : Tendsto (fun i => (secondPrime (a i):ℝ) / leastPrime (a i)) atTop (𝓝 1))
    (hg : Tendsto (fun i => height (a i) / decayScale (a i)) atTop (𝓝 0)) :
    1/16 ≤ liminf (fun i => -log (worstMean (a i)) / decayScale (a i)) atTop ∧
    1/8 ≤ liminf (fun i => -log (primeMean (a i) (productLength (a i))) /
      decayScale (a i)) atTop := by
  have hd : Tendsto (fun i => primeGap (a i)) atTop (𝓝 0) := by
    simpa [primeGap,relGap] using hr.sub_const 1
  have he := (ha.eventually eventually_large).and
    ((eventually_deep hg).and (hd.eventually (Iio_mem_nhds zero_lt_one)))
  constructor
  · apply liminf_from_upper (f:=fun i => worstMean (a i)) (G:=fun i => decayScale (a i))
      (fun _ => scale_pos _)
    · filter_upwards [he] with i hi
      exact log_control hi.1.2 hi.2.1 (le_of_lt hi.2.2)
        (prime_decay hi.1.1 hi.1.2 hi.2.1).1
    exact fun _ hε => (close_upper ha hr hg hε).mono fun _ h => h.1
  · apply liminf_from_upper (f:=fun i => primeMean (a i) (productLength (a i)))
      (G:=fun i => decayScale (a i)) (fun _ => scale_pos _)
    · filter_upwards [he] with i hi
      exact log_control hi.1.2 hi.2.1 (le_of_lt hi.2.2)
        (product_lower hi.1.1 hi.1.2 hi.2.1)
    intro ε hε
    filter_upwards [close_upper ha hr hg hε] with i hi
    exact hi.2 _ (product_long _) (dvd_mul_left _ _) (dvd_mul_right _ _)

end Delay.SharpSum
#print axioms Delay.SharpSum.speed_eq
#print axioms Delay.SharpSum.count_bound
#print axioms Delay.SharpSum.near_sum
#print axioms Delay.SharpSum.lag_cover
#print axioms Delay.SharpSum.lag_bound
#print axioms Delay.SharpSum.time_sum
#print axioms Delay.SharpSum.all_times
#print axioms Delay.SharpSum.coprime_near
#print axioms Delay.SharpSum.local_of_single
#print axioms Delay.SharpSum.scale_eq
#print axioms Delay.SharpSum.local_rate
#print axioms Delay.SharpSum.delay_envelope
#print axioms Delay.SharpSum.separated_far
#print axioms Delay.SharpSum.prime_envelope
#print axioms Delay.SharpSum.distant_dominates
#print axioms Delay.SharpSum.absorb_cube
#print axioms Delay.SharpSum.quota_ratio
#print axioms Delay.SharpSum.close_scale
#print axioms Delay.SharpSum.eventually_deep
#print axioms Delay.SharpSum.eventually_absorb
#print axioms Delay.SharpSum.coefficient_limit
#print axioms Delay.SharpSum.eventually_rate
#print axioms Delay.SharpSum.eventual_envelope
#print axioms Delay.SharpSum.close_upper
#print axioms Delay.SharpSum.product_lower
#print axioms Delay.SharpSum.log_control
#print axioms Delay.SharpSum.liminf_from_upper
#print axioms Delay.SharpSum.close_liminf
