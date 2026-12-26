import CenteredThresholds
open Real Filter Topology Finset
noncomputable section
namespace Delay.Observation
open SharpSum
variable {a H : ℕ → ℕ} {k L : ℕ}

def lin (d x : ℝ) := (exp (d*x)-1)/d
def quad (d x : ℝ) := (exp (d*x)-1-d*x)/d^2

lemma quad_err {d x : ℝ} (hd : 0 < d) (hx : |d*x| ≤ 1) :
    |quad d x - x^2/2| ≤ d * |x|^3 := by
  have he := Real.exp_bound hx (n:=3) (by decide)
  norm_num [sum_range_succ,Nat.factorial,abs_mul,abs_of_pos hd] at he
  unfold quad
  rw [div_sub' (by positivity : d^2 ≠ 0),abs_div,abs_of_pos (by positivity : 0 < d^2),
    div_le_iff₀ (by positivity)]
  convert he.trans (show _ ≤ d*|x|^3*d^2 by
    linarith only [show 0 ≤ d^3*|x|^3 by positivity]) using 2
  ring

lemma approx_limit {f g e : ℕ → ℝ} {b : ℝ} (hg : Tendsto g atTop (𝓝 b))
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ i in atTop, |f i - g i| ≤ e i) :
    Tendsto f atTop (𝓝 b) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hg.sub he : Tendsto (fun i => g i - e i) atTop (𝓝 b))
    (by simpa using hg.add he : Tendsto (fun i => g i + e i) atTop (𝓝 b))
    (h.mono fun i hi => by linarith only [(abs_le.mp hi).1])
    (h.mono fun i hi => by linarith only [(abs_le.mp hi).2])

lemma Regime.quad_limit (r : Regime a) (x : ℝ) :
    Tendsto (fun i => quad (primeGap (a i)) x) atTop (𝓝 (x^2/2)) := by
  have ht : Tendsto (fun i => |primeGap (a i)*x|) atTop (𝓝 0) := by
    simpa using (r.delta_zero.mul_const x).abs
  apply approx_limit (g:=fun _ => x^2/2) (e:=fun i => primeGap (a i)*|x|^3)
    tendsto_const_nhds (by simpa using r.delta_zero.mul_const (|x|^3))
  filter_upwards [ht.eventually (Iio_mem_nhds zero_lt_one)] with i h
  exact quad_err (delta_pos _) (le_of_lt h)

lemma Regime.lin_limit (r : Regime a) (x : ℝ) :
    Tendsto (fun i => lin (primeGap (a i)) x) atTop (𝓝 x) := by
  have h := (r.delta_zero.mul (r.quad_limit x)).add_const x
  rw [zero_mul,zero_add] at h
  apply h.congr'
  filter_upwards with i
  have hd := delta_pos (a i)
  unfold lin quad
  field_simp
  ring

def col (L m : ℕ) := Relative.law L m (fun x => x)
def firstC (k L : ℕ) := (leastPrime k:ℝ)*col L (leastPrime k)
def secondC (k L : ℕ) := (leastPrime k:ℝ)*col L (secondPrime k)
def bothC (k L : ℕ) := (leastPrime k:ℝ)*col L (leastPrime k * secondPrime k)

lemma col_multiple {m : ℕ} (hm : 0 < m) (hL : 0 < L) (hd : m ∣ L) :
    col L m = 1/(m:ℝ) := by
  let c : Joint.Model := ⟨L,m,m,0,0,hm,le_rfl,Nat.le_of_dvd hL hd⟩
  exact c.collision_multiple hm c.hh hd

lemma col_large {m : ℕ} (hL : 0 < L) (hm : L ≤ m) : col L m = 1/(L:ℝ) := by
  have hh : 0 < m := hL.trans_le hm
  unfold col Relative.law
  apply Eq.trans _ (av_const hL _)
  apply av_congr
  intro i hi
  change w L m (i%m) = _
  rw [Nat.mod_eq_of_lt (hi.trans_le hm),wcount (hi.trans_le hm)]
  rcases hm.eq_or_lt with h|h
  · subst m
    simp [Nat.div_self hL,ind]
  simp [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,ind,hi]

lemma short_collisions (hh : secondPrime k ≤ shortLength k) :
    firstC k (shortLength k) = 1 ∧ secondC k (shortLength k) = 1 - primeGap k/2 ∧
    bothC k (shortLength k) = 1/2 := by
  have hq := (least_spec k).1.pos
  have hp := (second_spec k).1.1.two_le
  have hL : 0 < shortLength k := by unfold shortLength; positivity
  have h1 : firstC k (shortLength k) = 1 := by
    rw [firstC,col_multiple hq hL (dvd_mul_left _ _)]
    field_simp
  refine ⟨h1,?_,?_⟩
  · have he := short_factor hh
    unfold factor Relative.moment Relative.diff at he
    simp only [pow_one] at he
    rw [div_eq_iff (delta_pos k).ne'] at he
    unfold firstC col at h1
    unfold secondC col
    linarith only [he,h1]
  · have hu : shortLength k ≤ leastPrime k * secondPrime k := by
      rw [shortLength,mul_comm]
      gcongr
    rw [bothC,col_large hL hu,shortLength]
    push_cast
    field_simp

lemma product_collisions (k : ℕ) :
    firstC k (productLength k) = 1 ∧
    secondC k (productLength k) = ((secondPrime k:ℝ)/leastPrime k)⁻¹ ∧
    bothC k (productLength k) = 1/(secondPrime k:ℝ) := by
  have hq := (least_spec k).1.pos
  have hp := (second_spec k).1.1.pos
  have hL : 0 < productLength k := Nat.mul_pos hp hq
  have he : leastPrime k * secondPrime k ∣ productLength k := by
    rw [productLength,mul_comm]
  rw [firstC,secondC,bothC,col_multiple hq hL (dvd_mul_left _ _),
    col_multiple hp hL (dvd_mul_right _ _),col_multiple (Nat.mul_pos hq hp) hL he]
  constructor
  · field_simp
  constructor <;> push_cast <;> field_simp

end Delay.Observation
