import EndpointLog
import BoundaryJump
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Endpoint

/- Compare both exponents with the width d (N/q)^2, where d = p - q. -/
variable {H N p q t d j x y : ℕ} {S : State} {A : State → Prop}

open SharpSum
variable {a : ℕ → ℕ} {k : ℕ}

def gap (k : ℕ) := secondPrime k - leastPrime k
def size (k : ℕ) := secondPrime k + 1
def low (k : ℕ) := lo (quota k) (size k)
def high (k : ℕ) := hi (quota k) (leastPrime k) (gap k)
def factor (k : ℕ) := (1-2*(1/(quota k:ℝ))) / lengthRatio k (size k)
def other (k : ℕ) := 1 / (2-lengthRatio k (size k))

lemma split (k : ℕ) : secondPrime k = leastPrime k + gap k := by
  have := (second_spec k).2.1
  unfold gap
  omega

lemma width_formula (k : ℕ) :
    width k = (gap k:ℝ) * ((quota k:ℝ) / leastPrime k)^2 := by
  have hq := (least_spec k).1.pos
  rw [width,primeGap,relGap,split k,Nat.cast_add]
  field_simp
  ring

lemma low_eq (k : ℕ) : low k = factor k * ((quota k:ℝ)/leastPrime k) := by
  have hq := (least_spec k).1.pos
  have hn : 0 < (quota k:ℝ) := by unfold quota; positivity
  have hh : 0 < size k := Nat.succ_pos _
  unfold low lo factor lengthRatio
  field_simp

lemma high_eq (k : ℕ) : high k = other k * ((quota k:ℝ)/leastPrime k) := by
  have hq := (least_spec k).1.pos
  unfold high hi other lengthRatio size
  rw [split k]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (2:ℝ) - (leastPrime k + (gap k:ℝ) + 1)/leastPrime k =
      ((leastPrime k:ℝ)-gap k-1)/leastPrime k by field_simp; ring]
  rw [div_div_eq_mul_div]
  simp only [div_eq_mul_inv,one_mul]
  have he : (leastPrime k:ℝ)*(leastPrime k:ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  generalize (quota k:ℝ) = n
  linear_combination -(n * ((leastPrime k:ℝ)-gap k-1)⁻¹) * he

lemma factors (r : Regime a) :
    Tendsto (fun i => factor (a i)) atTop (𝓝 1) ∧
    Tendsto (fun i => other (a i)) atTop (𝓝 1) := by
  have h : Tendsto (fun i => lengthRatio (a i) (size (a i))) atTop (𝓝 1) :=
    Boundary.next_length r
  constructor
  · simpa only [mul_zero,sub_zero,div_one] using
      ((r.inv_quota.const_mul 2).const_sub 1).div h (by norm_num)
  simpa only [show (2:ℝ)-1=1 by norm_num,div_one] using (tendsto_const_nhds (x:=(1:ℝ))).div (h.const_sub 2) (by norm_num)

lemma room (r : Regime a) :
    ∀ᶠ i in atTop, Room (size (a i)) (quota (a i)) (leastPrime (a i)) (gap (a i)) := by
  filter_upwards [r.grow.eventually eventually_large,
    r.sparse.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/32)),
    (Boundary.next_length r).eventually (Iio_mem_nhds (by norm_num : (1:ℝ) < 3/2))]
    with i hi hs hl
  have hq := (least_spec (a i)).1.pos
  have hn : (quota (a i):ℝ)/leastPrime (a i) < 1/32 := hs
  have hh : (size (a i):ℝ)/leastPrime (a i) < 3/2 := hl
  rw [div_lt_iff₀ (by positivity)] at hn hh
  have hb : 8*(quota (a i):ℝ)+size (a i) ≤ 2*leastPrime (a i) := by linarith
  have hc : 8*quota (a i)+size (a i) ≤ 2*leastPrime (a i) := by exact_mod_cast hb
  have he : size (a i) = leastPrime (a i) + gap (a i) + 1 := by rw [size,split]
  exact ⟨he,Nat.sub_pos_of_lt (second_spec _).2.1,(large_N hi.2).1,by omega⟩

lemma height_limit (r : Regime a) :
    Tendsto (fun i => height (a i)/width (a i)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r.scale
  · filter_upwards [r.grow.eventually height_pos] with i hi
    exact div_nonneg hi.le (width_pos _).le
  filter_upwards [r.grow.eventually height_pos,
    r.delta_zero.eventually (Iio_mem_nhds zero_lt_one)] with i hi hd
  apply div_le_div_of_nonneg_left hi.le (SharpSum.scale_pos _)
  rw [Observation.scale_eq (le_of_lt hd),width]
  have hd' : primeGap (a i) < 1 := hd
  exact mul_le_mul_of_nonneg_right (by nlinarith [delta_pos (a i)]) (by positivity)

lemma small_scale (r : Regime a) :
    ∀ᶠ i in atTop, (gap (a i):ℝ)*low (a i)^2 ≤ (1/(3*10^10))*(quota (a i):ℝ) := by
  have h := (r.delta_zero.mul r.sparse).mul ((factors r).1.pow 2)
  rw [zero_mul,zero_mul] at h
  filter_upwards [h.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/(3*10^10)))]
    with i hi'
  have ht : primeGap (a i) * ((quota (a i):ℝ)/leastPrime (a i)) * factor (a i)^2 <
      1/(3*10^10) := hi'
  have hn : 0 < (quota (a i):ℝ) := by unfold quota; positivity
  have he : (gap (a i):ℝ)*low (a i)^2 = width (a i)*factor (a i)^2 := by
    rw [width_formula,low_eq]; ring
  rw [he,width]
  convert mul_le_mul_of_nonneg_right ht.le hn.le using 1
  ring

end Delay.Observation.Endpoint
