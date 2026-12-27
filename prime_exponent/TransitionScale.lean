import TransitionWitness
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Transition

/- Express the two terms in the exponential bound in units of the endpoint rate. -/
open Endpoint SharpSum
variable {H N p q t d j x y r m k : ℕ} {S F : State} {a L : ℕ → ℕ} {b : ℝ}


def len (k r : ℕ) := secondPrime k + r
def last (k r : ℕ) := gap k + r - 1
def relative (k r : ℕ) := (r:ℝ)/gap k
def bot (k r : ℕ) := (1-2*(1/(quota k:ℝ))) / lengthRatio k (len k r)
def top (k r : ℕ) := 1 / (2-lengthRatio k (len k r))
def ceiling (k r : ℕ) := hi (quota k) (leastPrime k) (last k r)
def rate (k r : ℕ) := -log (primeMean k (len k r))/width k
def gain (k r : ℕ) (b : ℝ) :=
  (1+relative k r)*(1-exp (-b))*bot k r ^ 2 - relative k r*(exp b-1)*16

lemma gap_pos (k : ℕ) : 0 < gap k := Nat.sub_pos_of_lt (second_spec _).2.1

lemma len_eq (k r : ℕ) : len k r = leastPrime k + last k r + 1 := by
  have := gap_pos k
  rw [len,Endpoint.split,last]
  omega

lemma lo_eq (k r : ℕ) : lo (quota k) (len k r) = bot k r * ((quota k:ℝ)/leastPrime k) := by
  have hq := (least_spec k).1.pos
  have hn : 0 < (quota k:ℝ) := by unfold quota; positivity
  have hh : 0 < len k r := by rw [len_eq]; omega
  unfold lo bot lengthRatio
  field_simp

lemma hi_eq (k r : ℕ) : ceiling k r = top k r * ((quota k:ℝ)/leastPrime k) := by
  have hq := (least_spec k).1.pos
  unfold ceiling hi top lengthRatio
  rw [len_eq]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (2:ℝ) - (leastPrime k + (last k r:ℝ) + 1)/leastPrime k =
      ((leastPrime k:ℝ)-last k r-1)/leastPrime k by field_simp; ring]
  rw [div_div_eq_mul_div]
  simp only [div_eq_mul_inv,one_mul]
  have he : (leastPrime k:ℝ)*(leastPrime k:ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  generalize (quota k:ℝ) = n
  linear_combination -(n * ((leastPrime k:ℝ)-last k r-1)⁻¹) * he

lemma cost_id (k r : ℕ) (b : ℝ) :
    ((len k r - leastPrime k:ℕ):ℝ)*negCost (quota k) (len k r) b -
      ((len k r - secondPrime k:ℕ):ℝ)*posCost (quota k) (leastPrime k) b =
        gain k r b * width k := by
  have hd := gap_pos k
  have hq := (least_spec k).1.pos
  have h1 : len k r - leastPrime k = gap k+r := by rw [len,Endpoint.split]; omega
  have h2 : len k r - secondPrime k = r := by rw [len]; omega
  rw [h1,h2,negCost,posCost,cap,gain,relative,width_formula,lo_eq,Nat.cast_add]
  field_simp
  ring

structure Near (a L : ℕ → ℕ) : Prop extends Regime a where
  positive : ∀ᶠ i in atTop, 0 < L i
  little : Tendsto (fun i => relative (a i) (L i)) atTop (𝓝 0)

namespace Near
variable (h : Near a L)
include h

lemma length : Tendsto (fun i => lengthRatio (a i) (len (a i) (L i))) atTop (𝓝 1) := by
  have ht := h.toRegime.ratio.add (h.little.mul h.toRegime.delta_zero)
  rw [zero_mul,add_zero] at ht
  apply ht.congr'
  filter_upwards with i
  have hd := gap_pos (a i)
  have hq := (least_spec (a i)).1.pos
  simp only [relative,primeGap,relGap,lengthRatio,len,Endpoint.split,
    Nat.cast_add]
  field_simp
  ring

lemma coefficients :
    Tendsto (fun i => bot (a i) (L i)) atTop (𝓝 1) ∧
    Tendsto (fun i => top (a i) (L i)) atTop (𝓝 1) := by
  constructor
  · simpa only [mul_zero,sub_zero,div_one] using
      ((h.toRegime.inv_quota.const_mul 2).const_sub 1).div h.length (by norm_num)
  simpa only [show (2:ℝ)-1=1 by norm_num,div_one] using
    (tendsto_const_nhds (x:=(1:ℝ))).div (h.length.const_sub 2) (by norm_num)

lemma fits :
    ∀ᶠ i in atTop,
      Room (len (a i) (L i)) (quota (a i)) (leastPrime (a i)) (last (a i) (L i)) ∧
      2*(len (a i) (L i) - leastPrime (a i)) ≤ leastPrime (a i) := by
  filter_upwards [h.grow.eventually eventually_large,h.positive,
    h.toRegime.sparse.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/32)),
    h.length.eventually (Iio_mem_nhds (by norm_num : (1:ℝ) < 3/2))]
    with i hi' hr hs hl
  have hq := (least_spec (a i)).1.pos
  have hn : (quota (a i):ℝ)/leastPrime (a i) < 1/32 := hs
  have hh : (len (a i) (L i):ℝ)/leastPrime (a i) < 3/2 := hl
  rw [div_lt_iff₀ (by positivity)] at hn hh
  have hb : 8*(quota (a i):ℝ)+len (a i) (L i) ≤ 2*leastPrime (a i) := by linarith
  have hc : 8*quota (a i)+len (a i) (L i) ≤ 2*leastPrime (a i) := by exact_mod_cast hb
  have he := len_eq (a i) (L i)
  have hd := gap_pos (a i)
  have hf : 2*len (a i) (L i) ≤ 3*leastPrime (a i) := by
    exact_mod_cast (show 2*(len (a i) (L i):ℝ) ≤ 3*leastPrime (a i) by linarith)
  exact ⟨⟨he,by unfold last; omega,(large_N hi'.2).1,by omega⟩,by omega⟩

lemma gains (b : ℝ) :
    Tendsto (fun i => gain (a i) (L i) b) atTop (𝓝 (1-exp (-b))) := by
  have ht := (((h.little.const_add 1).mul_const (1-exp (-b))).mul
    (h.coefficients.1.pow 2)).sub ((h.little.mul_const (exp b-1)).mul_const 16)
  simpa only [add_zero,one_mul,one_pow,mul_one,zero_mul,sub_zero] using ht

end Near
end Delay.Observation.Transition
