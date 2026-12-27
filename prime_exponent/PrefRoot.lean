import PrefRecurrence
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Prefactor
open Endpoint SharpSum
variable {H N p q t m n d j k : ℕ} {S : State} {a : ℕ → ℕ} {A : State → Prop}
variable {x y z : ℕ} {F U : State} {b u v w : ℝ}

/-- The positive root of (H-2j)w² + (H-N)w = N, in stable form. -/
def root (H N j : ℕ) : ℝ :=
  2*N / ((H:ℝ)-N+√(((H:ℝ)-N)^2 + 4*((H:ℝ)-2*j)*N))

lemma root_spec (h : Room H N q d) (hj : j ≤ d) :
    let r := root H N j
    0 < r ∧ r ≤ 2*((N:ℝ)/H) ∧ r ≤ 1/4 ∧
    ((H:ℝ)-N)*r+((H:ℝ)-2*j)*r^2=N := by
  have ⟨hs,hd,hn,hq⟩ := h
  have h1 : 8*(N:ℝ) ≤ H := by exact_mod_cast (by omega : 8*N ≤ H)
  have h2 : 2*(j:ℝ) < H := by exact_mod_cast (by omega : 2*j < H)
  have h0 : 0 < (N:ℝ) := by positivity
  have hH : 0 < (H:ℝ) := by linarith
  let a := (H:ℝ)-N
  let b := (H:ℝ)-2*j
  let v := √(a^2+4*b*N)
  have ha : 0 < a := by unfold a; linarith
  have hb : 0 < b := sub_pos.mpr h2
  have hv : 0 < v := by unfold v; positivity
  have he : v^2=a^2+4*b*N := sq_sqrt (by positivity)
  have hl : a ≤ v := by nlinarith [mul_pos hb h0]
  have hu : (H:ℝ) ≤ a+v := by unfold a at *; linarith
  have hr : 2*(N:ℝ)/(a+v) ≤ 2*((N:ℝ)/H) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hH hu
  have hc : 2*((N:ℝ)/H) ≤ 1/4 := by
    rw [← mul_div_assoc,div_le_iff₀ hH]; linarith
  refine ⟨div_pos (by positivity) (add_pos ha hv),hr,hr.trans hc,?_⟩
  change a*(2*N/(a+v))+b*(2*N/(a+v))^2=N
  field_simp
  linear_combination -he

lemma contract {h n f c r P X Y : ℝ} (hf : 0 ≤ f) (hh : 8*n ≤ h) (hn : 0 ≤ n)
    (hc : 0 ≤ c) (hc' : c ≤ h) (hr : 0 < r) (hr' : r ≤ 1/4)
    (ha : (h-n)*r+(c+f+1)*r^2=n)
    (hp : 0 ≤ P) (hx : X ≤ 1/8*P)
    (he : (n-f)*P = (h-n+1)*X+c*Y)
    (hi : h*|Y-r*X| ≤ 4*(f+2)*X) :
    h*|X-r*P| ≤ 4*(f+1)*P := by
  have hu : h/2 ≤ h-n+1+c*r := by linarith [mul_nonneg hc hr.le]
  have hv : 0 ≤ h-n+1+c*r := by linarith
  have ht : h/2*|X-r*P| ≤ |(h-n+1+c*r)*(X-r*P)| := by
    rw [abs_mul,abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have hid : (h-n+1+c*r)*(X-r*P)=((f+1)*r^2-f-r)*P-c*(Y-r*X) := by
    linear_combination -he-P*ha
  have hq : |(f+1)*r^2-f-r| ≤ f+1 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hf (sq_nonneg r),
      mul_le_mul_of_nonneg_left (show r^2 ≤ 1 by nlinarith) hf]
  have hb := (mul_le_mul_of_nonneg_right hc' (abs_nonneg (Y-r*X))).trans hi
  have hs := mul_le_mul_of_nonneg_left hx (show 0 ≤ 4*(f+2) by positivity)
  rw [hid] at ht
  have hz := ht.trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hc] at hz
  linarith only [hz,mul_le_mul_of_nonneg_right hq hp,hb,hs,mul_nonneg hf hp]

end Delay.Observation.Prefactor
