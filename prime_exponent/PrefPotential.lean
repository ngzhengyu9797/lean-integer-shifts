import PrefStep
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Prefactor
open Endpoint SharpSum
variable {H N p q t m n d j k : ℕ} {S : State} {a : ℕ → ℕ} {A : State → Prop}
variable {x y z : ℕ} {F U : State} {b u v w : ℝ}

/-- Logarithm of the generating function evaluated at odds x/(1-x),
minus N times the log odds. -/
def phi (H N j : ℕ) (b : ℝ) :=
  j*log (1-b^2) - N*log b - ((H:ℝ)-N)*log (1-b)

lemma log_mix (hb : 0 ≤ b) (hb' : b ≤ 1) (hu : 0 < u) :
    b*log u ≤ log (1-b+b*u) := by
  let v := 1-b+b*u
  have hv : 0 < v := by
    by_cases he : b=0
    · simp [v,he]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hb') (mul_pos (lt_of_le_of_ne hb (Ne.symm he)) hu)
  have h1 := log_le_sub_one_of_pos (div_pos hu hv)
  have h2 := log_le_sub_one_of_pos (div_pos zero_lt_one hv)
  rw [log_div hu.ne' hv.ne'] at h1
  rw [log_div one_ne_zero hv.ne',log_one] at h2
  have he : b*(u/v-1)+(1-b)*(1/v-1)=0 := by
    field_simp
    unfold v
    ring
  change _ ≤ log v
  linarith only [mul_le_mul_of_nonneg_left h1 hb,
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hb'),he]

lemma phi_alt (hb : 0 < b) (hu : b < 1) (H N j : ℕ) :
    phi H N j b = ((H:ℝ)-2*j)*(-log (1-b)) +
      j*(log (1+b)-log (1-b)) - N*(log b-log (1-b)) := by
  rw [phi,show 1-b^2=(1-b)*(1+b) by ring,log_mul (sub_pos.mpr hu).ne' (by positivity)]
  ring

lemma tangent (hb : 0 < b) (hb' : b < 1) (hu : 0 < u) (hu' : u < 1)
    (hj : 2*j ≤ H)
    (he : ((H:ℝ)-N)*b+((H:ℝ)-2*j)*b^2=N) :
    phi H N j b ≤ phi H N j u := by
  have hb1 := sub_pos.mpr hb'
  have hu1 := sub_pos.mpr hu'
  let z := u*(1-b)/(b*(1-u))
  have hz : 0 < z := by unfold z; positivity
  have ha := log_mix hb.le hb'.le hz
  have hd := log_mix (by positivity : 0 ≤ 2*b/(1+b))
    ((div_le_one (by positivity)).mpr (by linarith)) hz
  have e1 : 1-b+b*z=(1-b)/(1-u) := by unfold z; field_simp; ring
  have e2 : 1-2*b/(1+b)+2*b/(1+b)*z=(1+u)*(1-b)/((1+b)*(1-u)) := by
    unfold z; field_simp; ring
  rw [e1,log_div hb1.ne' hu1.ne'] at ha
  rw [e2,log_div (by positivity : (1+u)*(1-b) ≠ 0) (by positivity),log_mul (by positivity) hb1.ne',
    log_mul (by positivity) hu1.ne'] at hd
  have hw : ((H:ℝ)-2*j)*b+j*(2*b/(1+b))=N := by
    field_simp
    linarith only [he]
  have hg : log z = log u + log (1-b) - (log b + log (1-u)) := by
    unfold z
    rw [log_div (by positivity) (by positivity),log_mul hu.ne' hb1.ne',
      log_mul hb.ne' hu1.ne']
  have hs : 0 ≤ (H:ℝ)-2*j := sub_nonneg.mpr (by exact_mod_cast hj)
  have ht := add_le_add (mul_le_mul_of_nonneg_left ha hs)
    (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) j))
  rw [← mul_assoc,← mul_assoc (j:ℝ),← add_mul,hw,hg] at ht
  rw [phi_alt hb hb',phi_alt hu hu']
  linarith only [ht]

end Delay.Observation.Prefactor
