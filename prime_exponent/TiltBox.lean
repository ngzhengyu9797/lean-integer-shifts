import MomentLimits
open Real Filter Topology
noncomputable section
namespace Delay.Observation
open SharpSum
variable {a H : ℕ → ℕ} {u x y b c z s : ℝ} {k L : ℕ}

/-- The weighted contribution allowed for one side of the complement. -/
def side (k L : ℕ) (x y c : ℝ) (v : State) :=
  exp (-(decayScale k)*c) * weight k L x y v

lemma side_le (k L : ℕ) (x y b c : ℝ) (v : State)
    (h : b*Y k L v + -b*V k L v + c ≤ x*Y k L v + y*V k L v) :
    weight k L b (-b) v ≤ side k L x y c v := by
  unfold side weight
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h (SharpSum.scale_pos k).le]

lemma pointwise_box (k L : ℕ) (hb : 0 < b) (z : ℝ) (hs : 0 < s) (v : State) :
    weight k L b (-b) v ≤
    exp (decayScale k*(2*b*(z+s))) * ind (box k L z s v) +
    side k L (b+s) (-b) (s*z+s^2) v +
    side k L (b-s) (-b) (-s*z+s^2) v +
    side k L b (-b+s) (-s*z+s^2) v +
    side k L b (-b-s) (s*z+s^2) v := by
  have hn (x y c : ℝ) : 0 ≤ side k L x y c v :=
    mul_nonneg (exp_pos _).le (exp_pos _).le
  have hn1 := hn (b+s) (-b) (s*z+s^2)
  have hn2 := hn (b-s) (-b) (-s*z+s^2)
  have hn3 := hn b (-b+s) (-s*z+s^2)
  have hn4 := hn b (-b-s) (s*z+s^2)
  have hn0 := mul_nonneg (exp_pos (decayScale k*(2*b*(z+s)))).le (ind_nn (box k L z s v))
  by_cases h : box k L z s v
  · have h0 : weight k L b (-b) v ≤
        exp (decayScale k*(2*b*(z+s))) * ind (box k L z s v) := by
      rw [ind,if_pos h,mul_one,weight,exp_le_exp]
      apply mul_le_mul_of_nonneg_left _ (SharpSum.scale_pos k).le
      change |Y k L v - z| < s ∧ |V k L v + z| < s at h
      linarith only [mul_lt_mul_of_pos_left (abs_lt.mp h.1).2 hb,
        mul_lt_mul_of_pos_left (abs_lt.mp h.2).1 hb]
    linarith only [h0,hn1,hn2,hn3,hn4]
  change ¬ (|Y k L v - z| < s ∧ |V k L v + z| < s) at h
  rw [abs_lt,abs_lt] at h
  push Not at h
  by_cases h1 : -s < Y k L v - z
  · by_cases h2 : Y k L v - z < s
    · have h3 := h ⟨h1,h2⟩
      by_cases h4 : -s < V k L v + z
      · have h5 := side_le k L b (-b+s) b (-s*z+s^2) v (by
          linarith only [mul_le_mul_of_nonneg_left (h3 h4) hs.le])
        linarith only [h5,hn0,hn1,hn2,hn4]
      · have h5 := side_le k L b (-b-s) b (s*z+s^2) v (by
          linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt h4) hs.le])
        linarith only [h5,hn0,hn1,hn2,hn3]
    · have h5 := side_le k L (b+s) (-b) b (s*z+s^2) v (by
        linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt h2) hs.le])
      linarith only [h5,hn0,hn2,hn3,hn4]
  · have h5 := side_le k L (b-s) (-b) b (-s*z+s^2) v (by
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt h1) hs.le])
    linarith only [h5,hn0,hn1,hn3,hn4]

def cost (k L : ℕ) (x y c : ℝ) := exp (-(decayScale k)*c) * massExp k L x y

lemma tilted_box (k L : ℕ) (hb : 0 < b) (z : ℝ) (hs : 0 < s) :
    massExp k L b (-b) ≤
    exp (decayScale k*(2*b*(z+s))) * boxProb k L z s +
    cost k L (b+s) (-b) (s*z+s^2) +
    cost k L (b-s) (-b) (-s*z+s^2) +
    cost k L b (-b+s) (-s*z+s^2) +
    cost k L b (-b-s) (s*z+s^2) := by
  have h := E_mono (H:=L) (t:=tick k L) (S:=∅) (pointwise_box k L hb z hs)
  simp only [side,E_add,E_mul] at h
  exact h

/-- A strict inequality between limiting exponents makes one shifted
moment less than a sixth of the original tilted moment. -/
lemma side_small (r : Regime a) (hh : Fits a H) (hl : MomentLimit a H u)
    (hd : limitForm u x y - c < limitForm u b (-b)) :
    ∀ᶠ i in atTop, cost (a i) (H (a i)) x y c ≤ massExp (a i) (H (a i)) b (-b) / 6 := by
  have hz : Tendsto (fun i => log 6 / decayScale (a i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop r.scale_grows
  have he := (((hl x y).sub_const c).add hz).eventually_lt (hl b (-b)) (by simpa using hd)
  filter_upwards [he,hh] with i hi hL
  have hp := (second_spec (a i)).1.1.pos.trans_le hL
  unfold cost
  rw [logRate_exact hp x y,logRate_exact hp b (-b),le_div_iff₀ (by norm_num)]
  conv_lhs => rhs; rw [← exp_log (by norm_num : (0:ℝ) < 6)]
  rw [← exp_add,← exp_add,exp_le_exp]
  have hg := SharpSum.scale_pos (a i)
  have h := mul_le_mul_of_nonneg_left hi.le hg.le
  rw [mul_add,mul_div_cancel₀ _ hg.ne'] at h
  linarith only [h]

end Delay.Observation
