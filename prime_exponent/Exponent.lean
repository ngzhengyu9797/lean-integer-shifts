import LogDelay
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
open Real
variable {H N p q t r k d : ℕ}
variable {L W D F x y z a : ℝ}

open Filter

def exponentAt (k : ℕ) := reward k / height k

def SmallPenalty : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ k : ℕ in atTop, primePenalty k < ε * height k

lemma large_height (hx : 0 < x) (y : ℝ) : ∀ᶠ k : ℕ in atTop, y < x * height k := by
  filter_upwards [height_grows.eventually (eventually_gt_atTop (y/x))] with k h
  exact (div_lt_iff₀' hx).mp h

lemma height_pos : ∀ᶠ k : ℕ in atTop, 0 < height k :=
  height_grows.eventually (eventually_gt_atTop 0)

lemma exponent_nonneg : ∀ᶠ k in atTop, 0 ≤ exponentAt k := by
  filter_upwards [eventually_large,height_pos] with k h hh
  exact div_nonneg (reward_bounds h.1 h.2).1 hh.le

lemma exponent_upper (hx : 0 < x) : ∀ᶠ k in atTop, exponentAt k ≤ 1/3+x := by
  filter_upwards [eventually_large,height_pos,large_height hx (log (1+10^50))] with k h hh ho
  rw [exponentAt, div_le_iff₀ hh]
  apply (reward_bounds h.1 h.2).2.trans
  exact (add_le_add le_rfl ho.le).trans_eq (by ring)

theorem exponent_ceiling : limsup exponentAt atTop ≤ 1/3 := by
  apply le_of_forall_pos_lt_add
  intro ε he
  have h := limsup_le_of_le
    (isBoundedUnder_of_eventually_ge exponent_nonneg).isCoboundedUnder_le
    (exponent_upper (half_pos he))
  linarith

lemma exponent_of_small (hp : SmallPenalty) : 1/3 ≤ limsup exponentAt atTop := by
  apply le_of_forall_pos_lt_add
  intro ε he
  have hl : 0 < loss := by unfold loss; norm_num
  have hh := hp (ε/(4*loss)) (by positivity)
  have hf : ∃ᶠ k in atTop, 1/3 - ε/2 ≤ exponentAt k := by
    apply (hh.and_eventually (eventually_large.and (height_pos.and
      (large_height (show 0 < ε/4 by positivity) loss)))).mono
    rintro k ⟨hc,⟨hk,hn⟩,ht,ho⟩
    rw [exponentAt, le_div_iff₀ ht]
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at hc
    linarith only [reward_lower hk hn,ho,hc]
  have h := le_limsup_of_frequently_le hf
    (isBoundedUnder_of_eventually_le (exponent_upper (show (0:ℝ) < 1 by norm_num)))
  linarith

lemma small_of_exponent (he : limsup exponentAt atTop = 1/3) : SmallPenalty := by
  intro ε hε
  have hl : 0 < loss := by unfold loss; norm_num
  let u := min (ε/(4*loss)) (1/(12*loss))
  have hu : 0 < u := by unfold u; positivity
  have hu1 : u*(4*loss) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hu2 : u*(12*loss) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hf : ∃ᶠ k in atTop, 1/3-u/2 < exponentAt k :=
    frequently_lt_of_lt_limsup (isBoundedUnder_of_eventually_ge exponent_nonneg).isCoboundedUnder_le
      (by rw [he]; linarith)
  apply (hf.and_eventually (eventually_large.and (height_pos.and
    ((large_height hu offset).and (large_height (half_pos hu) (log (1+baseCost))))))).mono
  rintro k ⟨hr,⟨hk,hn⟩,ht,ho,hb⟩
  have h1 := mul_lt_mul_of_pos_left ho hl
  have h2 : loss*(offset+u*height k) < height k/3 := by
    linarith only [ht,h1,mul_le_mul_of_nonneg_right hu2 ht.le]
  rcases reward_split hk hn (mul_pos hu ht).le h2 with h|h
  · linarith only [h,h1,mul_le_mul_of_nonneg_right hu1 ht.le,mul_pos hε ht]
  · rw [exponentAt, lt_div_iff₀ ht] at hr
    linarith only [h,hr,hb]

theorem exponent_criterion : limsup exponentAt atTop = 1/3 ↔ SmallPenalty :=
  ⟨small_of_exponent,fun hp => le_antisymm exponent_ceiling (exponent_of_small hp)⟩

end Delay
