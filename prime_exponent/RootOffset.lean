import RootBounded
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}


lemma offset_id (hp : secondPrime k < H) :
    let r := H-secondPrime k
    Eroot k H / width k =
      (1/((H:ℝ)/leastPrime k))^2 * profile (1+relative k r) (relative k r) := by
  let d := gap k
  let r := H-secondPrime k
  have hd : 0 < d := gap_pos k
  have hq := (least_spec k).1.pos
  have hqp := (second_spec k).2.1
  have hs : H-leastPrime k=d+r := by unfold d gap r; omega
  have hn : 0 < quota k := by unfold quota; positivity
  have hH : 0 < H := by omega
  have he : profile ((d+r:ℕ):ℝ) r = d*profile (1+relative k r) (relative k r) := by
    have h1 : ((d+r:ℕ):ℝ) = (d:ℝ)*(1+relative k r) := by
      change _ = (d:ℝ)*(1+(r:ℝ)/d)
      rw [Nat.cast_add,mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
    have h2 : √(r:ℝ) = √(d:ℝ)*√(relative k r) := by
      rw [← sqrt_mul (by positivity)]
      change _ = √((d:ℝ)*((r:ℝ)/d))
      rw [mul_div_cancel₀ _ (by positivity)]
    rw [profile,h1,sqrt_mul (by positivity),h2,← mul_sub,mul_pow,sq_sqrt (by positivity)]
    rfl
  dsimp only
  rw [Eroot,energy,hs,he,width_formula]
  change ((quota k:ℝ)/H)^2 * (d * profile (1+relative k r) (relative k r)) /
    (d*((quota k:ℝ)/leastPrime k)^2) = _
  field_simp
  rfl

lemma tiny (h : Window a L)
    (ht : Tendsto (fun i => relative (a i) (L i-secondPrime (a i))) atTop (𝓝 0)) :
    Tendsto (fun i => normalized (a i) (L i)) atTop (𝓝 1) := by
  have hn : Near a (fun i => L i-secondPrime (a i)) :=
    ⟨h.toRegime,h.past.mono fun _ hi => Nat.sub_pos_of_lt hi,ht⟩
  have he : Tendsto (fun i => Eroot (a i) (L i)/width (a i)) atTop (𝓝 1) := by
    have hu := ((h.ratioH.inv₀ one_ne_zero).pow 2).mul
      ((((ht.const_add 1).sqrt).sub ht.sqrt).pow 2)
    norm_num at hu
    apply hu.congr'
    filter_upwards [h.past] with i hi
    rw [offset_id hi,one_div,inv_div]
    rfl
  have hu := (near_rate hn).div he one_ne_zero
  rw [div_one] at hu
  apply hu.congr'
  filter_upwards [h.past] with i hi
  change Transition.rate (a i) (L i-secondPrime (a i)) / (Eroot (a i) (L i)/width (a i)) = _
  rw [Transition.rate,len,Nat.add_sub_of_le hi.le,div_div_div_cancel_right₀ (width_pos _).ne']
  rfl

lemma shape_bound (hp : secondPrime k < H) (hb : 0 < b)
    (hr : b ≤ relative k (H-secondPrime k)) :
    shape k H ≤ √(1+1/b) := by
  have hd := gap_pos k
  have hqp := (second_spec k).2.1
  have he : H-leastPrime k = gap k + (H-secondPrime k) := by unfold gap; omega
  have hr' := (le_div_iff₀ (by positivity : (0:ℝ)<gap k)).mp hr
  have hx : (0:ℝ)<((H-secondPrime k:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hp
  rw [shape,base,← sqrt_div (by positivity),he,Nat.cast_add]
  apply sqrt_le_sqrt
  rw [add_div,div_self hx.ne',add_comm]
  exact add_le_add le_rfl ((div_le_div_iff₀ hx hb).mpr (by linarith))
end Delay.Observation.RootLaw
