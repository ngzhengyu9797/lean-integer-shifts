import RootGlobal
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}


/-- Throughout the first interval the counts reduce to H-q and H-p. -/
theorem square_root_law (h : Regime a)
    (hp : ∀ᶠ i in atTop, secondPrime (a i) < L i)
    (hh : ∀ᶠ i in atTop, L i ≤ 2*leastPrime (a i)) :
    Tendsto (fun i => normalized (a i) (L i)) atTop (𝓝 1) := by
  apply (pair_count_law h hp).congr'
  filter_upwards [hp,hh] with i hi hu
  rw [pairRate,short_id hi hu,normalized]

/-- The coefficient at any finite limiting displacement in prime gaps. -/
theorem offset_limit (h : Regime a) (hr : ∀ᶠ i in atTop, 0 < L i)
    (ht : Tendsto (fun i => relative (a i) (L i)) atTop (𝓝 u)) :
    Tendsto (fun i => -log (primeMean (a i) (secondPrime (a i)+L i))/width (a i))
      atTop (𝓝 ((√(1+u)-√u)^2)) := by
  let H := fun i => secondPrime (a i)+L i
  have hp : ∀ᶠ i in atTop, secondPrime (a i) < H i :=
    hr.mono fun _ hi => Nat.lt_add_of_pos_right hi
  have hl : Tendsto (fun i => (H i:ℝ)/leastPrime (a i)) atTop (𝓝 1) := by
    have hu := h.ratio.add (ht.mul h.delta_zero)
    rw [mul_zero,add_zero] at hu
    apply hu.congr'
    filter_upwards with i
    have hq := (least_spec (a i)).1.pos
    have hg := gap_pos (a i)
    have hs := Endpoint.split (a i)
    simp only [H,Nat.cast_add,relative,primeGap,relGap]
    rw [hs,Nat.cast_add]
    field_simp
    ring
  have hw : Window a H := ⟨h,hp,hl⟩
  have he : Tendsto (fun i => Eroot (a i) (H i)/width (a i)) atTop (𝓝 ((√(1+u)-√u)^2)) := by
    have hu := ((hl.inv₀ one_ne_zero).pow 2).mul
      ((((ht.const_add 1).sqrt).sub ht.sqrt).pow 2)
    rw [inv_one,one_pow,one_mul] at hu
    apply hu.congr'
    filter_upwards [hp] with i hi
    rw [offset_id hi,one_div,show H i-secondPrime (a i) = L i by unfold H; omega]
    rfl
  have hu := (transition hw).mul he
  rw [one_mul] at hu
  apply hu.congr'
  filter_upwards [hw.grows.eventually (eventually_gt_atTop 0)] with i hi
  change -log (primeMean (a i) (H i))/Eroot (a i) (H i) *
    (Eroot (a i) (H i)/width (a i)) = _
  rw [← mul_div_assoc,div_mul_cancel₀ _ hi.ne']
end Delay.Observation.RootLaw

#print axioms Delay.Observation.RootLaw.short_pairs
#print axioms Delay.Observation.RootLaw.short_id
#print axioms Delay.Observation.RootLaw.pairs_mass
#print axioms Delay.Observation.RootLaw.pair_id
#print axioms Delay.Observation.RootLaw.normalized_id
#print axioms Delay.Observation.RootLaw.transfer
#print axioms Delay.Observation.RootLaw.long_rate
#print axioms Delay.Observation.RootLaw.cell_rate
#print axioms Delay.Observation.RootLaw.limit_rate
#print axioms Delay.Observation.RootLaw.global_rate
#print axioms Delay.Observation.RootLaw.pair_count_law
#print axioms Delay.Observation.RootLaw.square_root_law
#print axioms Delay.Observation.RootLaw.offset_limit
