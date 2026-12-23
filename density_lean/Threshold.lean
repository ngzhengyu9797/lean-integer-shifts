import Tail
import Places

open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace ShiftDensity
variable {m N p H B q : ℕ} {r : ℕ → ℕ}

lemma translate (x : Tuple m) (a : ℕ) :
    Universal r (fun i => x i + a) ↔ Universal r x := by
  have h (p : ℕ) (hp : p.Prime) :
      Good r p (fun i => x i + a) ↔ Good r p x := by
    let f (t : ℕ) := (t + a) % p
    have e : red p (fun i => x i + a) = f ∘ red p x := by
      funext i
      exact ((red_eq (p:=p) x i).add_right a)
    have hi : Set.InjOn f ↑(univ.image (red p x)) := by
      intro b hb c hc he
      change b ∈ univ.image (red p x) at hb
      change c ∈ univ.image (red p x) at hc
      change b + a ≡ c + a [MOD p] at he
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      obtain ⟨j,_,rfl⟩ := mem_image.mp hc
      exact (Nat.ModEq.add_right_cancel' a he).eq_of_lt_of_lt
        (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos)
    unfold Good
    rw [e, ← image_image,card_image_iff.mpr hi]
  exact forall_congr' fun p => forall_congr' (h p)

-- Sample with replacement from a, a+1, ..., a+H-1.
def probability (k m a H : ℕ) : ℝ :=
  freq H (fun x : Tuple m => Universal (places k) (fun i => x i + a))

lemma probability_eq (k m a : ℕ) :
    probability k m a = fun H => freq H (Universal (m:=m) (places k)) := by
  funext H
  simp only [probability,translate]

/-- The universal density threshold for the arithmetic residue criterion.
All parameters except the interval length H are fixed in the limits. -/
theorem universal_density_threshold (k : ℕ) (hk : 0 < k) (a : ℕ) :
    (∀ m, m < 2^k → ∀ x : Tuple m, ¬Universal (places k) x) ∧
    Universal (places k) (fun i : Fin (2^k) => i.val + a) ∧
    Tendsto (probability k (2^k) a) atTop (𝓝 0) ∧
    (∀ m, 2^k < m →
      Tendsto (probability k m a) atTop (𝓝 (density (places k) m)) ∧
      HasProd (factor (places k) m) (density (places k) m) ∧
      0 < density (places k) m) := by
  have hN := Nat.le_self_pow hk.ne' 2
  refine ⟨fun _ hm => impossible hm (places_split k), ?_, ?_, ?_⟩
  · rw [translate]
    exact fun p hp => consecutive_good (places_le k p) (places_le_prime k hp)
  · rw [probability_eq]
    exact critical hN (places_split k)
  · intro m hm
    rw [probability_eq]
    exact above (hN.trans hm.le) (fun p _ => (places_le k p).trans_lt hm)
      (fun _ hp => places_le_prime k hp)

#print axioms recip_diverges
#print axioms finite_limit
#print axioms critical
#print axioms places_le_prime
#print axioms above
#print axioms universal_density_threshold
end ShiftDensity
