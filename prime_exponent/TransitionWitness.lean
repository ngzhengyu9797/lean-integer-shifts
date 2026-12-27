import TransitionLocal
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Transition

/- Use a favorable endpoint event, then swap the last value with p. -/
open Endpoint SharpSum
variable {H N p q t d j x y r m k : ℕ} {S F : State} {a L : ℕ → ℕ} {b : ℝ}

/- Force the two original endpoints, reserving one further residue for a swap. -/
lemma extra_event (hx : 0 < x) (hxd : x ≤ d) (h : Room H N q d) (hp : p = q+d) :
    lo N H ^ 2 / 2 * ((1-hi N q d ^ 2)^(d-1) * P H t (level N)) ≤
      P H t (fun s => event N q p d s ∧ x ∉ s) := by
  have ⟨hs,hd,hn,hq⟩ := h
  have pair := two_hits (t:=t) (x:=0) (y:=p) h (by omega : d-1 ≤ d)
    (by omega) (by omega) (by omega) (fun i _ _ => by constructor <;> omega)
    (fun i _ _ => by constructor <;> omega)
  have hb (x : ℕ) := (upper_hit (x:=x) (t:=t) (N:=N) (q:=q) (F:={0,p}) (by omega : d+1 < q)
    (by omega : d-1 ≤ d) (by omega : q ≤ H))
  have hb1 := hb q (by omega : q < H) (by simp; omega)
  have hb2 := hb d (by omega : d < H) (by simp; omega)
  have hb3 := hb x (by omega : x < H) (by simp; omega)
  let A := good N q (d-1) {0,p}
  have hp' : P H t A ≤ P H t (fun s => event N q p d s ∧ x ∉ s) + P H t (good N q (d-1) (insert x {0,p})) + (P H t (good N q (d-1) (insert q {0,p})) +
      P H t (good N q (d-1) (insert d {0,p}))) := by
    apply le_trans _ (add_le_add (P_or _ _) (P_or _ _))
    apply le_trans _ (P_or _ _)
    apply P_mono
    rintro s ha
    by_cases h1 : q ∈ s
    · exact Or.inr (Or.inl ⟨ha.1,insert_subset h1 ha.2.1,ha.2.2⟩)
    by_cases h2 : d ∈ s
    · exact Or.inr (Or.inr ⟨ha.1,insert_subset h2 ha.2.1,ha.2.2⟩)
    by_cases h3 : x ∈ s
    · exact Or.inl (Or.inr ⟨ha.1,insert_subset h3 ha.2.1,ha.2.2⟩)
    exact Or.inl (Or.inl ⟨⟨ha,h1,h2⟩,h3⟩)
  have ht := mul_le_mul_of_nonneg_right h.rates.2.2.2 (P_nn H t A)
  have he := mul_le_mul_of_nonneg_left (survival (t:=t) h (by omega : d-1 < d)).1
    (sq_nonneg (lo N H))
  unfold A at *
  linarith only [he,pair.1,hp',hb1,hb2,hb3,ht,P_nn H t (good N q (d-1) {0,p})]


lemma shifted (h : Room H N q d) (hp : q < p) (hh : p < H) {R : ℕ → ℕ} (hr : R p = N) :
    lo N H ^ 2 / 2 * ((1-hi N q d ^ 2)^(d-1) * P H t (level N)) ≤ lag H N q R t := by
  have ⟨hs,hd,hn,hq⟩ := h
  have he := extra_event (t:=t) (by omega : 0 < p-q) (by omega : p-q ≤ d) h rfl
  apply he.trans
  have hw := swap_draw (S:=∅) (t:=t) hh (by omega : q+d < H)
    (fun s => ind (waiting N q R s))
  rw [image_empty] at hw
  rw [lag,P,P,← hw]
  apply supported (empty_subset _)
  intro s hsub
  apply ind_le (ind_nn _)
  rintro ⟨⟨⟨hc,hf,hg⟩,h0,h1⟩,h2⟩
  let T := swap p (q+d) s
  have hmem : q+d ∈ s := hf (by simp)
  have ht : T ⊆ range H := by
    intro i hi
    by_cases hu : i = p
    · exact mem_range.mpr (by omega)
    exact hsub (back hmem hi hu)
  have hcard : T.card = N := (card_image_of_injective _ (Equiv.swap p (q+d)).injective).trans hc
  have hnop : pairs q (H-q) T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi'
    obtain ⟨hi,hl,hu⟩ := mem_filter.mp hi'
    have := mem_range.mp hi
    have hl' := back hmem hl (by omega)
    have hu' := back hmem hu (by intro heq; exact h2 (by rwa [show p-q=i by omega]))
    by_cases hz : i = 0
    · exact h0 (by rwa [show q=q+i by omega])
    by_cases heq : i = d
    · exact h1 (by rwa [← heq])
    exact hg i (by omega) (by omega) hl' hu'
  have hk := residue_count (by omega : q ≤ H) (by omega) ht
  rw [hnop,card_empty,add_zero,hcard] at hk
  have hwait : waiting N q R T := by
    refine ⟨hk.ge,fun ha => ?_⟩
    have hinj : Set.InjOn (fun i => i%p) (T : Set ℕ) := card_image_iff.mp
      ((K_le p T).antisymm (hcard.le.trans (hr.ge.trans (ha p))))
    have hz : 0 ∈ T := keep (hf (by simp)) (by omega) (by omega)
    have hpp : p ∈ T := mem_image.mpr ⟨q+d,hmem,Equiv.swap_apply_right _ _⟩
    have : 0 = p := hinj hz hpp (by simp)
    omega
  change 1 ≤ ind (waiting N q R T)
  simp [ind,hwait]

theorem finite_shift (hk : 0 < k) (hn : 10^25 ≤ quota k)
    (h : Room H (quota k) (leastPrime k) d) (hp : secondPrime k < H) :
    lo (quota k) H ^ 2 / 4 * (1-hi (quota k) (leastPrime k) d ^ 2)^(d-1) ≤
      primeMean k H := by
  let N := quota k
  have hs := h.size
  have hq := h.space
  have hh : 2*(N+1) ≤ H := by unfold N; omega
  have hsum := (finite_and_limit hn (show quota k ≤ H by omega)
    (prime_admissible hk) 0).2.2.1
  have hp' := split_quota (second_spec k).1
  have hstep (t : ℕ) := shifted (t:=t) h (second_spec k).2.1 hp hp'
  apply le_trans _ (hsum.sum_le_tsum (range (2*(N+1))) (fun _ _ => P_nn _ _ _))
  apply le_trans _ (sum_le_sum fun i _ => hstep i)
  rw [← mul_sum,← mul_sum]
  have hu := h.rates.2.2
  have hpos : 0 ≤ 1-hi (quota k) (leastPrime k) d ^ 2 := by nlinarith [hu.1,hu.2]
  have ht := mul_le_mul_of_nonneg_left (visits hn hh).2
    (show 0 ≤ lo (quota k) H ^ 2 / 2 * (1-hi (quota k) (leastPrime k) d ^ 2)^(d-1)
      by positivity)
  rw [← mul_assoc]
  exact le_trans (by apply le_of_eq; ring) ht

end Delay.Observation.Transition
