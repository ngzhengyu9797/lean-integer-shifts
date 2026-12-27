import EndpointPairs
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Endpoint

/- At length p+1 the endpoints collide modulo p. Their partners modulo q must be absent. -/
variable {H N p q t d j x y : ℕ} {S : State} {A : State → Prop}

variable {R : ℕ → ℕ}

def event (N q p d : ℕ) (s : State) :=
  good N q (d-1) {0,p} s ∧ q ∉ s ∧ d ∉ s

lemma event_prob (h : Room H N q d) (hp : p = q+d) :
    lo N H ^ 2 / 2 * ((1-hi N q d ^ 2)^(d-1) * P H t (level N)) ≤
      P H t (event N q p d) := by
  have ⟨hs,hd,hn,hq⟩ := h
  have pair := two_hits (t:=t) (x:=0) (y:=p) h (by omega : d-1 ≤ d)
    (by omega) (by omega) (by omega) (fun i _ _ => by constructor <;> omega)
    (fun i _ _ => by constructor <;> omega)
  have hb (x : ℕ) := (upper_hit (x:=x) (t:=t) (N:=N) (q:=q) (F:={0,p}) (by omega : d+1 < q)
    (by omega : d-1 ≤ d) (by omega : q ≤ H))
  have hb1 := hb q (by omega : q < H) (by simp; omega)
  have hb2 := hb d (by omega : d < H) (by simp; omega)
  let A := good N q (d-1) {0,p}
  have hp' : P H t A ≤ P H t (event N q p d) + (P H t (good N q (d-1) (insert q {0,p})) +
      P H t (good N q (d-1) (insert d {0,p}))) := by
    apply le_trans _ (add_le_add le_rfl (P_or _ _))
    apply le_trans _ (P_or _ _)
    apply P_mono
    rintro s ha
    by_cases h1 : q ∈ s
    · exact Or.inr (Or.inl ⟨ha.1,insert_subset h1 ha.2.1,ha.2.2⟩)
    by_cases h2 : d ∈ s
    · exact Or.inr (Or.inr ⟨ha.1,insert_subset h2 ha.2.1,ha.2.2⟩)
    exact Or.inl ⟨ha,h1,h2⟩
  have ht := mul_le_mul_of_nonneg_right h.rates.2.2.2 (P_nn H t A)
  have he := mul_le_mul_of_nonneg_left (survival (t:=t) h (by omega : d-1 < d)).1
    (sq_nonneg (lo N H))
  unfold A at *
  linarith only [he,pair.1,hp',hb1,hb2,ht,P_nn H t (good N q (d-1) {0,p})]

lemma event_lag (h : Room H N q d) (hp : p = q+d) (hr : R p = N)
    (hs : S ⊆ range H) (he : event N q p d S) : waiting N q R S := by
  obtain ⟨hsz,hd,hn,hq⟩ := h
  obtain ⟨⟨hc,hf,hg⟩,h1,h2⟩ := he
  have unique (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S)
      (hxy : x < y) (hm : x % q = y % q) : False := by
    have hy' := mem_range.mp (hs hy)
    by_cases hl : y < q
    · rw [Nat.mod_eq_of_lt (hxy.trans hl),Nat.mod_eq_of_lt hl] at hm
      omega
    rw [Nat.mod_eq_sub_mod (by omega : q ≤ y),Nat.mod_eq_of_lt (by omega : y-q < q)] at hm
    by_cases hu : x < q
    · rw [Nat.mod_eq_of_lt hu] at hm
      have hx0 : x ≠ 0 := by intro hh; exact h1 (by rwa [show q=y by omega])
      have hxd : x ≠ d := by rintro rfl; contradiction
      exact hg x (by omega) (by omega) hx (by rwa [show q+x=y by omega])
    rw [Nat.mod_eq_sub_mod (by omega : q ≤ x),Nat.mod_eq_of_lt (by omega : x-q < q)] at hm
    omega
  constructor
  · have hinj : Set.InjOn (fun i => i%q) (S : Set ℕ) := by
      intro x hx y hy he'
      rcases lt_trichotomy x y with hl|heq|hg'
      · exact (unique _ _ hx hy hl he').elim
      · exact heq
      exact (unique _ _ hy hx hg' he'.symm).elim
    exact (card_image_iff.mpr hinj).trans hc |>.ge
  intro hw
  have heq := (K_le p S).antisymm (hc.le.trans (hr.ge.trans (hw p)))
  have hinj : Set.InjOn (fun i => i%p) (S : Set ℕ) := card_image_iff.mp heq
  have hzero : 0 = p := hinj (hf (by simp : 0 ∈ ({0,p}:State)))
    (hf (by simp : p ∈ ({0,p}:State))) (by simp)
  omega

lemma at_level (hpos : 0 < q) (hp : H = p+1) (hs : S ⊆ range H) (hw : N ≤ K q S)
    (hl : K p S < N) (d : ℕ) :
    good N q (d-1) ∅ S := by
  have hsub : S.erase p ⊆ range p := by
    intro i hi'
    obtain ⟨hn,hi''⟩ := mem_erase.mp hi'
    have := mem_range.mp (hs hi'')
    exact mem_range.mpr (by omega)
  have hb := K_mono p (erase_subset p S)
  rw [K_small hsub] at hb
  have hc : S.card = N := by
    have := K_le q S
    by_cases h : p ∈ S
    · rw [card_erase_of_mem h] at hb
      omega
    rw [erase_eq_of_notMem h] at hb
    omega
  have hinj : Set.InjOn (fun i => i%q) (S : Set ℕ) :=
    card_image_iff.mp ((K_le q S).antisymm (hc.le.trans hw))
  refine ⟨hc,empty_subset _,?_⟩
  intro i _ _ ha hb'
  have he : i = q+i := hinj ha hb' (by simp)
  omega

end Delay.Observation.Endpoint
