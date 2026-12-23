import FourShifts

/-! A finite decision procedure for the two counts. This module is downstream
of the universal theorem. It supplies a second, executable reading of the definitions. -/
namespace FourShifts

def primeB (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range (p+1)).all (fun q =>
    decide (q ∣ p → q = 1 ∨ q = p))

theorem primeB_spec (p : Nat) : primeB p = true ↔ Prime p := by
  simp only [primeB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨hp,fun q hd => h q (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd)) hd⟩
  · rintro ⟨hp,h⟩
    exact ⟨hp,fun q _ => h q⟩

def apartB (p a b c e : Nat) : Bool :=
  decide (a%p ≠ b%p ∧ a%p ≠ c%p ∧ a%p ≠ e%p ∧ b%p ≠ c%p ∧ b%p ≠ e%p ∧ c%p ≠ e%p)

def sameB (p a b c e : Nat) : Bool :=
  decide (a%p = b%p ∧ a%p = c%p ∧ a%p = e%p)

def splitB (H a b c e : Nat) : Bool :=
  apartB 17 a b c e &&
  (List.range (H+1)).all (fun p =>
    !(primeB p && decide (p % 8 = 1)) || apartB p a b c e)

def fullB (H a b c e : Nat) : Bool :=
  splitB H a b c e &&
  (List.range (H+1)).all (fun p =>
    !(primeB p && decide (p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7)) || !(sameB p a b c e))

theorem splitB_spec {H a b c e : Nat} (ha : a < H) (hb : b < H)
    (hc : c < H) (he : e < H) : splitB H a b c e = true ↔ Split a b c e := by
  rw [splitB, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h17, all⟩ p hp h1
    by_cases hl : p ≤ H
    · have h := all p (List.mem_range.mpr (by omega))
      have hpr := (primeB_spec p).mpr hp
      simpa [hpr,h1,apartB,Apart] using h
    · have h : Apart 17 a b c e := by simpa [apartB,Apart] using h17
      unfold Apart at h ⊢
      rw [Nat.mod_eq_of_lt (show a<p by omega), Nat.mod_eq_of_lt (show b<p by omega),
          Nat.mod_eq_of_lt (show c<p by omega), Nat.mod_eq_of_lt (show e<p by omega)]
      exact ⟨fun x => h.1 (congrArg (·%17) x),
             fun x => h.2.1 (congrArg (·%17) x),
             fun x => h.2.2.1 (congrArg (·%17) x),
             fun x => h.2.2.2.1 (congrArg (·%17) x),
             fun x => h.2.2.2.2.1 (congrArg (·%17) x),
             fun x => h.2.2.2.2.2 (congrArg (·%17) x)⟩
  · intro h
    constructor
    · simpa [apartB,Apart] using h 17 prime17 (by decide)
    intro p _
    by_cases hp : (primeB p && decide (p%8=1)) = true
    · have hh : Prime p ∧ p%8 = 1 := by simpa [primeB_spec] using hp
      have h1 : apartB p a b c e = true := by simpa [apartB,Apart] using h p hh.1 hh.2
      simp [h1]
    · rw [show (primeB p && decide (p%8=1)) = false from Bool.eq_false_iff.mpr hp]; rfl

theorem fullB_spec {H a b c e : Nat} (ha : a < H) (hb : b < H)
    (hc : c < H) (he : e < H) : fullB H a b c e = true ↔ AllGood a b c e := by
  rw [fullB, Bool.and_eq_true, List.all_eq_true, splitB_spec ha hb hc he]
  constructor
  · rintro ⟨hs, all⟩
    refine ⟨hs, fun p hp hh => ?_⟩
    by_cases hl : p ≤ H
    · have h := all p (List.mem_range.mpr (by omega))
      have hpr := (primeB_spec p).mpr hp.1
      have h1 : sameB p a b c e = true := by simpa [sameB,Same] using hh
      simp [hpr,hp.2,h1] at h
    · exact no_large (by omega) ha hb hs hh
  · rintro ⟨hs,h⟩
    refine ⟨hs,fun p _ => ?_⟩
    by_cases hp : Other p
    · have hn : sameB p a b c e = false := by simpa [sameB,Same] using h p hp
      simp [hn]
    · have hn : (primeB p && decide (p%8=3 ∨ p%8=5 ∨ p%8=7)) = false := by
        apply Bool.eq_false_iff.mpr
        simpa only [Ne, Bool.and_eq_true, primeB_spec, decide_eq_true_eq, Other] using hp
      rw [hn]; rfl

def countB (test : Nat → Nat → Nat → Nat → Nat → Bool) (H : Nat) : Int :=
  box H fun a b c e => if test H a b c e then 1 else 0

theorem countB_split (H : Nat) : countB splitB H = splitCount H := by
  rw [shift_split_count]
  apply box_congr
  intro a b c e ha hb hc he
  unfold indicator
  have iffTest := splitB_spec ha hb hc he
  by_cases h : splitB H a b c e = true
  · exact (if_pos h).trans (if_pos (iffTest.mp h)).symm
  · exact (if_neg h).trans (if_neg (fun heq => h (iffTest.mpr heq))).symm

theorem countB_full (H : Nat) : countB fullB H = fullCount H := by
  rw [shift_full_count]
  apply box_congr
  intro a b c e ha hb hc he
  unfold indicator
  have iffTest := fullB_spec ha hb hc he
  by_cases h : fullB H a b c e = true
  · exact (if_pos h).trans (if_pos (iffTest.mp h)).symm
  · exact (if_neg h).trans (if_neg (fun heq => h (iffTest.mpr heq))).symm

end FourShifts
