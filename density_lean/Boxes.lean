import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace ShiftDensity

abbrev Tuple (m : ℕ) := Fin m → ℕ

def box (m H : ℕ) : Finset (Tuple m) := Fintype.piFinset (fun _ => range H)

variable {m H p q : ℕ}

@[simp] lemma inBox {x : Tuple m} : x ∈ box m H ↔ ∀ i, x i < H := by
  simp [box, Fintype.mem_piFinset]

@[simp] lemma boxCard : (box m H).card = H^m := by
  simp [box, Fintype.card_piFinset]

def sel (H : ℕ) (P : Tuple m → Prop) := (box m H).filter P

@[simp] lemma inSel {x : Tuple m} {P : Tuple m → Prop} :
    x ∈ sel H P ↔ (∀ i, x i < H) ∧ P x := by simp [sel]

def freq (H : ℕ) (P : Tuple m → Prop) : ℝ := ((sel H P).card : ℝ) / (H:ℝ)^m

def Period (p : ℕ) (P : Tuple m → Prop) : Prop :=
  ∀ x y, (∀ i, x i ≡ y i [MOD p]) → (P x ↔ P y)

def red (p : ℕ) (x : Tuple m) : Tuple m := fun i => x i % p

lemma red_eq (x : Tuple m) : ∀ i, x i ≡ red p x i [MOD p] :=
  fun _ => (Nat.mod_mod _ _).symm

lemma red_mem {x : Tuple m} {P : Tuple m → Prop} (hp : 0<p) (h : Period p P)
    (hx : P x) : red p x ∈ sel p P :=
  inSel.mpr ⟨fun _ => Nat.mod_lt _ hp, (h _ _ (red_eq x)).mp hx⟩

lemma freq_nonneg (H : ℕ) (P : Tuple m → Prop) : 0 ≤ freq H P := by
  unfold freq; positivity

lemma freq_all (m : ℕ) (hH : 0<H) : freq H (fun _ : Tuple m => True) = 1 := by
  simp [freq, sel, div_self (show (H:ℝ)^m ≠ 0 by positivity)]

lemma freq_mono {P Q : Tuple m → Prop} (h : ∀ x, P x → Q x) : freq H P ≤ freq H Q := by
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (H:ℝ)^m)
  exact_mod_cast card_le_card (show sel H P ⊆ sel H Q by
    intro x hx
    exact inSel.mpr ⟨(inSel.mp hx).1, h x (inSel.mp hx).2⟩)

lemma freq_not (hH : 0<H) (P : Tuple m → Prop) :
    freq H (fun x => ¬ P x) = 1 - freq H P := by
  rw [eq_sub_iff_add_eq, freq, freq, ← add_div, ← Nat.cast_add]
  have e : (sel H (fun x => ¬ P x)).card + (sel H P).card = H^m := by
    unfold sel
    rw [add_comm, card_filter_add_card_filter_not, boxCard]
  rw [e, Nat.cast_pow, div_self (by positivity)]

lemma periodic_upper {P : Tuple m → Prop} (h : Period p P) (hp : 0<p) (hH : 0<H) :
    freq H P ≤ freq p P * (1 + (p:ℝ) / H)^m := by
  let enc (x : Tuple m) := (red p x, fun i => x i / p)
  have sub : (sel H P).card ≤ (sel p P ×ˢ box m (H / p + 1)).card := by
    apply card_le_card_of_injOn enc
    · intro x hx
      obtain ⟨hs,hx⟩ := inSel.mp hx
      exact mem_product.mpr ⟨red_mem hp h hx,
        inBox.mpr fun i => Nat.lt_succ_of_le (Nat.div_le_div_right (hs i).le)⟩
    · intro x _ y _ he
      funext i
      have hm : x i % p = y i % p := congrFun (congrArg Prod.fst he) i
      have hd : x i / p = y i / p := congrFun (congrArg Prod.snd he) i
      exact (Nat.mod_add_div (x i) p).symm.trans (by rw [hm, hd, Nat.mod_add_div])
  rw [card_product, boxCard] at sub
  have hc : ((H/p+1 : ℕ):ℝ) * p ≤ (H:ℝ)+p := by
    exact_mod_cast (show (H/p+1)*p ≤ H+p by
      rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self H p) p)
  have hc' : ((H/p+1 : ℕ):ℝ) ≤ ((H:ℝ)+p)/p := (le_div_iff₀ (by positivity)).mpr hc
  calc
    freq H P ≤ (sel p P).card * ((H/p+1 : ℕ):ℝ)^m / (H:ℝ)^m := by
      unfold freq
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast sub
    _ ≤ (sel p P).card * (((H:ℝ)+p)/p)^m / (H:ℝ)^m := by gcongr
    _ = _ := by
      unfold freq
      rw [show 1 + (p:ℝ) / H = (H+p) / H by field_simp, div_pow, div_pow]
      field_simp

lemma periodic_limit {P : Tuple m → Prop} (h : Period p P) (hp : 0<p) :
    Tendsto (fun H => freq H P) atTop (𝓝 (freq p P)) := by
  have hu (Q : Tuple m → Prop) : Tendsto
      (fun H : ℕ => freq p Q * (1 + (p:ℝ) / H)^m) atTop (𝓝 (freq p Q)) := by
    simpa using ((((tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (p:ℝ))).pow m).const_mul (freq p Q))
  have hh : Period p (fun x => ¬P x) := fun x y he => not_congr (h x y he)
  have low := (hu (fun x => ¬P x)).const_sub (1:ℝ)
  rw [freq_not hp, sub_sub_cancel] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low (hu P) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with H hH
    have := periodic_upper hh hp hH
    rw [freq_not hH, freq_not hp] at this
    exact sub_le_comm.mpr this
  · filter_upwards [eventually_gt_atTop 0] with H hH using periodic_upper h hp hH

lemma crt {P Q : Tuple m → Prop} (hp : 0<p) (hq : 0<q) (co : p.Coprime q)
    (hP : Period p P) (hQ : Period q Q) :
    freq (p*q) (fun x => P x ∧ Q x) = freq p P * freq q Q := by
  have cardEq : (sel (p*q) (fun x => P x ∧ Q x)).card = (sel p P ×ˢ sel q Q).card := by
    apply card_bij (fun x _ => (red p x, red q x))
    · intro x hx
      obtain ⟨_,ha,hb⟩ := inSel.mp hx
      exact mem_product.mpr ⟨red_mem hp hP ha, red_mem hq hQ hb⟩
    · intro x hx y hy he
      funext i
      have H := (Nat.modEq_and_modEq_iff_modEq_mul (a := x i) (b := y i) co).mp
        ⟨congrFun (congrArg Prod.fst he) i, congrFun (congrArg Prod.snd he) i⟩
      exact H.eq_of_lt_of_lt ((inSel.mp hx).1 i) ((inSel.mp hy).1 i)
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      obtain ⟨ha,pa⟩ := inSel.mp ha
      obtain ⟨hb,pb⟩ := inSel.mp hb
      let x : Tuple m := fun i => (Nat.chineseRemainder co (a i) (b i)).val
      have he : ∀ i, x i ≡ a i [MOD p] := fun i => (Nat.chineseRemainder co _ _).property.1
      have hf : ∀ i, x i ≡ b i [MOD q] := fun i => (Nat.chineseRemainder co _ _).property.2
      refine ⟨x,inSel.mpr ⟨fun i => Nat.chineseRemainder_lt_mul co _ _ hp.ne' hq.ne',
        (hP x a he).mpr pa, (hQ x b hf).mpr pb⟩, ?_⟩
      exact Prod.ext (funext fun i => Eq.trans (he i) (Nat.mod_eq_of_lt (ha i)))
        (funext fun i => Eq.trans (hf i) (Nat.mod_eq_of_lt (hb i)))
  unfold freq
  rw [cardEq, card_product, Nat.cast_mul, Nat.cast_mul, mul_pow, div_mul_div_comm]

def Good (r : ℕ → ℕ) (p : ℕ) (x : Tuple m) :=
  r p ≤ (univ.image (red p x)).card

def Universal (r : ℕ → ℕ) (x : Tuple m) := ∀ p, Nat.Prime p → Good r p x
def Partial (r : ℕ → ℕ) (s : Finset ℕ) (x : Tuple m) := ∀ p ∈ s, Good r p x

variable (r : ℕ → ℕ)

lemma good_period (p : ℕ) : Period p (Good (m:=m) r p) := by
  intro x y h
  have he : red p x = red p y := funext h
  simp only [Good,he]

lemma partial_period (s : Finset ℕ) : Period (∏ p ∈ s, p) (Partial (m:=m) r s) := by
  intro x y h
  unfold Partial
  exact forall_congr' fun p => forall_congr' fun hp =>
    good_period r p _ _ (fun i => (h i).of_dvd (dvd_prod_of_mem id hp))

def factor (m p : ℕ) := if p.Prime then freq p (Good (m:=m) r p) else 1
def below (B : ℕ) := (range B).filter Nat.Prime

lemma local_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    freq (∏ p ∈ s, p) (Partial (m:=m) r s) = ∏ p ∈ s, factor r m p := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show Partial (m:=m) r ∅ = fun _ => True by funext; simp [Partial], prod_empty, prod_empty]
    exact freq_all _ (by decide)
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have hq : ∀ q ∈ s, q.Prime := fun q h => hs q (mem_insert_of_mem h)
    have co : p.Coprime (∏ q ∈ s, q) :=
      Nat.coprime_prod_right_iff.mpr fun q h => (Nat.coprime_primes hp (hq q h)).mpr
        (by rintro rfl; contradiction)
    have e : Partial (m:=m) r (insert p s) = fun x => Good r p x ∧ Partial r s x := by
      funext x; simp [Partial]
    rw [prod_insert hn, prod_insert hn, e,
      crt hp.pos (prod_pos fun q h => (hq q h).pos) co (good_period r p) (partial_period r s),
      ih hq]
    simp [factor, hp]

lemma finite_limit (m B : ℕ) : Tendsto (fun H => freq H (Partial (m:=m) r (below B)))
    atTop (𝓝 (∏ p ∈ range B, factor r m p)) := by
  have hs : ∀ p ∈ below B, p.Prime := fun p h => (mem_filter.mp h).2
  have he : (∏ p ∈ range B, factor r m p) = ∏ p ∈ below B, factor r m p := by
    symm
    apply prod_subset (filter_subset _ _)
    intro p h hn
    simp [factor, show ¬p.Prime from fun hp => hn (mem_filter.mpr ⟨h,hp⟩)]
  rw [he, ← local_prod r _ hs]
  exact periodic_limit (partial_period r _) (prod_pos fun p h => (hs p h).pos)
end ShiftDensity
