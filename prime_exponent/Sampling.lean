import Mathlib.Tactic
import Mathlib.NumberTheory.LSeries.PrimesInAP

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : Finset ℕ}

abbrev State := Finset ℕ
def av (H : ℕ) (f : ℕ → ℝ) : ℝ := (∑ i ∈ range H, f i) / H
def E (H : ℕ) : ℕ → State → (State → ℝ) → ℝ
  | 0, s, f => f s
  | n+1, s, f => av H (fun i => E H n (insert i s) f)
def ind (A : Prop) : ℝ := if A then 1 else 0
def P (H t : ℕ) (A : State → Prop) := E H t ∅ (fun s => ind (A s))
def res (p : ℕ) (s : State) := s.image (fun i => i % p)
def K (p : ℕ) (s : State) := (res p s).card

lemma ind_nn (A : Prop) : 0 ≤ ind A := by unfold ind; split <;> norm_num
lemma ind_le {A : Prop} {x : ℝ} (hx : 0 ≤ x) (h : A → 1 ≤ x) : ind A ≤ x := by
  unfold ind; split <;> first | exact hx | solve_by_elim

lemma av_mono {f g : ℕ → ℝ} (h : ∀ i < H, f i ≤ g i) : av H f ≤ av H g :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ hi => h _ (mem_range.mp hi)) (by positivity)
lemma av_congr {f g : ℕ → ℝ} (h : ∀ i < H, f i = g i) : av H f = av H g :=
  congrArg (· / (H:ℝ)) (sum_congr rfl fun i hi => h i (mem_range.mp hi))
lemma av_const (h : 0 < H) (c : ℝ) : av H (fun _ => c) = c := by
  simp [av]; field_simp
lemma av_mul (f : ℕ → ℝ) (c : ℝ) : av H (fun i => c * f i) = c * av H f := by
  unfold av; rw [← mul_sum,mul_div_assoc]
lemma av_add (f g : ℕ → ℝ) : av H (fun i => f i + g i) = av H f + av H g := by
  unfold av; rw [sum_add_distrib,add_div]
lemma av_sub (f g : ℕ → ℝ) : av H (fun i => f i - g i) = av H f - av H g := by
  unfold av; rw [sum_sub_distrib,sub_div]
lemma av_sum {α : Type} (s : Finset α) (f : ℕ → α → ℝ) :
    av H (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, av H (fun i => f i j) := by
  unfold av; rw [sum_comm,sum_div]

lemma E_mono {f g : State → ℝ} (h : ∀ s, f s ≤ g s) : E H t S f ≤ E H t S g := by
  induction t generalizing S with
  | zero => exact h S
  | succ t ih => exact av_mono fun _ _ => ih
lemma E_nn {f : State → ℝ} (h : ∀ s, 0 ≤ f s) : 0 ≤ E H t S f := by
  induction t generalizing S with
  | zero => exact h S
  | succ t ih =>
    rw [E,av]; exact div_nonneg (sum_nonneg fun _ _ => ih) (by positivity)
lemma E_const (h : 0 < H) (c : ℝ) : E H t S (fun _ => c) = c := by
  induction t generalizing S with
  | zero => rfl
  | succ t ih => simp only [E,ih,av_const h]
lemma E_add (f g : State → ℝ) : E H t S (fun s => f s + g s) = E H t S f + E H t S g := by
  induction t generalizing S with
  | zero => rfl
  | succ t ih => simp only [E,ih,av_add]
lemma E_sum {α : Type} (s : Finset α) (f : State → α → ℝ) :
    E H t S (fun x => ∑ j ∈ s, f x j) = ∑ j ∈ s, E H t S (fun x => f x j) := by
  induction t generalizing S with
  | zero => rfl
  | succ t ih => simp only [E,ih,av_sum]
lemma E_mul (f : State → ℝ) (c : ℝ) : E H t S (fun s => c * f s) = c * E H t S f := by
  induction t generalizing S with
  | zero => rfl
  | succ t ih => simp only [E,ih,av_mul]
lemma E_time (f : State → ℝ) :
    E H (t+u) S f = E H t S (fun s => E H u s f) := by
  induction t generalizing S with
  | zero => simp [E]
  | succ t ih => simp only [Nat.succ_add,E,ih]
lemma E_state {f : State → ℝ} (h : Antitone f) {A B : State} (hs : A ⊆ B) :
    E H t B f ≤ E H t A f := by
  induction t generalizing A B with
  | zero => exact h hs
  | succ _ ih => exact av_mono fun _ _ => ih (insert_subset_insert _ hs)
lemma E_hit {f : State → ℝ} (h : ∀ s, S ⊆ s → f s = 0) :
    E H t S f = 0 := by
  induction t generalizing S with
  | zero => exact h S (Subset.refl _)
  | succ _ ih =>
    rw [E,av,sum_eq_zero fun i _ => ih (fun s hs => h s ((subset_insert _ _).trans hs)),zero_div]
lemma P_nn (H t) (A : State → Prop) : 0 ≤ P H t A := E_nn fun _ => ind_nn _
lemma P_le (h : 0 < H) (t) (A : State → Prop) : P H t A ≤ 1 := by
  unfold P
  apply le_trans _ (E_const (S:=∅) (t:=t) h 1).le
  exact E_mono fun _ => ind_le (by norm_num) fun _ => le_rfl
lemma P_union {α : Type} (s : Finset α) (A : α → State → Prop) {B : State → Prop}
    (h : ∀ x, B x → ∃ i ∈ s, A i x) :
    P H t B ≤ ∑ i ∈ s, P H t (A i) := by
  unfold P
  rw [← E_sum s (fun x i => ind (A i x))]
  apply E_mono
  intro x
  apply ind_le (sum_nonneg fun _ _ => ind_nn _)
  intro hb
  obtain ⟨i,hi,he⟩ := h x hb
  exact le_trans (by simp [ind,he] : 1 ≤ ind (A i x))
    (single_le_sum (f:=fun j => ind (A j x)) (fun _ _ => ind_nn _) hi)
lemma P_mono {A B : State → Prop} (h : ∀ x, A x → B x) : P H t A ≤ P H t B :=
  E_mono fun s => ind_le (ind_nn _) fun ha => by simp [ind,h s ha]
lemma P_or (A B : State → Prop) : P H t (fun s => A s ∨ B s) ≤ P H t A + P H t B := by
  unfold P
  rw [← E_add]
  apply E_mono
  intro s
  apply ind_le (add_nonneg (ind_nn _) (ind_nn _))
  rintro (h|h)
  · simpa [ind,h] using (ind_nn (B s))
  · simpa [ind,h] using (ind_nn (A s))

lemma K_mono (p) : Monotone (K p) := fun _ _ h => card_le_card (image_mono _ h)
lemma K_le (p s) : K p s ≤ s.card := card_image_le
lemma res_sub (hp : 0 < p) (s) : res p s ⊆ range p := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  exact mem_range.mpr (Nat.mod_lt _ hp)
lemma K_small (hs : S ⊆ range p) : K p S = S.card := by
  have : res p S = S := by
    unfold res
    convert image_id (s:=S) using 1
    exact image_congr fun i hi => Nat.mod_eq_of_lt (mem_range.mp (hs hi))
  rw [K,this]
end Delay
