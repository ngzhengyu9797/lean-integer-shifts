import Expected
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : Finset ℕ}

open Filter Topology
abbrev Draws (H t : ℕ) := Fin t → Fin H
def mean (H t : ℕ) (f : Draws H t → ℝ) := (∑ x, f x)/(H:ℝ)^t

-- First time A holds, capped at the number of draws available.
def stop (A : State → Prop) (a : ℕ) : (t : ℕ) → State → Draws H t → ℕ
  | 0, _, _ => 0
  | n+1, s, x => if A s then 0 else 1 + stop A a n (insert ((x 0).val + a) s) (fun j => x j.succ)

def sim (N q : ℕ) (R : ℕ → ℕ) (a t : ℕ) (s : State) (x : Draws H t) : ℝ :=
  (stop (done R) a t s x:ℝ) - stop (fun y => N ≤ K q y) a t s x

def averageDelay (H N q : ℕ) (R : ℕ → ℕ) (a t : ℕ) : ℝ :=
  mean H t (sim N q R a t ∅)

variable {R : ℕ → ℕ}
lemma stop_eq {A : State → Prop} (h : A S) (a : ℕ) (x : Draws H t) : stop A a t S x = 0 := by
  cases t <;> simp [stop,h]

lemma stop_step {A : State → Prop} (h : ∀ s y : State, s ⊆ y → A s → A y)
    (a : ℕ) (x : Draws H (t+1)) :
    (stop A a (t+1) S x:ℝ) =
      ind (¬A S) + stop A a t (insert ((x 0).val + a) S) (fun j => x j.succ) := by
  by_cases ha : A S
  · rw [stop_eq ha,stop_eq (h _ _ (subset_insert _ _) ha)]
    simp [ind,ha]
  · simp [stop,ind,ha]

lemma sim_step (hr : R q = N) (a) (s : State) (x : Draws H (t+1)) :
    sim N q R a (t+1) s x = ind (waiting N q R s) +
      sim N q R a t (insert ((x 0).val + a) s) (fun j => x j.succ) := by
  have hm : ∀ s y : State, s ⊆ y → done R s → done R y :=
    fun _ _ h hs p => le_trans (hs p) (K_mono p h)
  have hn : ∀ s y : State, s ⊆ y → N ≤ K q s → N ≤ K q y :=
    fun _ _ h hs => le_trans hs (K_mono q h)
  have he : ind (¬done R s) - ind (¬ N ≤ K q s) = ind (waiting N q R s) := by
    by_cases hs : done R s
    · have hk : N ≤ K q s := hr ▸ hs q
      simp [ind,waiting,hk,hs]
    · by_cases hk : N ≤ K q s
      · simp [ind,waiting,hk,hs]
      · simp [ind,waiting,hs,hk]
  unfold sim
  rw [stop_step hm,stop_step hn]
  linarith only [he]

lemma mean_step (f : Draws H (t+1) → ℝ) (g : ℕ → Draws H t → ℝ)
    (h : ∀ x, f x = g (x 0).val (fun i => x i.succ)) :
    mean H (t+1) f = av H (fun i => mean H t (g i)) := by
  have e : (∑ x, f x) = ∑ i : Fin H, ∑ y : Draws H t, g i.val y := by
    rw [← Fintype.sum_prod_type']
    symm
    apply Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin H))
    rintro ⟨i,y⟩
    rw [h]
    simp [Fin.consEquiv]
  unfold mean av
  have hs := Fin.sum_univ_eq_sum_range (fun i => ∑ y : Draws H t, g i y) H
  rw [e,pow_succ,hs,← sum_div]
  ring

lemma mean_add (hH : 0 < H) (c : ℝ) (g : Draws H t → ℝ) :
    mean H t (fun x => c + g x) = c + mean H t g := by
  unfold mean
  rw [sum_add_distrib,add_div,sum_const,card_univ,nsmul_eq_mul]
  simp
  field_simp

lemma mean_sim (hr : R q = N) (hH : 0 < H) (s : State) :
    mean H t (sim N q R 0 t s) =
    ∑ i ∈ range t, E H i s (fun y => ind (waiting N q R y)) := by
  induction t generalizing s with
  | zero => simp [mean,sim,stop]
  | succ t ih =>
    rw [mean_step _ (fun i x => ind (waiting N q R s) + sim N q R 0 t (insert i s) x)
      (fun x => sim_step hr 0 s x)]
    simp only [mean_add hH,ih,av_add,av_const hH,av_sum]
    rw [sum_range_succ',add_comm]
    simp only [E]

def shift (a : ℕ) (s : State) := s.image (fun i => i+a)
lemma shift_K (p a : ℕ) (s : State) : K p (shift a s) = K p s := by
  let f (j : ℕ) := (j+a)%p
  have he : res p (shift a s) = (res p s).image f := by
    unfold res shift
    rw [image_image,image_image]
    apply image_congr
    intro i _
    exact Nat.ModEq.add_right a (show i ≡ i%p [MOD p] from (Nat.mod_mod i p).symm)
  rw [K,he,K]
  apply card_image_iff.mpr
  intro i hi j hj h
  change i ∈ res p s at hi
  change j ∈ res p s at hj
  obtain ⟨m,_,rfl⟩ := mem_image.mp hi
  obtain ⟨n,_,rfl⟩ := mem_image.mp hj
  have e : m%p ≡ n%p [MOD p] := Nat.ModEq.add_right_cancel' a h
  simpa [Nat.ModEq] using e

lemma stop_shift {A : State → Prop} (a : ℕ) (ha : ∀ s, A (shift a s) ↔ A s)
    (x : Draws H t) : stop A a t (shift a S) x = stop A 0 t S x := by
  induction t generalizing S with
  | zero => rfl
  | succ n ih =>
    have he : insert ((x 0).val+a) (shift a S) = shift a (insert (x 0).val S) := by simp [shift]
    rw [stop,stop,he,ha,ih]
    rfl

lemma delay_identity (hr : R q = N) (hH : 0 < H) (a : ℕ) :
    averageDelay H N q R a t = ∑ i ∈ range t, lag H N q R i := by
  have h1 : ∀ s, done R (shift a s) ↔ done R s := by simp [done,shift_K]
  have h2 : ∀ s, N ≤ K q (shift a s) ↔ N ≤ K q s := by simp [shift_K]
  have he : sim (H:=H) N q R a t ∅ = sim N q R 0 t ∅ := by
    funext x
    unfold sim
    have h0 : shift a ∅ = ∅ := by simp [shift]
    have ha := stop_shift (S:=∅) a h1 x
    have hb := stop_shift (A:=fun s => N ≤ K q s) (S:=∅) a h2 x
    rw [h0] at ha hb
    rw [ha,hb]
  unfold averageDelay
  rw [he,mean_sim hr hH]
  rfl

theorem delay_limit (hr : R q = N) (hH : 0 < H) (a : ℕ) (h : Summable (lag H N q R)) :
    Tendsto (averageDelay H N q R a) atTop (𝓝 (expectedDelay H N q R)) := by
  have he : averageDelay H N q R a = fun t => ∑ i ∈ range t, lag H N q R i :=
    funext fun _ => delay_identity hr hH a
  rw [he]
  exact h.hasSum.tendsto_sum_nat

end Delay
