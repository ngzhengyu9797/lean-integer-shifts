import Events
open Finset Real
open scoped Classical
noncomputable section
namespace Delay.Joint
variable {H t n : ℕ} {S : State} {f g : ℕ → ℝ} {F G : State → ℝ} {b L : ℝ}

lemma av_abs (h : ∀ i < H, |f i| ≤ g i) : |av H f| ≤ av H g := by
  rw [av,abs_div,abs_of_nonneg (Nat.cast_nonneg H : (0:ℝ) ≤ H)]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun _ hi => h _ (mem_range.mp hi))) (by positivity)

lemma av_swap (H : ℕ) (u : ℕ → ℕ → ℝ) :
    av H (fun i => av H (u i)) = av H (fun j => av H (fun i => u i j)) := by
  simp only [av, ← sum_div]
  rw [sum_comm]

lemma av_right (f : ℕ → ℝ) (a : ℝ) :
    av H (fun i => f i * a) = av H f * a := by
  simp only [mul_comm _ a, av_mul]

lemma E_sub (F G : State → ℝ) :
    E H t S (fun s => F s - G s) = E H t S F - E H t S G := by
  induction t generalizing S with
  | zero => rfl
  | succ t ih => simp only [E,ih,av_sub]

lemma E_abs (h : ∀ s : State, s.card ≤ S.card+t → |F s| ≤ G s) :
    |E H t S F| ≤ E H t S G := by
  induction t generalizing S with
  | zero => exact h S (by omega)
  | succ t ih =>
    apply av_abs
    intro i _
    apply ih
    intro s hs
    exact h s (by have := card_insert_le i S; omega)

def step (H : ℕ) (F : State → ℝ) (s : State) := av H (fun i => F (insert i s))

lemma step_time (F : State → ℝ) : E H (t+1) S F = E H t S (step H F) :=
  E_time (u:=1) F

/-- Average variation after inserting a letter, relative to the average weight. -/
def Near (H n : ℕ) (F G : State → ℝ) (b : ℝ) :=
  ∀ s : State, s.card < n →
    av H (fun i => |F (insert i s) - G s|) ≤ b * step H F s

def Lip (F : State → ℝ) (L : ℝ) :=
  ∀ (s : State) (i : ℕ), |F (insert i s) - F s| ≤ L

lemma Near.smooth (h : Near H (n+1) F G b) :
    Near H n (step H F) (step H G) b := by
  intro s hs
  unfold step
  simp only [← av_sub]
  apply le_trans (av_mono (g:=fun i => av H
    (fun j => |F (insert j (insert i s)) - G (insert j s)|)) fun _ _ => av_abs fun _ _ => le_rfl)
  rw [av_swap H (fun i j => |F (insert j (insert i s)) - G (insert j s)|),← av_mul]
  apply av_mono
  intro j _
  simp only [insert_comm j]
  exact h _ (by have := card_insert_le j s; omega)

lemma Lip.smooth (hl : Lip F L) (hh : 0 < H) : Lip (step H F) L := by
  intro s i
  unfold step
  rw [← av_sub]
  apply le_trans _ (av_const hh L).le
  apply av_abs
  intro j _
  rw [insert_comm]
  exact hl _ _

lemma local_cov (hh : 0 < H) (h : Near H (n+1) F G b)
    {D : State → ℝ} (hl : Lip D L) (hs : S.card ≤ n) :
    |step H (fun x => F x * D x) S - step H F S * step H D S| ≤
      (2*L*b) * step H F S := by
  have hd : |step H D S - D S| ≤ L := by
    unfold step
    rw [← av_const hh (D S), ← av_sub]
    exact (av_abs (g:=fun _ => L) fun i _ => hl S i).trans (av_const hh L).le
  have hL := (abs_nonneg _).trans hd
  have eq : step H (fun x => F x * D x) S - step H F S * step H D S =
      av H (fun i => (F (insert i S)-G S)*(D (insert i S)-step H D S)) := by
    simp only [sub_mul, mul_sub, av_sub, av_right, av_mul, av_const hh, step]
    ring
  rw [eq]
  apply le_trans (b:=av H (fun i => 2*L*|F (insert i S) - G S|))
  · apply av_abs
    intro i _
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (by
      linarith only [abs_sub_le (D (insert i S)) (D S) (step H D S),hl S i,hd,
        abs_sub_comm (D S) (step H D S)]) (abs_nonneg _)
  rw [av_mul,mul_assoc (2*L) b]
  exact mul_le_mul_of_nonneg_left (h S (by omega)) (by positivity)

/-- Telescoping covariance estimate via smoothing by one fresh draw at a time. -/
theorem covariance (hh : 0 < H) (h : Near H t F G b)
    {D : State → ℝ} (hl : Lip D L) :
    |E H t ∅ (fun s => F s * D s) - E H t ∅ F * E H t ∅ D| ≤
      t * (2*L*b) * E H t ∅ F := by
  induction t generalizing F G D with
  | zero => simp [E]
  | succ t ih =>
    simp only [step_time, Nat.cast_succ]
    have h1 := ih h.smooth (hl.smooth hh)
    have h2 : |E H t ∅ (step H (fun x => F x * D x)) -
        E H t ∅ (fun s => step H F s * step H D s)| ≤
        (2*L*b) * E H t ∅ (step H F) := by
      rw [← E_sub,← E_mul]
      exact E_abs fun _ hs => local_cov hh h hl (by simpa using hs)
    apply (abs_sub_le _ (E H t ∅ (fun s => step H F s * step H D s)) _).trans
    linarith only [h1,h2]

end Delay.Joint
