import Balance
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : Finset ℕ}

def middle (N H q : ℕ) (s : State) : Prop := N ≤ K q s ∧
  ∃ r : ℕ, 0 < r ∧ q+2*N*r ≤ H ∧ q+2*N*r ≤ N^4 ∧ K (q+2*N*r) s < N

lemma middle_cost (hn : 2 ≤ N) (hq : 2*N ≤ q) (ht : N ≤ t) (ht' : t ≤ 2*N)
    (hx : 0 < |mu H q t - N|) :
    P H t (middle N H q) * |mu H q t - N|^2 ≤ price N |mu H q t-N| := by
  let x := |mu H q t - N|
  have hq0 : 0 < q := by omega
  have hN : 0 < N := by omega
  by_cases hH : q ≤ H
  · by_cases early : barrier N q ≤ (N:ℝ)-mu H q t
    · have hx' : x = (N:ℝ)-mu H q t := by
        have : 0 ≤ barrier N q := by unfold barrier; positivity
        unfold x; rw [abs_of_nonpos (by linarith)]; ring
      have h := unit_bound (r:=1) (x:=x) (z:=x) hq0 hH ht' (by decide) hx le_rfl
        (by rw [hx']; simpa [barrier] using early)
        (A:=middle N H q) (by
          intro s hs
          have h : (N:ℝ) ≤ K q s := by exact_mod_cast hs.1
          rw [hx']; exact le_abs.mpr (Or.inl (by linarith)))
      apply h.trans
      have hu := unit_sum (N:=N) (s:={1}) (by
        intro i hi
        rw [mem_singleton.mp hi]; exact ⟨by decide,Nat.pow_pos hN⟩) hx
      simpa using hu
    · let s := (range (N^4+1)).filter fun r =>
        0 < r ∧ q+2*N*r ≤ H ∧ q+2*N*r ≤ N^4
      let A := fun r y => K (q+2*N*r) y < N
      have hu : P H t (middle N H q) ≤ ∑ r ∈ s, P H t (A r) := by
        apply P_union
        rintro y ⟨_,r,hr,ha,hb,hc⟩
        exact ⟨r,mem_filter.mpr ⟨mem_range.mpr (by nlinarith),hr,ha,hb⟩,hc⟩
      apply le_trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
      rw [sum_mul]
      apply le_trans _ (unit_sum (s:=s) (by
        intro i hi
        exact ⟨(mem_filter.mp hi).2.1,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)⟩) hx)
      apply sum_le_sum
      intro r hr
      obtain ⟨hr,hh,_⟩ := (mem_filter.mp hr).2
      have g := gap_late hn hq hr rfl hh ht ht' (lt_of_not_ge early).le
      apply unit_bound (by omega) hh ht' hr hx g.1 g.2
      intro y hy
      have hy' : (K (q+2*N*r) y:ℝ) < N := by exact_mod_cast (show K (q+2*N*r) y < N from hy)
      exact le_abs.mpr (Or.inr (by linarith))
  · have he : P H t (middle N H q) = 0 := by
      apply P_box
      rintro s _ _ ⟨_,r,_,h,_⟩
      omega
    rw [he,zero_mul]
    have := bcpos
    have := cpos
    unfold price; positivity

def windowC := 1 + bigC*64*(1+2*C^3)
lemma window_one : 1 ≤ windowC := by
  have := bcpos
  have := cpos
  unfold windowC
  exact le_add_of_nonneg_right (by positivity)

lemma price_bound {L x : ℝ} (hL : 1 ≤ L) (hN : (N:ℝ) ≤ L^3) (hx : L ≤ x) :
    price N x ≤ windowC * L^2 := by
  have L0 : 0 < L := by linarith
  have x0 : 0 < x := by linarith
  have hn := bcpos
  have hc := cpos
  unfold price windowC
  calc
    _ ≤ bigC*64*((L^3)^4/L^10 + ((C*(L^3))^3/L^7)*2) := by gcongr
    _ = bigC*64*(1+2*C^3)*L^2 := by field_simp
    _ ≤ _ := by linarith [sq_nonneg L]

def phi (L x : ℝ) := x/(L+|x|)

lemma phi_bounds {L : ℝ} (hL : 1 ≤ L) (x : ℝ) : -1 ≤ phi L x ∧ phi L x ≤ 1 := by
  have h : 0 < L+|x| := by linarith [abs_nonneg x]
  unfold phi
  rw [le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith [le_abs_self x,neg_le_abs x]

lemma phi_step {L x y : ℝ} (hL : 1 ≤ L) (h : x+1/100 ≤ y) :
    L/200 ≤ (phi L y-phi L x)*(L+|x|)^2 := by
  have L0 : 0 < L := by linarith
  have xy : x ≤ y := by linarith
  have nonneg : 0 ≤ y*|x| - x*|y| := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx,abs_of_nonneg (hx.trans xy)]; nlinarith
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonpos hx,abs_of_nonneg hy]; nlinarith
    · rw [abs_of_nonpos hx,abs_of_nonpos hy]; nlinarith
  have f : L+|y| ≤ 200*(y-x)*(L+|x|) := by
    have hab := abs_add_le x (y-x)
    rw [add_sub_cancel,abs_of_nonneg (sub_nonneg.mpr xy)] at hab
    nlinarith [abs_nonneg x,mul_nonneg (by linarith : 0 ≤ 100*(y-x)-1) (abs_nonneg x)]
  unfold phi
  field_simp
  linarith only [mul_le_mul_of_nonneg_left f L0.le,
    mul_le_mul_of_nonneg_right nonneg (by positivity : 0 ≤ L+|x|)]

lemma charge {L x y d : ℝ} (hL : 1 ≤ L) (h : x+1/100 ≤ y)
    (hd : 0 ≤ d) (hu : d ≤ 1) (he : L ≤ |x| → d * |x|^2 ≤ windowC*L^2) :
    d ≤ 800*windowC*L * (phi L y-phi L x) := by
  have L0 : 0 < L := by linarith
  have hW := window_one
  have hs : d*(L+|x|)^2 ≤ 4*windowC*L^2 := by
    rcases le_total L |x| with hl|hl
    · have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ L+|x|) (by linarith : L+|x| ≤ 2*|x|) 2
      linarith only [mul_le_mul_of_nonneg_left h1 hd,he hl]
    · have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ L+|x|) (by linarith : L+|x| ≤ 2*L) 2
      have h2 := mul_le_mul hu h1 (by positivity) (by norm_num)
      linarith only [h2,mul_le_mul_of_nonneg_right hW (sq_nonneg L)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (L+|x|)^2)
  have h0 : 0 ≤ 800*windowC*L := by
    have hw : 0 < windowC := by linarith
    positivity
  linarith only [hs,mul_le_mul_of_nonneg_left (phi_step hL h) h0]

lemma middle_sum (hn : 2 ≤ N) (hq : 2*N ≤ q) (hh : q ≤ H)
    {L : ℝ} (hL : 1 ≤ L) (hN : (N:ℝ) ≤ L^3) :
    ∑ i ∈ range N, P H (N+i) (middle N H q) ≤ 1600*windowC*L := by
  let f := fun i => phi L (mu H q (N+i)-N)
  have hH : 0 < H := by omega
  have L0 : 0 < L := by linarith
  calc
    _ ≤ ∑ i ∈ range N, 800*windowC*L*(f (i+1)-f i) := by
      apply sum_le_sum
      intro i hi
      have ht : N+i ≤ 2*N := by have := mem_range.mp hi; omega
      apply charge hL _ (P_nn _ _ _) (P_le hH _ _)
      · intro hx
        exact (middle_cost hn hq (Nat.le_add_right _ _) ht (L0.trans_le hx)).trans
          (price_bound hL hN hx)
      · rw [← Nat.add_assoc]
        linarith only [slope hq hn hh ht]
    _ ≤ _ := by
      rw [← mul_sum,sum_range_sub]
      have h : f N - f 0 ≤ 2 := by
        unfold f
        linarith only [(phi_bounds hL (mu H q (N+N)-N)).2,(phi_bounds hL (mu H q (N+0)-N)).1]
      have h0 : 0 < windowC := by linarith [window_one]
      linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 800*windowC*L)]

end Delay
