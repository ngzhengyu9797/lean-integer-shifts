import Curves
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Delay
set_option linter.unusedSectionVars false
variable {H N p q t u b i j r : ℕ} {S : Finset ℕ}

lemma at_least (hp : 0 < p) (hh : p ≤ H) :
    1/(2*(p:ℝ)) ≤ (↑(H/p):ℝ) / H := by
  have hH := hp.trans_le hh
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : H ≤ H/p*(2*p) := by
    have h1 := Nat.mod_add_div H p
    have h2 := Nat.mod_lt H hp
    have h3 := Nat.mul_le_mul_left p (Nat.div_pos hh hp)
    nlinarith
  rw [one_mul]
  exact_mod_cast h

-- Supporting line through two adjacent class sizes on the integer grid.
lemma support_line {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (n : ℕ) :
    ∃ c d : ℝ,
      ((n:ℝ)+1)*n/2*a^2*(1-a)^n ≤ c ∧
      (∀ x, x=a ∨ x=b → 1-(1-x)^(n+1)=c+d*x) ∧
      (∀ x, b ≤ x → x ≤ 1 → 1-(1-x)^(n+1) ≤ c+d*x) := by
  let d := ((1-a)^(n+1)-(1-b)^(n+1))/(b-a)
  have hd : d*(b-a) = (1-a)^(n+1)-(1-b)^(n+1) := div_mul_cancel₀ _ (by linarith)
  have hgap := power_gap (sub_nonneg.mpr hb) (show 1-b ≤ 1-a by linarith) n
  have hu : d ≤ ((n:ℝ)+1)*(1-a)^n := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hab)
    linarith only [hd,hgap.2]
  have hl : ((n:ℝ)+1)*(1-b)^n ≤ d := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hab)
    linarith only [hd,hgap.1]
  refine ⟨1-(1-a)^(n+1)-d*a,d,?_,?_,?_⟩
  · linarith only [intercept ha (by linarith) n,mul_le_mul_of_nonneg_right hu ha]
  · rintro x (rfl|rfl) <;> linarith only [hd]
  · intro x h hx
    have h' := (power_gap (sub_nonneg.mpr hx) (show 1-x ≤ 1-b by linarith) n).2
    linarith only [hd,h',mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h)]

lemma mu_gap (hn : 2 ≤ N) (hq : 2*N ≤ q) (hqp : q ≤ p) (hh : p ≤ H)
    (ht : N ≤ t) (ht' : t ≤ 2*N) :
    ((p:ℝ)-q)*((N:ℝ)/p)^2/1600 ≤ mu H p t - mu H q t := by
  have q0 : 0 < q := by omega
  have p0 := q0.trans_le hqp
  have hH := p0.trans_le hh
  let a := (↑(H/p):ℝ)/H
  let b := ((↑(H/p):ℝ)+1)/H
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' := at_least p0 hh
  have hab : a < b := div_lt_div_of_pos_right (by linarith) (by positivity)
  have hu : a ≤ 1/(p:ℝ) := by
    unfold a
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast Nat.div_mul_le_self H p
  have hu' := (le_div_iff₀ (by positivity)).mp hu
  have hp4 : (4:ℝ) ≤ p := by exact_mod_cast (by omega : 4 ≤ p)
  have hal : a ≤ 1/2 := by nlinarith
  have hb : b ≤ 1 := by
    have e : b = a + 1/H := by unfold a b; rw [add_div]
    have he : 1/(H:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (by omega : 2 ≤ H))
    linarith
  obtain ⟨n,rfl⟩ : ∃ n, t=n+1 := ⟨t-1,by omega⟩
  obtain ⟨c,d,hc,he,hl⟩ := support_line ha hab hb n
  have hlc : ((N:ℝ)/p)^2/1600 ≤ c := by
    have hnp : (n:ℝ) ≤ p := by exact_mod_cast (by omega : n ≤ p)
    have hh' := pow_lower (t:=n) ha hal (by nlinarith)
    have hn1 : (N:ℝ) ≤ n+1 := by exact_mod_cast ht
    have hn2 : (N:ℝ)/2 ≤ n := by
      have h : (N:ℝ) ≤ 2*n := by exact_mod_cast (by omega : N ≤ 2*n)
      linarith
    calc
      _ = (N:ℝ)*(N/2)/2 * (1/(2*(p:ℝ)))^2 * (1/100) := by ring
      _ ≤ _ := le_trans (by gcongr) hc
  have ep : mu H p (n+1) = p*c + d := by
    unfold mu
    calc
      _ = ∑ j ∈ range p, (c+d*w H p j) := by
        apply sum_congr rfl
        intro j hj
        apply he
        rw [wcount (mem_range.mp hj)]
        by_cases h : j < H%p <;> simp [ind,h,a,b]
      _ = _ := by rw [sum_add_distrib,← mul_sum,wsum hH p0,sum_const,card_range,nsmul_eq_mul,mul_one]
  have eq : mu H q (n+1) ≤ q*c + d := by
    unfold mu
    calc
      _ ≤ ∑ j ∈ range q, (c+d*w H q j) := by
        apply sum_le_sum
        intro j hj
        have hhj := mem_range.mp hj
        by_cases h : w H q j = a
        · exact (he _ (Or.inl h)).le
        apply hl _ _ (wle hH _ _)
        rw [wcount hhj] at h ⊢
        have hdiv : H/p ≤ H/q := Nat.div_le_div_left hqp q0
        unfold a at h; unfold b
        apply div_le_div_of_nonneg_right _ (by positivity)
        by_cases hx : j < H%q
        · simp [ind,hx,hdiv]
        · simp only [ind, if_neg hx,add_zero] at h ⊢
          have hne : H/q ≠ H/p := fun he' => h (by rw [he'])
          exact_mod_cast (show H/p+1 ≤ H/q by omega)
      _ = _ := by rw [sum_add_distrib,← mul_sum,wsum hH q0,sum_const,card_range,nsmul_eq_mul,mul_one]
  have hpq : (q:ℝ) ≤ p := by exact_mod_cast hqp
  linarith only [ep,eq,mul_le_mul_of_nonneg_left hlc (sub_nonneg.mpr hpq)]

end Delay
