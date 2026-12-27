import PrefRoot
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Prefactor
open Endpoint SharpSum
variable {H N p q t m n d j k : ℕ} {S : State} {a : ℕ → ℕ} {A : State → Prop}
variable {x y z : ℕ} {F U : State} {b u v w : ℝ}

lemma one_error (h : Room H N q d) (hj : j ≤ d)
    (hf : ok H q j F) (hx : x ∈ unused H q j F) :
    (H:ℝ)*|P H t (good N q j (insert x F))-root H N j*P H t (good N q j F)| ≤
      4*((F.card:ℝ)+1)*P H t (good N q j F) := by
  have ⟨hz,_,hn,hq⟩ := h
  have hs : 8*(N:ℝ) ≤ H := by exact_mod_cast (by omega : 8*N ≤ H)
  have ⟨hr,_,hu,ha⟩ := root_spec h hj
  induction hm : N-F.card using Nat.strong_induction_on generalizing F x with
  | h m ih =>
    have hp := P_nn H t (good N q j F)
    obtain ⟨hx',hx'',hnx⟩ := unused_iff.mp hx
    have hb := (upper_hit (t:=t) (N:=N) (q:=q) (by omega : d+1 < q) hj
      (by omega : q ≤ H) hx' hnx).trans (mul_le_mul_of_nonneg_right h.rates.2.2.2 hp)
    by_cases he : N ≤ F.card
    · have hc : (H:ℝ)*root H N j ≤ 2*N := by
        have hH : 0 < H := by omega
        have hh := (root_spec h hj).2.1
        rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hh
        linarith
      have h0 : P H t (good N q j (insert x F)) = 0 := by
        apply P_box
        intro s _ _ hg
        have hh := card_le_card hg.2.1
        rw [card_insert_of_notMem hnx,hg.1] at hh
        omega
      rw [h0,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg hr.le hp),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [show (N:ℝ) ≤ F.card by exact_mod_cast he]) hp
    have hg := fresh hf hx' hx''
    have hc : (insert x F).card=F.card+1 := card_insert_of_notMem hnx
    have hc' : ((insert x F).card:ℝ)=F.card+1 := by rw [hc]; push_cast; rfl
    have hne : 0 < ((unused H q j (insert x F)).card:ℝ) := by
      rw [unused_card hg (by omega) (by omega),hc']
      have hl : F.card+1+2*j < H := by omega
      have hl' : (F.card:ℝ)+1+2*j < H := by exact_mod_cast hl
      linarith
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (unused H q j (insert x F)).card by exact_mod_cast hne)
    have hi := ih _ (by omega : N-(insert x F).card < m) hg hy rfl
    rw [hc',show (F.card:ℝ)+1+1=F.card+2 by ring] at hi
    have hd : 0 ≤ (H:ℝ)-F.card-1-2*j := by
      rw [unused_card hg (by omega) (by omega),hc'] at hne
      linarith
    apply contract (by positivity) hs (by positivity) hd
      (by linarith [Nat.cast_nonneg (α:=ℝ) F.card,Nat.cast_nonneg (α:=ℝ) j])
      hr hu _ hp hb (recurrence hf (by omega) (by omega) hx hy) hi
    convert ha using 1
    ring

end Delay.Observation.Prefactor
