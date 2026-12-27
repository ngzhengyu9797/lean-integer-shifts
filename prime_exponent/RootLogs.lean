import RootCompare
import RootFinite
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.RootLaw
open Transition Endpoint SharpSum
variable {H N p q t m n j k A B i r : ℕ} {S T U : State}
  {x y z b u v w J ε M : ℝ} {f g : State → ℝ} {a L : ℕ → ℕ}


lemma logs (hk : 0 < k) (hn : 10^25 ≤ quota k) (hg : Deep k)
    (hp : secondPrime k < H) (hh : H ≤ 2*leastPrime k) (hN : 2*quota k < H)
    (hf : Eroot k H ≤ farRate (quota k) (leastPrime k))
    (he : 0 < Eroot k H)
    (hl : exp (-z*Eroot k H) ≤ 4*((H:ℝ)+1)*primeMean k H) :
    1-10*(height k/Eroot k H) ≤ normalized k H ∧
    normalized k H ≤ z+4*(height k/Eroot k H) := by
  have hnn : (2587:ℝ) ≤ quota k := by exact_mod_cast (show 2587 ≤ quota k from
    le_trans (by norm_num) hn)
  have hn0 : 0 < (quota k:ℝ) := by linarith
  have hh' : (H:ℝ)+1 ≤ (quota k:ℝ)^3 := by
    have hc : (H:ℝ) ≤ 2*leastPrime k := by exact_mod_cast hh
    have hb : (leastPrime k:ℝ) ≤ (quota k:ℝ)^2 := count_bound (separated_far hn hg)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hnn (sq_nonneg (quota k:ℝ))]
  have ht := log_le_log (by positivity) hh'
  rw [log_pow] at ht
  norm_num only [Nat.cast_ofNat] at ht
  have hd : 0 < primeMean k H := pos_of_mul_pos_right ((exp_pos _).trans_le hl) (by positivity)
  have hb := log_le_log hd (upper_delay hk hn hg hp hh hN hf)
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp,log_mul (by norm_num) (by positivity),
    log_pow] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hl' := log_le_log (exp_pos _) hl
  rw [log_exp,log_mul (by positivity) hd.ne',log_mul (by norm_num) (by positivity)] at hl'
  change 1-10*(log (quota k:ℝ)/Eroot k H) ≤ -log (primeMean k H)/Eroot k H ∧
    -log (primeMean k H)/Eroot k H ≤ z+4*(log (quota k:ℝ)/Eroot k H)
  constructor
  · rw [le_div_iff₀ he,sub_mul,mul_assoc,div_mul_cancel₀ _ he.ne']
    linarith only [ht,hb,log_le_log (by norm_num) hnn]
  rw [div_le_iff₀ he,add_mul,mul_assoc,div_mul_cancel₀ _ he.ne']
  linarith only [ht,hl',log_le_log (by norm_num : (0:ℝ)<4)
    (show (4:ℝ) ≤ quota k by linarith)]

lemma choose_loss (M : ℝ) (hz : 1 < z) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 32*M*ε ≤ 1 ∧ loss M ε < z := by
  have hc : Continuous (loss M) := by unfold loss; fun_prop
  have ht : Tendsto (loss M) (𝓝[>] 0) (𝓝 1) := by
    rw [show (1:ℝ) = loss M 0 by simp [loss]]
    exact hc.continuousWithinAt
  have hu : Tendsto (fun ε : ℝ => 32*M*ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from
      continuousWithinAt_id).const_mul (32*M)
  have ha : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0<ε := self_mem_nhdsWithin
  obtain ⟨ε,he,he',hm,hl⟩ := (ha.and ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))).and
    ((hu.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1))).and (ht.eventually (Iio_mem_nhds hz))))).exists
  exact ⟨ε,he,he'.le,le_of_lt hm,hl⟩
end Delay.Observation.RootLaw
