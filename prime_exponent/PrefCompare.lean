import PrefFinite
open Real Finset Filter Topology
open scoped Classical
noncomputable section
namespace Delay.Observation.Prefactor
open Endpoint SharpSum
variable {H N p q t m n d j k : ℕ} {S : State} {a : ℕ → ℕ} {A : State → Prop}

def clear (N q d : ℕ) := good N q (d-1) ∅

lemma endpoint_bounds (h : Room H N q d) (hp : p=q+d) (t : ℕ) :
    ((1-2*hi N q d)*lo N H^2)*P H t (clear N q d) ≤ P H t (event N q p d) ∧
    P H t (event N q p d) ≤ hi N q d^2 * P H t (clear N q d) := by
  have ⟨hs,hd,hn,hq⟩ := h
  have pair := two_hits (t:=t) (x:=0) (y:=p) h (by omega : d-1 ≤ d)
    (by omega) (by omega) (by omega) (fun i _ _ => by constructor <;> omega)
    (fun i _ _ => by constructor <;> omega)
  refine ⟨?_,le_trans (P_mono (fun _ hw => hw.1)) pair.2⟩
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
  have hu : 0 ≤ 1-2*hi N q d := by linarith [h.rates.2.2.2]
  unfold clear
  unfold A at hp'
  linarith only [hp',hb1,hb2,mul_le_mul_of_nonneg_left pair.1 hu]

def probClear (k : ℕ) := share (size k) (quota k) (clear (quota k) (leastPrime k) (gap k))
def density (k : ℕ) := (quota k:ℝ)/leastPrime k
def mainTerm (k : ℕ) := density k ^ 2 * probClear k
def lowCoeff (k : ℕ) := (1-2*high k)*Endpoint.factor k^2*hold (size k) (quota k)
def highCoeff (k : ℕ) := other k^2*hold (size k) (quota k)

lemma compare (hn : 10^25 ≤ quota k)
    (h : Room (size k) (quota k) (leastPrime k) (gap k)) :
    lowCoeff k * mainTerm k ≤ exactPart k (size k) ∧
    exactPart k (size k) ≤ highCoeff k * mainTerm k := by
  let H := size k
  let N := quota k
  let q := leastPrime k
  let p := secondPrime k
  let d := gap k
  have hh : 2*(N+1) ≤ H := by unfold N H; have := h.size; have := h.space; omega
  have ht := share_limit (A:=event N q p d) hn hh (fun _ ha => ha.1.1)
  have hc := share_limit (A:=clear N q d) hn hh (fun _ ha => ha.1)
  have hl := hc.const_mul ((1-2*hi N q d)*lo N H^2)
  have hu := hc.const_mul (hi N q d^2)
  have h1 := le_of_tendsto_of_tendsto' hl ht (by
    intro m
    rw [mul_sum]
    exact sum_le_sum fun i _ => (endpoint_bounds h (Endpoint.split k) i).1)
  have h2 := le_of_tendsto_of_tendsto' ht hu (by
    intro m
    rw [mul_sum]
    exact sum_le_sum fun i _ => (endpoint_bounds h (Endpoint.split k) i).2)
  change (1-2*high k)*low k^2*(probClear k*hold H N) ≤ exactPart k H at h1
  change exactPart k H ≤ high k^2*(probClear k*hold H N) at h2
  rw [low_eq] at h1
  rw [high_eq] at h2
  unfold lowCoeff highCoeff mainTerm density
  exact ⟨le_trans (le_of_eq (by unfold H N; ring)) h1,
    le_trans h2 (le_of_eq (by unfold H N; ring))⟩


end Delay.Observation.Prefactor
