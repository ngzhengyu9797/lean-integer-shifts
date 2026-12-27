import OffsetRates
open Real Filter Topology
noncomputable section
namespace Delay.Observation.Ratio
open SharpSum Profile

def tri (n : ℕ) : ℝ := (n:ℝ)*(n+1)/2
def volume (n : ℕ) (u : ℝ) := ((n:ℝ)*u-tri n)/u^2
def clip (n : ℕ) (x : ℝ) := min (max x 0) ((n:ℝ)+1)
def shift (n k L : ℕ) :=
  (lengthRatio k L - ((n:ℝ)+1))/primeGap k
def weightAt (n k L : ℕ) := tri n + clip n (shift n k L)
def exponent (n : ℕ) (u z : ℝ) := z^2/(4*u^2*((n:ℝ)*u-tri n))

structure Cell (n : ℕ) (u : ℝ) : Prop where
  one : 1 ≤ n
  lo : (n:ℝ) < u
  hi : u ≤ (n:ℝ)+1

variable {u v w x : ℝ} {n k L : ℕ}

lemma tri_pos (hn : 1 ≤ n) : 0 < tri n := by
  have hn0 : 0 < n := hn
  unfold tri
  positivity

lemma Cell.gt (h : Cell n u) : 1 < u :=
  lt_of_le_of_lt (by exact_mod_cast h.one : (1:ℝ) ≤ n) h.lo

lemma Cell.bounds (h : Cell n u) : 0 < volume n u ∧ volume n u < 1/2 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h.one
  have hn0 : (0:ℝ) < n := by linarith
  have hu := h.gt
  have hl := mul_lt_mul_of_pos_left h.lo hn0
  have he := mul_le_mul_of_nonneg_left hn hn0.le
  unfold volume tri
  constructor
  · exact div_pos (by linarith) (sq_pos_of_pos (by linarith))
  rw [div_lt_iff₀ (sq_pos_of_pos (by linarith : 0 < u))]
  linarith only [sq_nonneg (u-n),hn0]

lemma clip_bounds (n : ℕ) (x : ℝ) :
    0 ≤ clip n x ∧ clip n x ≤ (n:ℝ)+1 :=
  ⟨le_min (le_max_right _ _) (by positivity),min_le_right _ _⟩

lemma mass_cell (hv : 0 < v) (hl : (n:ℝ)*v ≤ w) (hh : w < ((n:ℝ)+2)*v) :
    mass w v =
      ((n:ℝ)*w-v*tri n+max (w-((n:ℝ)+1)*v) 0)/w^2 := by
  have hw : 0 ≤ w := le_trans (by positivity) hl
  unfold mass tri
  by_cases he : w < ((n:ℝ)+1)*v
  · have hf : ⌊w/v⌋₊ = n :=
      (Nat.floor_eq_iff (by positivity)).mpr ⟨(le_div_iff₀ hv).mpr hl,(div_lt_iff₀ hv).mpr he⟩
    rw [hf,max_eq_right (sub_nonpos.mpr he.le)]
    ring
  have hf : ⌊w/v⌋₊ = n+1 := by
    apply (Nat.floor_eq_iff (by positivity)).mpr
    push_cast
    exact ⟨(le_div_iff₀ hv).mpr (le_of_not_gt he),(div_lt_iff₀ hv).mpr (by linarith)⟩
  rw [hf,max_eq_left (sub_nonneg.mpr (le_of_not_gt he))]
  push_cast
  ring

lemma corner (hv : 1 < v) (hw : w = (n:ℝ)+1+(v-1)*x) :
    max (w-((n:ℝ)+1)*1) 0 - max (w-((n:ℝ)+1)*v) 0 = (v-1)*clip n x := by
  have hd := sub_pos.mpr hv
  have hn : (0:ℝ) ≤ (n:ℝ)+1 := by positivity
  unfold clip
  rcases le_or_gt x 0 with h|h
  · have ha := mul_nonpos_of_nonneg_of_nonpos hd.le h
    have hb := mul_nonneg hn hd.le
    rw [max_eq_right h,min_eq_left hn,max_eq_right (by linarith : w-((n:ℝ)+1)*1 ≤ 0),
      max_eq_right (by linarith : w-((n:ℝ)+1)*v ≤ 0)]
    ring
  have ha := mul_pos hd h
  rw [max_eq_left h.le,max_eq_left (by linarith : 0 ≤ w-((n:ℝ)+1)*1)]
  rcases le_or_gt x ((n:ℝ)+1) with he|he
  · have hb := mul_le_mul_of_nonneg_left he hd.le
    rw [min_eq_left he,max_eq_right (by linarith : w-((n:ℝ)+1)*v ≤ 0)]
    linarith
  have hb := mul_lt_mul_of_pos_left he hd
  rw [min_eq_right he.le,max_eq_left (by linarith : 0 ≤ w-((n:ℝ)+1)*v)]
  ring

structure Window (n k L : ℕ) : Prop where
  one : 1 ≤ n
  fits : secondPrime k ≤ L
  low : (n:ℝ)*primeRatio k ≤ lengthRatio k L
  high : lengthRatio k L < (n:ℝ)+2

lemma Window.first (h : Window n k L) :
    mass (lengthRatio k L) 1 = ((n:ℝ)*lengthRatio k L-tri n+
      max (lengthRatio k L-((n:ℝ)+1)) 0)/(lengthRatio k L)^2 := by
  have hl := (mul_le_mul_of_nonneg_left (ratio_gt k).le (Nat.cast_nonneg (α:=ℝ) n)).trans h.low
  simpa using mass_cell zero_lt_one hl (by simpa using h.high)

theorem Window.diff (h : Window n k L) :
    mass (lengthRatio k L) 1 - mass (lengthRatio k L) (primeRatio k) =
      primeGap k*weightAt n k L/(lengthRatio k L)^2 := by
  have hr := ratio_gt k
  have hl := (mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg (α:=ℝ) n)).trans h.low
  have ht := (lt_of_lt_of_le h.high (le_mul_of_one_le_right (by positivity) hr.le))
  have hx : lengthRatio k L = (n:ℝ)+1+(primeRatio k-1)*shift n k L := by
    change _ = _ + primeGap k * _
    rw [shift,mul_div_cancel₀ _ (delta_pos k).ne',add_sub_cancel]
  rw [mass_cell zero_lt_one hl (by simpa using h.high),
    mass_cell (by linarith : 0 < primeRatio k) h.low ht,← sub_div,weightAt]
  congr 1
  change _ = (primeRatio k-1)*_
  linarith only [corner hr hx]

variable {a H : ℕ → ℕ} {z : ℝ}

structure Limits (a H : ℕ → ℕ) (n : ℕ) (u z : ℝ) : Prop where
  regime : Regime a
  cell : Cell n u
  length : Tendsto (fun i => lengthRatio (a i) (H (a i))) atTop (𝓝 u)
  weight : Tendsto (fun i => weightAt n (a i) (H (a i))) atTop (𝓝 z)

lemma weight_bounds (n k L : ℕ) :
    weightAt n k L ∈ Set.Icc (tri n) (tri n + ((n:ℝ)+1)) := by
  obtain ⟨hl,hu⟩ := clip_bounds n (shift n k L)
  exact ⟨le_add_of_nonneg_right hl,add_le_add_right hu _⟩

namespace Limits
variable (h : Limits a H n u z)
include h

lemma zpos : 0 < z :=
  (tri_pos h.cell.one).trans_le (ge_of_tendsto h.weight
    (Eventually.of_forall fun _ => (weight_bounds _ _ _).1))

lemma upos : 0 < u := zero_lt_one.trans h.cell.gt

lemma windows : ∀ᶠ i in atTop, Window n (a i) (H (a i)) := by
  have hr : Tendsto (fun i => primeRatio (a i)) atTop (𝓝 1) := h.regime.ratio
  filter_upwards [hr.eventually_lt h.length h.cell.gt,
    (hr.const_mul (n:ℝ)).eventually_lt h.length (by rw [mul_one]; exact h.cell.lo),
    h.length.eventually (Iio_mem_nhds (show u < (n:ℝ)+2 by linarith [h.cell.hi]))]
    with i hi hl hh
  have hq := (least_spec (a i)).1.pos
  have hf : (secondPrime (a i):ℝ) / leastPrime (a i) <
      (H (a i):ℝ) / leastPrime (a i) := hi
  exact ⟨h.cell.one,by exact_mod_cast ((div_lt_div_iff_of_pos_right (by positivity)).mp hf).le,
    hl.le,hh⟩

lemma fits : Fits a H := h.windows.mono fun _ hw => hw.fits

lemma mass_lim : Tendsto (fun i => mass (lengthRatio (a i) (H (a i))) 1)
    atTop (𝓝 (volume n u)) := by
  have hu := h.length
  have hf := (((hu.const_mul (n:ℝ)).sub_const (tri n)).add
    ((hu.sub_const ((n:ℝ)+1)).max (tendsto_const_nhds (x:=(0:ℝ))))).div
    (hu.pow 2) (sq_pos_of_pos h.upos).ne'
  rw [max_eq_right (sub_nonpos.mpr h.cell.hi),add_zero] at hf
  exact hf.congr' (h.windows.mono fun _ hw => hw.first.symm)

end Limits
end Delay.Observation.Ratio
