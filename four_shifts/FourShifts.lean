import Std

/-!
Exact counting for four integer shifts. No third-party dependencies.
All intervals start at zero. The public theorem also treats {1,...,H}.
-/
namespace FourShifts
open Classical
noncomputable section

/-- Sum over 0 ≤ i < n. -/
def S : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => S n f + f n

theorem sc {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    S n f = S n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [S, S, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sz (n : Nat) : S n (fun _ => 0) = 0 := by
  induction n <;> simp [S, *]

theorem sconst (n : Nat) (a : Int) : S n (fun _ => a) = n * a := by
  induction n with
  | zero => simp [S]
  | succ n ih => rw [S, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sadd (n : Nat) (f g : Nat → Int) :
    S n (fun i => f i + g i) = S n f + S n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [S, ih]; omega

theorem ssub (n : Nat) (f g : Nat → Int) :
    S n (fun i => f i - g i) = S n f - S n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [S, ih]; omega

theorem swap (n m : Nat) (f : Nat → Nat → Int) :
    S n (fun i => S m (f i)) = S m (fun j => S n (fun i => f i j)) := by
  induction n with
  | zero => simp [S, sz]
  | succ n ih => simp only [S, ih, sadd]

theorem delta (n a : Nat) (ha : a < n) (f : Nat → Int) :
    S n (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [S]
    by_cases h : n = a
    · have hz : S n (fun i => if i = a then f i else 0) = 0 :=
        (sc (g := fun _ => 0) (fun i hi => if_neg (by omega))).trans (sz n)
      rw [hz, if_pos h, h, Int.zero_add]
    · rw [if_neg h, ih (by omega), Int.add_zero]

/-- Quotient coordinates have one extra point in the first H mod d classes. -/
def width (H d r : Nat) := if r < H % d then H / d + 1 else H / d

theorem width_iff {H d r i : Nat} (hr : r < d) :
    i < width H d r ↔ r + d*i < H := by
  have he := Nat.mod_add_div H d
  have hl := Nat.mod_lt H (show 0 < d by omega)
  unfold width
  rcases Nat.lt_trichotomy i (H/d) with h|h|h
  · have hh := Nat.mul_le_mul_left d (show i+1 ≤ H/d by omega)
    rw [Nat.mul_succ] at hh
    split <;> omega
  · subst i; split <;> omega
  · have hh := Nat.mul_le_mul_left d (show H/d+1 ≤ i by omega)
    rw [Nat.mul_succ] at hh
    split <;> omega

theorem residue_sum (H d r : Nat) (hr : r < d) (f : Nat → Int) :
    S H (fun x => if x % d = r then f x else 0) =
      S (width H d r) (fun i => f (r + d*i)) := by
  let w := width H d r
  let t (x i : Nat) : Int := if x = r + d*i then f x else 0
  calc
    _ = S H (fun x => S w (t x)) := by
      apply sc
      intro x hx
      by_cases he : x % d = r
      · have key := Nat.mod_add_div x d
        rw [he] at key
        have hi : x / d < w := (width_iff hr).mpr (by omega)
        rw [if_pos he, ← delta w (x/d) hi (fun _ => f x)]
        apply sc
        intro i _
        have equival : x = r + d*i ↔ i = x/d := by
          constructor
          · intro h; apply Nat.mul_left_cancel (show 0 < d by omega); omega
          · intro h; rw [h, key]
        simp only [t, equival]
      · rw [if_neg he, ← sz w]
        apply sc
        intro i _
        have hn : x ≠ r + d*i := by
          intro eq; apply he; rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        simp [t, hn]
    _ = S w (fun i => S H (fun x => t x i)) := swap H w t
    _ = _ := by
      apply sc
      intro i hi
      exact delta H (r + d*i) ((width_iff hr).mp hi) f

theorem two_sizes (d k : Nat) (hk : k ≤ d) (a b : Int) :
    S d (fun r => if r < k then a else b) = ((d-k : Nat) : Int)*b + k*a := by
  induction d with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp [S]
  | succ d ih =>
    by_cases hd : k ≤ d
    · rw [S, if_neg (by omega), ih hd, show d+1-k = d-k+1 by omega,
        Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
    have eq : d+1=k := by omega
    rw [eq]
    have he : S k (fun r => if r < k then a else b) = S k (fun _ => a) :=
      sc fun _ h => if_pos h
    rw [he, sconst, Nat.sub_self]; simp

/-- Primality by the positive divisor characterization. -/
def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a : Nat, a ∣ p → a = 1 ∨ a = p

theorem prime_mul {p a b : Nat} (hp : Prime p) (h : p ∣ a*b) :
    p ∣ a ∨ p ∣ b := by
  obtain ⟨x,y,hx,hy,he⟩ := Nat.dvd_mul.mp h
  rcases hp.2 x ⟨y,he.symm⟩ with h1|h1
  · rw [h1, Nat.one_mul] at he; exact .inr (he ▸ hy)
  · exact .inl (h1 ▸ hx)

theorem prime17 : Prime 17 := by
  refine ⟨by decide, fun a ha => ?_⟩
  have : a ≤ 17 := Nat.le_of_dvd (by decide) ha
  rw [Nat.dvd_iff_mod_eq_zero] at ha
  have check : ∀ n : Fin 18, 17 % n.val = 0 → n.val = 1 ∨ n.val = 17 := by decide
  exact check ⟨a,by omega⟩ ha

theorem mod_gap {a b : Nat} (h : a ≤ b) (p : Nat) :
    a % p = b % p ↔ p ∣ b-a := by
  constructor
  · intro he
    have hb := Nat.mod_add_div b p
    rw [← he] at hb
    have ha := Nat.mod_add_div a p
    rw [show b-a = p*(b/p)-p*(a/p) by omega, ← Nat.mul_sub]
    exact Nat.dvd_mul_right _ _
  · rintro ⟨k,hk⟩
    rw [show b = a + p*k by omega, Nat.add_mul_mod_self_left]

theorem affine_mod {p d : Nat} (hp : Prime p) (hd : ¬ p ∣ d) (r a b : Nat) :
    (r+d*a) % p = (r+d*b) % p ↔ a % p = b % p := by
  have ordered : ∀ x y : Nat, x ≤ y →
      ((r+d*x) % p = (r+d*y) % p ↔ x % p = y % p) := by
    intro x y h
    rw [mod_gap (Nat.add_le_add_left (Nat.mul_le_mul_left d h) r), mod_gap h,
      Nat.add_sub_add_left, ← Nat.mul_sub]
    exact ⟨fun u => (prime_mul hp u).resolve_left hd, fun u => Nat.dvd_mul_left_of_dvd u _⟩
  rcases Nat.le_total a b with h|h
  · exact ordered a b h
  · rw [eq_comm, ordered b a h, eq_comm]

theorem mod_product {p d : Nat} (hp : Prime p) (hd : ¬ p ∣ d) (a b : Nat) :
    a % (p*d) = b % (p*d) ↔ a % p = b % p ∧ a % d = b % d := by
  have ordered : ∀ x y : Nat, x ≤ y →
      (x % (p*d) = y % (p*d) ↔ x % p = y % p ∧ x % d = y % d) := by
    intro x y h
    rw [mod_gap h, mod_gap h, mod_gap h]
    constructor
    · intro hc
      exact ⟨Nat.dvd_trans (Nat.dvd_mul_right _ _) hc, Nat.dvd_trans (Nat.dvd_mul_left _ _) hc⟩
    · rintro ⟨ha,k,hk⟩
      rw [hk] at ha ⊢
      obtain ⟨u,hu⟩ := (prime_mul hp ha).resolve_left hd
      exact ⟨u, by rw [hu, Nat.mul_left_comm, Nat.mul_assoc]⟩
  rcases Nat.le_total a b with h|h
  · exact ordered a b h
  · rw [eq_comm, ordered b a h, @eq_comm _ (a%p), @eq_comm _ (a%d)]

abbrev Weight := Nat → Nat → Nat → Nat → Int
def box (H : Nat) (f : Weight) : Int :=
  S H fun a => S H fun b => S H fun c => S H fun e => f a b c e

theorem box_congr {H : Nat} {f g : Weight}
    (h : ∀ a b c e, a < H → b < H → c < H → e < H → f a b c e = g a b c e) :
    box H f = box H g :=
  sc fun a ha => sc fun b hb => sc fun c hc => sc fun e he => h a b c e ha hb hc he

theorem box_sub (H : Nat) (f g : Weight) :
    box H (fun a b c e => f a b c e - g a b c e) = box H f - box H g := by
  simp only [box, ssub]

theorem box_sum (H d : Nat) (f : Nat → Weight) :
    box H (fun a b c e => S d (fun r => f r a b c e)) =
    S d (fun r => box H (f r)) := by
  unfold box
  rw [← swap H d (fun a r => S H fun b => S H fun c => S H fun e => f r a b c e)]
  apply sc; intro a _
  rw [← swap H d (fun b r => S H fun c => S H fun e => f r a b c e)]
  apply sc; intro b _
  rw [← swap H d (fun c r => S H fun e => f r a b c e)]
  apply sc; intro c _
  exact swap H d (fun e r => f r a b c e)

def Same (d a b c e : Nat) : Prop :=
  a % d = b % d ∧ a % d = c % d ∧ a % d = e % d

def Apart (p a b c e : Nat) : Prop :=
  a%p ≠ b%p ∧ a%p ≠ c%p ∧ a%p ≠ e%p ∧ b%p ≠ c%p ∧ b%p ≠ e%p ∧ c%p ≠ e%p

def Split (a b c e : Nat) : Prop :=
  ∀ p, Prime p → p % 8 = 1 → Apart p a b c e

def Other (p : Nat) : Prop :=
  Prime p ∧ (p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7)

def Safe (d : Nat) : Prop := 0 < d ∧ ∀ p, p ∣ d → Prime p → p%8 = 1 → False

theorem split_affine {d : Nat} (hd : Safe d) (r a b c e : Nat) :
    Split (r+d*a) (r+d*b) (r+d*c) (r+d*e) ↔ Split a b c e := by
  unfold Split
  apply forall_congr'
  intro p
  by_cases hp : Prime p
  · by_cases h : p%8 = 1
    · simp only [Apart, Ne, affine_mod hp (show ¬p ∣ d from fun hpd => hd.2 p hpd hp h)]
    · simp [h]
  · simp [hp]

def indicator (P : Prop) : Int := if P then 1 else 0
def F (H : Nat) := box H fun a b c e => indicator (Split a b c e)
def common (H d : Nat) := box H fun a b c e => indicator (Split a b c e ∧ Same d a b c e)

def slice (d r : Nat) (f : Weight) : Weight := fun a b c e =>
  if a%d = r then
    if b%d = r then
      if c%d = r then
        if e%d = r then f a b c e else 0
      else 0
    else 0
  else 0

theorem sum_if (n : Nat) (P : Prop) [Decidable P] (f : Nat → Int) :
    S n (fun i => if P then f i else 0) = if P then S n f else 0 := by
  by_cases hp : P <;> simp [hp, sz]

theorem slice_count (H d r : Nat) (hr : r < d) (f : Weight) :
    box H (slice d r f) =
    box (width H d r) (fun a b c e => f (r+d*a) (r+d*b) (r+d*c) (r+d*e)) := by
  simp only [box, slice, sum_if, residue_sum H d r hr]

theorem slice_partition (d : Nat) (hd : 0 < d) (f : Weight) (a b c e : Nat) :
    (if Same d a b c e then f a b c e else 0) =
      S d (fun r => slice d r f a b c e) := by
  let g := fun r => if b%d = r then
                       if c%d = r then
                         if e%d = r then f a b c e else 0
                       else 0
                     else 0
  have key : S d (fun r => slice d r f a b c e) = g (a%d) := by
    refine Eq.trans ?_ (delta d (a%d) (Nat.mod_lt a hd) g)
    apply sc; intro r _
    by_cases h : a%d = r
    · subst r; simp [slice, g]
    · simp [slice, h, Ne.symm h]
  rw [key]
  simp only [g, Same]
  split <;> split <;> (try split) <;> (try split) <;> first | rfl | omega

def grouped (H d : Nat) : Int :=
  ((d-H%d : Nat) : Int)*F (H/d) + (H%d : Nat)*F (H/d+1)

theorem common_formula (H d : Nat) (hd : Safe d) : common H d = grouped H d := by
  let f : Weight := fun a b c e => indicator (Split a b c e)
  calc
    _ = box H (fun a b c e => if Same d a b c e then f a b c e else 0) := by
      apply box_congr
      intro a b c e _ _ _ _
      by_cases h : Same d a b c e <;> simp [h, indicator, f]
    _ = S d (fun r => box H (slice d r f)) := by
      rw [← box_sum H d (fun r => slice d r f)]
      exact box_congr fun a b c e _ _ _ _ => slice_partition d hd.1 f a b c e
    _ = S d (fun r => if r < H%d then F (H/d+1) else F (H/d)) := by
      apply sc
      intro r hr
      rw [slice_count H d r hr]
      simp only [f, split_affine hd]
      unfold width
      split <;> rfl
    _ = _ := two_sizes d (H%d) (Nat.le_of_lt (Nat.mod_lt H hd.1)) _ _

/- Inclusion-exclusion over a list of distinct odd nonsplit primes. -/
def Valid (l : List Nat) : Prop := l.Nodup ∧ ∀ p ∈ l, Other p

theorem peel {p : Nat} {l : List Nat} (v : Valid (p::l)) :
    Other p ∧ p ∉ l ∧ Valid l :=
  ⟨v.2 p (by simp), (List.nodup_cons.mp v.1).1, (List.nodup_cons.mp v.1).2,
    fun q h => v.2 q (List.mem_cons_of_mem _ h)⟩

theorem prime_sep {p q : Nat} (hp : Prime p) (hq : Prime q) (neq : p ≠ q) : ¬p ∣ q := by
  intro h
  have := hp.1
  rcases hq.2 p h with h1|h1 <;> omega

theorem safe_mul {p d : Nat} (hp : Other p) (hd : Safe d) : Safe (p*d) := by
  refine ⟨Nat.mul_pos (by have := hp.1.1; omega) hd.1, ?_⟩
  intro q h hq he
  rcases prime_mul hq h with hpq | hdq
  · have := hp.2
    exact prime_sep hq hp.1 (by intro h'; subst q; omega) hpq
  · exact hd.2 q hdq hq he

def terms : List Nat → (Nat → Int) → Int
  | [], f => f 1
  | p::l, f => terms l f - terms l (fun d => f (p*d))

def Avoid (l : List Nat) (a b c e : Nat) : Prop :=
  ∀ p ∈ l, ¬ Same p a b c e

theorem same_mul {p m : Nat} (hp : Prime p) (hm : ¬p ∣ m) (a b c e : Nat) :
    Same (p*m) a b c e ↔ Same p a b c e ∧ Same m a b c e := by
  simp only [Same, mod_product hp hm]
  exact ⟨fun ⟨⟨u,v⟩,⟨w,x⟩,y,z⟩ => ⟨⟨u,w,y⟩,v,x,z⟩,
         fun ⟨⟨u,w,y⟩,v,x,z⟩ => ⟨⟨u,v⟩,⟨w,x⟩,y,z⟩⟩

theorem avoid_cons (p : Nat) (l : List Nat) (a b c e : Nat) :
    Avoid (p::l) a b c e ↔ ¬ Same p a b c e ∧ Avoid l a b c e := by
  simp [Avoid]

theorem inclusion (H : Nat) (l : List Nat) (v : Valid l) (m : Nat)
    (fresh : ∀ p ∈ l, ¬p ∣ m) :
    terms l (fun d => common H (d*m)) =
    box H (fun a b c e => indicator (Split a b c e ∧ Same m a b c e ∧ Avoid l a b c e)) := by
  induction l generalizing m with
  | nil => simp [terms, common, Avoid]
  | cons p l ih =>
    obtain ⟨hp,hn,vl⟩ := peel v
    have hm := fresh p (by simp)
    have old : ∀ q ∈ l, ¬q ∣ m := fun q h => fresh q (List.mem_cons_of_mem _ h)
    have new : ∀ q ∈ l, ¬q ∣ p*m := by
      intro q h hd
      have hq := (vl.2 q h).1
      rcases prime_mul hq hd with h1|h1
      · exact prime_sep hq hp.1 (by intro he; subst q; contradiction) h1
      · exact old q h h1
    have rearr : (fun d => common H (p*d*m)) = (fun d => common H (d*(p*m))) := by
      funext d
      rw [Nat.mul_comm p d, Nat.mul_assoc]
    rw [terms, ih vl m old, rearr, ih vl (p*m) new, ← box_sub]
    apply box_congr
    intro a b c e _ _ _ _
    rw [same_mul hp.1 hm, avoid_cons]
    by_cases h : Same p a b c e <;> simp [indicator, h, Int.sub_self]
    split <;> decide

def primes (H : Nat) := (List.range (H+1)).filter fun p => decide (Other p)

theorem mem_primes {H p : Nat} : p ∈ primes H ↔ p ≤ H ∧ Other p := by
  simp [primes, Nat.lt_succ_iff]

theorem valid_primes (H : Nat) : Valid (primes H) :=
  ⟨List.Pairwise.filter _ List.nodup_range, fun _ h => (mem_primes.mp h).2⟩

theorem no_large {H d a b c e : Nat} (h : H < d) (ha : a < H) (hb : b < H)
    (hs : Split a b c e) (hc : Same d a b c e) : False := by
  have he := hc.1
  rw [Nat.mod_eq_of_lt (show a < d by omega), Nat.mod_eq_of_lt (show b < d by omega)] at he
  exact (hs 17 prime17 (by decide)).1 (congrArg (· % 17) he)

def AllGood (a b c e : Nat) : Prop :=
  Split a b c e ∧ ∀ p, Other p → ¬ Same p a b c e

def U (H : Nat) := box H fun a b c e => indicator (AllGood a b c e)

theorem sieve (H : Nat) : U H = terms (primes H) (common H) := by
  have fr : ∀ p ∈ primes H, ¬p ∣ 1 := by
    intro p hp h
    have := (valid_primes H).2 p hp
    exact (by have := this.1.1; have := Nat.dvd_one.mp h; omega)
  have h := inclusion H (primes H) (valid_primes H) 1 fr
  simp only [Nat.mul_one] at h
  rw [h]
  apply box_congr
  intro a b c e ha hb _ _
  apply congrArg indicator
  apply propext
  constructor
  · rintro ⟨hs,hg⟩
    exact ⟨hs, by simp [Same, Nat.mod_one], fun _ hq => hg _ (mem_primes.mp hq).2⟩
  · rintro ⟨hs,_,hg⟩
    refine ⟨hs, ?_⟩
    intro p hp hc
    by_cases hle : p ≤ H
    · exact hg p (mem_primes.mpr ⟨hle,hp⟩) hc
    · exact no_large (by omega) ha hb hs hc

theorem vanish {H d : Nat} (h : H < d) : common H d = 0 := by
  have hz : common H d = box H (fun _ _ _ _ => 0) := by
    apply box_congr
    intro a b c e ha hb _ _
    exact if_neg (fun u => no_large h ha hb u.1 u.2)
  rw [hz]
  simp only [box, sz]

/- Indexing the inclusion-exclusion sum by integers, with no repeated products. -/
def factors : List Nat → Nat → List Nat
  | [], _ => []
  | p::l, d => if p ∣ d then p :: factors l d else factors l d

def product : List Nat → Nat
  | [] => 1
  | p::l => p * product l

theorem factor_valid {l : List Nat} (v : Valid l) (d : Nat) :
    Valid (factors l d) ∧ ∀ p ∈ factors l d, p ∈ l := by
  induction l with
  | nil => simp [Valid, factors]
  | cons p l ih =>
    obtain ⟨hp,hn,hv⟩ := peel v
    obtain ⟨vf,sub⟩ := ih hv
    have inc : ∀ q ∈ factors l d, q ∈ p::l := fun q hq => List.mem_cons_of_mem _ (sub q hq)
    rw [factors]
    split
    · have inc' : ∀ q ∈ p::factors l d, q ∈ p::l := by
        intro q hq
        rcases List.mem_cons.mp hq with he|hm
        · simp [he]
        · exact inc q hm
      exact ⟨⟨List.nodup_cons.mpr ⟨fun h => hn (sub p h), vf.1⟩,
        fun q h => v.2 q (inc' q h)⟩, inc'⟩
    · exact ⟨vf,inc⟩

theorem product_safe {l : List Nat} (v : Valid l) : Safe (product l) := by
  induction l with
  | nil =>
    refine ⟨by decide, fun p hd hp _ => ?_⟩
    have := Nat.dvd_one.mp hd
    have := hp.1
    omega
  | cons p l ih => exact safe_mul (peel v).1 (ih (peel v).2.2)

theorem product_fresh {p : Nat} {l : List Nat} (hp : Prime p)
    (v : Valid l) (hn : p ∉ l) : ¬ p ∣ product l := by
  induction l with
  | nil =>
    intro hd
    have := Nat.dvd_one.mp hd
    have := hp.1
    omega
  | cons q l ih =>
    intro hd
    have ne : p ≠ q := fun he => hn (by simp [he])
    rcases prime_mul hp (show p ∣ q*product l from hd) with h|h
    · exact prime_sep hp (peel v).1.1 ne h
    · exact ih (peel v).2.2 (fun hq => hn (List.mem_cons_of_mem _ hq)) h

theorem factors_mul {p : Nat} {l : List Nat} (hp : Prime p)
    (v : Valid l) (hn : p ∉ l) (d : Nat) :
    factors l (p*d) = factors l d := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨hq,_,hv⟩ := peel v
    have ne : q ≠ p := fun he => hn (by simp [he])
    have eq : q ∣ p*d ↔ q ∣ d :=
      ⟨fun h => (prime_mul hq.1 h).resolve_left (prime_sep hq.1 hp ne),
       fun h => Nat.dvd_mul_left_of_dvd h p⟩
    simp only [factors, eq, ih hv (fun h => hn (List.mem_cons_of_mem _ h))]

theorem terms_zero (l : List Nat) : terms l (fun _ => 0) = 0 := by
  induction l <;> simp [terms, *]

theorem terms_sum (l : List Nat) (n : Nat) (f : Nat → Nat → Int) :
    terms l (fun d => S n (f d)) = S n (fun i => terms l (fun d => f d i)) := by
  induction l generalizing f with
  | nil => rfl
  | cons p l ih =>
    simp only [terms]
    rw [ih f, ih (fun d => f (p*d)), ssub]

/-- A single coefficient of the subset expansion. -/
theorem coefficient (l : List Nat) (v : Valid l) (n : Nat) (a : Int) :
    terms l (fun d => if d = n then a else 0) =
      if product (factors l n) = n then (-1 : Int) ^ (factors l n).length * a else 0 := by
  induction l generalizing n with
  | nil => simp [factors, product, terms]
  | cons p l ih =>
    obtain ⟨hp,hn,vl⟩ := peel v
    have pos : 0 < p := by have := hp.1.1; omega
    rw [terms]
    by_cases hd : p ∣ n
    · obtain ⟨k,rfl⟩ := hd
      have notin : p ∉ factors l (p*k) := fun h => hn ((factor_valid vl _).2 p h)
      have ne : product (factors l (p*k)) ≠ p*k := by
        intro he
        exact product_fresh hp.1 (factor_valid vl _).1 notin ⟨k,he⟩
      rw [ih vl (p*k), if_neg ne]
      have cancel (x y : Nat) : p*x = p*y ↔ x = y :=
        ⟨Nat.mul_left_cancel pos, congrArg (p*·)⟩
      simp only [cancel, ih vl k, factors, if_pos (Nat.dvd_mul_right p k),
        factors_mul hp.1 vl hn k, product, List.length_cons, Int.pow_succ]
      split <;> simp [Int.mul_neg, Int.neg_mul]
    · have hz : (fun d : Nat => if p*d = n then a else 0) = fun _ => 0 := by
        funext d
        exact if_neg (fun h => hd ⟨d,h.symm⟩)
      rw [hz, terms_zero, Int.sub_zero, ih vl n, factors, if_neg hd]

def support (d : Nat) := factors (primes d) d

/-- Product of all distinct eligible primes dividing d, truncated at d. -/
def radical (d : Nat) := product (support d)

/-- Möbius summand, with zero at 0 and at disallowed or non-squarefree d. -/
def summand (H d : Nat) : Int :=
  if radical d = d then (-1 : Int) ^ (support d).length * grouped H d else 0

theorem factors_filter (l : List Nat) (d : Nat) :
    factors l d = l.filter (fun p => decide (p ∣ d)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases h : p ∣ d <;> simp [factors, ih, h]

theorem support_stable {d H : Nat} (hd : 0 < d) (hle : d ≤ H) :
    factors (primes H) d = support d := by
  unfold support
  rw [factors_filter, factors_filter]
  unfold primes
  rw [List.filter_filter, List.filter_filter]
  have eq : List.range (H+1) = List.range (d+1) ++ List.range' (d+1) (H-d) := by
    rw [List.range_eq_range', List.range_eq_range']
    have happ := @List.range'_append 0 (d+1) (H-d) 1
    simp only [Nat.one_mul, Nat.zero_add] at happ
    rw [happ]
    congr 1; omega
  rw [eq, List.filter_append]
  have none : (List.range' (d+1) (H-d)).filter
      (fun p => decide (p ∣ d) && decide (Other p)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    have hn : ¬p ∣ d := fun h => by
      have := Nat.le_of_dvd hd h
      have := (List.mem_range'_1.mp hp).1
      omega
    simp [hn]
  rw [none, List.append_nil]

theorem radical_pos (d : Nat) : 0 < radical d :=
  (product_safe (factor_valid (valid_primes d) d).1).1

theorem expand (H d : Nat) :
    common H d = S (H+1) (fun n => if d = n then common H n else 0) := by
  by_cases h : d ≤ H
  · have key := delta (H+1) d (by omega) (common H)
    rw [← key]
    apply sc; intro i _
    by_cases he : d = i
    · subst i; simp
    · simp [he, Ne.symm he]
  · rw [vanish (by omega : H < d), ← sz (H+1)]
    apply sc; intro i hi
    rw [if_neg (by omega : d ≠ i), sz]

theorem exact_count (H : Nat) : U H = S (H+1) (summand H) := by
  rw [sieve, show common H = (fun d => S (H+1) (fun n =>
    if d = n then common H n else 0)) from funext (expand H)]
  rw [terms_sum (primes H) (H+1) (fun d n => if d=n then common H n else 0)]
  apply sc
  intro n hn
  rw [coefficient _ (valid_primes H)]
  unfold summand radical
  by_cases hz : n = 0
  · subst n
    have ha := (product_safe (factor_valid (valid_primes H) 0).1).1
    have hb := radical_pos 0
    exact (if_neg (Nat.ne_of_gt ha)).trans (if_neg (Nat.ne_of_gt hb)).symm
  rw [support_stable (by omega : 0<n) (by omega : n≤H)]
  split
  · rename_i he
    have hs : Safe n := he ▸ (product_safe (factor_valid (valid_primes n) n).1 :
      Safe (product (support n)))
    rw [common_formula H n hs]
  · rfl

/- Identification with the usual squarefree support and Möbius sign. -/
def Eligible (d : Nat) : Prop :=
  0 < d ∧ ∀ q, Prime q → q ∣ d → Other q ∧ ¬ q*q ∣ d

theorem exists_prime {d : Nat} (h : 2 ≤ d) : ∃ q, Prime q ∧ q ∣ d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hp : Prime d
    · exact ⟨d,hp,Nat.dvd_refl _⟩
    apply Classical.byContradiction
    intro bad
    apply hp
    refine ⟨h, fun a ha => ?_⟩
    have le := Nat.le_of_dvd (by omega : 0 < d) ha
    have ne : a ≠ 0 := by intro he; subst a; simp at ha; omega
    by_cases small : a = 1 ∨ a = d
    · exact small
    · obtain ⟨q,hq,hqa⟩ := ih a (by omega) (by omega)
      exact False.elim (bad ⟨q,hq,Nat.dvd_trans hqa ha⟩)

theorem product_squarefree {l : List Nat} (v : Valid l) (q : Nat) (hq : Prime q) :
    ¬ q*q ∣ product l := by
  induction l with
  | nil =>
    intro hd
    have hh : q ∣ product [] := Nat.dvd_trans (Nat.dvd_mul_right _ _) hd
    exact product_fresh hq v (by simp) hh
  | cons p l ih =>
    obtain ⟨hp,hn,vl⟩ := peel v
    intro hd
    rw [product] at hd
    have pos : 0 < q := by have := hq.1; omega
    by_cases eq : q = p
    · subst p
      exact product_fresh hq vl hn (Nat.dvd_of_mul_dvd_mul_left pos hd)
    have sep := prime_sep hq hp.1 eq
    have first : q ∣ product l :=
      (prime_mul hq (Nat.dvd_trans (Nat.dvd_mul_right _ _) hd)).resolve_left sep
    obtain ⟨k,hk⟩ := first
    rw [hk,Nat.mul_left_comm p q k] at hd
    have second := (prime_mul hq (Nat.dvd_of_mul_dvd_mul_left pos hd)).resolve_left sep
    apply ih vl
    rw [hk]
    exact Nat.mul_dvd_mul_left q second

theorem factors_complete {l : List Nat} (v : Valid l) (d : Nat) (pos : 0 < d)
    (all : ∀ q, Prime q → q ∣ d → q ∈ l ∧ ¬ q*q ∣ d) :
    product (factors l d) = d := by
  induction l generalizing d with
  | nil =>
    by_cases he : d = 1
    · exact he.symm
    obtain ⟨q,hq,hd⟩ := exists_prime (by omega : 2 ≤ d)
    exact False.elim (List.not_mem_nil (all q hq hd).1)
  | cons p l ih =>
    obtain ⟨hp,hn,vl⟩ := peel v
    rw [factors]
    by_cases h : p ∣ d
    · rw [if_pos h,product]
      obtain ⟨k,hk⟩ := h
      have pk : 0 < k := by
        by_cases hh : k = 0
        · rw [hh,Nat.mul_zero] at hk; omega
        omega
      rw [hk, factors_mul hp.1 vl hn k]
      apply congrArg (p*·)
      refine ih vl k pk ?_
      intro q hq hd
      have hkd : k ∣ d := hk.symm ▸ Nat.dvd_mul_left k p
      obtain ⟨mem,sq⟩ := all q hq (Nat.dvd_trans hd hkd)
      refine ⟨?_, fun t => sq (Nat.dvd_trans t hkd)⟩
      rcases List.mem_cons.mp mem with he|hm
      · subst q
        exact False.elim (sq (by rw [hk]; exact Nat.mul_dvd_mul_left p hd))
      exact hm
    · rw [if_neg h]
      refine ih vl d pos ?_
      intro q hq hd
      obtain ⟨mem,sq⟩ := all q hq hd
      exact ⟨(List.mem_cons.mp mem).resolve_left (fun he => h (he ▸ hd)),sq⟩

theorem radical_iff (d : Nat) : radical d = d ↔ Eligible d := by
  constructor
  · intro he
    have hv : Valid (support d) := (factor_valid (valid_primes d) d).1
    refine ⟨he ▸ radical_pos d, ?_⟩
    intro q hq hd
    have dvd : q ∣ product (support d) := by change q ∣ radical d; rw [he]; exact hd
    have hm : q ∈ support d := Classical.byContradiction
      (fun hn => product_fresh hq hv hn dvd)
    exact ⟨hv.2 q hm, fun h => product_squarefree hv q hq (by change q*q ∣ radical d; rw [he]; exact h)⟩
  · rintro ⟨pos,all⟩
    refine factors_complete (valid_primes d) d pos ?_
    intro q hq hd
    obtain ⟨ho,sq⟩ := all q hq hd
    exact ⟨mem_primes.mpr ⟨Nat.le_of_dvd pos hd,ho⟩,sq⟩

theorem prime_support {d : Nat} (he : Eligible d) (q : Nat) :
    q ∈ support d ↔ Prime q ∧ q ∣ d := by
  rw [support, factors_filter, List.mem_filter, mem_primes, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨h.1.2.1,h.2⟩
  · rintro ⟨hp,hd⟩
    exact ⟨⟨Nat.le_of_dvd he.1 hd,(he.2 q hp hd).1⟩,hd⟩

theorem support_nodup (d : Nat) : (support d).Nodup :=
  (factor_valid (valid_primes d) d).1.1

/- Final statement with the original sampling interval {1,...,H}. -/
def splitCount (H : Nat) := box H fun a b c e =>
  indicator (Split (1+a) (1+b) (1+c) (1+e))

def fullCount (H : Nat) := box H fun a b c e =>
  indicator (AllGood (1+a) (1+b) (1+c) (1+e))

theorem split_shift (a b c e : Nat) :
    Split (1+a) (1+b) (1+c) (1+e) ↔ Split a b c e := by
  have hs : Safe 1 := product_safe (l := []) (by simp [Valid])
  simpa only [Nat.one_mul] using split_affine hs 1 a b c e

theorem same_shift (a b c e d : Nat) :
    Same d (1+a) (1+b) (1+c) (1+e) ↔ Same d a b c e := by
  have eq (x y : Nat) : (1+x)%d = (1+y)%d ↔ x%d = y%d := by
    rcases Nat.le_total x y with h|h
    · rw [mod_gap (Nat.add_le_add_left h 1), mod_gap h, Nat.add_sub_add_left]
    · rw [eq_comm, mod_gap (Nat.add_le_add_left h 1), @eq_comm _ (x%d) (y%d), mod_gap h,
        Nat.add_sub_add_left]
  simp only [Same,eq]

theorem shift_split_count (H : Nat) : splitCount H = F H := by
  simp only [splitCount, F, split_shift]

theorem shift_full_count (H : Nat) : fullCount H = U H := by
  simp only [fullCount, U, AllGood, split_shift, same_shift]

/-- Sum f(d) over d = 1,...,H, including the empty sum for H = 0. -/
def sumThrough (H : Nat) (f : Nat → Int) := S H (fun i => f (i+1))

theorem through_eq (H : Nat) (f : Nat → Int) (h : f 0 = 0) :
    sumThrough H f = S (H+1) f := by
  unfold sumThrough
  induction H with
  | zero => simp [S,h]
  | succ H ih =>
    rw [S, ih]
    rfl

/-- Exact integer identity. Both counts refer to ordered quadruples. For eligible
d, support contains each prime factor exactly once (prime_support, support_nodup).
The two integer coefficients count short and long residue classes respectively. -/
theorem degree_four (H : Nat) :
    fullCount H = sumThrough H (fun d =>
      if Eligible d then
        (-1 : Int) ^ (support d).length *
          (((d - H%d : Nat) : Int) * splitCount (H/d) +
           ((H%d : Nat) : Int) * splitCount (H/d + 1))
      else 0) := by
  rw [shift_full_count, exact_count, through_eq]
  · apply sc
    intro d _
    unfold summand grouped
    simp only [radical_iff, shift_split_count]
  · exact if_neg (fun h => Nat.lt_irrefl 0 h.1)

end
end FourShifts
