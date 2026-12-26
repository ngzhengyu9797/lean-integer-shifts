# Exponential decay of the extra waiting time

[Main Lean theorem](DecayRate.lean) · [Finite bounds](PrimeDecay.lean) · [Verification log](decay-verification.log) · [429 numerical cases](scan/decay.csv)

**Result.** Under the same first-prime hypothesis that gave $D_N\le 10^{50}/N$, the improved bound is at most $1/N^2$ and often much smaller. A second theorem uses the first two primes to give upper and lower bounds of the same order for $-\log D_N$. The constants differ substantially. The [follow-up note](LEADING.md) gives a written proof of a leading constant under additional hypotheses, with the interval optimization verified in Lean.

## The model

Let $N=2^k$ with $k\ge1$. Let $q<p$ be the first two primes congruent to 1 modulo $2N$. Draw independently and uniformly with replacement from an interval of $H\ge N$ consecutive integers. Every prime sees the same draws. At 2 require one residue. At an odd prime $d$ require $N/\operatorname{ord}_{2N}(d)$ distinct residues. In particular, both $q$ and $p$ require $N$ distinct residues.

Let $T_q$ be the first time that $q$ passes and $T$ the first time all tests pass. All logarithms are natural. Define

```math
D_N=\sup_{H\ge N}\mathbb E_H[T-T_q],
\qquad G=\frac{N^2\min(p-q,q)^2}{q^3}.
```

Here $H$ ranges over integer lengths. The upper bound applies at every length. The lower bound uses the specific length $H=pq$. It cannot hold at every length, since the delay is zero at $H=N$.

## Two-sided result

For $N\ge10^{25}$ and $G\ge 8\cdot10^{10}\log N$, [`prime_decay`](PrimeDecay.lean) gives

```math
\frac{\exp(-10^9G)}{p}\le D_N\le
\exp\!\left(-\frac{G}{4\cdot10^{10}}\right).
```

When $p\le N^3$ as well, [`log_decay_rate`](DecayRate.lean) gives $D_N>0$ and

```math
\frac{G}{4\cdot10^{10}}\le-\log D_N\le 2\cdot10^9 G.
```

For $p<2q$ the controlling quantity is $N^2(p-q)^2/q^3$. For $p\ge2q$ it is $N^2/q$. The formula says the gap matters quadratically up to the size of the first prime. Beyond that point the two bounds use the same scale for every larger gap.

The hypotheses are explicit. The [earlier literature comparison](THRESHOLD.md#what-the-literature-supplies) explains why $p\le N^3$ follows eventually from an external prime number theorem for powerful moduli. That analytic input is outside the formalization. The proof does not establish that the lower bound on $G$ holds for every sufficiently large $k$.

## Consequence requiring only the first prime

The progression spacing gives $\min(p-q,q)\ge 2N$. Hence $G\ge4N^4/q^3$. Under the [previous hypothesis](THRESHOLD.md) $2\cdot10^{10}q^3\log N\le N^4$, for $N\ge10^{25}$, [`first_decay`](PrimeDecay.lean) therefore gives

```math
D_N\le\exp\!\left(-\frac{N^4}{10^{10}q^3}\right)\le N^{-2}.
```

If the upper side of [Fiori's Conjecture 9](https://arxiv.org/abs/2404.02329) holds eventually for residue 1 at these moduli, then $q\le 3N\log(2N)\log N$ eventually. Under that assumption [`fiori_decay`](DecayRate.lean) gives, for all sufficiently large $k$,

```math
D_N\le\exp\!\left(-\frac{N}{216\cdot10^{10}(\log N)^6}\right).
```

The conjectural prime estimate is a hypothesis in the Lean theorem.

## How the proof works

### Upper bound uniform in the interval length

Put $g=G/10^{10}$. During draws $N$ through $2N$, a separation estimate for the expected numbers of occupied residues forces one of two events. Either the first prime passes unusually early or a later prime requiring $N$ classes fails unusually late. Each deviation has probability at most $2e^{-g}$. In the latter case the separation is large enough to force at least six repeats among the draws modulo that later prime.

A direct sum of the exponential bound over moduli would depend on the interval length. For an event of probability $P$ requiring six repeats modulo $d$, [SummableTail.lean](SummableTail.lean) combines two estimates.

```math
P\le 2e^{-g},\qquad P\le (8N^2/d)^6
\quad\Longrightarrow\quad
Pe^{2g/3}\le 128N^4/d^2.
```

Use the exponential bound alone below $N^2$, and sum the inverse squares from $N^2$ onwards. [ExpBlocks.lean](ExpBlocks.lean) handles the smaller quotas and the probability of unfinished tests at draw $2N$. [Separation.lean](Separation.lean) and [LagExp.lean](LagExp.lean) handle the full quotas. Independent blocks of draws control the remaining tail. [ExpUpper.lean](ExpUpper.lean) obtains $2585N^3e^{-2g/3}$ as an upper bound and uses $g\ge8\log N$ and $N\ge10^{25}$ to make this at most $e^{-g/4}$.

### An interval that witnesses the lower bound

At $H=pq$, the Chinese remainder theorem makes the residues modulo $p$ and $q$ independent on each draw. [Collision.lean](Collision.lean) considers a concrete event. The first two draws agree modulo $p$, and all of the first $N$ draws are distinct modulo $q$. The first prime has passed by draw $N$ while the second is still unfinished. This event alone gives a lower bound $e^{-2N^2/q}/p$.

For smaller gaps the collision event can be too rare to give the claimed scale. [ExpLower.lean](ExpLower.lean) also uses the [earlier exponential moment bound](LogLower.lean) for the difference of remaining collection times. The proof switches between the two arguments according to their explicit ranges. All prime tests remain active throughout.

## Finite verification

[decay_check.py](scan/decay_check.py) recomputes the first two primes using [check.py](scan/check.py) and tests sufficient inequalities using integers and exact fractions. It uses $\log N<k$. All 429 exponents $84\le k\le512$ pass. Of those, 208 satisfy $p\ge2q$. The optional SymPy scan agrees on the prime pairs.

The [full table](scan/decay.csv) gives the indices $i,j$ with $q=1+2Ni$, $p=1+2Nj$, an exact fraction for $G$ and an integer $M=\lfloor G/(12\cdot10^{10})\rfloor$. Since $\log 10<3$, the theorem implies $D_N<10^{-M}$ for each row. The smallest $M$ is 243,028,864,135 at $k=88$. The table gives proven bounds conditional on the arithmetic checks. It contains no simulated delays. The finite checks do not settle the infinite sequence.

## Reproduction

Use Elan, Git, Bash and Python 3. Start in this directory.

```sh
sha256sum -c SHA256SUMS
python3 -B scan/decay_check.py
lake update
lake exe cache get
lake env bash verify.sh
```

The optional command `python3 -B scan/crosscheck.py` needs SymPy. Keep the long integers in the CSV as text when importing them into spreadsheets.

The 61 modules for this result use Lean 4.27.0 and the pinned Mathlib revision in [lakefile.toml](lakefile.toml). Local compilation ran in three stages with warnings treated as errors. The [first 48 modules](verification.log), [next four](threshold-verification.log) and [nine new modules](decay-verification.log) have separate logs. The extension was rebuilt in a fresh output directory against the previously compiled modules. The checks through this stage confirm 94 axiom lists containing only `propext`, `Classical.choice` and `Quot.sound`. The local Mathlib installation used MoteMath precompiled modules and locally compiled dependencies. A fresh download and full source rebuild of Mathlib were not run. The numerical checks are separate from Lean. Research priority and independent peer review remain open.
