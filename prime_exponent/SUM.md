# Upper bounds for the full expected delay

[Lean upper bounds](CloseUpper.lean) · [Normalized log bounds](CloseLog.lean) · [Verification log](sum-verification.log) · [Leading-constant argument](LEADING.md)

The [single-competitor theorem](SINGLE.md) bounds one failure at one time. The new Lean proof sums over **every prime and every observation time**, uniformly in the length of the sampling interval. The coefficients $1/16$ and $1/8$ survive this summation.

## What Lean proves

Use the [prime tests](DECAY.md#the-model) with $N=2^k$. Let $q<p$ be the first two primes congruent to $1$ modulo $2N$. A single stream of independent uniform draws with replacement from an interval of $H\ge N$ integers feeds every test. Write $T_q$ for the time when $q$ first passes and $T$ for the time when all tests pass. Define

```math
D_N(H)=\mathbb E_H[T-T_q],\quad D_N=\sup_{H\ge N}D_N(H),\quad
\delta=p/q-1,\quad G=\delta^2N^2/q.
```

Consider any sequence of exponents $k\to\infty$ along which $p/q\to1$ and $\log N/G\to0$. The project's `decayScale` caps the relative gap at 1. It equals $G$ eventually on every such sequence by [`close_scale`](CloseUpper.lean).

For each $\epsilon>0$, [`Delay.SharpSum.close_upper`](CloseUpper.lean) proves that eventually

```math
D_N \le \exp\bigl(-(1/16-\epsilon)G\bigr),\qquad
D_N(H) \le \exp\bigl(-(1/8-\epsilon)G\bigr)
\quad\text{if }q\mid H\text{ and }p\mid H.
```

The first inequality includes $H=2q$. The second holds simultaneously for every common multiple, including $H=pq$. The index after which the bounds hold can depend on the sequence and $\epsilon$, but is independent of $H$.

[`Delay.SharpSum.close_liminf`](CloseLog.lean) proves the corresponding one-sided statements

```math
\liminf \frac{-\log D_N}{G}\ge\frac1{16},\qquad
\liminf \frac{-\log D_N(pq)}{G}\ge\frac18.
```

The earlier [finite lower bound](ExpLower.lean) ensures positivity at $pq$ and hence for the supremum. It also bounds the normalized logarithms from above, as needed for the real-valued liminf. Lean verifies the [observation time and centered thresholds](OBSERVATION.md) for [Section 6](LEADING.md#6-matching-lower-bounds-at-two-lengths). The [matching lower bounds](LIMITS.md) turn these liminf inequalities into equalities for the limits. Whether infinitely many exponents meet the sequence hypotheses is open here.

## The finite inequality

Let $N\ge10^{25}$ and suppose $8\cdot10^{10}\log N\le \min(\delta,1)^2N^2/q$. For $\beta=1/16$ in general or $\beta=1/8$ at common multiples, put

```math
R_\beta=\beta-\delta/2-\beta/N-(2+256e^{3\delta})N/q,\qquad
F=\frac{2N^2}{3\cdot10^{10}q},\qquad
r=\min\{R_\beta G,F\}.
```

Then [`prime_envelope`](DelayEnvelope.lean) gives

```math
D_N(H)\le2587N^3e^{-r}.
```

Here the near exponent uses the **uncapped** $G$, including when $p>2q$. The finite estimate is conservative. On the 429 pairs in [the existing table](scan/decay.csv), the [coefficient checks](SINGLE.md#numerical-scope-and-verification) find $R_\beta<0$ for both choices. The [earlier finite bounds](DECAY.md) are more useful on those examples.

## How the proof adds up

The expected delay equals the sum over integer times $t$ of $\Pr(T_q\le t<T)$. A lag is impossible before $N$. Once $q$ has passed, every modulus above $H$ sees at least as many classes as $q$, so the remaining competitors can be split at $2q$.

| Contribution | Bound after multiplication by $e^r$ | Lean proof |
| --- | ---: | --- |
| Smaller quotas at one time $N\le t<2N$ | $259N^2$ | [`small_exp`](ExpBlocks.lean) |
| All full-quota competitors $d\ge2q$ together at that time | $258N^2$ | [`after_bound`](LagExp.lean) at $m=2q$ |
| Competitors $p\le d<2q$ at that time | $2N^2$ | [`near_sum`](CompetitorSum.lean) |
| Sum of the preceding three rows over $N$ times | $519N^3$ | [`time_sum`](CompetitorSum.lean) |
| All times $t\ge2N$ together | $2068N^3$ | [`scaled_late`](ExpUpper.lean) at $m=2q$ |

The key step is applying the existing simultaneous estimate at $2q$. At this separation its exponent is $F$, independent of the number of larger primes. Only the range below $2q$ requires individual bounds. The finite hypotheses give $q\le N^2$, so this range contains at most $2N^2$ integers. Each $d$ with $q<d<2q$ is coprime to the prime $q$. This allows the comparison theorem to cover every candidate even when the union bound includes composite integers.

The two time ranges give $519+2068=2587$. [`all_times`](CompetitorSum.lean) controls arbitrary finite partial sums before passing to the infinite sum.

## Why the coefficients survive

Progression spacing gives $N/q\le\delta/2$, so $R_\beta\to\beta$. Meanwhile $F/G=2/(3\cdot10^{10}\delta^2)\to\infty$. Thus $r\ge(\beta-\epsilon/2)G$ eventually. Since $\log(2587N^3)\le4\log N$ for the stated sizes and $\log N=o(G)$, the prefactor costs at most $\epsilon G/2$ in the exponent eventually. The bound is uniform in $H$, so taking the supremum introduces no additional factor.

## Reproduction

Follow the [project setup](README.md#reproduce) and run `lake env bash verify.sh`. The local [verification log](sum-verification.log) records a focused rebuild of nine modules against compiled dependencies and an audit of all 170 axiom lists in one Lean environment. The 28 new checks include the finite estimate, the conditional upper bounds and the two liminf inequalities. All use only `propext`, `Classical.choice` and `Quot.sound`.
