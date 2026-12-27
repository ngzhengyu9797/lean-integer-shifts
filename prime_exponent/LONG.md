# A single decay rate for long intervals

[Lean limit](LongRate.lean) · [Uniform theorem](LongUniform.lean) · [Verification log](long-verification.log) · [Finite ratios](RATIOS.md)

**The rate is $1/8$ whenever $H/q\to\infty$ under the prime assumptions below.** This works whether the interval is much shorter than $pq$, close to $pq$, or much longer. The length need not be divisible by either prime.

## The theorem

Let $N=2^k$ and let $q<p$ be the first two primes congruent to $1$ modulo $2N$. In the [sampling model](README.md#model), $D_N(H)$ is the expected number of extra draws between the first time the test at $q$ passes and the first time all prime tests pass. Set

```math
G=\frac{N^2\min(p-q,q)^2}{q^3}.
```

For any sequence of exponents and positive integer lengths satisfying

```math
k\to\infty,\qquad \frac pq\to1,\qquad
\frac{\log N}{G}\to0,\qquad \frac Hq\to\infty,
```

[`long_interval_rate`](LongUniform.lean) gives

```math
\lim\frac{-\log D_N(H)}G=\frac18.
```

The length may depend on the sequence index even if the same exponent occurs several times. [`unbounded_interval`](LongRate.lean) is the version for a length function $H(k)$. Both require divergence to infinity. An unbounded sequence that keeps returning to $H=2q$ need not have this limit.

| Example length | Ratio to $q$ | Behavior relative to $pq$ |
| --- | --- | --- |
| $q\lfloor\sqrt p\rfloor+1$ | $\lfloor\sqrt p\rfloor+1/q$ | $H/(pq)\to0$ |
| $pq-1$ | $p-1/q$ | Just below $pq$ |
| $pq$ | $p$ | The [previous product case](LIMITS.md) |
| $(pq)^2+1$ | $p^2q+1/q$ | $H/(pq)\to\infty$ |

Every row has the same leading logarithmic rate. The theorem does not equate the expected delays or their prefactors. The existence of an infinite prime sequence satisfying the first three hypotheses remains open here.

## Uniform version

[`uniform_long`](LongUniform.lean) proves a statement about individual pairs $(k,H)$. For every $\varepsilon>0$ there is one positive integer $M$ such that all pairs satisfying

```math
k\ge M,\qquad p/q-1\le1/M,\qquad
(\log N)/G\le1/M,\qquad H\ge Mq
```

obey

```math
e^{-(1/8+\varepsilon)G}\le D_N(H)\le e^{-(1/8-\varepsilon)G}.
```

The proof gives no numerical value for $M$. If every cutoff failed, one could choose a violating pair for each successive cutoff. The exponents would tend to infinity and satisfy both prime hypotheses. Passing to a subsequence with strictly increasing exponents makes the violating lengths a function of $k$, contradicting the [two-sided bounds](LongRate.lean). Along any admissible prime sequence, [`all_long_lengths`](LongUniform.lean) thus gives the bounds simultaneously for every $H\ge Mq$ from some index onward.

## Why the integer transitions disappear

The [finite-ratio theorem](RATIOS.md) treats each fixed limiting ratio. Taking a second limit of those formulas alone would leave a gap, since the number of multiples in a growing interval can increase without bound.

Write $u=H/q$, $r=p/q$, $\delta=r-1$ and let $c_d$ be the probability that two independent draws agree modulo $d$. Use the [interval mass](LEADING.md#2-a-uniform-interval-inequality)

```math
A(u,v)=\frac1{u^2}\sum_{j\ge1}\max(u-jv,0).
```

The key quantity is the difference divided by the small prime gap,

```math
F=\frac{q(c_q-c_p)}{\delta}
=\frac{2(A(u,1)-A(u,r))}{\delta}.
```

**Count the difference directly.** For $j\le\lfloor u/r\rfloor$ the two summands differ by $j\delta$. Up to $j=\lfloor u\rfloor$ the difference is at most $j\delta$, and beyond it both vanish. Putting $m=\lfloor u/r\rfloor$ and $n=\lfloor u\rfloor$ gives

```math
\frac{m(m+1)}{u^2}\le F\le\frac{n(n+1)}{u^2}.
```

[`contrast_bounds`](LongProfile.lean) deduces, for every $u\ge r>1$,

```math
\frac1{r^2}-\frac1u\le F\le1+\frac1u.
```

Thus $F\to1$ even if $u$ grows very slowly compared with $1/\delta$. [LongBounds](LongBounds.lean) also proves $1/2-1/u\le A(u,1)\le1/2$. The exponential parameter from the [upper bound](LengthUpper.lean) gives the normalized coefficient $(F-A(u,1))/4\to1/8$.

**Control simultaneous repeats.** When $H\le pq$, only identical draws can match modulo both primes. For $H\ge pq$, a residue modulo $pq$ has probability at most $2/(pq)$. In particular,

```math
0\le q c_{pq}\le\frac1u+\frac2p\to0.
```

[LongMoments](LongMoments.lean) proves $q(c_q,c_p,c_{pq})\to(1,1,0)$ and the same centered thresholds and joint log moments as at $pq$. The [probability lower bound](BoxLower.lean) now applies without independence of the residue tests. [LongRate](LongRate.lean) combines both estimates to give the limit.

## Checks

The [recorded run](long-verification.log) rebuilt five modules against compiled dependencies with Lean 4.27.0. It checked 24 fresh axiom reports and 281 saved reports for unchanged modules. See the [full build instructions](README.md#reproduce).

Run `python3 -B scan/long_check.py` for an independent arithmetic check of the finite formulas. It enumerates residue class sizes in 30,365 cases below, at and above $pq$, then checks 28 large integer cases by quotient and remainder. These checks include composite moduli. The limiting statement comes from Lean. Research priority and independent review remain unestablished.
