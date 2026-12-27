# Why one extra integer changes the delay

At length $p$, no two distinct draws can agree modulo $p$. At length $p+1$, the two endpoints agree modulo $p$ and differ modulo $q$. This single pair changes the order of the logarithm of the expected delay.

Under the assumptions below, [`one_letter_jump`](BoundaryJump.lean) proves that eventually

```math
0 < D_N(p), \qquad
\frac{D_N(p+1)}{D_N(p)}
> \exp\!\left(\frac{N}{6\cdot10^{10}}\right).
```

Both expectations tend to zero. The exponential bound measures their **ratio**. Its constant is conservative.

## Model and assumptions

Use the [shared-draw model](README.md#model). For $N=2^k$, let $q<p$ be the first two primes congruent to $1$ modulo $2N$. Draw independently and uniformly from the integers $0,\ldots,H-1$ with replacement. All tests use the same draws. Each of $q$ and $p$ needs $N$ distinct residues. Write $T_q$ for the time when $q$ passes and $T$ for the time when every test passes. Set

```math
D_N(H)=\mathbb E_H[T-T_q],\qquad
G=\frac{N^2\min(p-q,q)^2}{q^3}.
```

The asymptotic theorems assume a [sequence of exponents](CrossingLimit.lean) satisfying

```math
k\to\infty,\qquad p/q\to1,\qquad \frac{\log N}{G}\to0.
```

Whether such an infinite sequence exists remains open here. The finite bounds below have explicit hypotheses and do not require this existence assumption.

## The transition at the second prime

Take any integer lengths with $H/q\to1$. The lengths can approach from either side or oscillate. The [boundary rate](BoundaryRate.lean) and [classification](BoundaryTransition.lean) give

```math
\frac{-\log D_N(H)}{G}\to+\infty,
```

```math
\frac{-\log D_N(H)}{N}\to0
\quad\Longleftrightarrow\quad
H>p\ \text{eventually}.
```

These conclusions describe two different scales. The [fixed-ratio formula](RATIOS.md) for $H/q\to u>1$ does not apply at $u=1$.

| Length near $q$ | Eventual bounds for $-\log D_N(H)$ |
| --- | --- |
| $H\le p$ | Between $N/(3\cdot10^{10})$ and $N\log 16$ |
| $H>p$ | Above every fixed multiple of $G$ eventually, yet $o(N)$ along these indices |

If both inequalities occur infinitely often, the normalized logarithm on the $N$ scale cannot converge. On the first subsequence it stays bounded away from zero and on the second it tends to zero.

## Why the threshold is strict

**At or below $p$.** Each prime after $q$ that requires $N$ residues is at least $p$. If $H\le p$, all distinct integers in the interval are distinct modulo each such prime. Once $q$ passes, these tests pass too. Tests with smaller quotas can still be behind.

For $k\ge2$, [`quota_three`](BoundaryWitness.lean) shows that the test at $3$ requires at least two residues. The proof uses repeated squaring to give $3^{2^{k-1}}\equiv1\pmod{2^{k+1}}$. Take the first $N$ draws distinct from the set

```math
\{3j:0\le j<\lfloor H/8\rfloor\}.
```

When $16N\le H\le 2q$, all of these values are below $q$ and at least $H/16$ choices remain before each draw. With probability at least $16^{-N}$, the test at $q$ passes at time $N$ while $3$ still fails. This gives a positive lower bound for the delay.

For the opposite bound, [`small_total`](BoundarySmall.lean) sums the probabilities of remaining behind over all times using the [block estimate](Blocks.lean). Applying the [exponential estimate](ExpBlocks.lean) at time $N$ and absorbing the polynomial factor gives [`linear_scale`](BoundarySmall.lean). For $k\ge2$, $N\ge10^{25}$ and $16N\le H\le\min(p,2q)$,

```math
16^{-N}\le D_N(H)\le\exp\!\left(-\frac{N}{3\cdot10^{10}}\right).
```

**Above $p$.** Require the first draws to be $0$ and $p$, in that order. For each remaining draw through time $N$, choose a previously unused residue modulo $q$ from $0,\ldots,q-1$. At least $q-N$ choices remain. The first pair ensures that $p$ has at most $N-1$ residues at time $N$. For $k\ge1$, $N\ge10^{25}$ and $H>p$, [`pair_lower`](BoundaryPair.lean) gives the slightly weakened bound

```math
D_N(H)\ge\frac1{H^2}\left(\frac{q-N}{H}\right)^N.
```

Since $p-q\ge 2N$ and $p/q\to1$, we have $N/q\to0$. Also $G\le N^2/q$ and $G\to\infty$, so eventually $H\le2q\le N^3$. Thus

```math
\frac{-\log D_N(H)}N
\le \frac{6\log N}N-\log\!\left(\frac{q-N}{H}\right)\to0.
```

The uniform upper bound below makes the left side eventually nonnegative. Taking $H=p+1$ makes it eventually smaller than $1/(6\cdot10^{10})$. At $H=p$ it is at least twice that large. Subtracting the logarithms gives the jump.

## Why the rate on the G scale diverges

For each fixed $B\ge0$, [`uniform_upper`](BoundaryRate.lean) proves that eventually, simultaneously for every admissible integer length in the stated range,

```math
N\le H\le q\left(1+\frac1{32(B+1)}\right)
\quad\Longrightarrow\quad
D_N(H)\le e^{-BG}.
```

Set $t=32(B+1)$ and $w=H/q$. For $p\le H\le q(1+1/t)$, [`gain_bounds`](BoundaryTilt.lean) bounds the coefficient in the exponential moment estimate by

```math
\frac{1}{16t}\le
\frac{1/(2t)-(w-1)/4}{w^2}\le\frac18.
```

After multiplication by $t^2$, the lower bound approaches $t/16$ as the error terms vanish. This leaves room above $B$ to sum over nearby primes and all times. For $H<p$ there are no nearby full-quota tests that can be behind. The distant-prime estimate dominates every fixed multiple of $G$, and $\log N=o(G)$ absorbs the polynomial factors in the [summation](SUM.md).

Every sequence with $H/q\to1$ eventually lies in this range for each fixed $B$. The event at $3$ guarantees positivity, so taking logarithms gives the divergent rate.

## Verification and scope

The [verification log](boundary-verification.log) records a rebuild of seven modules against compiled dependencies with warnings treated as errors. It includes 28 fresh axiom reports. The combined check also uses 305 saved reports for the 108 unchanged modules. See the [full build instructions](README.md#reproduce).

Run `python3 -B scan/boundary_check.py` for 60 exact subset counts, 511 congruences, 2,016 pool bounds and 808 coefficient bounds. These [finite checks](scan/boundary_check.py) test the proof ingredients independently of Lean.

The [endpoint theorem](ENDPOINT.md) determines the leading term $-\log D_N(p+1)\sim N^2(p-q)/q^2$ under the same assumptions. The proofs establish conditional implications. Research priority and independent peer review remain unestablished.
