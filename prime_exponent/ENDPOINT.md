# The first extra integer beyond p

At interval length $H=p+1$, the leading coefficient of the negative log delay is **one**. The [Lean theorem](EndpointRate.lean) gives

```math
\boxed{\displaystyle
\lim \frac{-\log D_N(p+1)}{N^2(p-q)/q^2}=1.}
```

The [earlier result](BOUNDARY.md) showed that increasing $H$ from $p$ to $p+1$ increases the expected delay by an exponential factor. This result determines the leading logarithmic term at the longer length. The subsequent [prefactor theorem](PREFACTOR.md) determines the delay up to a factor tending to one.

The [growing-offset theorem](TRANSITION.md) extends this limit to all positive $r=o(p-q)$ at length $p+r$.

## Assumptions and notation

In the [shared-draw model](README.md#model), let $N=2^k$ and let $q<p$ be the first two primes congruent to $1$ modulo $2N$. Each requires $N$ distinct residues. On independent uniform draws with replacement from the integers $0,\ldots,H-1$, let $T_q$ be the time when the test at $q$ passes and $T$ the time when every prime test passes. Write

```math
D_N(H)=\mathbb E_H[T-T_q],\qquad d=p-q,\qquad
W=d\left(\frac Nq\right)^2,\qquad
G=\frac{N^2\min(d,q)^2}{q^3}.
```

The theorem uses the same [sequence assumptions](CrossingLimit.lean) as the boundary result.

```math
k\to\infty,\qquad p/q\to1,\qquad \frac{\log N}{G}\to0.
```

Whether an infinite sequence of exponents satisfies all three conditions remains open here. Eventually $G=(d/q)W$. Since $d/q\to0$ and $d\ge2N$, we have $N/q\to0$, $\log N=o(W)$ and $W=o(N)$.

## Where the coefficient comes from

Set $H=p+1$. The only distinct values that agree modulo $p$ are $0$ and $p$. If $q$ has passed and $p$ is still waiting, the set of observed integers has exactly $N$ members. It contains both endpoints and has no repeated residue modulo $q$. A later full-quota prime exceeds $p$ and cannot be behind. Primes with smaller quotas are handled separately.

For $H\le2q$, every pair of distinct integers agreeing modulo $q$ has the form

```math
\{i,q+i\},\qquad 0\le i\le d.
```

Taking both endpoints forces $q$ and $d$ to be absent. This leaves $d-1$ disjoint interior pairs. At the level of $N$ distinct values, each additional pair has conditional probability close to $(N/q)^2$ of being fully present, even after ruling out the previous pairs. Multiplying the conditional survival probabilities produces the exponent $W$.

### Finite bounds proved in Lean

For $k\ge1$, $N\ge10^{25}$ and $8N+d+1\le q$, put

```math
\ell=\frac{N-2}{p+1},\qquad u=\frac{N}{q-d-1}.
```

The [finite bounds](EndpointBounds.lean) hold without any assumption about infinite prime sequences.

```math
\frac{\ell^2}{4}(1-u^2)^{d-1}\le D_N(p+1)
\le \exp\!\left(-\frac{N}{3\cdot10^{10}}\right)+2(1-\ell^2)^{d-1}.
```

The following steps explain how the proof treats dependence and repeated draws.

1. [Exchange two values](EndpointSwap.lean). At a fixed time, swapping all occurrences of two draw values preserves probability. After imposing the previous pair exclusions and forcing at most two values, the probability of including a new unrestricted value lies between $\ell$ and $u$ whenever the conditioning event has positive probability. For the lower bound, at least $N-2$ selected values are unforced. For the upper bound, the $q-d-1$ values strictly between $d$ and $q$ are free of all pair restrictions.
2. [Expose pairs sequentially](EndpointPairs.lean). Applying the exchange bounds twice gives conditional inclusion bounds $\ell^2$ and $u^2$ for a pair. The proof uses inequalities of joint probabilities throughout, so impossible conditioning events cause no division by zero.
3. [Handle the endpoints](EndpointEvent.lean). Forcing $0,p$ costs a factor of at least $\ell^2$. Excluding their two partners retains at least half the remaining probability since $u\le1/8$.
4. [Sum over times](EndpointVisits.lean). Let $S_t$ be the set seen by time $t$. A new value leaves the level of $N$ distinct integers with probability $1-N/H$. Telescoping gives

```math
\left(1-\frac NH\right)\sum_{t=0}^{m-1}\Pr(|S_t|=N)=\Pr(|S_m|>N).
```

The visit sum is at most $2$ for every horizon and at least $1/2$ by $m=2(N+1)$ under the finite hypotheses. The [small-quota estimate](EndpointBounds.lean) contributes at most the separate exponential term in the upper bound.

### Taking the limit

[Logarithmic estimates](EndpointLog.lean) and the [scale comparisons](EndpointScale.lean) give the following eventual bounds.

```math
d\ell^2-(1+\log 3)\le -\log D_N(p+1)
\le 7\log N+\frac{du^2}{1-u^2}.
```

Both $\ell/(N/q)$ and $u/(N/q)$ tend to one, and $u\to0$. Dividing by $W$ squeezes the normalized logarithm to one. The [final module](EndpointRate.lean) states the result both with the project's existing `width` and with the prime formula expanded.

## Independent finite check

There is also a direct count for the delay caused by $p$ alone. For $2\le N\le q$ and $H=p+1\le2q$, let $T_p$ be the time of passing the test at $p$. Then

```math
\mathbb E_H[\max(T_p-T_q,0)]
=\frac{H}{H-N}\,
\frac{[z^{N-2}](1+2z)^{d-1}(1+z)^{q-d-1}}{\binom HN}.
```

The first $N$ distinct values form a uniform subset. After fixing the endpoints and removing their partners, each interior pair offers two ways to choose one value and each singleton offers one. The coefficient counts the admissible subsets. The factor $H/(H-N)$ is the expected number of further draws until a new integer appears.

This formula is an independent check for two tests. The Lean proof above bounds the full delay over all primes directly. Run `python3 -B scan/endpoint_check.py` to compare coefficient extraction with inclusion-exclusion and exhaustive subset enumeration. The [script](scan/endpoint_check.py) checks 169 enumerations, 5,508 conditional pair bounds, 648 synthetic two-test delay bounds and the prime pairs at $k=8,9$. The small examples test the counting argument outside the large-$N$ hypotheses of the full theorem.

## Verification

The [verification log](endpoint-verification.log) records a rebuild of eight new modules using Lean 4.27.0 against compiled dependencies with warnings treated as errors. The combined audit checks 35 fresh axiom reports and 333 saved reports from 115 unchanged modules. See the [reproduction instructions](README.md#reproduce).

Formal verification establishes the conditional theorem. Research priority and independent peer review remain unestablished.
