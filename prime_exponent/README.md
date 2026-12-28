# The exponent of the extra waiting time

[Optimal exponent theorem](Arithmetic.lean) · [Proof of the logarithmic criterion](EXPONENT.md) · [Positive limsup proof](prime-equivalence.pdf) · [Verification log](verification.log)

How many extra draws can it take for all prime tests to pass once the first prime requiring the full quota has passed? The expected delay is at most a constant times the cube root of the quota for large quotas. Lean verifies two criteria for when this bound is sharp. Both use just the first two primes in one arithmetic progression.

**Open question.** This work leaves undecided whether either prime condition holds infinitely often. Formal verification does not establish research priority or independent peer review.

## Model

Let $N=2^k$ with $k\ge1$. Draw integers independently and uniformly with replacement from an interval of $H\ge N$ consecutive integers. All primes see the same draws. At $2$ require one residue. At each odd prime $m$ require $N/\operatorname{ord}_{2N}(m)$ distinct residues, where the denominator is the multiplicative order of $m$ modulo $2N$.

Let $q<p$ be the first two primes congruent to $1$ modulo $2N$. Each requires $N$ distinct residues. Let $T_q$ be the first time the test at $q$ passes and let $T$ be the first time every prime test passes. Define

```math
D_N=\sup_{H\ge N}\mathbb E_H[T-T_q].
```

The supremum ranges over integer interval lengths. This matters because at $H=N$ the two times agree.

## How fast can the delay vanish?

[The two-sided decay theorem](DECAY.md) uses the first two primes $q<p$. Define

```math
G=\frac{N^2\min(p-q,q)^2}{q^3}.
```

For $N\ge10^{25}$ and $G\ge8\cdot10^{10}\log N$, [`prime_decay`](PrimeDecay.lean) proves

```math
\frac{\exp(-10^9G)}{p}\le D_N\le\exp\!\left(-\frac{G}{4\cdot10^{10}}\right).
```

If $p\le N^3$ as well, [`log_decay_rate`](DecayRate.lean) bounds $-\log D_N$ above and below by constant multiples of $G$. A [first-prime condition](THRESHOLD.md) alone also suffices for vanishing delay. The [finite checks](scan/decay-results.txt) cover $84\le k\le512$ and are separate from the proofs.

For $p/q\to1$ and $\log N=o(G)$, [`exact_rates`](ExactRates.lean) determines the leading constants. With $D_N(H)=\mathbb E_H[T-T_q]$,

```math
\lim\frac{-\log D_N}{G}=\lim\frac{-\log D_N(2q)}{G}=\frac{1}{16},\qquad
\lim\frac{-\log D_N(pq)}{G}=\frac{1}{8}.
```

The [full upper bounds](SUM.md) control all competitors and times. The [matching lower bounds](LIMITS.md) use one [observation time](OBSERVATION.md) and the joint occupancy distribution. See [the full argument](LEADING.md) for the interval estimates, relative mean gap and summation. Existence of an infinite sequence satisfying these hypotheses is open here.

## Which lengths attain the worst-case rate?

The [classification theorem](LENGTHS.md) gives all integer lengths $H=H(k)\ge N$ attaining this rate under the same assumptions.

```math
\frac{-\log D_N(H)}G\to\frac1{16}
\quad\Longleftrightarrow\quad
\frac Hq\to2\quad\text{and}\quad
\frac{\max(H-2q,0)}{p-q}\to0.
```

For example, $2q-N$ and $2q+1$ both work. The length $p+q$ has $H/q\to2$ but exceeds $2q$ by a full prime gap, so it fails the second condition.

## How does the rate change beyond 2q?

For a fixed real $\lambda$, take $H=\lfloor 2q+\lambda(p-q)\rfloor$. Under the same sequence assumptions, the [fixed-displacement theorem](OFFSET.md) gives

```math
\lim\frac{-\log D_N(H)}{G}
=\frac{\bigl(1+\min(\max(\lambda,0),2)\bigr)^2}{16}.
```

The rate rises from $1/16$ at $H=2q$ to $1/4$ at $H=p+q$ and $9/16$ at $H=2p$. It stays at $9/16$ for every fixed $\lambda\ge2$. The formula also holds when $(H-2q)/(p-q)$ merely converges to $\lambda$.

![Exponential rate by displacement in prime gaps](offset-rate.svg)

## What happens at other interval ratios?

Under the same sequence assumptions, suppose $H/q\to u$ for a fixed real $u>1$. For $n<u<n+1$, the [general theorem](RATIOS.md) gives

```math
\frac{-\log D_N(H)}G\longrightarrow
\frac{n(n+1)^2}{8u^2(2u-n-1)}.
```

At an integer $u=m\ge2$, put $c=\min(\max((H-mq)/(p-q),0),m)$. Then

```math
\frac{-\log D_N(H)}G=\frac{(m(m-1)/2+c)^2}{2m^3(m-1)}+o(1).
```

The rate converges exactly when $c$ converges. For example, $3q$ and $3p$ both have limiting ratio 3, but their rates are $1/12$ and $1/3$ respectively.

![Decay rates across finite ratios and the transition at 3](ratio-rates.svg)

## What if the interval grows faster than the first prime?

Under the same prime assumptions, the [long-interval theorem](LONG.md) gives

```math
\frac Hq\to\infty\quad\Longrightarrow\quad
\frac{-\log D_N(H)}G\to\frac18.
```

The result holds for all growth speeds and requires no divisibility conditions. For any fixed error tolerance, the [uniform bound](LongUniform.lean) eventually applies to every $H\ge Mq$ at once for some positive integer $M$.

## What changes when one integer is added?

For $H/q\to1$ under the same prime assumptions, the [boundary theorem](BOUNDARY.md) gives $-\log D_N(H)/G\to+\infty$. On the larger scale $N$,

```math
\frac{-\log D_N(H)}{N}\to0\quad\Longleftrightarrow\quad H>p\ \text{eventually}.
```

At length $p+1$, the endpoints agree modulo $p$ and differ modulo $q$. Both delays tend to zero, yet [adding this one value](BoundaryJump.lean) eventually gives

```math
D_N(p+1)>\exp\!\left(\frac{N}{6\cdot10^{10}}\right)D_N(p)>0.
```

At the longer length, the [exact logarithmic rate](ENDPOINT.md) is

```math
\lim\frac{-\log D_N(p+1)}{N^2(p-q)/q^2}=1.
```

Only the endpoints collide modulo $p$. Once they are selected, the proof bounds the probability of avoiding the remaining $p-q-1$ interior pairs that collide modulo $q$.

The [relative estimate](PREFACTOR.md) determines the delay itself at $H=p+1$. Write $J=p-q-1$, $y=N/H$ and $x=2N/(H-N+\sqrt{(H-N)^2+4(H-2J)N})$. Under the same assumptions, [Lean proves](PrefRate.lean)

```math
D_N(p+1)\sim\left(\frac Nq\right)^2(1-x^2)^J
\left(\frac yx\right)^N\left(\frac{1-y}{1-x}\right)^{H-N}.
```

The ratio of the two sides tends to one. The [finite bounds](PREFACTOR.md#finite-certificate) also quantify the error before taking the limit.

The [second-order theorem](SECOND_ORDER.md) explains how far the leading exponential misses the delay. Write $d=p-q$, $W=d(N/q)^2$ and $G=N^2\min(d,q)^2/q^3$. Then

```math
\log D_N(p+1)=-W+2G+o(G).
```

The simpler estimate $(N/q)^2\exp(-W+2G)$ has [vanishing relative error](SecondCriterion.lean) exactly when $(d/q)G\to0$.

## How far does the endpoint rate persist?

Under the same prime assumptions, Lean verifies that the [endpoint rate persists](TRANSITION.md) for every positive integer offset $r=o(p-q)$, including growing offsets.

```math
\frac{-\log D_N(p+r)}{N^2(p-q)/q^2}\to1.
```

The [pair-count law](TRANSITION.md#one-formula-for-all-longer-intervals) covers every integer length $H>p$ under the same assumptions. Let $C_m(H)$ count unordered pairs of different integers in the interval that agree modulo $m$. Lean proves the logarithmic equivalent

```math
-\log D_N(H)\sim\frac{N^2}{H^2}
\left(\sqrt{C_q(H)}-\sqrt{C_p(H)}\right)^2.
```

For $p<H\le 2q$, these counts are $H-q$ and $H-p$. If $r/(p-q)\to c$ for a finite $c\ge0$, [the coefficient](RootRate.lean) relative to the endpoint rate tends to $(\sqrt{1+c}-\sqrt c)^2$. For example, taking $r=p-q$ gives $3-2\sqrt 2\approx0.1716$. The [general theorem](RootGlobal.lean) also allows oscillating lengths and unbounded $H/q$.

## When is the exponent optimal?

Write $y$ for the relative size of the first prime and $R$ for the number of progression steps to the second prime. Define

```math
y=\frac{q}{N^{4/3}},\qquad R=\frac{p-q}{2N},\qquad A_k=|\log y|+\frac{R^2}{y^3}.
```

The following statements are equivalent by [`optimal_exponent_iff` and `no_power_saving_iff`](Arithmetic.lean).

1. The logarithmic growth exponent is exactly one third.
2. For every real $\varepsilon>0$, arbitrarily large $k$ satisfy $A_k<\varepsilon\log N$.
3. For every real $b<1/3$ and $C>0$, arbitrarily large $k$ admit an integer $H\ge N$ for which $\mathbb E_H[T-T_q]>CN^b$.

In formula form, the first two statements give

```math
\limsup_{k\to\infty}\frac{\log(1+D_N)}{\log N}=\frac13
\quad\Longleftrightarrow\quad
\liminf_{k\to\infty}\frac{A_k}{\log N}=0.
```

The Lean statement uses the quantifiers in item 2. They handle unbounded sequences directly. Item 3 gives actual interval lengths even if the supremum defining $D_N$ is never attained.

## When is the normalized limsup positive?

[`prime_delay_iff`](PrimeCriterion.lean) proves that

```math
\limsup_{k\to\infty}\frac{D_N}{N^{1/3}}>0
```

holds **if and only if** there exists a fixed real $F\ge 1$ such that for infinitely many $k$ both conditions hold together,

```math
\frac{N^{4/3}}{F}\le q\le F N^{4/3},
\qquad p-q\le FN.
```

The first condition fixes the size of the first prime up to constant factors. The second places the next prime within at most $F/2$ steps of size $2N$. The same $F$ must work along the entire subsequence.

This prime condition implies the logarithmic condition since $A_k$ stays bounded along the same subsequence. The distinction matters. A hypothetical delay of order $N^{1/3}/\log N$ would defeat every smaller power even though its normalized limsup is zero.

## How the proof fits together

| Source | Role |
|---|---|
| [Hitting](Hitting.lean) and [CubeRoot](CubeRoot.lean) | `expected_integral` identifies the series of waiting probabilities with the expected delay for a uniform stream. The earlier cube-root bound gives summability and a uniform upper bound for $N\ge10^{25}$, sufficient for this limit. |
| [TiltStep](TiltStep.lean), [TiltBounds](TiltBounds.lean) and [BandLower](BandLower.lean) | At $H=pq$, the Chinese remainder theorem makes the two residue streams independent. Exponential moment estimates for the difference in remaining collection times give a positive lower fraction depending only on $F$. All other tests remain active. |
| [Detect](Detect.lean), [Geometry](Geometry.lean) and [Budget](Budget.lean) | A large contribution to delay forces a deviation in the number of occupied residues. Twelfth moments and separation of the means constrain the size and distance of any prime responsible for such a contribution. |
| [Focus](Focus.lean) and [Isolate](Isolate.lean) | Sum the probability estimates over competing primes and times. Without a prime pair in the required range, the normalized mean is eventually small uniformly over $H$. |
| [PrimePeak](PrimePeak.lean) | `second_spec` proves minimality of the second prime. `worstMean` takes the supremum over interval lengths. `band_peak` transfers the lower bound to this supremum. |
| [PrimeCriterion](PrimeCriterion.lean) | `peak_band` proves the converse estimate. `prime_delay_iff` combines the two directions with the explicit quantifiers on $F$ and $k$. |
| [GapTail](GapTail.lean), [BandGrowth](BandGrowth.lean) and [LogWeight](LogWeight.lean) | An exponential probability bound controls the squared gap term. Explicit polynomial estimates control how the constants grow. |
| [LogLower](LogLower.lean) and [LogDelay](LogDelay.lean) | Scale the exponential moment argument to the actual gap, then bound the loss in logarithmic growth in both directions. |
| [Exponent](Exponent.lean) and [Arithmetic](Arithmetic.lean) | Pass to the limsup and prove the criterion for finite interval counterexamples to smaller powers. |

For earlier results see the [uniform upper bound](UPPER.md), the [general grid construction](GENERAL.md) and the [refined prime bound](PrimeUpper.lean). The general construction allows the reference modulus to vary freely. Its lower bound does not resolve the prime case.

## Supplementary finite search

The [table of prime pairs](scan/primes.csv) is separate from the Lean proof. In this section $y=q/N^{4/3}$ and $L=N^{1/3}$.

[check.py](scan/check.py) uses Python integers to inspect candidates $1+2^{k+1}j$ in increasing order for each $1\le k\le512$. It stops at the second prime. Every negative result uses a divisor or a failed Fermat congruence. For larger primes the script finds a base $a$ with $a^{(n-1)/2}\equiv-1\bmod n$ and checks that the full power of two dividing $n-1$ exceeds $\sqrt n$. This forces each prime divisor of $n$ to exceed $\sqrt n$ by multiplicative order. Smaller primes are decided by trial division. A zero base or a base equal to the candidate in the CSV denotes elementary trial division.

The [results](scan/results.txt) compare ratios by exact rational cubes. The largest value of $y$ over $84\le k\le512$ is about $5.14477\cdot10^{-7}$ at $k=85$. The [optional SymPy check](scan/crosscheck.txt) agrees on all 512 pairs. It also checks by rational cubes that the additive term $10^{50} L(80y)^{16}$ is below one throughout that last range. The constant term $10^{50}$ is still present. This scan concerns prime positions only and cannot determine the limiting behavior.

## Reproduce

This directory contains all Lean project sources. With Elan and network access, start in this directory.

```sh
sha256sum -c SHA256SUMS
lake update
lake exe cache get
lake build
lake env bash verify.sh
python3 -B scan/decay_check.py
python3 -B scan/profile_check.py
python3 -B scan/relative_check.py
python3 -B scan/single_check.py
python3 -B scan/observation_check.py
python3 -B scan/lengths_check.py
python3 -B scan/offset_check.py
python3 -B scan/ratio_check.py
python3 -B scan/long_check.py
python3 -B scan/boundary_check.py
python3 -B scan/endpoint_check.py
python3 -B scan/transition_check.py
python3 -B scan/prefactor_check.py
python3 -B scan/second_check.py
python3 scan/check.py
python3 scan/crosscheck.py
```

The [base build](verification.log), [first-prime extension](threshold-verification.log), [decay extension](decay-verification.log), [interval optimization](profile-verification.log), [joint moments](joint-verification.log), [relative mean gap](relative-verification.log), [single competitor](single-verification.log), [full upper bounds](sum-verification.log), [observation time](observation-verification.log), [exact rates](limits-verification.log), [optimal lengths](lengths-verification.log), [fixed displacements](offset-verification.log), [general ratios](ratio-verification.log), [long intervals](long-verification.log), [the boundary](boundary-verification.log), [the endpoint](endpoint-verification.log), [growing offsets](transition-verification.log), [the pair-count law](root-verification.log), [the endpoint prefactor](prefactor-verification.log) and [the second-order correction](second-verification.log) have separate logs. Only the last command needs SymPy. The local verification used the commands in [verify.sh](verify.sh) in twenty stages with Lean 4.27.0 directly and an installed Mathlib at commit `a3a10db0e9d66acbebf76c5e6a135066525ac900`. The installation used MoteMath precompiled modules and some locally compiled dependencies. The latest stage rebuilt six modules against the compiled dependencies with warnings treated as errors. It combined 24 fresh axiom reports with the 550 saved reports for the 168 unchanged modules. All 574 reports use a subset of `propext`, `Classical.choice` and `Quot.sound`. A fresh Lake download and a complete Mathlib rebuild were not run here.

To regenerate the positive limsup proof guide, run `pdflatex proof.tex` and `python3 finish.py` from [article/](article/). The scripts use ReportLab and pypdf. These tools are optional for Lean verification.

