# Integer shifts in Lean 4

How often does a list of integers occupy enough residue classes modulo every prime? The three Lean projects below count successful lists, determine their limiting density and bound the extra waiting time for all prime tests to pass.

| Result | Main declaration | Toolchain | Verification |
| --- | --- | --- | --- |
| [Exact count for four shifts](four_shifts/) | [`FourShifts.degree_four`](four_shifts/FourShifts.lean#L743) | Lean 4.19.0, standard library | [Build and examples](four_shifts/verification.txt) |
| [Universal density threshold](density_lean/) | [`ShiftDensity.universal_density_threshold`](density_lean/Threshold.lean#L42) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](density_lean/verification.log) |
| [Cube-root delay](prime_exponent/UPPER.md) | [`Delay.prime_cube_root_theorem`](prime_exponent/CubeRoot.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/verification.log) |
| [Positive normalized limsup](prime_exponent/prime-equivalence.pdf) | [`Delay.prime_delay_iff`](prime_exponent/PrimeCriterion.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/verification.log) |
| [Optimal exponent criterion](prime_exponent/) | [`Delay.optimal_exponent_iff`](prime_exponent/Arithmetic.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/verification.log) |
| [Vanishing delay](prime_exponent/THRESHOLD.md) | [`Delay.prime_fast`](prime_exponent/Vanishing.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/threshold-verification.log) |
| [Exponential decay](prime_exponent/DECAY.md) | [`Delay.log_decay_rate`](prime_exponent/DecayRate.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/decay-verification.log) |
| [Interval optimization](prime_exponent/LEADING.md) | [`Delay.Profile.tilt_limit`](prime_exponent/IntervalCost.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/profile-verification.log) |
| [Joint exponential moments](prime_exponent/JOINT.md) | [`Delay.Joint.Model.joint_mgf`](prime_exponent/JointMoment.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/joint-verification.log) |
| [Relative mean gap](prime_exponent/RELATIVE.md) | [`Delay.Joint.Model.relative_mean_gap`](prime_exponent/RelativeGap.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/relative-verification.log) |
| [Single-competitor probability](prime_exponent/SINGLE.md) | [`Delay.Joint.Model.eventual_single`](prime_exponent/SingleCompetitor.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/single-verification.log) |
| [Full expected-delay upper bounds](prime_exponent/SUM.md) | [`Delay.SharpSum.close_upper`](prime_exponent/CloseUpper.lean) · [`close_liminf`](prime_exponent/CloseLog.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/sum-verification.log) |
| [Observation time and centered thresholds](prime_exponent/OBSERVATION.md) | [`Delay.Observation.two_lengths`](prime_exponent/CenteredThresholds.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/observation-verification.log) |
| [Exact conditional delay rates](prime_exponent/LIMITS.md) | [`Delay.Observation.exact_rates`](prime_exponent/ExactRates.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/limits-verification.log) |
| [Classification of optimal lengths](prime_exponent/LENGTHS.md) | [`Delay.Observation.optimal_lengths`](prime_exponent/OptimalLengths.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/lengths-verification.log) |
| [Rates at fixed displacements](prime_exponent/OFFSET.md) | [`Delay.Observation.fixed_displacement`](prime_exponent/OffsetRates.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/offset-verification.log) |
| [Rates for all finite limiting ratios above one](prime_exponent/RATIOS.md) | [`Ratio.all_ratios`](prime_exponent/RatioLaw.lean) · [`Ratio.convergence_iff`](prime_exponent/RatioRates.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/ratio-verification.log) |
| [Long intervals and uniform bounds](prime_exponent/LONG.md) | [`Delay.Observation.long_interval_rate`](prime_exponent/LongUniform.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/long-verification.log) |
| [Boundary and one-integer jump](prime_exponent/BOUNDARY.md) | [`Delay.Observation.Boundary.one_letter_jump`](prime_exponent/BoundaryJump.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/boundary-verification.log) |
| [Logarithmic rate at p + 1](prime_exponent/ENDPOINT.md) | [`Delay.Observation.Endpoint.endpoint_explicit`](prime_exponent/EndpointRate.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/endpoint-verification.log) |
| [Positive offsets smaller than the prime gap in the limit](prime_exponent/TRANSITION.md) | [`Delay.Observation.Transition.subgap_explicit`](prime_exponent/TransitionRate.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/transition-verification.log) |
| [Square-root transition and pair counts for every H > p](prime_exponent/TRANSITION.md#one-formula-for-all-longer-intervals) | [`RootLaw.pair_count_law`](prime_exponent/RootGlobal.lean) · [`RootLaw.square_root_law`](prime_exponent/RootRate.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/root-verification.log) |
| [Multiplicative prefactor at p + 1](prime_exponent/PREFACTOR.md) | [`Prefactor.saddle_prefactor`](prime_exponent/PrefRate.lean) · [`Prefactor.certified`](prime_exponent/PrefRate.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/prefactor-verification.log) |
| [Second-order correction and relative error at p + 1](prime_exponent/SECOND_ORDER.md) | [`SecondOrder.second_order`](prime_exponent/SecondRate.lean) · [`SecondOrder.relative_iff`](prime_exponent/SecondCriterion.lean) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](prime_exponent/second-verification.log) |

**[Counting and density formulas](FORMULAS.md)** · [Worked example](FORMULAS.md#worked-example) · [Local factors](FORMULAS.md#local-factors) · [Proof estimates](FORMULAS.md#how-the-limit-is-proved)

## Counting and density

**Exact four-shift count.** Let $F(H)$ count quadruples passing the distinctness test at primes congruent to 1 modulo 8. The full count $U(H)$ is

```math
U(H)=\sum_{d\in D,\,d\le H}\mu(d)
\Big[(d-s_d)F(k_d)+s_d F(k_d+1)\Big].
```

Here $D$ consists of the positive squarefree integers whose prime factors are all congruent to 3, 5 or 7 modulo 8. It includes 1. The sign $\mu(d)$ is the Möbius function, $k_d=\lfloor H/d\rfloor$, and $s_d=H\bmod d$.

**Universal density threshold.** For fixed $N=2^k\ge2$ and list length $m$, let $P_{N,m}(H)$ be the probability of passing every prime test. Write $b_p(N,m)$ for the fraction of the $p^m$ residue lists that pass at $p$.

```math
\lim_{H\to\infty}P_{N,m}(H)=0 \qquad (m\le N).
```

```math
\lim_{H\to\infty}P_{N,m}(H)=\prod_p b_p(N,m)>0 \qquad (m>N).
```

The product runs over all primes $p$.

## What connects the results?

Fix $N=2^k$ with $k\ge 1$. A list passes the residue test if its entries occupy at least $r_p$ distinct classes modulo every prime $p$. For $p=2$, set $r_2=1$. For odd primes, let $d_p$ be the multiplicative order of $p$ modulo $2N$. Then $r_p=N/d_p$.

For $N=4$, the test requires four distinct residues at primes congruent to 1 modulo 8 and at least two at every other odd prime. The **finite identity** uses inclusion–exclusion to express the full count in terms of counts with just the four-distinct-residues condition. At $H=10$, exactly 5,016 of the 10,000 ordered quadruples in $\{1,\ldots,10\}^4$ pass the full test.

The **density theorem** explains what happens to a sample of $m$ independent uniform integers from the same interval, with replacement, as $H$ tends to infinity for fixed $N,m$.

- If $m < N$, no list passes.
- If $m=N$, consecutive lists pass, but the probability of passing tends to zero.
- If $m>N$, the probability tends to a strictly positive product of local probabilities.

Thus at $N=4$ there are two different answers to two natural questions. Four entries suffice to pass the test. Five entries are needed for a positive limiting probability.

## When does the cube-root exponent matter?

For $N=2^k$, let $q<p$ be the first two primes congruent to 1 modulo $2N$. Draw uniformly with replacement from an interval of $H\ge N$ consecutive integers. Count the extra draws after the test at $q$ passes until all prime tests pass. Write $D_N$ for the supremum of this expected delay over $H$.

The [delay project](prime_exponent/) proves a uniform $O(N^{1/3})$ upper bound. It also characterizes when the exponent is optimal. Set

```math
y=\frac{q}{N^{4/3}},\qquad R=\frac{p-q}{2N}.
```

Then [the Lean theorem](prime_exponent/Arithmetic.lean) gives

```math
\limsup_{k\to\infty}\frac{\log(1+D_N)}{\log N}=\frac13
```

if and only if, for every $\varepsilon>0$, arbitrarily large $k$ satisfy

```math
|\log y|+\frac{R^2}{y^3}<\varepsilon\log N.
```

Whether the primes meet this condition remains open in this work. See the [proof guide](prime_exponent/EXPONENT.md) and the [separate criterion for positive normalized delay](prime_exponent/PrimeCriterion.lean).

## When does the delay become small?

For the same $N,q,p$, let $G=N^2\min(p-q,q)^2/q^3$. If $N\ge 10^{25}$, $G\ge 8\cdot10^{10}\log N$ and $p\le N^3$, the [Lean proof](prime_exponent/DecayRate.lean) gives

```math
\frac{G}{4\cdot10^{10}}\le -\log D_N\le 2\cdot10^9 G.
```

The upper bound on the expected delay holds for all interval lengths. The lower bound uses $H=pq$. See the [proof guide](prime_exponent/DECAY.md) and [429 finite checks](prime_exponent/scan/decay.csv).

### When the first two primes are close

Take any sequence of exponents $k\to\infty$ with $p/q\to1$ and $\log N=o(G)$. Write $D_N(H)$ for the expected delay at length $H$. The [Lean theorem](prime_exponent/ExactRates.lean) gives the three limits

```math
\lim\frac{-\log D_N}{G}=\lim\frac{-\log D_N(2q)}{G}=\frac1{16},\qquad
\lim\frac{-\log D_N(pq)}{G}=\frac18.
```

So $H=2q$ matches the worst-case delay on the logarithmic scale. At $H=pq$ the delay decays with twice the exponential rate. The [proof guide](prime_exponent/LIMITS.md) explains how a single observation time gives matching lower bounds. The existence of an infinite sequence satisfying both hypotheses remains open here.

### Which lengths attain the worst-case rate?

The [classification theorem](prime_exponent/LENGTHS.md) gives all integer lengths $H=H(k)\ge N$ attaining this rate under the same assumptions.

```math
\frac{-\log D_N(H)}G\to\frac1{16}
\quad\Longleftrightarrow\quad
\frac Hq\to2\quad\text{and}\quad
\frac{\max(H-2q,0)}{p-q}\to0.
```

For example, $2q-N$ and $2q+1$ both work. The length $p+q$ has $H/q\to2$ but exceeds $2q$ by a full prime gap, so it fails the second condition.

### How does the rate change beyond 2q?

For a fixed real $\lambda$, take $H=\lfloor 2q+\lambda(p-q)\rfloor$. Under the same sequence assumptions, the [fixed-displacement theorem](prime_exponent/OFFSET.md) gives

```math
\lim\frac{-\log D_N(H)}{G}
=\frac{\bigl(1+\min(\max(\lambda,0),2)\bigr)^2}{16}.
```

The rate rises from $1/16$ at $H=2q$ to $1/4$ at $H=p+q$ and $9/16$ at $H=2p$. It stays at $9/16$ for every fixed $\lambda\ge2$. The formula also holds when $(H-2q)/(p-q)$ merely converges to $\lambda$.

### What happens at other interval ratios?

Under the same sequence assumptions, suppose $H/q\to u$ for a fixed real $u>1$. For $n<u<n+1$, the [general theorem](prime_exponent/RATIOS.md) gives

```math
\frac{-\log D_N(H)}G\longrightarrow
\frac{n(n+1)^2}{8u^2(2u-n-1)}.
```

At an integer $u=m\ge2$, put $c=\min(\max((H-mq)/(p-q),0),m)$. Then

```math
\frac{-\log D_N(H)}G=\frac{(m(m-1)/2+c)^2}{2m^3(m-1)}+o(1).
```

The rate converges exactly when $c$ converges. For example, $3q$ and $3p$ both have limiting ratio 3, but their rates are $1/12$ and $1/3$ respectively.

### What if the interval grows faster than the first prime?

Under the same prime assumptions, the [long-interval theorem](prime_exponent/LONG.md) gives

```math
\frac Hq\to\infty\quad\Longrightarrow\quad
\frac{-\log D_N(H)}G\to\frac18.
```

The result holds for all growth speeds and requires no divisibility conditions. For any fixed error tolerance, the [uniform bound](prime_exponent/LongUniform.lean) eventually applies to every $H\ge Mq$ at once for some positive integer $M$.

### What changes when one integer is added?

For $H/q\to1$ under the same prime assumptions, the [boundary theorem](prime_exponent/BOUNDARY.md) gives $-\log D_N(H)/G\to+\infty$. On the larger scale $N$,

```math
\frac{-\log D_N(H)}{N}\to0\quad\Longleftrightarrow\quad H>p\ \text{eventually}.
```

At length $p+1$, the endpoints agree modulo $p$ and differ modulo $q$. Both delays tend to zero, yet [adding this one value](prime_exponent/BoundaryJump.lean) eventually gives

```math
D_N(p+1)>\exp\!\left(\frac{N}{6\cdot10^{10}}\right)D_N(p)>0.
```

At the longer length, the [exact logarithmic rate](prime_exponent/ENDPOINT.md) is

```math
\lim\frac{-\log D_N(p+1)}{N^2(p-q)/q^2}=1.
```

Only the endpoints collide modulo $p$. Once they are selected, the proof bounds the probability of avoiding the remaining $p-q-1$ interior pairs that collide modulo $q$.

The [relative estimate](prime_exponent/PREFACTOR.md) determines the delay itself at $H=p+1$. Write $J=p-q-1$, $y=N/H$ and $x=2N/(H-N+\sqrt{(H-N)^2+4(H-2J)N})$. Under the same assumptions, [Lean proves](prime_exponent/PrefRate.lean)

```math
D_N(p+1)\sim\left(\frac Nq\right)^2(1-x^2)^J
\left(\frac yx\right)^N\left(\frac{1-y}{1-x}\right)^{H-N}.
```

The ratio of the two sides tends to one. The [finite bounds](prime_exponent/PREFACTOR.md#finite-certificate) also quantify the error before taking the limit.

The [second-order theorem](prime_exponent/SECOND_ORDER.md) explains how far the leading exponential misses the delay. Write $d=p-q$, $W=d(N/q)^2$ and $G=N^2\min(d,q)^2/q^3$. Then

```math
\log D_N(p+1)=-W+2G+o(G).
```

The simpler estimate $(N/q)^2\exp(-W+2G)$ has [vanishing relative error](prime_exponent/SecondCriterion.lean) exactly when $(d/q)G\to0$.

### How far does the endpoint rate persist?

Under the same prime assumptions, Lean verifies that the [endpoint rate persists](prime_exponent/TRANSITION.md) for every positive integer offset $r=o(p-q)$, including growing offsets.

```math
\frac{-\log D_N(p+r)}{N^2(p-q)/q^2}\to1.
```

The [pair-count law](prime_exponent/TRANSITION.md#one-formula-for-all-longer-intervals) covers every integer length $H>p$ under the same assumptions. Let $C_m(H)$ count unordered pairs of different integers in the interval that agree modulo $m$. Lean proves the logarithmic equivalent

```math
-\log D_N(H)\sim\frac{N^2}{H^2}
\left(\sqrt{C_q(H)}-\sqrt{C_p(H)}\right)^2.
```

For $p<H\le 2q$, these counts are $H-q$ and $H-p$. If $r/(p-q)\to c$ for a finite $c\ge0$, [the coefficient](prime_exponent/RootRate.lean) relative to the endpoint rate tends to $(\sqrt{1+c}-\sqrt c)^2$. For example, taking $r=p-q$ gives $3-2\sqrt 2\approx0.1716$. The [general theorem](prime_exponent/RootGlobal.lean) also allows oscillating lengths and unbounded $H/q$.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan) and Git. Each project has its own pinned toolchain. From the repository root, run each block in a shell with Bash available.

```sh
(cd four_shifts && sh verify.sh)
```

```sh
(cd density_lean && lake update && lake exe cache get && lake build && lake env bash verify.sh)
```

```sh
(cd prime_exponent && lake update && lake exe cache get && lake build && lake env bash verify.sh)
```

The density project documents its [dependency provenance](density_lean/README.md#reproduce), including the third-party Mathlib cache used for the recorded run. Each project also includes a SHA-256 manifest for its published files.

## Scope

Lean reports only `propext`, `Classical.choice`, and `Quot.sound` for the main theorems. The formal statements start from explicit residue conditions. The equivalence to a number-field norm formulation, a precise decay rate at the threshold, and claims of research priority are outside these proofs.
