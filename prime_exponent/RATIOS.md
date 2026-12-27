# Delay rates for every finite limiting ratio above one

[General theorem](RatioLaw.lean) · [Explicit formulas and convergence criterion](RatioRates.lean) · [Verification log](ratio-verification.log)

If $H/q$ approaches a noninteger $u>1$, the ratio determines a unique exponential rate. If $H/q$ approaches an integer $m\ge2$, an entire interval of rates is possible. For example, $3q$ and $3p$ both have limiting ratio 3, yet their rates are $1/12$ and $1/3$ respectively.

![For noninteger ratios the rate falls between consecutive integers. The vertical orange segments show attainable rates at integers. The second plot expands the transition at 3.](ratio-rates.svg)

The orange segments show ranges of possible limits. The right panel expands the segment at 3 using displacement in units of the gap $p-q$. The graph evaluates the formulas below.

## Model and hypotheses

Let $N=2^k$ and let $q<p$ be the two smallest primes congruent to $1$ modulo $2N$. Draw independently with replacement from $H=H(k)$ consecutive integers. In the [prime-test model](README.md#model), $D_N(H)$ is the expected number of additional draws from passing the test at $q$ until all tests pass. Define

```math
G=\frac{N^2\min(p-q,q)^2}{q^3},\qquad
R_k(H)=\frac{-\log D_N(H)}G.
```

All results here are conditional on a sequence satisfying

```math
k\to\infty,\qquad p/q\to1,\qquad (\log N)/G\to0.
```

Take any integer length function with $H/q\to u$ for a fixed finite real $u>1$. Such lengths eventually exceed $p$ and $N$. The existence of an infinite sequence with the prime hypotheses remains open here.

## Between integers

For $n<u<n+1$ with $n\ge1$, [`interior_formula`](RatioRates.lean) gives

```math
R_k(H)\longrightarrow
\frac{n(n+1)^2}{8u^2(2u-n-1)}.
```

The denominator increases with $u$ on this interval. At $u=3/2$ the rate is $2/9$, and at $u=5/2$ it is $9/50$.

## At an integer

Suppose $u=m$ with $m\ge2$. Define the displacement and its value clipped to the interval $[0,m]$ by

```math
x_k=\frac{H-mq}{p-q},\qquad c_k=\min(\max(x_k,0),m).
```

[`tracking`](RatioLaw.lean) and [`integer_formula`](RatioRates.lean) give the following approximation even if $x_k$ oscillates or diverges.

```math
R_k(H)=\frac{(m(m-1)/2+c_k)^2}{2m^3(m-1)}+o(1).
```

[`convergence_iff`](RatioRates.lean) proves that the rate converges **if and only if** $c_k$ converges. For a fixed real $\lambda$, the choice $H=\lfloor mq+\lambda(p-q)\rfloor$ gives $c_k\to\min(\max(\lambda,0),m)$ by [`integer_floor`](RatioRates.lean). Rounding changes the displacement by at most $1/(p-q)$ eventually, and $p-q\ge2N$.

| Limiting ratio $m$ | Rate at $mq$ | Rate at $mp$ | Transition width |
| --- | ---: | ---: | ---: |
| 2 | $1/16$ | $9/16$ | $2(p-q)$ |
| 3 | $1/12$ | $1/3$ | $3(p-q)$ |
| 4 | $3/32$ | $25/96$ | $4(p-q)$ |
| General $m$ | $(m-1)/(8m)$ | $(m+1)^2/(8m(m-1))$ | $m(p-q)$ |

The endpoint values follow by inserting $0$ and $m$ into the formula. Every intermediate rate can be realized with a fixed displacement. The case $m=2$ recovers the [earlier result](OFFSET.md). For $H/q\to\infty$, including $H=pq$, the [long-interval theorem](LONG.md) gives a single rate of $1/8$.

## How the proof works

**Counting pairs.** Put $w=H/q$, $r=p/q$, $\delta=r-1$, $n=\lceil u\rceil-1$, $m=n+1$ and $T=n(n+1)/2$. Then $n<u\le m$. Use the displacement $x_k$ and clipped value $c_k$ defined above with this $m$, and let $Z_k=T+c_k$. For noninteger $u$, eventually $c_k=0$.

Eventually $nr\le w<n+2$. For $v=1,r$ the [interval mass](LEADING.md#2-a-uniform-interval-inequality) satisfies

```math
A(w,v)=\frac{nw-vT+\max(w-mv,0)}{w^2},\qquad
A(w,1)-A(w,r)=\frac{\delta Z_k}{w^2}.
```

[RatioCell](RatioCell.lean) proves these identities. Pairs at distance $mq$ first contribute when $H>mq$. Once $H>mp$, the number of pairs at distance $mp$ increases at the same speed, so the additional difference stops growing. Write $A=(nu-T)/u^2$. Then $0<A<1/2$ and $A(w,1)\to A$.

**Matching probability bounds.** First suppose $Z_k\to Z$ and set $t=Z/(u^2 A)$. [RatioUpper](RatioUpper.lean) uses the exponential parameter $\log(1+\delta t/2)$. After extracting the factor $2(\delta t)^2/q$, the gain for the second prime is

```math
\frac{Z_k}{2tw^2}-\frac{A(w,1)}4\longrightarrow\frac A4.
```

The gain is at least this large for later nearby competitors. The distant tail admits any fixed multiple of $G$ in its exponent, which matters when $u$ is close to 1. The [sum over competitors and times](SUM.md) therefore gives a lower bound of $At^2/4$ on the limiting normalized negative log.

At the [observation time](OBSERVATION.md), [RatioMoments](RatioMoments.lean) gives centered thresholds tending to $\pm At/2$. The limiting joint log moment is

```math
\Lambda(x,y)=\left(\frac1u+2A\right)\frac{(x+y)^2}{4}-Axy.
```

Along $(b,-b)$ it equals $Ab^2$. [RatioLower](RatioLower.lean) bounds the probability of a box where the first prime passes and the second fails. Taking $b$ just above $t/2$ gives the other bound. Hence

```math
R_k(H)\longrightarrow \frac{At^2}{4}=\frac{Z^2}{4u^2(nu-T)}.
```

**Oscillating displacements.** Since $T\le Z_k\le T+m$, every subsequence contains a further subsequence along which $Z_k$ converges. The preceding result forces the approximation error to vanish on every such further subsequence. [`all_ratios`](RatioLaw.lean) concludes

```math
R_k(H)-\frac{Z_k^2}{4u^2(nu-T)}\longrightarrow0.
```

Because $Z_k$ is positive, taking the positive square root recovers its limit whenever the rate converges.

## Verification and scope

The [recorded build](ratio-verification.log) compiled six new modules with Lean 4.27.0 against existing dependencies. The audit checks 28 new axiom reports and 253 saved reports for unchanged modules. The [project instructions](README.md#reproduce) include the full build.

Run `python3 -B scan/ratio_check.py` for 15,230 exact finite pair-count and gain checks across $n=1$ through $9$, including composite moduli. Add `--plot` to regenerate the chart. The finite checks test arithmetic identities. Lean proves the conditional limits. The [boundary theorem](BOUNDARY.md) treats $u=1$. Multiplicative prefactors and the exact maximizing integer length remain unresolved. Research priority and independent review remain unestablished.
