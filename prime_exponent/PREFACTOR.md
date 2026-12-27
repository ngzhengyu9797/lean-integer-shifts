# A relative estimate for the delay at p + 1

At the first length beyond the second prime, the [Lean theorem](PrefRate.lean) gives a formula for the delay itself with relative error tending to zero. It uses one square root and elementary functions. There is no sum over subsets, primes or times to evaluate.

Let $N=2^k$ and let $q<p$ be the first two primes congruent to $1$ modulo $2N$. In the [shared-draw model](README.md#model), $D_N(H)$ is the expected number of draws between passing the test at $q$ and passing all prime tests. Write

```math
H=p+1,\qquad d=p-q,\qquad J=d-1,\qquad y=N/H.
```

As in the [logarithmic result](ENDPOINT.md), assume

```math
k\to\infty,\qquad p/q\to1,\qquad
\log N=o(G),\qquad G=\frac{N^2\min(d,q)^2}{q^3}.
```

Existence of an infinite sequence satisfying these hypotheses remains open here.

## Formula

Define the positive root

```math
x=\frac{2N}{H-N+\sqrt{(H-N)^2+4(H-2J)N}}.
```

Then [`saddle_prefactor`](PrefRate.lean) proves

```math
\boxed{\displaystyle
D_N(p+1)\sim
\left(\frac Nq\right)^2
(1-x^2)^J
\left(\frac yx\right)^N
\left(\frac{1-y}{1-x}\right)^{H-N}.}
```

Here $\sim$ means the ratio tends to one. The factor $(N/q)^2$ accounts for selecting both endpoints. Call the product of the other three factors $S_J$. It captures the cost of avoiding the interior pairs. The choice of exponent matters. Replacing $S_J$ by $\exp(-d(N/q)^2)$ loses information needed at this precision.

For numerical work, evaluate the logarithm before exponentiating. The [check script](scan/prefactor_check.py) uses 60 decimal digits.

```math
\log\widehat D=2\log(N/q)+J\log(1-x^2)
    +N\log(y/x)+(H-N)\log((1-y)/(1-x)).
```

## How the proof works

### 1. Separate the contribution from p

The only different integers in the interval agreeing modulo $p$ are $0,p$. For $q$ to have passed while $p$ is behind, the observed set must have exactly $N$ members, contain both endpoints, and have distinct residues modulo $q$. Thus $q$ and $d$ must be absent. No later prime requiring $N$ residues can still be behind.

Let $E$ be this event for a uniform $N$-subset. [`share_limit`](PrefVisits.lean) gives the exact mean time spent in the event, accounting for repeated draws. [`finite`](PrefFinite.lean) bounds the remainder from smaller quotas. Under the finite hypotheses below,

```math
0\le D_N(H)-\frac{\Pr(E)}{1-N/H}
\le \exp\left(-\frac{N}{3\cdot10^{10}}\right).
```

The [previous log rate](EndpointRate.lean) and $d(N/q)^2=o(N)$ make this remainder negligible relative to $D_N(H)$.

Let $Q_j$ be the probability that a uniform $N$-subset avoids taking both members of any of the pairs $\{i,q+i\}$ for $1\le i\le j$. The endpoints and their two partners lie outside all $J$ interior pairs. Exchange bounds give

```math
(1-2u)\ell^2 Q_J\le \Pr(E)\le u^2 Q_J,
\qquad \ell=\frac{N-2}{H},\quad u=\frac{N}{q-d-1}.
```

Both $\ell$ and $u$ are asymptotic to $N/q$, which tends to zero since $d\ge2N$. This proves the [first prefactor result](PrefLimit.lean), $D_N(H)\sim (N/q)^2 Q_J$.

### 2. Estimate the probability of the next pair

After excluding $j$ pairs, force $f$ other, unpaired values to be present. Let $P_f$ denote the joint probability, with the next forced values also outside the excluded pairs. [Swapping two values](PrefSwap.lean) and [summing over the possible partners](PrefSum.lean) give the [exact recurrence](PrefRecurrence.lean)

```math
(N-f)P_f=(H-N+1)P_{f+1}+(H-f-1-2j)P_{f+2}.
```

For intuition, take an unforced, unpaired value $a$. Each already paired value $b$ is less likely to occur than $a$ by precisely the probability that $a$ and the partner of $b$ occur together, with all prior restrictions retained. Summing those deficits gives the recurrence. The formal proof uses joint probabilities at fixed draw times, so zero-probability conditioning events cause no division by zero.

Let $x_j$ be the root in the formula with $J$ replaced by $j$. It solves

```math
(H-N)x_j+(H-2j)x_j^2=N.
```

[Backward induction](PrefError.lean) in the recurrence gives $H|P_{f+1}-x_jP_f|\le4(f+1)P_f$. Applying it twice to the next pair gives the [one-step bounds](PrefStep.lean)

```math
e^{-4/H}(1-x_j^2)Q_j\le Q_{j+1}
\le e^{4/H}(1-x_j^2)Q_j.
```

### 3. Evaluate the product with one root

Write $S_j$ for the same three-factor expression evaluated with $j,x_j$. The function

```math
\Phi_j(b)=j\log(1-b^2)-N\log b-(H-N)\log(1-b)
```

is minimized over $0<b<1$ at $x_j$ by the [logarithmic inequality](PrefPotential.lean). Since $\log S_j=\Phi_j(x_j)-\Phi_0(y)$, evaluating two consecutive minima at each other's minimizers gives

```math
(1-x_{j+1}^2)S_j\le S_{j+1}\le(1-x_j^2)S_j.
```

The [telescoping bounds](PrefScale.lean) and [occupation limit](PrefAvoid.lean) now give

```math
e^{-4J/H}\le \frac{Q_J}{S_J}\le \frac{e^{4J/H}}{1-x^2}.
```

Both sides tend to one because $J/H\to0$ and $0<x\le2N/H\to0$.

## Finite certificate

For $k\ge1$, $N\ge10^{25}$ and $8N+d+1\le q$, [`certified`](PrefRate.lean) proves the following bounds without assuming an infinite prime sequence. Write $B=1/(1-N/H)$ and $e=4J/H$.

```math
B(1-2u)\ell^2 e^{-e} S_J\le D_N(H)
\le B u^2\frac{e^e S_J}{1-x^2}
    +\exp\left(-\frac{N}{3\cdot10^{10}}\right).
```

## Why the old exponent needs a correction

This short consequence is a written asymptotic calculation. The Lean results above establish the relative formula and finite bounds. Put $W=d(N/q)^2$ and $\delta=d/q$. Eventually $G=\delta W$. Then

```math
\log D_N(p+1)=-W+2G+o(G).
```

To see this, the two minimum properties for $\Phi_0$ and $\Phi_J$ give

```math
J\log(1-x^2)\le \log S_J\le J\log(1-y^2).
```

The root equation gives $x-y=2Jx^2/(H(1+x))$. Since $x\le2y$ and $y\le N/q\le\delta/2$, the two bounds both equal $-Jy^2+O(Jy^4+J^2y^3/H)=-Jy^2+o(G)$. Also

```math
Jy^2=W(1-1/d)(1+\delta+1/q)^{-2}
=W-2G+o(G).
```

Indeed $1/d=o(\delta)$ follows from $G\le d^2/q$ and $G\to\infty$, while $1/q=o(\delta)$ follows from $d\to\infty$. Finally $G\le N^2/q$ implies $q\le N^2$ eventually, so the log of the prefactor is $O(\log N)=o(G)$. Consequently $D_N(p+1)/\exp(-W)$ diverges even though the two negative logarithms are asymptotic.

## Independent checks and scope

Run `python3 -B scan/prefactor_check.py`. The script checks 13,475 recurrence cases against inclusion-exclusion and 648 small examples against exact subset counts. Its larger examples use synthetic moduli $q=t^5$, $d=t^4$, $N=d/2$. The exact comparison value is the [two-test delay](ENDPOINT.md#independent-finite-check) obtained by integer coefficient extraction. These examples are outside the large-$N$ theorem and do not test the all-prime remainder.

| $t$ | $N$ | Exact two-test delay divided by the approximation |
|---:|---:|---:|
| 8 | 2,048 | 0.767427 |
| 12 | 10,368 | 0.830718 |
| 16 | 32,768 | 0.866856 |
| 20 | 80,000 | 0.890262 |

The [verification log](prefactor-verification.log) covers 14 modules rebuilt against compiled dependencies and 44 fresh axiom checks. See [reproduction instructions](README.md#reproduce). This result concerns $H=p+1$. A relative equivalent for general $H>p$, independent peer review and research priority remain open.
