# The second term in the logarithmic delay at p + 1

The [leading term](ENDPOINT.md) gives the scale of the negative logarithm. At the same interval length, the next term explains why using the leading exponential alone can underestimate the delay by an arbitrarily large factor.

Let $N=2^k$ and let $q<p$ be the first two primes congruent to $1$ modulo $2N$. In the [shared-draw model](README.md#model), $D_N(H)$ is the mean number of extra draws between passing the test at $q$ and passing every prime test. Set

```math
H=p+1,\quad d=p-q,\quad \delta=d/q,\quad \rho=N/q,\quad
W=d\rho^2,\quad G=N^2\min(d,q)^2/q^3.
```

All limits use the existing [sequence hypotheses](CrossingLimit.lean)

```math
k\to\infty,\qquad p/q\to1,\qquad (\log N)/G\to0.
```

In particular $G\to\infty$ and eventually $G=\delta W$. It remains open here whether an infinite sequence satisfying all three hypotheses exists.

## Lean results

[`second_order`](SecondRate.lean) gives the coefficient **2**.

```math
\boxed{\displaystyle
\frac{\log D_N(p+1)+W}{G}\longrightarrow 2.}
```

Equivalently, $\log D_N(p+1)=-W+2G+o(G)$. Since $G$ diverges, [`leading_ratio`](SecondRate.lean) gives $D_N(p+1)/\exp(-W)\to\infty$.

To approximate the delay itself, keep the endpoint multiplier from the [relative estimate](PREFACTOR.md) and simplify its exponent. Write

```math
A_2=\rho^2\exp(-W+2G).
```

The error in the logarithm must tend to zero to give a relative estimate. [`relative_iff`](SecondCriterion.lean) characterizes exactly when this happens.

```math
\boxed{\displaystyle
\frac{D_N(p+1)}{A_2}\longrightarrow1
\quad\Longleftrightarrow\quad \delta G\longrightarrow0.}
```

This equivalence allows oscillating sequences. If $\delta G\to\infty$, [`overestimate`](SecondCriterion.lean) proves that $D_N(p+1)/A_2\to0$. When the condition for $A_2$ fails, the full [one-root formula](PREFACTOR.md#formula) still gives relative error tending to zero.

## Where the correction comes from

Put $J=d-1$, $y=N/H$, and take $x$ to be the positive root of $(H-2J)x^2+(H-N)x=N$. The earlier theorem gives $D_N(H)=\rho^2 S_J\exp(\eta)$ with $\eta\to0$, where

```math
S_J=(1-x^2)^J(y/x)^N((1-y)/(1-x))^{H-N}.
```

Define $R=\log S_J+W-2G$. For $4\le N\le d$ and $8N+d+1\le q$, the [finite bound](SecondBounds.lean) gives

```math
\boxed{-59\delta G\le R\le 3\rho^2-\delta G.}
```

These size conditions hold eventually under the sequence hypotheses. The constant 59 is an explicit bound. Its optimality has not been studied.

1. The [saddle bounds](SecondSaddle.lean) put $\log S_J$ between $J\log(1-x^2)$ and $J\log(1-y^2)$. The identity $x-y=2Jx^2/(H(1+x))$ controls the change in the root. Using $x\le2y$ and $y\le\rho\le\delta$ gives

```math
-Jy^2-56\delta^2 W\le\log S_J\le-Jy^2.
```

2. The [length calculation](SecondLength.lean) replaces $Jy^2$ by $W/(1+\delta)^2=d(N/p)^2$ at a cost of at most $3\rho^2$. The coefficient 2 comes from this change of length. For $0<\delta\le1$,

```math
1-2\delta+\delta^2\le (1+\delta)^{-2}\le1-2\delta+3\delta^2.
```

3. Combining the bounds gives the displayed inequality for $R$. Dividing by $G$ gives $R/G\to0$. Also $q\le N^2$ eventually, so $|\log\rho|/G\to0$ by the [density estimate](SecondCore.lean). This proves the logarithmic limit.

4. For the relative criterion, $\log(D_N(H)/A_2)=\eta+R$. If $\delta G\to0$, both bounds force $R\to0$. Conversely, if the ratio tends to one then $R\to0$, and $0\le\delta G\le3\rho^2-R$ forces $\delta G\to0$.

## Numerical checks

Run `python3 -B scan/second_check.py`. At 240 decimal digits the script checks the finite bound and two independent evaluations of $\log S_J$ on 240 eligible rows from [the prime table](scan/primes.csv), 144 additional parameter triples and nine synthetic scaling examples.

For illustration set $N=2^{bm}$, $d=2N$ and $q=2^{2m}d$. The table uses $m=20$. Here $\widehat D=\rho^2 S_J$ is the one-root estimate. These moduli are synthetic and the entries evaluate the formulas only.

| $b$ | $\delta G$ | $(\log\widehat D+W)/G$ | $\log(\widehat D/A_2)$ |
|---:|---:|---:|---:|
| 7 | $4.7684\times10^{-7}$ | 1.999891590 | $-1.9670\times10^{-6}$ |
| 8 | $0.5$ | 1.9999999999 | $-2.0625$ |
| 10 | $5.4976\times10^{11}$ | 2.0000000000 | $-2.2677\times10^{12}$ |

The middle row illustrates the distinction. The normalized correction is very close to 2, yet the one-root estimate is only about 12.7% of the two-term estimate.

## Verification and scope

The [verification log](second-verification.log) records the six new modules and their axiom reports. See [reproduction instructions](README.md#reproduce). The statements concern $H=p+1$. The [general pair-count law](TRANSITION.md#one-formula-for-all-longer-intervals) for $H>p$ remains a leading logarithmic result. Independent review and mathematical priority remain open.
