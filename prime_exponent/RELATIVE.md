# Relative error in the difference of two occupancy means

[Lean theorem](RelativeGap.lean) · [All orders](AlternatingGap.lean) · [Class comparison](ClassOrder.lean) · [Axiom audit](relative-verification.log) · [Exact checks](scan/relative_check.py)

The estimate in [equation (2)](LEADING.md#3-a-relative-estimate-for-the-mean-gap) needs an error that shrinks with the **difference** between two collision probabilities. Lean proves this estimate with explicit constants. It also verifies a correction based on triple collisions and alternating bounds at every order.

## Finite theorem

Take $t\ge0$ independent uniform draws with replacement from the same interval of $H$ consecutive integers. For integers $1\le q\le d\le H$, let $K_m(t)$ count the occupied classes modulo $m$. Neither primality nor coprimality is required. Write

```math
\mu_m=\mathbb E K_m(t),\qquad M=\mu_d-\mu_q,\qquad
c_{m,r}=\sum_{j=0}^{m-1} w_{m,j}^r,
```

where $w_{m,j}$ is the probability mass of class $j$ modulo $m$. Thus $c_{m,r}$ is the probability that $r$ independent draws agree modulo $m$. Put

```math
A_r=\binom tr(c_{q,r}-c_{d,r}),\qquad P=A_2,\qquad C=A_3.
```

[`relative_mean_gap`](RelativeGap.lean) gives

```math
0\le P-M\le\frac{4(t-2)_+}{3q}P.
```

Including the triple term, [`corrected_gap`](RelativeGap.lean) gives

```math
0\le M-(P-C)\le\frac{(t-2)_+(t-3)_+}{q^2}P.
```

Here $x_+=\max(x,0)$. The estimates apply even when $P=0$. For $t/q$ small, the error relative to $P$ drops from order $t/q$ to order $(t/q)^2$ after the correction. For large $t/q$ the bounds can be loose.

## Alternating bounds at every order

For $k\ge0$ let $S_k=\sum_{i=0}^{k-1}(-1)^i A_{i+2}$, with $S_0=0$. The theorem [`alternating_series`](AlternatingGap.lean) states

```math
0\le(-1)^k(M-S_k)\le A_{k+2}.
```

Hence $P-C\le M\le P$ and $M\le P-C+A_4$. As soon as $k+2>t$, the expansion is exact. Subtracting two separate inclusion-exclusion bounds would leave the signs of their errors unresolved. The proof compares the two remainder terms directly.

### Example

For $H=10$, $q=5$, $d=7$ and $t=4$, all five classes modulo 5 have size two. Modulo 7 there are three classes of size two and four of size one.

| Approximation | Value | Relation to the mean gap |
| --- | ---: | --- |
| $P$ | $0.2400$ | Upper bound |
| $P-C$ | $0.1920$ | Lower bound |
| $P-C+A_4$ | $0.1948$ | Exact |

## Proof guide

**Compare the class containing a draw.** Let $X$ be uniform on the interval and $Y_m=w_{m,X\bmod m}$. For an increasing function $f$ on the relevant range, [`law_order`](ClassOrder.lean) proves $\mathbb E f(Y_d)\le\mathbb E f(Y_q)$. Write $H=nm+s$ with $0\le s<m$. The two possible masses are $n/H$ and $(n+1)/H$. The probability of the larger mass is $s(n+1)/H$, since the class is selected by a draw. If the two quotients differ, the largest possible mass for $d$ is at most the smallest for $q$. If the quotients agree, the larger mass is less frequent for $d$ or equally frequent.

**Track the signed remainder.** Define $g_0(x)=0$ and $g_{t+1}(x)=1+(1-x)g_t(x)$. Since $xg_t(x)=1-(1-x)^t$, we have $\mu_m=\mathbb E g_t(Y_m)$. Set

```math
e_{0,t}(x)=t-g_t(x),\qquad
e_{k+1,t}(x)=\binom{t}{k+2}x^{k+1}-e_{k,t}(x).
```

Pascal's identity yields $e_{k+1,t+1}=e_{k+1,t}+xe_{k,t}$. The function $g_t$ is decreasing on $[0,1]$, and the remainders start at zero for $t=0$. Induction shows each $e_{k,t}$ is nonnegative and increasing on $[0,1]$. The class comparison now gives

```math
(-1)^k(M-S_k)=\mathbb E e_{k,t}(Y_q)-\mathbb E e_{k,t}(Y_d)\ge0.
```

Consecutive signed errors sum to $A_{k+2}$, proving the upper bound as well.

**Convert to a relative estimate.** The masses are at most $2/q$. For $k\ge0$ the function $(k+1)(2/q)^k x-x^{k+1}$ is increasing on $[0,2/q]$. Applying the same comparison gives [`moment_bound`](RelativeGap.lean),

```math
c_{q,k+2}-c_{d,k+2}
\le (k+1)(2/q)^k(c_{q,2}-c_{d,2}).
```

Use $k=1,2$ and the ratios of consecutive binomial coefficients to bound $A_3$ and $A_4$ in terms of $P$. Lean uses multiplication identities so no division by zero is needed.

## Verification and scope

[`mean_eq`](ClassOrder.lean) connects the closed formula for $\mu_m$ to the sampler's exact expectation. [`pair_diff` and `meanScore_eq`](RelativeGap.lean) connect it to the collision probabilities and centering used in the [joint exponential-moment theorem](JOINT.md).

After [project setup](README.md#reproduce), run

```sh
lake env bash verify.sh
python3 -B scan/relative_check.py
```

The [recorded run](relative-verification.log) rebuilt the 12 modules in this dependency chain with warnings treated as errors. The combined audit uses 101 earlier reports, ten rebuilt joint-moment reports and 14 new reports. The separate Python check uses integer arithmetic on 54,560 cases with $1\le q\le d\le H\le30$ and $0\le t\le10$. For the 175 cases with $H\le5$ and $t\le4$ it also enumerates all words.

This establishes a finite ingredient of the [waiting-time argument](LEADING.md). The limiting constants for the waiting time still require a proof connecting these estimates to lag probabilities and their sum over times and primes. Research priority has not been established.
