# Exact delay rates at fixed displacements from 2q

[Lean theorem](OffsetRates.lean) · [Optimal lengths](LENGTHS.md) · [Verification log](offset-verification.log)

Moving one prime gap to the right of $2q$ multiplies the leading decay rate by four. Moving two gaps multiplies it by nine. Further fixed displacements to the right give the same rate as two gaps.

![The rate is flat at 1/16 up to zero, passes through 1/4 at one gap and is flat at 9/16 from two gaps onward.](offset-rate.svg)

## Conditional theorem

Take $N=2^k$. Let $q<p$ be the first two primes congruent to $1$ modulo $2N$. In the [sampling model](README.md#model), $D_N(H)$ is the expected number of additional draws after the test at $q$ passes until every prime test passes. For any sequence $k\to\infty$, assume

```math
\frac pq\to 1,\qquad G=\frac{N^2\min(p-q,q)^2}{q^3},\qquad
\frac{\log N}{G}\to0.
```

For any fixed real $\lambda$, let $H=\lfloor 2q+\lambda(p-q)\rfloor$. Then [`fixed_displacement`](OffsetRates.lean) proves

```math
\lim\frac{-\log D_N(H)}{G}
=I(\lambda)=\frac{\bigl(1+\min(\max(\lambda,0),2)\bigr)^2}{16}.
```

| Displacement | Rate | Example |
| --- | --- | --- |
| $\lambda\le 0$ | $1/16$ | $H=2q$ |
| $0\le\lambda\le2$ | $(1+\lambda)^2/16$ | $H=p+q$ gives $1/4$ |
| $\lambda\ge2$ | $9/16$ | $H=2p$ |

The formulas agree at both endpoints. [`offset_rate`](OffsetRates.lean) allows any integer length function with $(H-2q)/(p-q)\to\lambda$. For fixed $\lambda$, the length is eventually positive and larger than $N$. Rounding changes the normalized displacement by at most $1/(p-q)$, which tends to zero because $p-q\ge2N$.

The last row concerns **fixed** displacements. It cannot be applied to $H=pq$, whose normalized displacement diverges and whose rate is $1/8$ by the [long-interval theorem](LONG.md) for $H/q\to\infty$. These results concern leading logarithmic rates. They leave the prefactors and the exact maximizing length undetermined. Existence of an infinite sequence meeting both prime hypotheses remains open here.

The [general ratio theorem](RATIOS.md) extends this calculation to every finite limiting ratio $u>1$. Each integer $m\ge2$ has a transition from $mq$ to $mp$.

## Why the rate changes

Write $u=H/q$, $r=p/q$, $\delta=r-1$, $x=(H-2q)/(p-q)$ and $z=1+\min(\max(x,0),2)$. We have $u=2+\delta x\to2$. Eventually $p\le H<3q$, so the only possible positive distances between distinct integers that agree modulo $q$ are $q$ and $2q$. The analogous statement holds at $p$. Counting the pairs at each distance gives the two [interval masses](LEADING.md#2-a-uniform-interval-inequality)

```math
A=\frac{u-1+\max(u-2,0)}{u^2},\qquad
B=\frac{u-r+\max(u-2r,0)}{u^2}.
```

As $H$ crosses $2q$, pairs at distance $2q$ start to contribute. Once $H$ crosses $2p$, the two extra pair counts increase at the same speed. [OffsetProfile](OffsetProfile.lean) verifies the exact identity

```math
A-B=\frac{\delta z}{u^2}.
```

### Upper bound on the expected delay

For two independent draws, write $c_m$ for their probability of agreement modulo $m$. The comparison uses $d=\delta z$ and exponential parameter $\log(1+d/2)$. At $p$ the gain per pair is exactly

```math
\frac d2(c_q-c_p)-\frac{d^2}{4}(c_q-1/H)
=\frac{2d^2}{q}\left(\frac{1}{2u^2}-\frac A4\right).
```

The parenthesis tends to $1/16$. The gain can only increase for later competing moduli up to $H$ because their collision probabilities decrease. [OffsetTilt](OffsetTilt.lean) bounds the probability at a single time with the adjusted parameter. [OffsetUpper](OffsetUpper.lean) combines this with the [summation over all tests and times](SUM.md). The distant tail admits exponent $G$, which suffices since $I(\lambda)\le9/16$. The polynomial factor costs $o(G)$ on the log scale by hypothesis.

### Matching lower bound

Let $Z=1+\min(\max(\lambda,0),2)$. The simultaneous collision probability is $1/H$ eventually, because $H\le pq$. The exact counts give

```math
q(c_q,c_p,c_{pq})\to(1,1,1/2),\qquad
\frac{q(c_q-c_p)}{\delta}=\frac{2z}{u^2}\to\frac Z2.
```

At the [observation time](OBSERVATION.md) the two centered thresholds therefore tend to $Z/8$ and $-Z/8$. The [limiting joint log moment](LIMITS.md) stays $(a^2+ab+b^2)/4$. [OffsetLower](OffsetLower.lean) scales the center and radius of the earlier probability box by $Z$. This multiplies the limiting cost by $Z^2$. For every $\varepsilon>0$ the combined inequalities eventually give

```math
e^{-(I(\lambda)+\varepsilon)G}\le D_N(H)
\le e^{-(I(\lambda)-\varepsilon)G}.
```

## Verification

See the [project instructions](README.md#reproduce) and [verification log](offset-verification.log). The run rebuilt the five new modules against compiled dependencies. It checked 20 fresh axiom reports with 233 saved reports for unchanged modules.

Run `python3 -B scan/offset_check.py` to check the pair-count and gain identities with exact fractions on 62,463 triples, including composite moduli. The script tests the finite formulas only. The limits are proved in Lean. Independent review and research priority remain unestablished.
