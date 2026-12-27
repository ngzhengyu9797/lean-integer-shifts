# Which intervals attain the worst-case exponential rate?

[Lean theorem](OptimalLengths.lean) · [Exact rates](LIMITS.md) · [Verification log](lengths-verification.log)

**The length $2q$ is one of many choices.** How far one can move away from it depends on the direction. On the short side, measure the displacement in units of $q$. On the long side, measure it in units of the smaller gap $p-q$.

## Conditional classification

Use the [prime tests](README.md#model) with $N=2^k$. Let $q<p$ be the first two primes congruent to $1$ modulo $2N$. For independent uniform draws with replacement from $H$ consecutive integers, $D_N(H)$ is the expected extra waiting time after the test at $q$ passes until every test passes. Set

```math
G=\frac{N^2\min(p-q,q)^2}{q^3}.
```

Fix any sequence $k\to\infty$ with $p/q\to1$ and $\log N/G\to0$. For any integer length function $H=H(k)$ with $H\ge N$ eventually, [`Delay.Observation.optimal_lengths`](OptimalLengths.lean) proves

```math
\frac{-\log D_N(H)}{G}\to\frac1{16}
\quad\Longleftrightarrow\quad
\frac Hq\to2\quad\text{and}\quad
\frac{\max(H-2q,0)}{p-q}\to0.
```

The [previous theorem](ExactRates.lean) gives $1/16$ for the supremum of the expected delay over all lengths. Thus the criterion classifies lengths on the leading logarithmic scale. Two lengths with this rate can have different expected delays. The theorem leaves the exact maximizer, the prefactor and existence of a sequence satisfying the prime hypotheses open.

| Length | Has rate $1/16$? | Reason |
| --- | --- | --- |
| $2q-N$ | Yes | $N/q\to0$, and there is no positive excess. |
| $2q+C$ for any fixed nonnegative integer $C$ | Yes | $p-q\ge2N$, so $C/(p-q)\to0$. |
| $p+q$ | No | $H/q\to2$, but the positive excess equals one full gap. |

All three cases are proved in [OptimalLengths.lean](OptimalLengths.lean). In particular, convergence of $H/q$ alone does not characterize the rate. The [fixed-displacement theorem](OFFSET.md) gives the exact rate $1/4$ at $H=p+q$ and covers every fixed offset in units of $p-q$.

## Why the two sides differ

Write $u=H/q$, $r=p/q$, $\delta=r-1$ and $e=\max(u-2,0)/\delta$. The [interval profile](LEADING.md#2-a-uniform-interval-inequality) counts pairs of different integers agreeing modulo a given prime. With $A=A(u,1)$ and $B=A(u,r)$, define

```math
J=\frac{A-B}{2\delta}-\frac A4 .
```

At lengths exceeding $2q$, pairs separated by $2q$ start contributing to $A$. Pairs separated by $2p$ cannot contribute to $B$ until the length exceeds $2p$. For $p\le H<2p$ and $u<3$, the exact formulas are

```math
A=\frac{u-1+\delta e}{u^2},\qquad
B=\frac{u-r}{u^2},\qquad
J=\frac{3-u+(3-r)e}{4u^2}.
```

The factor $1/\delta$ in $J$ makes the extra term significant even while $u\to2$.

### Necessity

[LengthUpper](LengthUpper.lean) carries the actual profile through the bound for all prime tests and times. For any fixed $1/16<\beta\le1/8$ and $\varepsilon>0$, eventually every admissible length with $H<p$ or $J\ge\beta$ satisfies

```math
D_N(H)\le\exp(-(\beta-\varepsilon)G).
```

Thus, if the rate tends to $1/16$, eventually $H\ge p$ and $J<1/16+\eta$ for each fixed $0<\eta\le1/100$. For $H\ge2p$, the integer $m=\lfloor H/p\rfloor$ is at least two. Using $m(m+1)\ge 2(H/p)^2/3$ in the interval estimate gives $J\ge 1/12-\delta/2$, excluding that range for small $\delta$.

[IntervalRigidity](IntervalRigidity.lean) combines this bound with the explicit formula at shorter lengths. Whenever $\delta<\eta\le1/100$ and $J<1/16+\eta$ with $H\ge p$, both $|u-2|$ and $e$ are less than $42\eta$. [NecessaryLength](NecessaryLength.lean) sends $\eta$ to zero.

### Sufficiency

Suppose $u\to2$ and $e\to0$. Eventually $p\le H<2p$ and $u<3$. Let $c_m$ be the probability that two independent draws agree modulo $m$. The exact pair counts in [LengthMoments](LengthMoments.lean) give

```math
q(c_q,c_p,c_{qp})\to(1,1,1/2),\qquad
\frac{q(c_q-c_p)}{\delta}=\frac{2(1+e)}{u^2}\to\frac12 .
```

These are precisely the limits used at $2q$. They give the same centered thresholds and joint log moments. The [box probability lower bound](BoxLower.lean) and [uniform upper bound](CloseUpper.lean) then give the claimed rate.

## Checks

See the [build instructions](README.md#reproduce). The [recorded run](lengths-verification.log) rebuilds the five new modules with Lean 4.27.0 against compiled dependencies. It checks 15 fresh axiom reports together with [218 earlier reports](limits-verification.log) for unchanged modules.

Run `python3 -B scan/lengths_check.py` for a separate arithmetic check. It uses exact fractions and counts equal residues for 5,945 intervals with $p\le H<2p$ and 14,450 with $H\ge2p$, including composite moduli. These calculations check the finite interval formulas. The limiting claims follow from the Lean proofs. Independent review and priority remain unestablished.
