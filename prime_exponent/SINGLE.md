# The probability that one later test is still behind

[Lean theorem](SingleCompetitor.lean) · [Axiom audit](single-verification.log) · [Coefficient checks](scan/single_check.py) · [Waiting-time argument](LEADING.md#5-upper-bound-for-the-delay)

Suppose two residue tests see the same independent uniform draws from an interval. Both tests need $N$ distinct classes. How likely is it that the first test has passed by time $t$ while the other still needs more classes?

[`eventual_single`](SingleCompetitor.lean) verifies the upper bound for one competitor in Section 5 of the waiting-time argument. The result is uniform over the competitor, interval and observation time. The [full upper-bound proof](SUM.md) controls the union of failures and sums over all times. The [matching lower bounds](LIMITS.md) use a joint occupancy event.

## Finite bound

Let $1\le q<p\le d\le H$ be integers with $\gcd(q,d)=1$. Take $N\ge1$ and $N\le t\le2N$. Let $K_m(t)$ count occupied residue classes modulo $m$ after $t$ draws with replacement from $H$ consecutive integers. Put

```math
\delta=p/q-1,\qquad G=N^2\delta^2/q,\qquad
L_d(t)=\Pr(K_q(t)\ge N>K_d(t)).
```

The intermediate modulus $p$ gives a lower bound on the competitors we consider. In the prime problem it is the second prime in the progression. Here the moduli need not be prime. The uncapped definition of $G$ agrees with [the earlier scale](DECAY.md#the-model) for $p\le2q$.

Define the finite coefficient

```math
R_\beta=\beta-\frac{\delta}{2}-\frac{\beta}{N}
             -(2+256e^{3\delta})\frac{N}{q}.
```

Then $L_d(t)\le\exp(-R_\beta G)$, with the following choices.

| Interval | $\beta$ | Lean declaration |
| --- | ---: | --- |
| Any $H\ge d$ | $1/16$ | [`single_competitor`](SingleCompetitor.lean) |
| Both $q\mid H$ and $p\mid H$ | $1/8$ | [`single_multiple`](SingleCompetitor.lean) |

The second row includes $H=pq$ whenever $d\le pq$. There is no divisibility requirement on $d$. For $d>H$, a draw has the same residue as an earlier draw modulo $d$ only when the integers coincide, so $K_d(t)\ge K_q(t)$. This last observation is outside the model's hypothesis $d\le H$.

## Uniform asymptotic consequence

Along any sequence with $N\to\infty$, $q>0$ and $p-q\ge2N$ eventually, and $p/q\to1$, one has $N/q\le\delta/2\to0$. For each $\epsilon>0$, eventually

```math
L_d(t)\le\exp\bigl(-(\beta-\epsilon)G\bigr).
```

The same cutoff works for all eligible $d,H,t$ and both rows of the table. Lean proves this quantifier order explicitly. The condition $\log N=o(G)$ used later to absorb polynomial factors is unnecessary for this single-event result. These are one-sided probability bounds. They do not establish equality of rates or existence of a suitable infinite sequence of primes.

## How the constants enter the proof

Let $c_m$ be the probability that two independent uniform draws agree modulo $m$, $\Delta=c_q-c_d$, $x=\delta/2$ and $y=\log(1+x)$. Set $Z=\mathbb E\exp(y(K_q-K_d))$. On the event of interest $K_q>K_d$, so Markov's inequality gives $L_d(t)\le Z$.

**Pair calculation.** [OneTilt.lean](OneTilt.lean) applies the [joint moment bound](JOINT.md) to the two repeat counts with parameters $-y,y$. The identities $e^y=1+x$ and $e^{-y}=1/(1+x)$ make the centered pair term exactly

```math
(y-x)\Delta+\frac{x^2}{1+x}(c_q-c_{qd}).
```

The second term is at most $x^2(c_q-1/H)$ because equal integers always agree. The mean contribution to $\log Z$ is $-y(\mu_d-\mu_q)$. By the [relative mean estimate](RELATIVE.md), the error from replacing $\mu_d-\mu_q$ by $\binom t2\Delta$ is at most $y(2t/q)\binom t2\Delta$. Since $0\le y\le x$ we obtain

```math
\log Z\le\binom t2\bigl[-(1-2t/q)x\Delta+x^2(c_q-1/H)\bigr]
  +128e^{3\delta}\delta^2t^3/q^2.
```

**Interval comparison.** [PairGeometry.lean](PairGeometry.lean) connects the pair probabilities to the exact [interval profile](IntervalCost.lean). Since $c_d\le c_p$, it proves

```math
x\Delta-x^2(c_q-1/H)\ \ge\
\frac{2\delta^2}{q}(\beta-\delta/2).
```

The general case uses `tilt_floor`. For common multiples the exact values $c_q=1/q$ and $c_p=1/p$ give the stronger coefficient.

**Uniform errors.** [OneRate.lean](OneRate.lean) first factors the relative loss $2t/q$ out of the full difference on the left, using $c_q\le2/q$ to bound the extra quadratic term. When $2t\le q$ this gives

```math
\log Z\le -\frac{\delta^2 t(t-1)}q(\beta-\delta/2-t/q)
             +128e^{3\delta}\delta^2t^3/q^2.
```

The right side is at most $-R_\beta t^2\delta^2/q$. If $R_\beta>0$, it implies $4N\le q$, hence $2t\le q$, and we can use $t^2\ge N^2$. For $R_\beta\le0$ the finite probability bound follows from $L_d(t)\le1$.

## Numerical scope and verification

The explicit constants are conservative. [The exact checks](scan/single_check.py) show that both coefficients are negative on all 429 pairs in [the stored table](scan/decay.csv), even after replacing $e^{3\delta}$ by 1 to increase the coefficient. This bound gives no improvement over probability one on those rows. The [earlier delay bounds](DECAY.md) still apply under their own hypotheses.

For a synthetic coprime example, take $N=10^{12}$, $q=10^{16}+1$, $p=q+10^{14}$ and $d=p$. The two bounds give $L_d(t)<e^{-300}$ for any allowed interval and $L_d(t)<e^{-900}$ for common multiples. The script checks these inequalities with rational arithmetic using $e^z\le 1/(1-z)$ for $0\le z<1$. No primality claim is needed.

After [project setup](README.md#reproduce), run

```sh
lake env bash verify.sh
python3 -B scan/single_check.py
```

The [recorded verification](single-verification.log) rebuilt the 17 modules in this dependency chain with warnings treated as errors. The combined audit uses 94 previous axiom reports and 48 from this build, including 17 for the single-competitor proof. The Python checks are separate from Lean.
