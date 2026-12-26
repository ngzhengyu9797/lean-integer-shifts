# When to compare the two prime tests

[Main theorem](CenteredThresholds.lean) · [Lean verification](observation-verification.log) · [442 crossings](scan/observation.csv) · [Lower-bound argument](LEADING.md#6-matching-lower-bounds-at-two-lengths)

The lower-bound argument needs a time when the first prime can pass while the second still fails. Choose the first integer draw count at which their **average expected occupancy** reaches the quota. This time is determined by the interval and the two moduli before any samples are drawn.

[`Delay.Observation.two_lengths`](CenteredThresholds.lean) verifies the two pairs of limiting thresholds and proves that a suitable event at this time gives a lower bound on the full expected delay. Estimating the probability of that event remains the next part of the proof.

## First crossing

Write $K_m(t)$ for the number of occupied classes modulo $m$ after $t$ draws and $\mu_m(t)=\mathbb E K_m(t)$. Draws are independent and uniform with replacement from the same interval of $H$ integers. Put

```math
M(t)=\frac{\mu_q(t)+\mu_p(t)}2,\qquad
t_{\ast}=\min\{t\in\mathbb N:M(t)\ge N\}.
```

For integers $N\ge1$ and $2N\le q\le p\le H$, [`crossing_spec`](Observation.lean) proves

```math
N\le t_{\ast}\le 2N,\qquad
t_{\ast}\le N+1+\frac{4N^2}{q},\qquad
N\le M(t_{\ast})<N+1.
```

It also proves $M(j)<N$ for every $j<t_{\ast}$. The earlier occupancy lower bound guarantees a crossing by $2N$. At each step either test gains at most one class in expectation, so the overshoot is strictly less than one. The loss estimate $t-\mu_m(t)\le t^2/q$ for $m=q,p$ then bounds $t_{\ast}-N$.

## Centered thresholds

Now use the [prime model](DECAY.md#the-model). Let $N=2^k$ and let $q<p$ be the first two primes congruent to $1$ modulo $2N$. Consider any sequence with $k\to\infty$, $p/q\to1$ and $\log N/G\to0$, where

```math
\delta=p/q-1,\qquad S=N^2/q,\qquad G=\delta^2 S,\qquad W=\delta S.
```

The [crossing limits](CrossingLimit.lean) give $t_{\ast}/N\to1$, $W\to\infty$ and $(M(t_{\ast})-N)/W\to0$. Write $c_m$ for the probability that two independent draws agree modulo $m$. The [exact pair calculations](ThresholdGap.lean) and [threshold limits](CenteredThresholds.lean) are

| Length | $q(c_q-c_p)/\delta$ | Limit of $(N-\mu_q(t_{\ast}))/W$ | Limit of $(N-\mu_p(t_{\ast}))/W$ |
| --- | ---: | ---: | ---: |
| $2q$ | $1/2$ | $1/8$ | $-1/8$ |
| $pq$ | $q/p$ | $1/4$ | $-1/4$ |

To see how the constants arise, let $b$ be the limit of the second column. The [relative mean gap](RELATIVE.md) gives

```math
\frac{\mu_p(t_{\ast})-\mu_q(t_{\ast})}{W}
=\frac{t_{\ast}(t_{\ast}-1)}{2N^2}
 \frac{q(c_q-c_p)}{\delta}\bigl(1+o(1)\bigr)
\longrightarrow \frac b2.
```

The two centered thresholds equal plus and minus half this normalized difference, each shifted by the same vanishing overshoot. The $1/8$ and $1/4$ here are thresholds for centered counts. The proposed exponential rates for the delay are $1/16$ and $1/8$.

## An event that forces delay

Let $Y_m=(K_m(t_{\ast})-\mu_m(t_{\ast}))/W$ and take $h$ from the positive threshold column. Fix $z,\eta$ with $\eta>0$ and $z-\eta>h$. Define

```math
B=\{|Y_q-z|<\eta,\quad |Y_p+z|<\eta\}.
```

Eventually every outcome in $B$ satisfies $K_q(t_{\ast})\ge N>K_p(t_{\ast})$. This forces at least one draw of delay. In particular, [`box_delay`](CenteredThresholds.lean) gives

```math
\Pr(B)\le D_N(H)=\mathbb E_H[T-T_q].
```

This implication holds regardless of which other prime tests have passed. It does not yet give the exponential size of $\Pr(B)$. The proposed matching lower bounds in [Section 6](LEADING.md#6-matching-lower-bounds-at-two-lengths) require a joint log-moment limit and a change of measure. Existence of an infinite sequence satisfying the hypotheses remains open here.

## Finite examples

For $k=144$ the [stored prime indices](scan/decay.csv) are 68 and 69, so $q=1+136N$ and $p=1+138N$. The integer crossing is computed separately at each length.

| Length | $t_{\ast}/N$ | First threshold | Second threshold |
| --- | ---: | ---: | ---: |
| $2q$ | 1.00368093 | 0.12545827 | −0.12545827 |
| $pq$ | 1.00366769 | 0.24697850 | −0.24697850 |

The thresholds can differ in absolute value before rounding because of overshoot. The [full table](scan/observation.csv) gives the exact integer times and eight-decimal values for both lengths for all 221 rows of `decay.csv` with $p<2q$. Treat the integer times as text when importing into spreadsheets.

[The numerical check](scan/observation_check.py) uses the stored prime indices. For each class size $s$ it encloses $(1-s/H)^t$ in a dyadic interval by repeated squaring with outward rounding. It verifies the strict inequality at $t_{\ast}-1$ and the crossing at $t_{\ast}$. Both endpoints must round to the same reported threshold. The script also checks 500 small cases against exact fractions. These computations are separate from Lean and do not establish convergence or recheck primality.

## Reproduction

After the [project setup](README.md#reproduce), run

```sh
lake env bash verify.sh
python3 -B scan/observation_check.py
```

The [recorded build](observation-verification.log) compiled the four new modules against the previously compiled project with warnings treated as errors. The combined audit checks 27 new axiom lists and 170 from the upper-bound build. All list only `propext`, `Classical.choice` and `Quot.sound`.
