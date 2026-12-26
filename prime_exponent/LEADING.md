# The leading constant when the first two primes are close

[Model and earlier bounds](DECAY.md) · [Lean proof of the interval estimates](IntervalCost.lean) · [Axiom checks](profile-verification.log)

**Status.** [`Delay.Observation.exact_rates`](ExactRates.lean) proves all three conditional limits in Section 1. The [upper bounds](SUM.md) apply to all times and primes. The [lower bounds](LIMITS.md) use the centered thresholds, limiting joint log moments and exponential weights at one observation time. The argument has not had independent review. No claim of priority is made.

## 1. Statement

Take $N=2^k$ and let $q<p$ be the first two primes congruent to $1$ modulo $2N$. Use the [prime tests](DECAY.md#the-model) on a common sequence of independent uniform draws with replacement from $H$ consecutive integers. Write $K_d(t)$ for the number of occupied classes modulo $d$ after $t$ draws. The time $T_q$ is the first time $K_q$ reaches $N$, and $T$ is the first time every test passes. Put

```math
D_N(H)=\mathbb E_H[T-T_q],\qquad D_N=\sup_{H\in\mathbb Z,\ H\ge N}D_N(H).
```

Consider any sequence with $N\to\infty$ satisfying

```math
r=p/q=1+\delta,\qquad \delta\longrightarrow0,\qquad
S=N^2/q,\qquad G=S\delta^2,\qquad \frac{\log N}{G}\longrightarrow0.
```

**Conditional asymptotic.** Along every such sequence,

```math
\lim\frac{-\log D_N}{G}
=\lim\frac{-\log D_N(2q)}{G}
=\frac1{16},\qquad
\lim\frac{-\log D_N(pq)}{G}=\frac18.
```

Thus $H=2q$ attains the optimal exponential rate. This does not determine the exact maximizing integer $H$ or the prefactor. Whether infinitely many powers of two meet the joint asymptotic conditions is left open.

The difference between the constants comes from how often two **different** integers in the interval agree modulo one prime. At $H=2q$ each class modulo $q$ has just two representatives. At $H=pq$ the two residues of a draw are independent. The calculation below keeps track of repeats of the same integer, which contribute simultaneously to both counts.

We use $p-q\ge2N$, so $N/q\le\delta/2\to0$. In particular $G=o(S)$, $S=o(N)$ and $G\to\infty$. All estimates below are uniform in the permitted $H$ unless a particular length is specified.

The [classification of optimal lengths](LENGTHS.md) extends this result. An integer length function attains the same leading rate as $2q$ exactly when $H/q\to2$ and $\max(H-2q,0)/(p-q)\to0$ under the same hypotheses.

## 2. A uniform interval inequality

For real $u\ge v>0$, set $n=\lfloor u/v\rfloor$ and define

```math
A(u,v)=\frac{1}{u^2}\sum_{j\ge1}(u-jv)_+
=\frac{nu-vn(n+1)/2}{u^2}.
```

For $u=H/q$ and a positive integer $d\le H$, let $c_d$ be the probability that two independent draws agree modulo $d$. Counting ordered pairs at distance $jd$ gives

```math
c_d=\frac1H+\frac2q A(u,d/q),\qquad
\frac1H\le c_d\le\frac1H+\frac1d.
```

The upper estimate follows by integrating the decreasing summand starting at zero. These formulas extend to $d>H$ with the sum zero. In particular $c_d$ is nonincreasing in $d$.

For $u\ge r>1$ abbreviate $A=A(u,1)$, $B=A(u,r)$ and put $\theta=\delta/2$. Then

```math
\theta(A-B)-\theta^2 A
\ \ge\ \delta^2\left(\frac1{16}-\frac{\delta}{2}\right). \tag{1}
```

To see this put $w=u/r$ and $m=\lfloor w\rfloor\ge1$. Keeping just the first $m$ terms in the sum for $A$ gives $2u^2(A-B)\ge\delta m(m+1)$. Two bounds for the same integer product are useful.

* Since $w\le m+1$ and $m\ge1$, we have $m(m+1)\ge w^2/2\ge(1/2-\delta)u^2$.
* At $w$ the sum of $(w-j)_+$ is at most $m(m+1)/2$. Moving from $w$ to $u$ increases the sum by at most $u(u-w)\le\delta u^2$. Thus $m(m+1)\ge 2u^2 A-2\delta u^2$.

Averaging gives $m(m+1)\ge(1/4+A-2\delta)u^2$, which proves (1). At $u=2$ and $1<r\le2$ we have $A=1/4$, $B=(2-r)/4$. The left side of (1) is then exactly $\delta^2/16$.

[IntervalCost.lean](IntervalCost.lean) proves (1) as `tilt_floor`, the evaluation as `tilt_two` and the limit of the infimum after division by $\delta^2$ as `tilt_limit`. It also proves the related identity in the limit

```math
\lim_{r\downarrow1}\inf_{u\ge r}
\frac{(\sqrt{A(u,1)}-\sqrt{A(u,r)})^2}{(r-1)^2}=\frac1{16}
```

as `optimum_limit`. Indeed the squared difference dominates the left side of (1) by completing the square. At $u=2$ its normalized value is $1/[4(1+\sqrt{2-r})^2]$. The proof of the waiting-time result uses (1) directly.

## 3. A relative estimate for the mean gap

For $q\le d\le H$ and $N\le t\le2N$, write $\mu_d=\mathbb E K_d(t)$. Then

```math
\mu_d-\mu_q=\binom t2(c_q-c_d)(1+O(t/q)). \tag{2}
```

For $P=\binom t2(c_q-c_d)$, [`relative_mean_gap`](RelativeGap.lean) proves $0\le P-(\mu_d-\mu_q)\le 4(t-2)_+P/(3q)$ for all $t$. The [discrete Lean proof](RELATIVE.md) compares the mass of the class containing a random draw at the two moduli. It also proves alternating bounds involving collisions of three or more draws. The following argument gives a separate derivation of (2) by interpolation.

A separate additive error on each mean could obscure the small difference. Instead, interpolate the modulus by a real $x\in[q,d]$. For $n=\lfloor H/x\rfloor$ put

```math
L_f(x)=((n+1)x-H)f(n)+(H-nx)f(n+1).
```

This continuous piecewise linear function gives the expected occupancy at integer moduli for $f(z)=1-(1-z/H)^t$ and the pair probability for $f(z)=(z/H)^2$, by counting classes of sizes $n$ and $n+1$. The latter slope is $-n(n+1)/H^2$. For the occupancy function the slope is

```math
(n+1)f(n)-nf(n+1)=-n(n+1) f''(\xi)/2
```

for some $\xi\in(0,n+1)$, by the divided difference formula at $0,n,n+1$ and $f(0)=0$. Since $(n+1)/H\le2/q$, this slope is $\binom t2 n(n+1)H^{-2}(1+O(t/q))$. Integrating over the pieces proves (2).

## 4. Joint exponential moments with shared draws

Write $R_m(t)=t-K_m(t)$ for the number of repeats, and $\bar R_m=R_m(t)-\mathbb E R_m(t)$. Suppose $q<d\le H$ and $q,d$ are coprime. A pair agrees modulo both with probability $c_{qd}$. For $w=|\lambda|+|\nu|\le M$ with $M$ fixed and $t\le2N$,

```math
\begin{aligned}
\log\mathbb E e^{\lambda\bar R_q+\nu\bar R_d}
=\binom t2\big[&
 c_q(e^\lambda-1-\lambda)+c_d(e^\nu-1-\nu)\\
 &+c_{qd}(e^\lambda-1)(e^\nu-1)\big]
 +O_M(w^2t^3/q^2). \tag{3}
\end{aligned}
```

The factor $w^2$ in the error is important as the parameters tend to zero. [`joint_mgf`](JointMoment.lean) bounds the absolute error by $128 e^{3w}w^2t^3/q^2$ for every nonnegative integer $t$ and all real parameters. The [Lean proof guide](JOINT.md) uses a covariance bound obtained by averaging one draw at a time. The argument below gives a second derivation via coupling.

**Proof.** Put $Z_j=\mathbb E\exp(\lambda R_q(j)+\nu R_d(j))$. Give each word of $j$ draws probability proportional to its original probability times this exponential. Denote the resulting expectation by $\mathbb E_*$, with the length understood. For a fixed word, $F_m$ is the probability that a fresh uniform draw hits an occupied class modulo $m$. Let $F_b$ denote the probability of hitting both sets of occupied classes, possibly via different earlier draws. With $a=e^\lambda-1$ and $b=e^\nu-1$, the exact recursion is

```math
Z_{j+1}/Z_j=1+a\mathbb E_* F_q+b\mathbb E_* F_d+ab\mathbb E_* F_b.
```

For all three functions we have

```math
|\mathbb E_* F-\mathbb E F|=O_M(w j^2/q^2).
```

To prove this, condition on every letter except one under the tilted law. The remaining letter has uniform weight multiplied, before normalization, by $\exp(\lambda I_q+\nu I_d)$, where $I_m$ indicates matching one of the other letters modulo $m$. This follows by deleting the letter and adding it back last. The factor differs from 1 by $O_M(w)$ only on a set of uniform mass at most $4j/q$, because a class has mass at most $2/q$. The normalizer is at least $e^{-M}$. Hence the total variation distance to uniform is $O_M(wj/q)$. The bound survives conditioning on just the preceding letters by averaging. Couple the word sequentially to independent uniform letters, using maximal coupling at each step. The expected number of mismatches is $O_M(w j^2/q)$. Replacing one letter changes each $F$ by at most $8/q$ since only the old and new classes in the two moduli can matter. This proves the estimate.

Under the original law,

```math
\mathbb E F_m=j c_m+O(j^2/q^2),\qquad
\mathbb E F_b=j c_{qd}+O(j^2/q^2).
```

Indeed, conditional on the fresh draw, two distinct earlier letters meeting prescribed matches have probability at most $4/q^2$. Apply the first two inclusion-exclusion bounds to the union of matches via a single index. For $F_b$ also bound all matches via two different indices by the sum of their probabilities.

All $F$ are $O(j/q)$ pointwise. Expanding the logarithm of the recursion thus costs $O_M(w^2j^2/q^2)$, uniformly since $j/q=o(1)$. Replacing tilted by ordinary expectations costs the same. For centering, subtract **exactly** $\lambda\mathbb E F_q+\nu\mathbb E F_d$ at this step. The coefficients left on the three expectations are $a-\lambda,b-\nu,ab$, all $O_M(w^2)$. Substituting the preceding estimates and summing over $0\le j<t$ proves (3). For centered occupancies, negate both parameters.

## 5. Upper bound for the delay

Fix $N\le t\le2N$. If $q$ passes but a later full-quota prime $d\ge p$ fails, then $K_q(t)>K_d(t)$. We need only consider $d\le H$ because for larger moduli the count equals the number of distinct integers, which is at least $K_q(t)$.

**One competitor.** The [Lean proof](SINGLE.md) uses $\theta=\log(1+\delta/2)$ in the exponential Markov bound for $K_q-K_d$. By (1), (2), (3) and the exact interval collision formula, [`single_competitor`](SingleCompetitor.lean) gives

```math
\Pr(K_q(t)\ge N>K_d(t))\le\exp(-R_\beta G),\qquad
R_\beta=\beta-\frac\delta2-\frac{\beta}{N}-(2+256e^{3\delta})\frac Nq.
```

Take $\beta=1/16$ for any $H\ge d$. If both $q$ and $p$ divide $H$, in particular at $H=pq$, [`single_multiple`](SingleCompetitor.lean) gives $\beta=1/8$. Since $N/q\le\delta/2\to0$, we have $R_\beta=\beta-o(1)$ uniformly. [`eventual_single`](SingleCompetitor.lean) proves the resulting bound for every fixed positive error and all sufficiently large indices.

**Summing competitors and times.** The identity

```math
D_N(H)=\sum_{t\ge N}\Pr(T_q\le t<T)
```

follows by counting integer times and taking expectations. The [Lean proof](SUM.md) splits the full-quota competitors at $2q$. Set $F=2N^2/(3\cdot10^{10}q)$ and $r_{\ast}=\min\{R_\beta G,F\}$. The hypotheses of [`prime_envelope`](DelayEnvelope.lean) hold eventually since $\log N=o(G)$ and $\delta\to0$.

* For $p\le d<2q$, apply the single-competitor estimate. There are at most $2q\le2N^2$ candidates under the finite hypotheses. Thus the total at a fixed time is at most $2N^2e^{-r_{\ast}}$.
* For all $d\ge2q$ together, [`after_bound`](LagExp.lean) with cutoff $2q$ gives $258N^2e^{-F}$. This avoids any factor depending on the length $H$.
* Smaller-quota failures at time $N$ contribute at most $259N^2e^{-F}$ by [`small_exp`](ExpBlocks.lean), and their probability decreases with time.

Sum these bounds from $N$ through $2N-1$. The contribution is at most $519N^3e^{-r_{\ast}}$. The independent-block estimate [`scaled_late`](ExpUpper.lean) bounds the remaining sum from time $2N$ onward by $2068N^3e^{-F}$. Therefore

```math
D_N(H)\le 2587N^3e^{-r_{\ast}}.
```

Since $F/G\to\infty$, $R_\beta\to\beta$ and $\log(2587N^3)=o(G)$, [`close_upper`](CloseUpper.lean) gives $D_N\le\exp(-(1/16-o(1))G)$ and $D_N(pq)\le\exp(-(1/8-o(1))G)$.

## 6. Matching lower bounds at two lengths

Use $H=2q$ or $H=pq$. The following time and threshold estimates are proved in [`crossing_spec`](Observation.lean) and [`two_lengths`](CenteredThresholds.lean). Both intervals contain at least $p$ integers eventually. Choose the least integer $t$ at which $(\mu_q(t)+\mu_p(t))/2\ge N$. This average increases by at most one at each step. For $t\le2N$ the expected loss $t-\mu_m(t)$ is at most $\binom t2 c_m=O(S)$ for $m=q,p$, by counting equal pairs. Thus $t=N+O(S)$, the average is in $[N,N+1]$ and $t/N\to1$.

Write $h=1/8$ at $H=2q$ and $h=1/4$ at $H=pq$. From (2) and the values of $A-B$ above,

```math
\frac{N-\mu_q(t)}{\delta S}\to h,\qquad
\frac{N-\mu_p(t)}{\delta S}\to-h .
```

Here $\delta S\to\infty$, so the integer overshoot vanishes on this scale. Set

```math
Y=\frac{(K_q(t)-\mu_q(t),K_p(t)-\mu_p(t))}{\delta S},\qquad
L_N(z)=G^{-1}\log\mathbb E e^{G z\cdot Y}.
```

For any fixed $z=(a,b)$, insert $(\lambda,\nu)=(-\delta a,-\delta b)$ into (3). At $H=2q$, the triple $q(c_q,c_p,c_{qp})$ equals $(1,1-\delta/2,1/2)$. At $H=pq$ it is $(1,1/r,1/p)$. The error in (3) divided by $G$ is $O_z(N/q)=o(1)$, and the cubic remainders are $O_z(\delta)$. We obtain the following limits.

| Length | $\Lambda(a,b)=\lim L_N(a,b)$ | $\nabla\Lambda(a,-a)$ | $z\cdot\nabla\Lambda(z)-\Lambda(z)$ at $z=(a,-a)$ |
| --- | --- | --- | --- |
| $2q$ | $(a^2+ab+b^2)/4$ | $(a/4,-a/4)$ | $a^2/4$ |
| $pq$ | $(a^2+b^2)/4$ | $(a/2,-a/2)$ | $a^2/2$ |

Fix $a>1/2$, take $z=(a,-a)$ and $y=\nabla\Lambda(z)$. Then $y_1>h$ and $y_2<-h$. A sufficiently small fixed box $E_\epsilon$ given by $\|Y-y\|_\infty<\epsilon$ therefore implies $K_q(t)\ge N>K_p(t)$ for all sufficiently large $N$.

The [Lean box estimate](CenteredThresholds.lean) gives $D_N(H)\ge\Pr(E_\epsilon)$ under this strict margin. To estimate that probability, change the law by the density $\exp(G(z\cdot Y-L_N(z)))$. Under this new law $E_\epsilon$ has probability tending to one. Indeed for each signed coordinate vector $e$, the upper limit of $G^{-1}$ times the log probability of $e\cdot(Y-y)\ge\epsilon$ is bounded for any fixed $s>0$ by

```math
\Lambda(z+se)-\Lambda(z)-s(e\cdot y+\epsilon).
```

This follows from exponential Markov under the new law. Taking $s=\epsilon$ gives $-3\epsilon^2/4$ for each of the four sides. The [Lean proof](TiltBox.lean) works directly with unnormalized weights. It shows that eventually each side contributes at most one sixth of the total weight, leaving at least one third inside the box. This fixed fraction suffices since $G\to\infty$.

Changing back on the box gives

```math
\liminf \frac{\log D_N(H)}{G}
\ge \liminf \frac{\log\Pr(E_\epsilon)}{G}
\ge \Lambda(z)-z\cdot y-2a\epsilon,
```

since one lag event contributes at least its probability to the expectation. First send $\epsilon$ to zero and then $a$ down to $1/2$. The table gives the matching bounds $-1/16$ and $-1/8$. Finally $D_N\ge D_N(2q)$, completing the proof.

## Verification and next step

Run `lake env bash verify.sh` from this directory after the [project setup](README.md). The seven `Delay.Profile` checks cover the interval inequalities, evaluations and limits. The ten [joint moment checks](joint-verification.log) cover the covariance bound through `joint_mgf`. The 14 [mean gap checks](relative-verification.log) include `relative_mean_gap` and `alternating_series`. The 17 [single-competitor checks](single-verification.log) include `eventual_single`. The 28 [summation checks](sum-verification.log) include `close_upper` and `close_liminf`. The 27 [observation-time checks](observation-verification.log) include `two_lengths` and `box_delay`. The earlier finite exponential bounds are proved separately in [DecayRate.lean](DecayRate.lean).

The separate command `python3 -B scan/profile_check.py` checks the interval formulas on 3,023 triples $(q,d,H)$ including coprime composite examples. It also checks the recursion for six small examples by enumerating all words through length four, using exponential weights $2$ and $1/3$. These checks use exact arithmetic. They do not test the asymptotic error estimates.

The [21 additional checks](limits-verification.log) include [`joint_limits`](MomentLimits.lean), [`box_lower` and `delay_lower`](BoxLower.lean) and [`exact_rates`](ExactRates.lean). See the [442 finite crossing calculations](scan/observation.csv) for examples of the centered thresholds. One remaining question is whether the two prime conditions in Section 1 hold along an infinite sequence.
