# Exact exponential rates for the extra waiting time

[Lean theorem](ExactRates.lean) · [Full argument](LEADING.md) · [Verification log](limits-verification.log)

Let $N=2^k$ and let $q<p$ be the smallest two primes congruent to $1$ modulo $2N$. Draw independently with replacement from an interval of $H$ consecutive integers. Write $D_N(H)$ for the expected number of extra draws between passing the test at $q$ and passing [all prime tests](README.md#model). Put $D_N=\sup_{H\ge N} D_N(H)$ over integers.

**Conditional theorem.** Take any sequence of exponents tending to infinity for which

```math
\delta=p/q-1\longrightarrow 0,\qquad
G=\frac{N^2\min(p-q,q)^2}{q^3},\qquad
\frac{\log N}{G}\longrightarrow 0.
```

Then [`Delay.Observation.exact_rates`](ExactRates.lean) proves

```math
\lim\frac{-\log D_N}{G}
=\lim\frac{-\log D_N(2q)}{G}
=\frac{1}{16},\qquad
\lim\frac{-\log D_N(pq)}{G}=\frac{1}{8}.
```

At $2q$ the delay therefore matches the worst case on the logarithmic scale. At $pq$ the leading exponent is twice as large, so the expected delay is exponentially smaller. This leaves the exact maximizing length and the prefactors undetermined. Whether such an infinite sequence exists remains open here.

The [classification of optimal lengths](LENGTHS.md) extends this result. An integer length function attains the same leading rate as $2q$ exactly when $H/q\to2$ and $\max(H-2q,0)/(p-q)\to0$ under the same hypotheses.

The [long-interval theorem](LONG.md) extends the rate at $pq$ to every sequence with $H/q\to\infty$ under the same assumptions on $k$, $p$ and $q$.

## How the lower bounds work

The [upper bounds](SUM.md) control every prime and every time. For a lower bound, one time suffices. At the [first time](OBSERVATION.md) $t$ when the average expected occupancy at $q$ and $p$ reaches $N$, let $K_m$ count occupied classes modulo $m$ and set

```math
Y=\frac{K_q-\mathbb E K_q}{\delta N^2/q},\qquad
V=\frac{K_p-\mathbb E K_p}{\delta N^2/q}.
```

Use $u=1/4$ at $2q$ and $u=1/2$ at $pq$. The normalized thresholds for passing tend to $u/2$ and $-u/2$. For any fixed $x,y$ the [joint log-moment limit](MomentLimits.lean) is

```math
M(x,y)=\mathbb E\exp(G(xY+yV)),\qquad
\frac{\log M(x,y)}G\longrightarrow
\Lambda_u(x,y)=\frac{(x+y)^2}{4}-uxy .
```

The difference between the two lengths comes from simultaneous collisions. At $2q$ two independent draws agree modulo both primes with probability $1/(2q)$. At $pq$ the probability is $1/(pq)$. After multiplication by $q$, only the first contribution survives in the limit. [MomentInputs](MomentInputs.lean) evaluates those probabilities and [ScaledMoment](ScaledMoment.lean) bounds the approximation error.

Choose $b>1/2$ and a radius $s$ with $0<s<ub-u/2$. The event

```math
B=\{|Y-ub|<s,\ |V+ub|<s\}
```

eventually forces $K_q\ge N>K_p$, so $D_N(H)\ge\Pr(B)$. To estimate its probability, [TiltBox](TiltBox.lean) weights outcomes by $\exp(Gb(Y-V))$. For example, on the side $Y\ge ub+s$ the weighted contribution is bounded by $e^{-Gs(ub+s)}M(b+s,-b)$. Relative to the total weight $M(b,-b)$, its limiting log bound divided by $G$ is

```math
\Lambda_u(b+s,-b)-s(ub+s)-\Lambda_u(b,-b)=-3s^2/4.
```

The other three sides give the same strictly negative number. Eventually each side contributes at most a sixth of the total weight. Thus at least a third remains in the box, where the weight is at most $\exp(2Gb(ub+s))$. This gives

```math
\Pr(B)\ge \frac{M(b,-b)}{3}\exp(-2Gb(ub+s)).
```

Since $\Lambda_u(b,-b)=ub^2$, [BoxLower](BoxLower.lean) obtains $\Pr(B)\ge e^{-cG}$ eventually for any $c>ub^2+2bs$. Taking $b=1/2+x$ and $s=ux/2$ with $x>0$ small gives $c=u/4+\varepsilon$ for every fixed $\varepsilon>0$. The [final comparison](ExactRates.lean) uses $D_N(2q)\le D_N$ and the earlier upper bounds. Its two-sided bounds also justify taking logarithms.

## Verification and scope

Follow the [project setup](README.md#reproduce) to run `lake env bash verify.sh`. The [recorded run](limits-verification.log) rebuilt six modules against the compiled dependencies with warnings treated as errors. It checked 21 fresh axiom reports alongside 197 saved reports for the unchanged modules. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`. The sequence conditions are explicit hypotheses. Independent review and research priority remain separate questions.
