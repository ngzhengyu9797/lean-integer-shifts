# How the delay changes beyond the second prime

Let $N=2^k$ and let $q<p$ be the first two primes congruent to $1$ modulo $2N$. Draw independently and uniformly with replacement from $0,\ldots,H-1$. In the [shared-draw model](README.md#model), $D_N(H)$ is the expected number of additional draws after passing the test at $q$ until all prime tests pass. Write

```math
H=p+r,\qquad d=p-q,\qquad W=d(N/q)^2,\qquad G=N^2\min(d,q)^2/q^3.
```

Throughout, take positive integer offsets $r$ and a sequence satisfying the [existing assumptions](CrossingLimit.lean)

```math
k\to\infty,\qquad p/q\to1,\qquad \log N=o(G).
```

Whether such an infinite prime sequence exists remains open here.

**Lean-verified result.** For every positive offset sequence with $r=o(d)$, [`subgap_explicit`](TransitionRate.lean) proves

```math
\boxed{\displaystyle\frac{-\log D_N(p+r)}{W}\longrightarrow 1.}
```

This includes every fixed positive integer, growing offsets such as $\lfloor\sqrt d\rfloor$, and oscillating offsets satisfying the same condition. The earlier [jump at $p$](BOUNDARY.md) explains why $r=0$ is excluded.

**Lean-verified transition.** [`square_root_law`](RootRate.lean) gives a single expression for the entire range $1\le r\le 2q-p$.

```math
-\log D_N(p+r)\sim \frac{N^2}{(p+r)^2}\left(\sqrt{d+r}-\sqrt r\right)^2.
```

In particular, [`offset_limit`](RootRate.lean) proves that if $r/d\to c$ with $0\le c<\infty$, the coefficient relative to $W$ tends to

```math
f(c)=\left(\sqrt{1+c}-\sqrt c\right)^2
=\frac{1}{(\sqrt{1+c}+\sqrt c)^2}.
```

![Analytic coefficient as a function of the offset in prime gaps](transition.svg)

The chart evaluates the formula. The point at zero is the limit through positive offsets. For $c=1/8$ the coefficient is $1/2$, and for $c=1$ it is $3-2\sqrt2$. If $d=o(r)$ and $r=o(q)$, the formula becomes $N^2d^2/(4q^2r)$. A [pair-count version](#one-formula-for-all-longer-intervals) also covers $H>2q$.

## The small-offset proof

The proof uses the actual dependence between prime tests. If $H\le2m$, every residue class modulo $m$ occurs at most twice. For a set $S$ of seen integers, let $X_m$ count pairs $\{i,i+m\}$ contained in $S$. Then [`residue_count`](TransitionCount.lean) gives $K_m=|S|-X_m$, where $K_m$ counts the occupied residues. When $q$ passes and a full-quota competitor $m\ge p$ fails, $X_m>X_q$ and $N\le|S|\le2N$.

**Upper bound for the delay.** On this cardinality range weight the observed set by $\exp(b(X_m-X_q))$ with fixed $b\ge0$. Give it weight zero elsewhere. For $2(H-q)\le q$ the [weighted exchanges](TransitionSwap.lean) and [moment calculation](TransitionMoment.lean) work in two stages.

1. Insert the negative weights for the $q$ pairs. For each new pair, moving a selected value to a fresh endpoint cannot create any earlier pair. Applying the exchange twice gives a lower bound $\ell^2$ for the weighted fraction containing both endpoints, where $\ell=(N-2)/H$.
2. Insert the positive weights for the competitor. Moving an endpoint of its next pair into the unused middle interval $[H-q,q)$ cannot destroy a previous competitor pair or create a $q$ pair. There are at least $q/2$ middle values. The fraction for both endpoints is at most $(4N/q)^2$.

The [single-time bound](TransitionLocal.lean) is therefore $e^{-B}$ with

```math
B=(H-q)(1-e^{-b})\ell^2-(H-p)(e^b-1)(4N/q)^2.
```

[Summing over tests and times](SUM.md) costs at most a polynomial factor once the distant-prime exponent dominates $B$. For fixed $b$, $B/W\to 1-e^{-b}$ when $r/d\to0$. Also $\log N=o(W)$, and the distant-prime exponent divided by $W$ diverges. Taking $b$ arbitrarily large gives the lower limit of at least one for the normalized negative logarithm.

**Lower bound for the delay.** Put $j=H-q-1$ and $v=N/(q-j-1)$. For $N\ge10^{25}$, $8N+j+1\le q$ and $H>p$, the [swapped endpoint event](TransitionWitness.lean) gives

```math
D_N(H)\ge\frac{\ell^2}{4}(1-v^2)^{j-1}.
```

Start from the [endpoint argument](ENDPOINT.md) with $0$ and $H-1$ present. Require $p-q$ to be absent as well. Swap the values $H-1$ and $p$ throughout the draws. Uniform sampling is preserved, $q$ still has $N$ distinct residues, and $0,p$ agree modulo $p$. For $r=o(d)$, $j/d\to1$ and $v/(N/q)\to1$. The [scale calculations](TransitionScale.lean) and [logarithmic bounds](TransitionLimits.lean) make the contribution of the prefactor negligible and give the other limit.

## The square-root transition

The proof below explains the method. The formal proof uses explicit finite bounds, with slightly different constants and a direct comparison of exponential weights. In particular, the argument does not assume independent outcomes for the two primes.

| Step | Formal proof |
| --- | --- |
| Convert between uniform draws, fixed-size subsets and independent selection | [RootUniform](RootUniform.lean), [RootBinomial](RootBinomial.lean) |
| Control pairs sharing an endpoint and bound every competitor | [RootMoment](RootMoment.lean), [RootUpper](RootUpper.lean) |
| Obtain a strict advantage for the second prime in the number of completed pairs | [RootTilt](RootTilt.lean) |
| Fill the remaining quota using the independent middle interval | [RootQuota](RootQuota.lean), [RootFill](RootFill.lean), [RootFinite](RootFinite.lean) |
| Bound the logarithm and remove restrictions on the offset when $H/q\to1$ | [RootLogs](RootLogs.lean), [RootBounded](RootBounded.lean), [RootNear](RootNear.lean) |
| Combine all interval lengths | [RootPairs](RootPairs.lean), [RootRatios](RootRatios.lean), [RootGlobal](RootGlobal.lean) |

### Switching from draws to subsets

First suppose $r=o(q)$. Put $A=H-q=d+r$ and $B=H-p=r$. Then $A=o(q)$, and eventually $H<2q$. Set

```math
J_0=(N/H)^2(\sqrt A-\sqrt B)^2
=\frac{N^2d^2}{H^2(\sqrt A+\sqrt B)^2}.
```

Here $N/q\to0$ since $2N\le d=o(q)$. We have $G=o(J_0)$ by $A=o(q)$, and $J_0\le (N/H)^2A=o(N)$. Moreover $q\le N^2$ eventually since $G\le N^2/q$ tends to infinity. Thus $\log H=o(J_0)$.

The first $n$ distinct values form a uniform $n$-subset by permutation symmetry. Its mean holding time before the next new integer is $H/(H-n)$, independently of the subset. Consequently the expected total time of any lag event is the sum of its uniform-subset probabilities times these factors over $n<H$. At $n=H$ all tests pass. The following three consequences will be used.

- A full-quota lag has $N\le n<2N$, so each holding factor is at most two eventually.
- The full delay dominates the probability of a lag under **independent selection** of each integer with any common probability $x$. Conditional on its size this random set is uniform, and each mixing weight is at most one.
- For an upper bound at fixed size $n$, choose $x=n/H$. The binomial mass at its mode $n$ is at least $1/(H+1)$, so conditioning costs at most $H+1$.

### Upper bound for every competitor

Use independent selection with $x=n/H$. A possible full-quota competitor $m$ has $p\le m<H$. Write $X=X_q$, $Y=X_m$, $Z=Y-X$, and $C=H-m\le B$. Each family consists of disjoint pairs. Different families may share vertices.

For $z=e^t\ge1$, start by weighting by $z^{-X}$. Its expectation is $(1-x^2(1-1/z))^A$. Next multiply by $z$ for each completed $m$ pair, one pair at a time. Under the current normalized weights, conditional on all other vertices, the two fresh endpoints are independent. Each touches at most one negative edge and no earlier positive edge. They cannot form a negative edge with each other because $m\ne q$. Each conditional inclusion probability is at most $x$. Thus

```math
\mathbb E_x e^{tZ}
\le (1-x^2(1-1/z))^A(1+x^2(z-1))^C
\le \exp\{x^2[A(1/z-1)+B(z-1)]\}.
```

Choosing $z=\sqrt{A/B}$ gives an upper bound $e^{-J_0}$ on $\Pr_x(Z>0)$ since $x\ge N/H$. [`best_tilt`](TransitionRate.lean) verifies the scalar optimization. The number of sizes, moduli and the conditioning losses are polynomial in $H$. Smaller quotas contribute at most $\exp(-N/(3\cdot10^{10}))$ in total by [`small_cost`](EndpointBounds.lean) and [the block sum](Blocks.lean) starting at time $N$. Thus $D_N(H)\le \exp(-(1-o(1))J_0)$.

### A matching lower bound when r is comparable to or larger than d

Take $m=p$ so $C=B$. It suffices to treat $B/A\ge c_0>0$ along a subsequence. When $B/A\to0$, the [small-offset result](TransitionRate.lean) applies and $J_0\sim W$. Any sequence has a subsequence on which $B/A$ converges.

Choose $x$ to solve $Hx-Ax^2=N$. The left side is at most $N$ at $N/H$ and at least $N$ at $2N/H$ eventually. Take the root in that interval. Then $x\sim N/H$. Define

```math
t_0=\tfrac12\log(A/B),\qquad J=x^2(\sqrt A-\sqrt B)^2\sim J_0,
```
```math
F(t)=\log\mathbb E_x e^{tZ},\qquad
F_0(t)=x^2[A(e^{-t}-1)+B(e^t-1)].
```

Uniformly on $0\le t\le2t_0$,

```math
F(t)=F_0(t)+O(Ax^3t^2).
```

To see the lower estimate, revisit a fresh positive pair in the preceding product. Each endpoint with a selected negative neighbor has conditional inclusion probability $xe^{-t}/(1-x+xe^{-t})\ge x(1-t)$. Without that neighbor it has probability $x$. Each neighbor has marginal inclusion probability at most $xe^t$, by conditioning on all other vertices and using that at most one earlier positive edge touches it. The probability for both endpoints, averaged over the remaining vertices, is therefore at least $x^2(1-2txe^t)$, using $e^{-t}\ge1-t$ for one neighbor and $e^{-2t}\ge1-2t$ for two. This costs $O(x^3t^2)$ per positive edge since $t_0$ is bounded. The logarithms of the product factors differ from their linear terms by $O(x^4t^2)$ each. Together with the upper estimate this proves the expansion, with constants depending only on $c_0$.

Crucially, this error is $o(J)$ even when $t_0\to0$, since $J=Ax^2(1-e^{-t_0})^2\asymp Ax^2t_0^2$. Fix $0<\varepsilon<1/2$, set $t_1=(1+\varepsilon)t_0$, $t_2=(1+2\varepsilon)t_0$ and tilt by $e^{t_1 Z-F(t_1)}$. The identity

```math
F_0(t_0+s)=-J+2x^2\sqrt{AB}(\cosh s-1)
```

gives $F(t_1)-F(t_0)\ge c\varepsilon^2J$ and $F(t_2)-F(t_1)\le C\varepsilon^2J$ eventually, with positive constants depending only on $c_0$. Under the tilted law, exponential Markov bounds give

```math
\Pr_{t_1}(Z\le0)\le e^{F(t_0)-F(t_1)},\qquad
\Pr_{t_1}(Z>M)\le e^{F(t_2)-F(t_1)-(t_2-t_1)M}.
```

For $M=(C+1)\varepsilon J/t_0$ both vanish. Undoing the tilt on $0<Z\le M$ gives probability at least $\exp(-(1+O(\varepsilon)+o(1))J)$ under independent selection. Sending $\varepsilon$ to zero gives $\Pr_x(Z>0)\ge\exp(-(1+o(1))J)$.

### Making q pass at the same time

The sign of $Z$ alone does not put the quota between the two counts. There are $A$ disjoint $q$ pairs. Their $2A$ endpoints contain every $p$ pair, since the left endpoints lie below $B$ and the right endpoints lie in $[p,H)$. Let $U$ count occupied $q$ pairs, meaning pairs with at least one selected endpoint. The other $H-2A$ integers contribute an independent binomial count $V$.

```math
U\sim\operatorname{Bin}(A,2x-x^2),\qquad
V\sim\operatorname{Bin}(H-2A,x),\qquad
K_q=U+V,\qquad \mathbb E_x K_q=N.
```

Both $U$ and $Z$ depend only on the paired endpoints. Bernstein's inequality gives $\Pr(|U-\mathbb EU|>s)\le2e^{-3J}$ for $s=\sqrt{12AxJ}+2J$, since $\operatorname{Var}U\le2Ax$. Removing this tail leaves the same logarithmic lower bound for $Z>0$.

For each retained configuration, require $V=N-U$. This integer is within $s$ of its mean, which is asymptotic to $N$. We have $s^2/N=O(J A/H+J^2/N)=o(J)$, hence $s=o(N)$. The binomial point mass is at least $\exp(-O(s^2/N+\log H))=\exp(-o(J))$ uniformly. Indeed for $n=H-2A$, $v=N-U$, $y=v/n$, changing the Bernoulli parameter from $y$ to $x$ multiplies the mass at $v$ by $\exp(-nD(y\Vert x))$. The original mass at its mode is at least $1/(n+1)$ and $\log u\le u-1$ gives $D(y\Vert x)\le(y-x)^2/(x(1-x))$.

Now $K_q=N$ and $K_p=K_q-Z<N$. The independent-selection lower bound on the delay finishes the proof when $H/q\to1$.

## One formula for all longer intervals

Count the unordered pairs of different integers in the interval agreeing modulo $m$.

```math
C_m(H)=\sum_{j\ge1}(H-jm)_+
=h_m H-\frac{m h_m(h_m+1)}2,\qquad h_m=\left\lfloor\frac{H-1}{m}\right\rfloor.
```

[`pair_count_law`](RootGlobal.lean) applies to arbitrary sequences of integer lengths $H>p$. It allows repeated exponents and does not require $H/q$ to converge. The Lean definition [`pairs`](RootPairs.lean) uses $\lfloor H/m\rfloor$ in place of $h_m$. When $m$ divides $H$ this adds a zero term, and otherwise the two floors coincide. The result is

```math
\boxed{\displaystyle -\log D_N(H)\sim
\frac{N^2}{H^2}\left(\sqrt{C_q(H)}-\sqrt{C_p(H)}\right)^2.}
```

To check this synthesis, pass from any subsequence to one on which $w=H/q$ has a limit in $[1,\infty]$. If necessary pass to strictly increasing exponents so lengths are a function of $k$. For limit one, the two counts are exactly $H-q,H-p$, as above. Otherwise put $\delta=d/q$ and $A_m=qC_m(H)/H^2$. Dividing the proposed expression by $G$ gives

```math
\frac{((A_q-A_p)/\delta)^2}{(\sqrt{A_q}+\sqrt{A_p})^2}.
```

For a finite limit $u>1$, take $n<u\le n+1$, $T=n(n+1)/2$ and $Z_k=T+\min(\max((H-(n+1)q)/d,0),n+1)$. The [finite-ratio identities](RATIOS.md) give $(A_q-A_p)/\delta=Z_k/w^2$ eventually and $A_q,A_p\to(nu-T)/u^2$. The display therefore equals $Z_k^2/(4u^2(nu-T))+o(1)$, matching the established rate even for oscillating displacements. It stays bounded away from zero. For infinite limit, the [long-interval estimates](LONG.md) give $(A_q-A_p)/\delta\to1/2$ and $A_q,A_p\to1/2$, hence $1/8$. Every subsequence thus has a further subsequence with ratio tending to one.

## Verification and scope

The [pair-count verification log](root-verification.log) covers 23 modules rebuilt against compiled dependencies with warnings treated as errors. The combined audit checks 89 fresh reports and 417 saved reports for the 131 unchanged modules, including the [small-offset proof](transition-verification.log). See the [build commands](README.md#reproduce).

Run `python3 -B scan/transition_check.py` for 2,211 direct pair counts, 622 comparisons of occupation sums with independent selection and 1,212 checks of both moment bounds across 101 small two-modulus models. The [script](scan/transition_check.py) uses exact fractions. Adding `--plot` regenerates the analytic curve with Matplotlib and NumPy.

The [prefactor theorem](PREFACTOR.md) gives a relative estimate at $H=p+1$. Multiplicative prefactors for general lengths remain open. Neither research priority nor independent peer review has been established.
