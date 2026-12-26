# How small must the first prime be to force vanishing delay?

[Finite bound](Vanishing.lean) · [Consequences for the exponent](PrimeScale.lean) · [Lean verification](threshold-verification.log) · [Finite check](scan/barrier-results.txt)

For powers of two, I found no unconditional least-prime estimate that decides the optimal exponent question. The following implications identify where improvements would matter. They also give a finite bound for the expected delay at individual exponents.

## Model and theorem

Put $N=2^k$ with $k\ge1$. Let $q<p$ be the first two primes congruent to $1$ modulo $2N$. Draw independently with replacement from an interval of $H\ge N$ consecutive integers. Require one distinct residue at $2$ and $N/\operatorname{ord}_{2N}(m)$ distinct residues at each odd prime $m$. Let $T_q$ be the first draw count at which $q$ has collected $N$ distinct residues and $T$ the first count at which all primes pass. Define

```math
D_N=\sup_{H\ge N}\mathbb E_H[T-T_q],\qquad
U_k=\frac{q^3\log N}{N^4}.
```

All logarithms are natural. For every $N\ge 10^{25}$ in this family, [`Delay.prime_fast`](Vanishing.lean) gives

```math
U_k\le\frac{1}{2\cdot10^{10}}
\quad\Longrightarrow\quad
D_N\le\frac{10^{50}}{N}.
```

Only the first prime enters the hypothesis. The numerical constants are sufficient and have not been optimized. The proof has three consequences.

1. If $U_k$ is eventually bounded by **any** fixed constant, [`saving_from_scale`](PrimeScale.lean) gives some $b<1/3$ and $C>0$ with $D_N\le CN^b$ eventually.
2. If $U_k$ is eventually at most $1/(2\cdot10^{10})$, [`first_prime_vanishing`](Vanishing.lean) gives $D_N\to0$. In particular $q=o(N^{4/3}/(\log N)^{1/3})$ suffices.
3. The conjectured upper bound $q\le 3N\log(2N)\log N$ eventually implies $D_N\to0$ by [`fiori_vanishing`](PrimeScale.lean). The prime estimate is an explicit hypothesis. No conjecture has been added as an axiom.

## Why the logarithm enters

Write $y=q/N^{4/3}$ and $R=(p-q)/(2N)$. The [previous theorem](Arithmetic.lean) equates optimality of the exponent $1/3$ with arbitrarily large $k$ satisfying $|\log y|+R^2/y^3<\varepsilon\log N$ for every $\varepsilon>0$. The progression spacing gives $R\ge1$. Thus each such witness has

```math
U_k=y^3\log N>R^2/\varepsilon\ge1/\varepsilon.
```

This proves the one-prime obstruction [`necessary_scale`](PrimeScale.lean). In particular, optimality requires $q/(N^{4/3}/(\log N)^{1/3})$ to be unbounded. This is only a necessary condition. The actual gap and the upper size of $q$ still matter.

## Proof of the stronger finite bound

Write $K_d(t)$ for the number of occupied classes modulo $d$ and $\mu_d(t)$ for its mean. Suppose $N\le t\le 2N$. Set $b=N^3/(6400q^2)$.

* The earlier separation estimate gives $\mu_{q+2N}(t)-\mu_q(t)\ge2b$ when $q+2N\le H$. Every later competing modulus at most $H$ has at least this mean. If $q+2N>H$, no later full-quota test can delay completion after $q$ passes.
* [Barrier.lean](Barrier.lean) uses the exponential estimate [`gap_tail`](GapTail.lean) with comparison modulus $q+2N$. For $q\le d\le H$, a deviation $|K_d(t)-\mu_d(t)|\ge b$ has probability at most $2\exp(-4N^4/(10^{10}q^3))\le 2/N^8$. The hypothesis also implies $b\ge1$.
* If $N-\mu_q(t)\ge b$, passing at $q$ requires this deviation. Otherwise, failure at a later full-quota modulus requires it. In the latter case $\mu_{q+2N}(t)>N+b$ forces $t\ge N+2$ because the mean cannot exceed $t$. This allows the existing bound for moduli above $N^4$ to apply even at the start of the waiting period.
* [FastLag.lean](FastLag.lean) sums over the at most $N^4$ smaller competing moduli and adds the bounds for large moduli and lower quotas. It gives $\Pr(T_q\le t<T)\le(C_0+1026)/N^2$ where $C_0$ is `blockC` in [Blocks.lean](Blocks.lean).
* [Vanishing.lean](Vanishing.lean) sums over the first $N$ possible waiting times. From $2N$ onwards, the independent-block estimate contributes at most $8C_0/N$. Since $9C_0+1026\le10^{50}$, this proves the uniform bound.

## What the literature supplies

Here the modulus is $m=2N=2^{k+1}$, its squarefree kernel is 2, and $\varphi(m)=N$. These comparisons are a reading of the cited results. Lean checks the implications for the delay model separately.

| Result | Implication for this family |
|---|---|
| [Thorner and Zaman, Section 3.1, Corollary 3.1 and (3.2)](https://arxiv.org/pdf/2108.10878v2#page=7) | Unconditionally, for every fixed $\delta>0$, the first two primes are at most $N^{12/5+\delta}$ for all sufficiently large $k$. This range is too large to bound $U_k$. |
| [Carneiro, Milinovich, Quesada-Herrera and Ramos, Theorem 3](https://arxiv.org/abs/2404.08380) | Under GRH, the cited upper estimate is of order $N^2\log^2(2N)$. Even its improved leading constant leaves the exponent above $4/3$. |
| [Kandhil, Languasco and Moree, Theorem 5](https://arxiv.org/abs/2607.14515) | The preprint assumes GRH **and** its pair-correlation Hypothesis 2. Its bound $q\ll N\exp(B(\log(2N))^A)$ with $A<1$ implies $q\le N^{1+o(1)}$, hence $U_k\to0$ and $D_N\to0$. This conclusion requires the extra hypothesis. |
| [Fiori, Conjecture 9](https://arxiv.org/abs/2404.02329) | The upper side for residue 1 alone gives the hypothesis of `fiori_vanishing`. The conjecture concerns the maximum over reduced residues. Its lower side gives no lower bound for residue 1 individually. |

For the first row, take $x=N^{12/5+\delta}$ and $h=x/2$ in (3.2). The fixed kernel removes the exceptional zero for sufficiently large $m$. Since $(12/5+\delta)(5/12)>1$, one can choose a small positive $\eta$ with $h/N\ge x^{7/12+\eta}$ eventually. The weighted prime count in $(x/2,x]$ is asymptotic to $x/(2N)$, which exceeds $2\log x$ eventually. This gives at least two primes. This is one applicable unconditional estimate, with no claim that the exponent is the best published one.

Two cautions matter. A result for almost all moduli may exclude every power of two. Also [Banks and Shparlinski, Theorem 3.5 in the arXiv version](https://arxiv.org/pdf/1605.07553v2#page=7) explicitly fixes an odd prime. I have not used that statement for powers of two.

## Finite check

[The independent witness check](scan/barrier_check.py) uses the [existing prime table](scan/primes.csv). For each $84\le k\le512$ it proves primality of a candidate $P=1+2Nj$ by verifying $1<P<(2N)^2$ and $a^{(P-1)/2}\equiv-1\pmod P$. The order modulo every prime divisor of $P$ must be divisible by the full power of two dividing $P-1$, so every such divisor exceeds $\sqrt P$. Therefore $P$ is prime. Its minimality is unnecessary because $q\le P$.

Using $\log N<k$, the script compares $2\cdot10^{10}P^3k$ with $N^4$ by integer arithmetic. All 429 cases pass. The largest upper ratio is about $2.315\cdot10^{-7}$ at $k=85$. At $k=512$ the resulting bound on $D_N$ is about $7.46\cdot10^{-105}$ draws. This is a theoretical upper bound. These computations are separate from the Lean proof and establish no infinite pattern.

## Reproduce

The package includes the 48 source modules from [the previous project](https://github.com/ngzhengyu9797/lean-integer-shifts/tree/d1838a976d4b0f331ff1f3d18a94ff495526969d/prime_exponent) and four additional modules. With Elan, Bash and Python 3 available, run

```sh
sha256sum -c SHA256SUMS
python3 scan/barrier_check.py
lake update
lake exe cache get
lake env bash verify.sh
```

The [base log](verification.log) records the previous 48-module build. The [extension log](threshold-verification.log) records a fresh compilation of the four added modules against those project objects with Lean 4.27.0, warnings treated as errors and the installed Mathlib dependencies. The installation used MoteMath precompiled modules and locally built dependencies. The original two stages check 73 axiom reports. The recorded runs used the installed dependencies without a fresh Lake download or a Mathlib source rebuild.
