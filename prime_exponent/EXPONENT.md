# Why the logarithmic criterion works

[The two criteria](README.md) · [Lean statements](Arithmetic.lean) · [Build record](verification.log)

Put $N=2^k$, $L=N^{1/3}$ and let $q<p$ be the first two primes congruent to $1$ modulo $2N$. Write $D_N$ for the supremum over integer lengths $H\ge N$ of the expected extra waiting time after the $q$ test passes. All primes see the same sequence of independent, uniformly distributed draws.

The two arithmetic quantities that matter are the size of the first prime and the separation of the two primes. Set

```math
y=q/L^4,\qquad R=(p-q)/(2N),\qquad A_k=|\log y|+R^2/y^3.
```

The identity in [`primePenalty_eq`](Arithmetic.lean) explains the squared gap. With $s=N/\sqrt q$ and $z=s(p-q)/q$,

```math
s^2=L^2/y,\qquad z^2=4R^2/y^3.
```

## 1. Small arithmetic cost forces large delay

Choose the interval length $H=pq$. The Chinese remainder theorem makes the residues modulo $q$ and $p$ independent in each draw. The other prime tests can only add to the wait. The [positive limsup proof](prime-equivalence.pdf) explains the remaining-time process. At draw $N$ let $X_N$ be the expected remaining time at $p$ minus that at $q$, given the observations to date. Its positive part has expectation at most $D_N$.

The key change in [`moderate_excess`](LogLower.lean) is to take $J=256(4z+2)$ and use the actual scale $s$. If $8J\le s$, exponential moments at $J/s$ and $2J/s$ yield

```math
s\le \mathbb E[(X_N)_+]\,J\exp(16J^2).
```

If $s<8J$, use $\log s\le\log(8J)$ directly. Both cases give the following inequality for $N\ge10^{25}$ by [`reward_lower`](LogDelay.lean), with an intentionally loose absolute constant $B=10^{14}$.

```math
\frac{\log N}{3}\le\log(1+D_N)+B(1+A_k).
```

Thus $A_k=o(\log N)$ along a subsequence forces the logarithmic growth rate to approach $1/3$ there. The [uniform upper bound](UPPER.md) rules out a larger limsup.

## 2. Large delay forces small arithmetic cost

Fix $x\ge0$ and test whether the mean delay can exceed a constant times $W=L\exp(-x)$. The earlier proof allocates a summable probability bound to each possible competing prime. For a prime $m>q$ whose event exceeds this allocation, the twelfth-moment argument locates $q$ and $m$ in a band of size $F$.

```math
L^4/F\le q\le FL^4,\qquad m-q\le FN.
```

[`band_polynomial`](BandGrowth.lean) proves that the band size at $\exp x$ is at most its value at $1$ times $\exp(49x)$. Thus $|\log y|$ is at most a constant plus $49x$.

For the second term of $A_k$, a polynomial bound on the gap alone would be too weak. [`gap_tail`](GapTail.lean) uses the moment generating function at parameter $(m-q)/(256000q)$. With $m-q\le q$ and the deviation forced by separation of the mean occupancies, the probability $P$ of the event satisfies

```math
P\exp\!\left(\frac{N^2(m-q)^2}{10^{10}q^3}\right)\le2.
```

Exceeding the allocation also gives $PF^4\ge1$ by [`test_budget`](Budget.lean). Combining the two estimates and using $p\le m$ bounds $4R^2/y^3$ by $10^{10}\log(2F^4)$. This is linear in $x$ up to absolute constants.

In detail, [`reward_split`](LogDelay.lean) uses the fixed constants $a=$ `offset` and $c=$ `baseCost`. For $N\ge10^{25}$ and $B(a+x)<(\log N)/3$, at least one of these alternatives holds.

```math
A_k\le B(a+x)
```

```math
\log(1+D_N)\le (\log N)/3-x+\log(1+c).
```

Choose $x=u\log N$ with $u>0$ sufficiently small. If the exponent has limsup $1/3$, the second alternative fails infinitely often. Taking $u$ as small as needed gives $A_k<\varepsilon\log N$ for arbitrarily large $k$ for each $\varepsilon>0$. See [`small_of_exponent`](Exponent.lean).

## 3. What optimality means for finite intervals

Suppose a bound $CN^b$ held uniformly over all $H\ge N$ for all sufficiently large $k$, with $b<1/3$ and $C>0$. Taking the supremum gives $\log(1+D_N)\le\log(1+C)+\max(b,0)\log N$, contradicting the optimal exponent. Conversely, a limsup below $1/3$ would allow an intermediate exponent to bound every interval eventually.

[`no_power_saving_iff`](Arithmetic.lean) formalizes this statement. The equivalence is unconditional. Deducing that smaller exponents actually fail still requires proving the arithmetic condition.
