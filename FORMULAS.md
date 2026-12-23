# Formulas for integer shifts

[Four-shift identity](#four-shift-identity) · [Density threshold](#density-threshold) · [Local factors](#local-factors) · [How the limit is proved](#how-the-limit-is-proved) · [Connecting the results](#connecting-the-results)

For a list $x=(x_1,\ldots,x_m)$, write $\nu_p(x)$ for the number of distinct residues it occupies modulo $p$. Throughout, $p$ denotes a prime. Write $\mathbf{1}[E]$ for 1 when $E$ holds and 0 otherwise.

```math
\nu_p(x)=\left|\{x_i\bmod p:1\le i\le m\}\right|.
```

For example, $(1,4,7,10)$ has $\nu_3=1$ and $\nu_{17}=4$. It passes the first test below and fails the second.

## Four-shift identity

**Lean theorem** [`FourShifts.degree_four`](four_shifts/FourShifts.lean#L743-L758) · [Verification and counts](four_shifts/verification.txt)

Take $I_H=\{1,\ldots,H\}$ for any integer $H\ge 0$. We count **ordered** quadruples. Divide the odd primes into two sets.

```math
\begin{aligned}
S &= \{p:p\equiv 1\pmod 8\},\\
T &= \{p:p\bmod 8\in\{3,5,7\}\}.
\end{aligned}
```

The count $F(H)$ applies only the test at primes in $S$. The full count $U(H)$ also requires at least two residues at every prime in $T$.

```math
\begin{aligned}
A(x)&=\mathbf{1}[\nu_p(x)=4\ \text{for every }p\in S],\\
B(x)&=\mathbf{1}[\nu_p(x)\ge 2\ \text{for every }p\in T],\\
F(H)&=\sum_{x\in I_H^4} A(x),\\
U(H)&=\sum_{x\in I_H^4} A(x)B(x).
\end{aligned}
```

The prime 2 adds no restriction. For an executable test it suffices to check $\nu_{17}=4$ and the relevant primes through $H$. Distinct residues modulo 17 force distinct entries. Their nonzero differences have absolute value less than $H$, so every prime above $H$ sees four different residues. See [`splitB` and `fullB`](four_shifts/Finite.lean#L23-L34).

### Exact formula

Let $D$ consist of the positive squarefree integers supported on primes in $T$, including 1. For $d\in D$, define

```math
\begin{aligned}
\omega(d)&=\left|\{p:p\mid d\}\right|, & \mu(d)&=(-1)^{\omega(d)},\\
k_d&=\left\lfloor H/d\right\rfloor, & s_d&=H-dk_d=H\bmod d.
\end{aligned}
```

Then for every $H\ge 0$,

```math
\boxed{
U(H)=\sum_{d\in D,\,d\le H}
\mu(d)\Big[(d-s_d)F(k_d)+s_d F(k_d+1)\Big].
}
```

At $H=0$ the sum is empty. For $H>0$, the $d=1$ term is $F(H)$. The remaining terms correct for quadruples that fail at primes in $T$.

### Why the two weights occur

Let $C_d(H)$ count quadruples included in $F(H)$ whose entries all agree modulo $d$. For each $d\in D$, partition the translated interval $\{0,\ldots,H-1\}$ by residues $0\le r < d$. The size of class $r$ is

```math
w_r=k_d+\mathbf{1}[r < s_d].
```

Within one class write $x_i=r+dy_i$. Since no prime in $S$ divides $d$, the distinctness test at those primes is unchanged. Thus [`common_formula`](four_shifts/FourShifts.lean#L278-L300) gives

```math
C_d(H)=\sum_{r=0}^{d-1}F(w_r)
=(d-s_d)F(k_d)+s_d F(k_d+1).
```

A failure at $p\in T$ means all four entries agree modulo $p$. Simultaneous failures at several such primes amount to agreement modulo their product. [Inclusion–exclusion](four_shifts/FourShifts.lean#L338-L361) gives the sign $\mu(d)$, and [`vanish`](four_shifts/FourShifts.lean#L405) removes $d>H$.

### Worked example

At $H=10$, all entries must be different and the smallest prime in $S$ is 17. Therefore $F(10)=10\cdot9\cdot8\cdot7=5040$. The eligible moduli through 10 are $1,3,5,7$. The last two contribute zero because their classes contain fewer than four entries.

```math
\begin{aligned}
10&=3\cdot3+1,\\
C_3(10)&=2F(3)+F(4)=2\cdot0+24=24,\\
U(10)&=5040-24=\boxed{5016}.
\end{aligned}
```

The 24 exclusions are precisely the permutations of $(1,4,7,10)$.

## Density threshold

**Lean theorem** [`ShiftDensity.universal_density_threshold`](density_lean/Threshold.lean#L42-L59) · [Verification log](density_lean/verification.log)

Fix $N=2^k$ with $k\ge 1$. For odd $p$, the multiplicative order $d_p$ and the required number $r_p$ of occupied classes are given by

```math
\begin{aligned}
d_p&=\min\{d\ge1:p^d\equiv1\pmod{2N}\}\quad(p\ne2),\\
r_p&=\begin{cases}
1 & p=2,\\
N/d_p & p\ne2.
\end{cases}
\end{aligned}
```

The [arithmetic bounds](density_lean/Places.lean) used in the proof are

```math
r_p\le\min(N,p),\qquad
p\equiv1\pmod{2N}\ \Longrightarrow\ r_p=N.
```

The predicate called `Universal` in Lean is

```math
\mathcal U_N(x)\ \Longleftrightarrow\
\nu_p(x)\ge r_p\quad\text{for every prime }p.
```

For $H\ge1$, draw $m$ independent entries uniformly with replacement from $I_{a,H}=\{a,\ldots,a+H-1\}$, where $a\ge0$ is an integer. Translating every entry by the same amount preserves $\nu_p$ at every prime. Thus [`probability_eq`](density_lean/Threshold.lean#L10-L38) lets us omit $a$ from the probability

```math
P_{N,m}(H)=\frac{1}{H^m}
\sum_{x\in I_{a,H}^m}\mathbf{1}[\mathcal U_N(x)].
```

### The three cases

- **Below the threshold** ($m < N$), every list fails, so $P_{N,m}(H)=0$ for every $H\ge1$.
- **At the threshold** ($m=N$), $\mathcal U_N(a,a+1,\ldots,a+N-1)$ holds for every $a\ge0$. The probability of success for a random list tends to zero.
- **Above the threshold** ($m>N$), the limiting probability is strictly positive.

For fixed $N$ and $m$, the limits are

```math
\lim_{H\to\infty}P_{N,m}(H)=0 \qquad (m\le N).
```

```math
\lim_{H\to\infty}P_{N,m}(H)=\prod_p b_p(N,m)>0 \qquad (m>N).
```

## Local factors

The factor $b_p(N,m)$ is the probability of success at one prime when all $p^m$ residue lists are equally likely. This is the [definition used in Lean](density_lean/Boxes.lean#L128-L155). For nonprime indices Lean uses the neutral factor 1.

```math
b_p(N,m)=\frac{1}{p^m}
\sum_{y\in\{0,\ldots,p-1\}^m}\mathbf{1}[\nu_p(y)\ge r_p].
```

### Equivalent counting formulas

The formulas in this subsection are elementary expansions of the preceding definition. They are included for calculation and have no separate Lean declarations in this repository.

Let $S(m,j)$ be a Stirling number of the second kind. It counts partitions of the $m$ positions into $j$ nonempty groups. Assigning different residue labels to the groups can be done in $(p)_j$ ways. Hence

```math
\begin{aligned}
(p)_j&=\frac{p!}{(p-j)!},\\
S(m,j)&=\frac{1}{j!}\sum_{i=0}^{j}(-1)^{j-i}\binom{j}{i}i^m,\\
b_p(N,m)&=\frac{1}{p^m}\sum_{j=r_p}^{\min(m,p)}(p)_j S(m,j).
\end{aligned}
```

For $N=m=4$ this simplifies to

```math
b_p(4,4)=
\begin{cases}
1 & p=2,\\
(1-1/p)(1-2/p)(1-3/p) & p\equiv1\pmod8,\\
1-1/p^3 & p\bmod8\in\{3,5,7\}.
\end{cases}
```

In the last case the only excluded lists are the $p$ constant lists among $p^4$ possibilities.

## How the limit is proved

### Finitely many primes

Let $`P^{(< B)}_{N,m}(H)`$ use only primes $`p < B`$. Set $`Q_B=\prod_{p < B}p`$. The [Chinese remainder theorem and periodic counting](density_lean/Boxes.lean#L156-L184) yield

```math
P^{(< B)}_{N,m}(Q_B)
=\prod_{p < B} b_p(N,m)
=\lim_{H\to\infty}P^{(< B)}_{N,m}(H).
```

The equality at $Q_B$ counts complete residue periods. A general finite interval can end partway through a period, so multiplying local factors need not give its exact probability.

### Exactly N entries

When $p\equiv1\pmod{2N}$, the first two entries agreeing modulo $p$ already forces failure. This occurs in $p^{N-1}$ out of $p^N$ residue lists. The [collision bound](density_lean/Critical.lean#L34) and [reciprocal divergence](density_lean/Reciprocal.lean#L16) give

```math
\begin{aligned}
b_p(N,N)&\le1-\frac1p
\quad(p\equiv1\pmod{2N}),\\
\sum_{\substack{p\ \mathrm{prime}\\p\equiv1\pmod{2N}}}\frac1p&=\infty.
\end{aligned}
```

Consequently the [finite products](density_lean/Critical.lean#L79) tend to zero.

```math
0\le\prod_{p < B}b_p(N,N)
\le\exp\left(-\sum_{\substack{p < B\\p\equiv1\pmod{2N}}}\frac1p\right)
\xrightarrow[B\to\infty]{}0.
```

Requiring every prime can only reduce the probability relative to any finite cutoff.

### More than N entries

A failure implies $\nu_p(x)\le r_p-1\le m-2$. Each such residue list can be described using $m$ labels and a table of $m-2$ possible values. This gives the [count and uniform bound](density_lean/Sparse.lean#L24-L78)

```math
\begin{aligned}
\#\{y\in\{0,\ldots,p-1\}^m:\nu_p(y)\le m-2\}
&\le (m-2)^m p^{m-2},\\
C_m&=2^m(m-2)^m,\\
\Pr_H(\nu_p(x)\le m-2)&\le C_m/p^2\quad(p\le H).
\end{aligned}
```

Here $\Pr_H$ uses the original interval sample. Each local factor is positive because consecutive residues suffice. The [summable bound](density_lean/Positive.lean#L21-L62) ensures the infinite product stays positive.

```math
0<b_p(N,m)\le1,\qquad
\sum_p(1-b_p(N,m))\le C_m\sum_p\frac1{p^2}<\infty.
```

For $p>H$ the residue pattern is the equality pattern of the entries, already captured by modulus $H$. The [uniform error estimate](density_lean/Tail.lean#L10-L59) for $1\le B\le H$ is

```math
0\le P^{(< B)}_{N,m}(H)-P_{N,m}(H)
\le C_m\sum_{n=B}^{\infty}\frac1{n^2}.
```

The last sum runs over **all integers** $n\ge B$. Its convergence to zero as $B$ grows allows the proof to pass from finitely many primes to all primes.

## Connecting the results

For $N=4$ the modulus $2N$ is 8. Odd primes in $S$ have order 1 modulo 8 and those in $T$ have order 2. Thus the two projects describe the same test for quadruples. Matching their definitions gives the following interpretation for $H\ge1$.

```math
P_{4,4}(H)=\frac{U(H)}{H^4},\qquad
P_{4,4}(10)=\frac{5016}{10000}=0.5016.
```

Despite that finite probability, the density theorem gives

```math
\lim_{H\to\infty}\frac{U(H)}{H^4}=0,\qquad
\lim_{H\to\infty}P_{4,5}(H)=\prod_p b_p(4,5)>0.
```

The two Lean projects use different toolchains. This comparison reads their definitions side by side. A joint Lean theorem identifying the two implementations, a rate of decay at $m=N$, and an equivalence to a number-field norm condition are outside the published proofs.
