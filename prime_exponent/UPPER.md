# The cube-root delay theorem in Lean 4

How many extra draws are needed for all residue tests to pass once the least selected modulus passes? For the family below, the **expected delay** is at most a constant times the cube root of the quota. The constant is independent of the interval length, the selected moduli and the other quotas.

## Statement

Draw independently with replacement from $H$ consecutive integers starting at $a$, each with probability $1/H$. Here $a$ is a natural number, including zero. Every test uses the same stream of draws. Let $K_p(t)$ count distinct residues modulo $p$ among the first $t$ draws.

* Select any nonempty subset $S$ of the numbers $1+2Nj$ for positive integers $j$. It may be infinite. Set $q=\min S$.
* Require $N$ distinct residues at every $p\in S$.
* At any other modulus $p\ge 2$, one may require an integer quota $1\le r_p\le\min(N/2,(p+1)/2)$. Zero means the test is omitted.

Let $R(p)$ denote the resulting quota. Write

$$
T_q=\min\{t:K_q(t)\ge N\},\qquad
T=\min\{t:\text{for every }p,\ K_p(t)\ge R(p)\}.
$$

For $H\ge N\ge 10^{25}$, both times are finite almost surely, the difference is integrable, and

$$
0\le \mathbb{E}[T-T_q]\le 10^{50}N^{1/3}.
$$

The two powers of ten are deliberately loose, explicit witnesses for an asymptotic bound. They give little guidance about practical delay. The proof imposes **no upper bound on $q$**. Once $q$ has passed, at least $N$ different integers have appeared. Every modulus at least $H$ distinguishes those integers. If $q$ itself is at least $H$, only the smaller quotas can cause further delay. If $q<H$, the argument below compares the relevant moduli directly, without an estimate for the least prime in an arithmetic progression.

## Where to check the statements

All declaration names below are in namespace `Delay`.

| Declaration | Source | Conclusion |
| --- | --- | --- |
| `grid_cube_root_theorem` | [Grid.lean](Grid.lean) | The selected grid above, with the least modulus chosen by `sInf` |
| `cube_root_theorem` | [CubeRoot.lean](CubeRoot.lean) | Almost-sure attainment, ordering of the times, integrability and the expectation bound |
| `prime_cube_root_theorem` | [CubeRoot.lean](CubeRoot.lean) | The same mean bound for the prime quotas below |
| `finite_and_limit` | [CubeRoot.lean](CubeRoot.lean) | The bound at every finite horizon and convergence of the finite averages |
| `cube_root_delay` | [Expected.lean](Expected.lean) | The uniform existential-constant version for the sum of waiting probabilities |

[Expected.lean](Expected.lean) defines the more general hypothesis `Admissible`. Here $q\ge 2N$ may be arbitrary, $R(q)=N$, and all other full quotas occur among $q+2Nj$ for positive $j$. Every other positive quota satisfies the two smaller-quota bounds. The general version permits modulus 1 with quota 1. [Grid.lean](Grid.lean) proves that the original selection satisfies these requirements.

### Prime specialization

For $N=2^k$ with $k\ge1$, choose the least prime $q\equiv1\pmod{2N}$. The thresholds are $R(2)=1$ and, for odd primes,

$$
R(p)=\frac{N}{\operatorname{ord}_{2N}(p)}.
$$

All nonprimes have quota zero. [PrimeDelay.lean](PrimeDelay.lean) uses Mathlib's theorem on primes in arithmetic progressions to establish existence. It proves that the other full quotas lie on the required grid and checks both smaller-quota inequalities using the multiplicative order and a valuation bound. This specialization has the same lower cutoff $N\ge10^{25}$.

## How the proof works

1. **Count the waiting steps.** At time $t$ the delay is accumulating precisely when $T_q\le t<T$. Taking expectations yields

$$
\mathbb E[T-T_q]=\sum_{t\ge0}\Pr(T_q\le t<T).
$$

[Paths.lean](Paths.lean) proves the identity for times capped at each horizon $m$ by averaging over all $H^m$ words. [Streams.lean](Streams.lean) specifies a uniform stream by measurable prefixes with probability $H^{-t}$ for each word of length $t$. It proves that every integer in the interval eventually appears almost surely. [Hitting.lean](Hitting.lean) identifies the integral of the delay with the sum above. The stream theorem applies to any probability space with this prefix law. The finite averaging theorem needs no stream hypothesis.

2. **Compare the mean occupancies.** [Sampling.lean](Sampling.lean) and [Mass.lean](Mass.lean) define the draw recursion and the class masses $w_{p,i}$. Write $\mu_p(t)=\sum_i(1-(1-w_{p,i})^t)$. For $2N\le q\le p\le H$ and $N\le t\le2N$, [Curves.lean](Curves.lean) and [Gap.lean](Gap.lean) prove the discrete bounds

$$
\mu_q(t+1)-\mu_q(t)\ge 1/100,\qquad
\mu_p(t)-\mu_q(t)\ge\frac{p-q}{1600}\left(\frac{N}{p}\right)^2.
$$

3. **Control fluctuations.** [Concentration.lean](Concentration.lean) proves an exponential moment estimate and extracts the following bound for $1\le p\le H$ and $z>0$.

$$
\Pr(|K_p(t)-\mu_p(t)|\ge z)\,z^{12}
\le 2e\,(12!)\,(1+2t^2/p)^6.
$$

4. **Sum over the grid.** Let $x=|\mu_q(t)-N|$. For $N\le t<2N$, let $A_t$ be the event that $q$ passes while a later grid modulus at most $\min(H,N^4)$ fails the full quota. [Balance.lean](Balance.lean) and [Window.lean](Window.lean) give, with an absolute constant $B$ and $x>0$,

$$
x^2\Pr(A_t)\le B\left(\frac{N^4}{x^{10}}+\frac{N^3}{x^7}\right).
$$

This shows where the cube root enters. At $x=L=N^{1/3}$, both terms have size $L^2$. Beyond this point the bound only decreases. The proof uses $\phi(y)=y/(L+|y|)$ and the lower bound on the growth of $\mu_q$ to bound each probability by a constant times $L$ times the one-step increase of $\phi(\mu_q(t)-N)$. These increases telescope to at most 2.

5. **Handle the other times and moduli.** [Events.lean](Events.lean), [Low.lean](Low.lean) and [Blocks.lean](Blocks.lean) control large moduli, smaller quotas and failures across successive independent blocks of draws. [Expected.lean](Expected.lean) combines the bounds on partial sums. [CubeRoot.lean](CubeRoot.lean) verifies the numerical constants and gives the integral formulation.

## Reproduce the checks

The project pins Lean 4.27.0 and Mathlib commit `a3a10db0e9d66acbebf76c5e6a135066525ac900`. With Elan and a network connection, run these commands in the extracted project directory.

```sh
sha256sum -c SHA256SUMS
lake update
lake exe cache get
lake build
lake env bash verify.sh
```

[verify.sh](verify.sh) compiles every project module into a new temporary directory in dependency order. Warnings are errors. It also checks the exact output of 60 `#print axioms` commands, including the upper and lower integral bounds. The expected list is `propext`, `Classical.choice` and `Quot.sound`. See [verification.log](verification.log) for the local run.

The local run used the Lean executable directly with `LEAN_PATH` set to an existing Mathlib installation. That installation used precompiled modules from the MoteMath mirror and some locally compiled dependencies. The fresh Lake download and a full Mathlib source rebuild were not performed here. The archive contains the project sources, build instructions, verification log and checksums. It contains no compiled Lean objects.

## Scope

This formalization covers the **mean upper bound** in the draft *How long after the first modulus?* It uses a polynomial deviation estimate to prove it. The new lower bound in [Sharpness.lean](Sharpness.lean) proves the optimal exponent using a different pair. The exponential tail, probability of exact agreement and the original example’s proposed limiting constant remain outside this verification. Lean checks the stated implications. Novelty and independent peer review are separate questions.
