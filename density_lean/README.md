# Universal density threshold for integer lists

Lean 4.27.0 verified `ShiftDensity.universal_density_threshold` in [Threshold.lean](Threshold.lean). The [verification log](verification.log) records a clean build of the eight project modules with warnings treated as errors.

## Exact statement

Fix a positive integer $k$, set $N=2^k$, and fix a nonnegative starting point $a$. Sample $m$ independent uniform integers from $a,\ldots,a+H-1$ with replacement. Taking $a=1$ gives the interval in the research note.

A list passes if, for every prime $p$, the number of distinct residues among its entries modulo $p$ is at least

```math
r_p=\begin{cases}
1 & p=2,\\
N/\operatorname{ord}_{2N}(p) & p\text{ odd}.
\end{cases}
```

Here the order is multiplicative. This condition is the definition of `Universal (places k)` in the formalization.

* For $m<N$ no list passes.
* For $m=N$ every list of $N$ consecutive integers starting at $a$ passes. Yet the probability of passing tends to zero as $H$ tends to infinity.
* For every fixed $m>N$ the probability tends to a strictly positive product $\prod_p b_p$. Each $b_p$ is the fraction of the $p^m$ lists of residues modulo $p$ meeting the condition at $p$. The Lean product uses factor 1 at every nonprime index. The theorem includes the convergence statement `HasProd` explicitly.

For example, when $N=4$, four consecutive entries work, but random lists of length four have limiting probability zero. Five is the first length with positive limiting probability.

## Proof map

| Source | Main step |
| --- | --- |
| [Boxes.lean](Boxes.lean) | Counts tuples, proves periodic frequency convergence, and uses the Chinese remainder theorem to multiply finite local probabilities. |
| [Reciprocal.lean](Reciprocal.lean) | Proves divergence of the reciprocal sum over primes congruent to 1 modulo any positive modulus. It removes the logarithmic weight from a Mathlib estimate by dominated convergence. |
| [Critical.lean](Critical.lean) | Uses the first two equal residues to bound the probability of local failure from below by $1/p$ at primes congruent to 1 modulo $2N$. |
| [Places.lean](Places.lean) | Proves the upper bounds $r_p\le N$ and $r_p\le p$ using multiplicative orders and the 2-adic valuation. |
| [Sparse.lean](Sparse.lean) | Encodes a failing list by $m$ labels and a table of at most $m-2$ values when $m>N$. For $1\le p\le H$ this gives a bound $2^m(m-2)^m/p^2$. |
| [Positive.lean](Positive.lean) | Proves positivity of every local factor and summability of the deficits, then convergence to a nonzero product. |
| [Tail.lean](Tail.lean) | Controls omitted primes uniformly. For $p>H$, the residue pattern is just the equality pattern of the entries, already covered by modulus $H$. |
| [Threshold.lean](Threshold.lean) | Proves translation invariance, assembles the theorem, and requests six axiom reports. |

## Audit and scope

The main theorem and five intermediate results depend only on the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. No proof placeholder or project-specific axiom occurs in those reports. This establishes the density theorem for the explicit residue criterion. The equivalence of that criterion to the original number-field norm and ideal statement remains outside this formalization. The critical decay rate, its leading constant, and any claim of novelty also remain outside the result.

## Reproduce

With an installed Lean toolchain manager (elan), Git, and Bash, run from this directory in a fresh extraction.

```sh
lake update
lake exe cache get
lake build
lake env bash verify.sh
```

The Lake file pins Mathlib to commit `a3a10db0e9d66acbebf76c5e6a135066525ac900`. The cache step is optional when building dependencies from source. The script builds the eight local modules in dependency order in a new temporary directory, treats warnings as errors, and checks the exact axiom reports. The checksums cover the source, configuration, script, README and log.

```sh
sha256sum -c SHA256SUMS
```

The recorded run used the Lean compiler directly via `bash verify.sh` with dependencies already on `LEAN_PATH`. The official Mathlib cache was inaccessible in this environment. The run used precompiled Mathlib modules from the [MoteMath mirror](https://huggingface.co/datasets/MoteMath/lean-builds-leanprover-community-mathlib4) for the pinned revision, with archive hashes checked against that mirror's manifest, plus locally built dependencies. Those hashes establish consistency with the mirror. An independent source rebuild of Mathlib and a fresh online Lake setup were not performed.
