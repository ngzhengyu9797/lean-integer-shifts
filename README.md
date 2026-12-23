# Integer shifts in Lean 4

How often does a list of integers occupy enough residue classes modulo every prime? These two Lean projects study that question at two scales. One counts quadruples in a finite interval. The other determines when the probability of success stays positive as the interval grows.

| Result | Main declaration | Toolchain | Verification |
| --- | --- | --- | --- |
| [Exact count for four shifts](four_shifts/) | [`FourShifts.degree_four`](four_shifts/FourShifts.lean#L743) | Lean 4.19.0, standard library | [Build and examples](four_shifts/verification.txt) |
| [Universal density threshold](density_lean/) | [`ShiftDensity.universal_density_threshold`](density_lean/Threshold.lean#L42) | Lean 4.27.0, pinned Mathlib | [Build and axiom checks](density_lean/verification.log) |

## What connects the results?

Fix $N=2^k$ with $k\ge 1$. A list passes the residue test if its entries occupy at least $r_p$ distinct classes modulo each prime $p$, where $r_2=1$ and $r_p=N/\operatorname{ord}_{2N}(p)$ for odd primes. Here $\operatorname{ord}_{2N}(p)$ is the multiplicative order of $p$ modulo $2N$.

For $N=4$, the test requires four distinct residues at primes congruent to 1 modulo 8 and at least two at every other odd prime. The **finite identity** uses inclusion–exclusion to express the full count in terms of counts with just the four-distinct-residues condition. At $H=10$, exactly 5,016 of the 10,000 ordered quadruples in $\{1,\ldots,10\}^4$ pass the full test.

The **density theorem** explains what happens to a sample of $m$ independent uniform integers from the same interval, with replacement, as $H$ tends to infinity for fixed $N,m$.

- If $m<N$, no list passes.
- If $m=N$, consecutive lists pass, but the probability of passing tends to zero.
- If $m>N$, the probability tends to a strictly positive product of local probabilities.

Thus at $N=4$ there are two different answers to two natural questions. Four entries suffice to pass the test. Five entries are needed for a positive limiting probability.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan) and Git. Each project has its own pinned toolchain. From the repository root, run each block in a shell with Bash available.

```sh
(cd four_shifts && sh verify.sh)
```

```sh
(cd density_lean && lake update && lake exe cache get && lake build && lake env bash verify.sh)
```

The density project documents its [dependency provenance](density_lean/README.md#reproduce), including the third-party Mathlib cache used for the recorded run. Each project also includes a SHA-256 manifest for its published files.

## Scope

Lean reports only `propext`, `Classical.choice`, and `Quot.sound` for both main theorems. The formal statements start from explicit residue conditions. The equivalence to a number-field norm formulation, a precise decay rate at the threshold, and claims of research priority are outside these proofs.
