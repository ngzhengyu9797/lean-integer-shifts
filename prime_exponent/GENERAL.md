# Sharpness of the cube-root delay bound

**The worst-case exponent is exactly $1/3$ for the general grid of moduli.** The proof uses just two consecutive grid points. The prime-only problem remains open in this work.

[Read the two-page proof](sharpness.pdf) · [Inspect the main Lean theorems](Sharpness.lean) · [Review the upper bound](UPPER.md) · [Check the build log](verification.log)

## What is bounded?

Draw uniformly and independently with replacement from an interval of $H$ consecutive integers. For each modulus $a$, let $T_a$ be the first time that $N$ distinct residues modulo $a$ have appeared. All moduli use the same draws. For the example below, the full collection time is $T=\max(T_q,T_p)$ and the delay is $T-T_q$.

For every $N\ge 10^9$, set

$$
L=\frac{N^{1/3}}{1000},\qquad j=\lceil 500000000 L\rceil,\qquad
q=1+2Nj,\qquad p=q+2N,\qquad H=pq.
$$

These are valid consecutive grid points, and $\gcd(p,q)=1$. For this pair, Lean proves

$$
\mathbb E[T-T_q]\ge \frac{N^{1/3}}{10^7}.
$$

For $N\ge 10^{25}$ the general upper theorem also gives $\mathbb E[T-T_q]\le 10^{50}N^{1/3}$. Its scope includes arbitrary nonempty selections of points on the grid, with the least selected modulus as the reference, and optional smaller quotas as specified in [UPPER.md](UPPER.md). This example therefore fixes the best possible **uniform exponent**. The constants are conservative.

## What the formal statements say

All results are in the namespace `Delay`.

| Declaration in [Sharpness.lean](Sharpness.lean) | Meaning |
| --- | --- |
| `pair_summable` | The series of waiting probabilities converges for this pair for every $N\ge10^9$. |
| `pair_lower` | Its sum, `pairMean N`, satisfies the explicit lower bound. |
| `pair_bounds` | The constructed family satisfies both bounds for every $N\ge10^{25}$. |
| `no_smaller_power` | For every real $\alpha<1/3$ and every real $C$, eventually $C N^\alpha$ is strictly smaller than `pairMean N`. |
| `sharp_delay` | The actual delay on any uniform stream is integrable and its integral satisfies the lower bound for every $N\ge10^9$. |

The finite series terms are computed from exact averages over all words of each length. [Hitting.lean](Hitting.lean) identifies the sum with the integral of the difference of first hitting times. The stream hypothesis requires all finite prefixes to be measurable and each word of length $t$ to have probability $H^{-t}$. The interval offset can be any natural number.

## Why the lower bound works

* [Coupons.lean](Coupons.lean) proves a Chinese remainder identity and computes the conditional expected decrease of the remaining collection cost.
* [Increment.lean](Increment.lean) calculates the first two moments of the one-step change in the difference $D_t$ of those two costs. Up to time $N$, its conditional mean change is zero.
* [MomentStep.lean](MomentStep.lean) and [Moments.lean](Moments.lean) propagate second- and fourth-moment estimates through $N$ draws.
* [Bridge.lean](Bridge.lean) proves $\mathbb E[(D_N)_+]\le\mathbb E[T-T_q]$ by summing one-step inequalities. It proves that the remainder tends to zero.
* [Scale.lean](Scale.lean) shows that the starting bias is at most $L/10^6$, the second moment at time $N$ is at least $L^2/16$, and the fourth moment is at most $209L^4$. An elementary positive-part inequality gives the lower bound.
* [Witness.lean](Witness.lean) verifies the construction, its coprimality and its eligibility under the general upper theorem.

The original draft used $j=\lfloor N^{1/3}\rfloor$. The new construction uses a larger index to keep the initial bias small enough for the moment argument. It leaves the draft's proposed limiting constant $0.1745443311\ldots$ for the original pair unverified. The proof uses no central limit theorem. It gives no assertion of novelty, independent review, or sharpness for primes alone.

## Reproduce the verification

Lean 4.27.0 and Mathlib commit `a3a10db0e9d66acbebf76c5e6a135066525ac900` are pinned in the project files. In a fresh extraction with Elan and network access, run

```sh
sha256sum -c SHA256SUMS
lake update
lake exe cache get
lake build
lake env bash verify.sh
```

The local check ran [verify.sh](verify.sh) with Lean on the path and `LEAN_PATH` pointing at the installed dependencies. It builds all 48 project modules in a temporary directory, treats warnings as errors and checks the exact axiom lists for 60 declarations. The expected dependencies are `propext`, `Classical.choice` and `Quot.sound`. The Mathlib installation used the MoteMath precompiled mirror and some locally compiled dependencies. A fresh Lake download and full source rebuild of Mathlib have not been tested here.

The optional PDF build uses pdfLaTeX for the mathematics and Python with ReportLab and pypdf for the page headers. In `proof/` run `pdflatex proof.tex` and then `python3 finish.py`. No PDF tools are required to verify the Lean files.

