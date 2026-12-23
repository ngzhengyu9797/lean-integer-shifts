# Exact inversion for four integer shifts

**Lean 4.19.0 • standard library only.** The theorem is `FourShifts.degree_four` at the end of [FourShifts.lean](FourShifts.lean). No external proof libraries are needed.

## What is proved

Let $F(H)$ count the ordered quadruples in $\{1,\dots,H\}^4$ whose four entries occupy four distinct residue classes modulo **every** prime congruent to 1 modulo 8. Let $U(H)$ count the same quadruples with an extra condition. For **every** prime congruent to 3, 5 or 7 modulo 8, the four entries must occupy at least two classes. There is no condition at 2.

Let $D$ be the positive squarefree integers whose prime factors all lie in the classes 3, 5 and 7 modulo 8. It includes 1. For each $d$, put $k_d=\lfloor H/d\rfloor$ and $s_d=H\bmod d$. Lean checked for every natural $H$, including zero,

$$
U(H)=\sum_{\substack{1\le d\le H\\ d\in D}}
(-1)^{\omega(d)}
\big[(d-s_d)F(k_d)+s_d F(k_d+1)\big],
$$

where $\omega(d)$ counts distinct prime factors. The signed weight is the Möbius function on $D$. The formal statement uses integers for the sums, naturals for the entries and moduli, and `Eligible` for membership in $D$.

## How to check the project

With Lean and Lake from the pinned toolchain on the command line, run the following in this directory.

~~~sh
lake build
lake env lean Check.lean
~~~

On a POSIX shell, `./verify.sh` performs both steps. With elan installed, the lean-toolchain file selects version 4.19.0. A first run may download Lean itself. No Mathlib cache is required. The single proof file can also be checked with `lean FourShifts.lean`.

[verification.txt](verification.txt) is the output of a clean build and the subsequent checks. The main theorem depends on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The formal proofs contain no admitted steps and do not use native decision procedures. The numerical table is a separate regression check.

## Guide to the proof

| Lean declaration | Mathematical role |
|---|---|
| `box`, `Split`, `AllGood` | Four independent sums of a zero-or-one indicator, with the prime conditions quantified over all naturals |
| `residue_sum`, `width_iff` | Reindex a residue class by its quotient and prove its exact length |
| `common_formula` | Count quadruples constant modulo $d$ by dividing out $d$ in each residue class |
| `inclusion`, `sieve`, `no_large` | Apply inclusion–exclusion and rule out further exclusions above $H$ using distinctness modulo 17 |
| `coefficient`, `exact_count` | Collect products of subsets of distinct primes by their integer value |
| `radical_iff` | Prove the product test is equivalent to the squarefree and prime-support conditions |
| `prime_support`, `support_nodup` | Prove the sign counts each prime factor exactly once |
| `shift_full_count`, `shift_split_count` | Transfer both counts from the internal interval $0,\dots,H-1$ to $1,\dots,H$ |
| `degree_four` | The public identity with no assumptions on $H$ |

[Finite.lean](Finite.lean) proves that executable tests give the same counts. They use zero-based entries, check distinctness modulo 17 and inspect primes through $H$. Every larger prime sees distinct entries. The tests enumerate quadruples and are intended for small inputs.

[Check.lean](Check.lean) prints the statement and axiom dependencies, checks four individual test cases by kernel reduction and evaluates the two counts at ten box sizes. At $H=10$, for example, the 5,040 split-admissible tuples lose the 24 permutations of $(1,4,7,10)$, leaving 5,016.

## Boundary of this verification

The theorem starts from the stated modular conditions. It does not prove that a particular number ring leads to those conditions. The [second project](../density_lean) treats the density threshold separately.
