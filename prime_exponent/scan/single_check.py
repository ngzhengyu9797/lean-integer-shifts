"""Check the finite coefficients in SINGLE.md using rational arithmetic."""

import csv
from fractions import Fraction as F
from math import gcd
from pathlib import Path


def rate_with_exp(N, q, p, beta, exponential):
    delta = F(p-q, q)
    return beta - delta/2 - beta/N - (2 + 256*exponential)*F(N, q)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    # Substituting 1 for exp(3 delta) gives an upper bound for the coefficient.
    with Path(__file__).with_name("decay.csv").open() as f:
        rows = list(csv.DictReader(f))
    assert [int(row["k"]) for row in rows] == list(range(84, 513))
    for row in rows:
        N = 2**int(row["k"])
        q = 1 + 2*N*int(row["first_index"])
        p = 1 + 2*N*int(row["second_index"])
        assert 1 < q < p
        assert rate_with_exp(N, q, p, F(1, 8), 1) < 0
    print(f"Both finite coefficients are negative for all {len(rows)} stored pairs.")

    # Synthetic coprime example. Bound exp(x) from above by 1/(1-x).
    N, q = 10**12, 10**16 + 1
    p = q + 10**14
    assert gcd(q, p) == 1 and p-q >= 2*N
    delta = F(p-q, q)
    assert 0 < 3*delta < 1
    G = F(N*N, q)*delta**2
    for beta, target in [(F(1, 16), 300), (F(1, 8), 900)]:
        lower = rate_with_exp(N, q, p, beta, 1/(1-3*delta))
        assert G*lower > target
        print(f"Synthetic example, beta={beta}, exponent exceeds {target}.")


if __name__ == "__main__":
    main()
