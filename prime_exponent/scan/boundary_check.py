"""Exact finite checks of the two events and the tilt used at H/q -> 1."""

from fractions import Fraction
from itertools import combinations
from math import factorial, prod


def count_choices(q, p, n):
    """At H = p + 1 the only p-collision of distinct values is {0,p}."""
    # Choose one value from each of n-2 other classes modulo q.
    coeff = [1] + [0] * (n - 2)
    for r in range(q):
        if r not in (0, p % q):
            size = len(range(r, p + 1, q))
            for i in range(n - 2, 0, -1):
                coeff[i] += coeff[i - 1] * size
    return coeff[-1]


def check_pair(q, p, n, h):
    # Distinct q residues imply distinct integers, so each subset
    # corresponds to exactly n! ordered draws in this event.
    count = sum(
        len({x % q for x in s}) == n and len({x % p for x in s}) < n
        for s in combinations(range(h), n)
    )
    assert (count > 0) == (h > p)
    if h == p + 1:
        assert count == count_choices(q, p, n)
    if h > p:
        prob = Fraction(count * factorial(n), h**n)
        assert prob >= Fraction(q - n, h)**n / h**2


def main():
    pairs = pools = gains = 0
    # Include the first two actual prime pairs for N=2,4. Also vary n
    # independently of q and p to test the combinatorial argument.
    for q, p in [(5, 13), (17, 41), (5, 7), (7, 11), (11, 13)]:
        for n in range(2, min(q, 5)):
            for h in range(p - 1, p + 3):
                check_pair(q, p, n, h)
                pairs += 1
    for k in range(2, 513):
        assert pow(3, 2**(k - 1), 2**(k + 1)) == 1
    for n in range(2, 65):
        for h in range(16 * n, 16 * n + 32):
            size = h // 8
            assert 3 * (size - 1) < Fraction(h, 2)
            assert 16**n * prod(size - j for j in range(n)) >= h**n
            pools += 1
    for t in [4, 5, 8, 16, 32, 64, 128, 1024]:
        for j in range(101):
            w = 1 + Fraction(j, 100 * t)
            beta = (Fraction(1, 2 * t) - (w - 1) / 4) / w**2
            assert Fraction(1, 16 * t) <= beta <= Fraction(1, 8)
            gains += 1
    print(f"Passed {pairs} pair counts, 511 congruences, {pools} pool bounds "
          f"and {gains} gain bounds.")


if __name__ == "__main__":
    main()
