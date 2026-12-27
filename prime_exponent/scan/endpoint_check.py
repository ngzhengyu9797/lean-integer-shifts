"""Exact finite checks for the p-only delay and the no-pair bounds at H=p+1."""

import csv
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path


def avoiding(h, n, pairs):
    """Inclusion-exclusion for n-subsets avoiding disjoint forbidden pairs."""
    return sum((-1)**j * comb(pairs, j) * comb(h - 2*j, n - 2*j)
               for j in range(min(n // 2, pairs) + 1))


def endpoints(n, q, d):
    """Select the endpoints, then at most one value per remaining q-class."""
    singles = q - d - 1
    return sum(2**j * comb(d-1, j) * comb(singles, n-2-j)
               for j in range(min(n-2, d-1) + 1))


def brute(n, q, d):
    p = q + d
    count = 0
    for s in combinations(range(p + 1), n):
        if len({x % q for x in s}) == n and len({x % p for x in s}) < n:
            count += 1
    assert count == endpoints(n, q, d) == avoiding(p - 3, n - 2, d - 1)


def bounds(n, q, d):
    assert n >= 4 and 1 <= d and 8*n + d + 1 <= q
    h = q + d + 1
    l2 = Fraction(n - 2, h)**2
    u2 = Fraction(n, q - d - 1)**2
    total = comb(h, n)
    count = endpoints(n, q, d)
    assert count == avoiding(h - 4, n - 2, d - 1)
    # The first n distinct values form a uniform n-subset. It remains
    # unchanged for a geometric holding time with mean h/(h-n).
    delay = Fraction(count * h, total * (h - n))
    assert l2 / 4 * (1-u2)**(d-1) <= delay <= 2 * (1-l2)**(d-1)
    if n <= 12:
        previous = total
        for j in range(1, d):
            current = avoiding(h, n, j)
            assert l2 <= Fraction(previous - current, previous) <= u2
            previous = current


def main():
    small = cases = steps = 0
    for q in range(3, 11):
        for d in range(1, q):
            for n in range(2, min(q, 5) + 1):
                brute(n, q, d)
                small += 1
    for n in range(4, 13):
        for d in range(1, 19):
            for extra in (0, 1, 10, 80):
                bounds(n, 8*n+d+1+extra, d)
                cases += 1
                steps += d-1
    exponents = []
    with Path(__file__).with_name("primes.csv").open(newline="") as f:
        for row in csv.DictReader(f):
            k = int(row["k"])
            if k > 9:
                break
            n = 2**k
            q = 1 + 2*n*int(row["j_first"])
            d = 2*n*int(row["gap_steps"])
            if n >= 4 and 8*n+d+1 <= q:
                bounds(n, q, d)
                exponents.append(k)
    assert exponents == [8, 9]
    print(f"Passed {small} enumerations, {steps} conditional pair checks, "
          f"{cases} synthetic delay bounds and prime cases k={exponents}.")


if __name__ == "__main__":
    main()
