"""Certify the finite sufficient condition using only a prime upper witness at each k."""
import csv
from fractions import Fraction
from pathlib import Path


def check():
    ratios = []
    with Path(__file__).with_name("primes.csv").open() as infile:
        rows = list(csv.DictReader(infile))
    if [int(row['k']) for row in rows] != list(range(1, 513)):
        raise ValueError("Missing or duplicated exponents")
    for row in rows:
        k = int(row['k'])
        N = 2**k
        if N < 10**25:
            continue
        P = 1 + 2*N*int(row['j_first'])
        a = int(row['first_base'])
        # Every prime divisor of P is 1 modulo 2*N by multiplicative order.
        # Its size then exceeds sqrt(P). Thus P is prime and q <= P.
        if not (1 < P < (2*N)**2 and pow(a, (P-1)//2, P) == P-1):
            raise ValueError(f"Invalid prime witness at k={k}")
        # Natural log(N) = k*log(2) < k. All comparisons use integers.
        ratio = Fraction(2*10**10 * P**3 * k, N**4)
        if ratio >= 1:
            raise ValueError(f"Condition not certified at k={k}")
        ratios.append((ratio, k))
    peak, kmax = max(ratios)
    print(f"Verified {len(ratios)} prime witnesses for k={ratios[0][1]}..{ratios[-1][1]}.")
    print(f"Maximum upper bound for 2*10^10*q^3*log(N)/N^4 is at k={kmax}.")
    print(f"Exact upper bound there: {peak}")
    print(f"Approximate upper bound there: {float(peak):.10g}")
    print("All ratios are strictly below 1 by integer comparison.")
    print(f"At k=512 the bound 10^50 / N is approximately {float(Fraction(10**50,2**512)):.10g}.")


if __name__ == "__main__":
    check()
