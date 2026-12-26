"""Verify the first two primes and the decay hypotheses with integer arithmetic.

Run with Python 3. No floating point approximation enters a test.
"""
import csv
from fractions import Fraction
from pathlib import Path
from check import pair


def main():
    with Path(__file__).with_name("primes.csv").open() as f:
        rows = list(csv.DictReader(f))
    if [int(row["k"]) for row in rows] != list(range(1,513)):
        raise ValueError("Missing or duplicated exponents")
    data = []
    for row in rows:
        k = int(row["k"])
        N = 2**k
        if N < 10**25:
            continue
        (i,a),(j,b) = pair(k)
        if [i,j,j-i,a,b] != [int(row[key]) for key in
             ('j_first','j_second','gap_steps','first_base','second_base')]:
            raise ValueError(f"Prime table disagreement at k={k}")
        q,p = 1+2*N*i, 1+2*N*j
        G = Fraction(N**2*min(p-q,q)**2, q**3)
        # log(2^k) < k, so this is a sufficient check for Deep.
        if G <= 8*10**10*k or p > N**3:
            raise ValueError(f"Two-sided hypotheses not certified at k={k}")
        if 2*10**10*q**3*k > N**4:
            raise ValueError(f"First-prime condition not certified at k={k}")
        # log(10)<3, so D_N < 10^(-digits) for the positive integers here.
        digits = G // (12*10**10)
        if digits <= 0:
            raise ValueError("No positive exponent")
        data.append((k,i,j,p>=2*q,G,digits))
    with Path(__file__).with_name("decay.csv").open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["k", "first_index", "second_index", "p_ge_2q",
                         "G_approx", "G_numerator", "G_denominator", "M"])
        for k, i, j, capped, G, digits in data:
            writer.writerow([k, i, j, int(capped), f"{float(G):.10g}",
                             G.numerator, G.denominator, digits])
    print(f"Verified prime pairs and theorem hypotheses for {len(data)} exponents, k={data[0][0]}..{data[-1][0]}.")
    print("Pairs with p >= 2q:",sum(row[3] for row in data))
    minimum = min(data, key=lambda row: row[5])
    print("Smallest certified decimal exponent at k =", minimum[0])
    print("The last column M gives the upper bound D_N < 10^(-M).")
    print("k   first_index  second_index  G_approx   M")
    for k,i,j,_,G,digits in data:
        if k in (84,85,128,256,512) or digits == minimum[5]:
            print(k,i,j,f"{float(G):.8g}",digits)


if __name__ == '__main__':
    main()
