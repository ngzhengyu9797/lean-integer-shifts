"""Numerical checks of the finite saddle bound, independent of Lean."""

import csv
from decimal import Decimal as D, localcontext
from pathlib import Path

from prefactor_check import saddle


def check(n, q, d):
    assert 4 <= n <= d and 8*n+d+1 <= q
    h, j = q+d+1, d-1
    x, log_s = saddle(h, n, j)
    rho = D(n)/q
    delta = D(d)/q
    width = d*rho**2
    scale = delta*width
    rem = log_s + width - 2*scale
    assert -59*delta*scale <= rem <= 3*rho**2 - delta*scale
    # Cross-check the expression using the potential at the two minimizers.
    def phi(b, pairs):
        return pairs*(1-b*b).ln() - n*b.ln() - (h-n)*(1-b).ln()
    assert abs(log_s - (phi(x, j)-phi(D(n)/h, 0))) < D('1e-50')
    return delta*scale, rem, (2*rho.ln()+log_s+width)/scale


def main():
    with localcontext() as ctx:
        ctx.prec = 240
        rows = 0
        with Path(__file__).with_name('primes.csv').open(newline='') as f:
            for row in csv.DictReader(f):
                n = 2**int(row['k'])
                q = 1 + 2*n*int(row['j_first'])
                d = 2*n*int(row['gap_steps'])
                if n >= 4 and 8*n+d+1 <= q:
                    check(n, q, d)
                    rows += 1
        print(f"Checked {rows} eligible rows of primes.csv.")
        for n in range(4, 13):
            for d in (n, 2*n, 10*n, 100*n):
                for extra in (0, 1, n, n**3):
                    check(n, 8*n+d+1+extra, d)
        print("Checked 144 synthetic triples including the room boundary.")
        print("Synthetic saddle values, not all-prime delays")
        print("  b   m    delta*G          log ratio      normalized correction")
        for b in (7, 8, 10):
            for m in (6, 12, 20):
                n, t = 2**(b*m), 2**(2*m)
                u, rem, corr = check(n, 2*n*t, 2*n)
                print(f"{b:3} {m:3} {u:12.5E} {rem:18.8E} {corr:24.12f}")


if __name__ == '__main__':
    main()
