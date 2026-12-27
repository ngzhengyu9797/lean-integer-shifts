"""Check the quadratic-root approximation against exact matching counts."""

from decimal import Decimal as D, localcontext
from math import comb

from endpoint_check import avoiding, endpoints


def coeff(h, n, j):
    """[z^n](1+2z)^j (1+z)^(h-2j), via the logarithmic derivative."""
    prev, cur = 0, 1
    for i in range(n):
        val = (h-3*i)*cur + 2*(h-j-i+1)*prev
        cur, rem, prev = *divmod(val, i+1), cur
        assert rem == 0
    return cur


def saddle(h, n, j):
    """Return the root and log of the explicit avoidance approximation."""
    x = 2*n / (D(h-n) + D((h-n)**2 + 4*(h-2*j)*n).sqrt())
    y = D(n)/h
    log_s = j*(1-x*x).ln() + n*(y/x).ln() + (h-n)*((1-y)/(1-x)).ln()
    return x, log_s


def check(h, n, d):
    q, j = h-d-1, d-1
    assert n >= 4 and 8*n+d+1 <= q
    total = comb(h, n)
    good = coeff(h, n, j)
    win = coeff(h-4, n-2, j)
    if n <= 12:
        assert good == avoiding(h, n, j)
        assert win == endpoints(n, q, d)
    x, log_s = saddle(h, n, j)
    err = (D(good)/total).ln() - log_s
    slack = D(4*j)/h
    assert -slack <= err <= slack - (1-x*x).ln()
    lo, hi = D(n-2)/h, D(n)/(q-d-1)
    assert (1-2*hi)*lo**2 <= D(win)/good <= hi**2
    log_exact = (D(win)*h/(total*(h-n))).ln()
    log_model = 2*(D(n)/q).ln() + log_s
    return (log_exact-log_model).exp(), log_exact + d*(D(n)/q)**2


def main():
    rec = 0
    for h in range(3, 45):
        for n in range(2, h):
            for j in range((h-2)//2 + 1):
                c = coeff(h, n, j)
                assert c == avoiding(h, n, j)
                assert n*c == ((h-n+1)*coeff(h-1, n-1, j)
                               + (h-2*j-1)*coeff(h-2, n-2, j))
                rec += 1
    print(f"Passed {rec} recurrence and inclusion-exclusion comparisons.")
    with localcontext() as ctx:
        ctx.prec = 60
        cases = 0
        for n in range(4, 13):
            for d in range(1, 19):
                for extra in (0, 1, 10, 80):
                    check(8*n+2*d+2+extra, n, d)
                    cases += 1
        print(f"Passed {cases} avoidance and endpoint comparisons.")
        print("Synthetic two-modulus examples, q=t^5, d=t^4, N=d/2")
        print("  t         N    exact/estimate     log(exact)+W")
        for t in (8, 12, 16, 20):
            q, d = t**5, t**4
            n = d//2
            ratio, shift = check(q+d+1, n, d)
            print(f"{t:3d} {n:9d} {ratio:17.10f} {shift:16.8f}")


if __name__ == "__main__":
    main()
