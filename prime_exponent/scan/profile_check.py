"""Exact small examples for LEADING.md. Run with Python 3.9 or newer."""

from fractions import Fraction as F
from itertools import product
from math import gcd


def mass(u, v):
    n = u // v
    return (n*u - v*n*(n+1)/2) / u**2


def check_interval(q, d, H):
    u, r = F(H, q), F(d, q)
    A, B = mass(u, F(1)), mass(u, r)
    delta = r - 1
    assert delta*(A-B)/2 - delta**2*A/4 >= delta**2*(F(1, 16)-delta/2)
    if H == 2*q:
        assert delta*(A-B)/2 - delta**2*A/4 == delta**2/16

    counts = {}
    for m in (q, d, q*d):
        sizes = [len(range(i, H, m)) for i in range(min(H, m))]
        counts[m] = F(sum(a*a for a in sizes), H**2)
        assert counts[m] == F(1, H) + 2*mass(u, F(m, q))/q
        for t in (2, 3, 5):
            def f(s):
                return 1 - (1 - F(s, H))**t
            n = H // m
            assert sum(map(f, sizes)) == ((n+1)*m-H)*f(n)+(H-n*m)*f(n+1)
    if H == 2*q:
        assert [q*c for c in counts.values()] == [1, 1-delta/2, F(1, 2)]
    if H == q*d:
        assert [q*c for c in counts.values()] == [1, 1/r, F(1, d)]


def check_recursion(q, d, H):
    # The two weights are exp(lambda) and exp(nu). Keep exact integers
    # by multiplying each letter's weight by 3 for the second parameter.
    predicted = 1
    for j in range(5):
        direct = following = 0
        for word in product(range(H), repeat=j):
            Q = {x % q for x in word}
            D = {x % d for x in word}
            weight = 2**(j-len(Q)) * 3**len(D)
            direct += weight
            if j < 4:
                fq = fd = both = 0
                for x in range(H):
                    a, b = x % q in Q, x % d in D
                    fq += a
                    fd += b
                    both += a and b
                following += weight * (3*H + 3*fq - 2*fd - 2*both)
        assert direct == predicted
        predicted = following


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so all assertions are enabled.')
    cases = 0
    for q in range(2, 18):
        for d in range(q+1, 2*q):
            if gcd(q, d) == 1:
                for H in sorted(set(range(d, 4*q+1)) | {q*d}):
                    check_interval(q, d, H)
                    cases += 1
    pairs = [(2, 3), (3, 5), (5, 7)]
    for q, d in pairs:
        for H in (2*q, q*d):
            check_recursion(q, d, H)
    print(f'Passed {cases} interval checks and {2*len(pairs)} exhaustive recursion checks.')
