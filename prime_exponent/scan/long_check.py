"""Check the long-interval estimates using exact residue class sizes."""
from fractions import Fraction as F
from math import gcd

from lengths_check import collision


def pair_probability(length, modulus):
    """Each class has size either a or a+1, with b larger classes."""
    a, b = divmod(length, modulus)
    return F((modulus-b)*a*a + b*(a+1)**2, length**2)


def check(q, p, length, enumerate_classes=False):
    assert 1 < q < p <= length and gcd(q, p) == 1
    probs = [pair_probability(length, m) for m in (q, p, q*p)]
    if enumerate_classes:
        assert probs == [collision(length, m) for m in (q, p, q*p)]
    cq, cp, joint = probs
    r, u = F(p, q), F(length, q)
    a = (q*cq - 1/u)/2
    contrast = q*(cq-cp)/(r-1)
    tilt = (contrast-a)/4
    lo, hi = length//p, length//q
    assert lo*(lo+1) <= contrast*u**2 <= hi*(hi+1)
    assert 1/r**2 - 1/u <= contrast <= 1 + 1/u
    assert F(1, 2) - 1/u <= a <= F(1, 2)
    assert 1/(4*r**2) - 1/(4*u) - F(1, 8) <= tilt <= F(1, 8) + 1/(2*u)
    assert 0 <= q*joint <= 1/u + F(2, p)
    if length <= p*q:
        assert joint == F(1, length)
    if length == p*q:
        assert (q*cq, q*cp, q*joint) == (1, 1/r, F(1, p))


if __name__ == '__main__':
    counts = [0, 0, 0]
    for q in range(2, 17):
        for p in range(q+1, 2*q):
            if gcd(q, p) != 1:
                continue
            for length in range(p, 2*p*q+2):
                check(q, p, length, enumerate_classes=True)
                counts[(length >= p*q) + (length > p*q)] += 1
    print('Enumerated classes for H < pq, H = pq, H > pq:', *counts)
    extra = 0
    for digits in (4, 12, 40, 100):
        q = 10**digits
        p = q+1
        for length in (p, digits*q+1, p*q-1, p*q, p*q+1, q**4+3, q**10+7):
            check(q, p, length)
            extra += 1
    print('Large integer cases:', extra)
    print('Total:', sum(counts)+extra)
