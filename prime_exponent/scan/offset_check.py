"""Exact finite checks for the two collision breakpoints in OFFSET.md."""

from fractions import Fraction as F
from lengths_check import collision


def verify(q, p, length):
    u = F(length, q)
    delta = F(p - q, q)
    x = F(length - 2*q, p - q)
    z = 1 + min(max(x, 0), 2)
    cq = collision(length, q)
    cp = collision(length, p)
    a = (cq - F(1, length)) * q / 2
    assert u == 2 + delta*x
    assert q * (cq - cp) / delta == 2*z / u**2
    d = delta*z
    beta = 1 / (2*u**2) - a/4
    gain = d / 2 * (cq - cp) - d**2 / 4 * (cq - F(1, length))
    assert gain == 2 * d**2 * beta / q
    return (length > 2*q) + (length >= 2*p)


if __name__ == '__main__':
    cases = [0, 0, 0]
    for q in range(4, 51):
        for p in range(q + 1, 2*q):
            for length in range(p, 3*q):
                cases[verify(q, p, length)] += 1
    print('Exact pair-count and gain checks')
    for name, count in zip(('H <= 2q', '2q < H < 2p', 'H >= 2p'), cases):
        print(name, count)
    print('Total', sum(cases))
