"""Check the interval formulas by counting ordered pairs with equal residues."""

from fractions import Fraction as F


def collision(length, modulus):
    return F(sum(len(range(i, length, modulus))**2
                 for i in range(modulus)), length**2)


def check(q, p, length):
    u, r = F(length, q), F(p, q)
    d = r - 1
    a = (collision(length, q) - F(1, length)) * q / 2
    b = (collision(length, p) - F(1, length)) * q / 2
    tilt = (a - b) / (2 * d) - a / 4
    e = F(max(length - 2 * q, 0), p - q)
    assert e == max(u - 2, 0) / d
    if length >= 2 * p:
        assert tilt >= F(1, 12) - d / 2
        return 'late'
    assert length < 3 * q
    assert a == (u - 1 + d * e) / u**2
    assert b == (u - r) / u**2
    assert tilt == (3 - u + (3 - r) * e) / (4 * u**2)
    assert 2 * (a - b) / d == 2 * (1 + e) / u**2
    return 'early'


if __name__ == '__main__':
    counts = {'early': 0, 'late': 0}
    for q in range(4, 41):
        for p in range(q + 1, q + q // 4 + 1):
            for length in range(p, 5 * q + 1):
                counts[check(q, p, length)] += 1
    print(f"Checked {counts['early']} early and {counts['late']} late intervals.")
