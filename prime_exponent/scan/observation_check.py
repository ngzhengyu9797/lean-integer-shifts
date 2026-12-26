"""Enclose both occupancies with dyadic intervals and certify first crossings.

Uses the stored prime indices in decay.csv. No floating-point arithmetic.
Run with --write to regenerate observation.csv, or without to verify it.
"""
import argparse
import csv
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent


def mul(a, b, scale):
    """Outward rounding for nonnegative intervals in units of 1/scale."""
    return (a[0]*b[0]//scale, (a[1]*b[1]+scale-1)//scale)


def classes(H, m):
    size, count = divmod(H, m)
    return [(n, s) for n, s in ((m-count, size), (count, size+1)) if n]


def mean(groups, powers, scale):
    # The powers enclose (1 - size/H)^t for each class size.
    return tuple(sum(n*(scale-powers[s][j]) for n, s in groups) for j in (1, 0))


def crossing(N, q, p, H):
    scale = 1 << (2*N.bit_length() + 160)
    groups = (classes(H, q), classes(H, p))
    sizes = {s for group in groups for _, s in group}
    base = {s: divmod((H-s)*scale, H) for s in sizes}
    unit = {s: (v, v + int(rem != 0)) for s, (v, rem) in base.items()}

    def times(left, right):
        return {s: mul(left[s], right[s], scale) for s in sizes}

    def means(powers):
        return tuple(mean(group, powers, scale) for group in groups)

    table = [unit]
    for _ in range((2*N).bit_length()-1):
        table.append(times(table[-1], table[-1]))
    # Greedily find the last integer with midpoint strictly below N.
    t = 0
    current = {s: (scale, scale) for s in sizes}
    for j in reversed(range(len(table))):
        candidate = times(current, table[j])
        a, b = means(candidate)
        if a[1]+b[1] < 2*N*scale:
            t += 1 << j
            current = candidate
        elif a[0]+b[0] < 2*N*scale:
            raise ArithmeticError("insufficient precision to decide the crossing")

    prev = means(current)
    a, b = means(times(current, unit))
    assert prev[0][1]+prev[1][1] < 2*N*scale <= a[0]+b[0]
    assert a[1]+b[1] < 2*(N+1)*scale
    assert N <= t+1 <= 2*N and (t-N)*q <= 4*N**2
    return t+1, a, b, scale


def decimal(x):
    # Round to eight decimal places using exact nearest-even rounding.
    n = round(x*10**8)
    return f"{'-' if n < 0 else ''}{abs(n)//10**8}.{abs(n)%10**8:08d}"


def threshold(N, bounds, scale, width):
    lo, hi = [decimal((N-Fraction(v, scale))/width) for v in bounds[::-1]]
    assert lo == hi, "interval too wide for rounding"
    return lo


def small_checks():
    count = 0
    for N in range(2, 7):
        for q in range(2*N+1, 2*N+6):
            for p in range(q+1, 2*q):
                for H in (2*q, p*q):
                    t, a, b, scale = crossing(N, q, p, H)
                    def exact(m, n):
                        return sum(1-Fraction(H-len(range(i, H, m)), H)**n
                                   for i in range(m))
                    assert exact(q, t-1)+exact(p, t-1) < 2*N
                    assert 2*N <= exact(q, t)+exact(p, t)
                    for m, pair in ((q, a), (p, b)):
                        assert pair[0] <= scale*exact(m, t) <= pair[1]
                    count += 1
    return count


def rows():
    yield ['k', 'first_index', 'second_index', 'length', 'first_crossing',
           'crossing_over_N', 'threshold_q', 'threshold_p']
    with (HERE/'decay.csv').open() as f:
        for row in csv.DictReader(f):
            k, i, j = (int(row[key]) for key in ('k', 'first_index', 'second_index'))
            N = 2**k
            q, p = 1+2*N*i, 1+2*N*j
            assert q < p and (p >= 2*q) == bool(int(row['p_ge_2q']))
            if p >= 2*q:
                continue
            width = Fraction((p-q)*N*N, q*q)
            for name, H in [('2q', 2*q), ('pq', p*q)]:
                t, a, b, scale = crossing(N, q, p, H)
                yield [str(k), str(i), str(j), name, str(t), decimal(Fraction(t, N)),
                       threshold(N, a, scale, width), threshold(N, b, scale, width)]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    print('Small cases checked against exact fractions:', small_checks())
    table = list(rows())
    assert len(table) == 443
    path = HERE/'observation.csv'
    if args.write:
        with path.open('w', newline='') as f:
            csv.writer(f, lineterminator='\n').writerows(table)
    with path.open() as f:
        assert list(csv.reader(f)) == table
    print('Verified first crossings and rounded thresholds:', len(table)-1)
