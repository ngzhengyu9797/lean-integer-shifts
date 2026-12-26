"""Check alternating residue mean gaps using integer arithmetic and small words."""

from collections import Counter
from itertools import product
from math import comb


def check(H, q, d, t, sizes):
    # Scale all probabilities and expectations by H**t.
    def occupancy(p):
        return sum(H**t - (H - n)**t for n in sizes[p])

    gap = occupancy(d) - occupancy(q)
    if H <= 5 and t <= 4:
        def distinct(word, p):
            return len({x % p for x in word})

        assert gap == sum(distinct(word, d) - distinct(word, q)
                          for word in product(range(H), repeat=t))

    def contribution(r):
        if r > t:
            return 0
        delta = sum(n**r for n in sizes[q]) - sum(n**r for n in sizes[d])
        return comb(t, r) * delta * H**(t-r)

    pair = contribution(2)
    triple = contribution(3)
    assert 0 <= (pair - gap)*3*q <= 4*max(t-2, 0)*pair
    assert 0 <= (gap - pair + triple)*q*q <= max(t-2, 0)*max(t-3, 0)*pair
    partial = 0
    for k in range(t+1):
        term = contribution(k+2)
        assert 0 <= (-1)**k * (gap - partial) <= term
        partial += (-1)**k * term
    assert partial == gap


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so all assertions are enabled.')
    count = 0
    for H in range(1, 31):
        sizes = {p: list(Counter(i % p for i in range(H)).values())
                 for p in range(1, H+1)}
        for q in range(1, H+1):
            for d in range(q, H+1):
                for t in range(11):
                    check(H, q, d, t, sizes)
                    count += 1
    print(f'Passed {count} exact cases, including 175 exhaustive word checks.')
