"""Exact checks for the transition argument. Use --plot for its analytic profile."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path
from sys import argv


def pair_count(h, m):
    n = (h-1) // m
    return n*h - m*n*(n+1)//2


def enumerate_sets(q, m, h):
    table = Counter()
    for n in range(h+1):
        for s in combinations(range(h), n):
            lost_q = n - len({x % q for x in s})
            lost_m = n - len({x % m for x in s})
            assert lost_q == sum(x+q in s for x in s)
            assert lost_m == sum(x+m in s for x in s)
            table[n, lost_q, lost_m] += 1
    return table


def level_checks(q, m, h, table):
    # Exact occupation at level n, normalized by the number of n-subsets.
    # The sum of Bernoulli probabilities at x is a lower bound for the delay.
    for n in range(h+1):
        assert sum(c for (k, _, _), c in table.items() if k == n) == comb(h, n)
    for quota in range(2, q+1):
        lag = Counter()
        for (n, a, b), count in table.items():
            if n-a >= quota > n-b:
                lag[n] += count
        delay = sum(F(c*h, (h-n)*comb(h, n)) for n, c in lag.items())
        assert delay > 0
        for x in (F(1, 5), F(2, 5)):
            prob = sum(c*x**n*(1-x)**(h-n) for n, c in lag.items())
            assert prob <= delay
    return q-1


def moments(q, m, h, table):
    # Weight pairs at distance q by 1/z and pairs at distance m by z.
    # Check both bounds using rational arithmetic, including overlaps.
    a, b = h-q, h-m
    for x in (F(1, 20), F(1, 9), F(1, 6)):
        for z in (F(11, 10), F(3, 2), F(2), F(3)):
            exact = sum(c*x**n*(1-x)**(h-n)*z**(j-i)
                        for (n, i, j), c in table.items())
            base = (1-x*x*(1-1/z))**a
            lower = base*(1+x*x*(z-1)*(1-2*x*(z-1)))**b
            upper = base*(1+x*x*(z-1))**b
            assert lower <= exact <= upper
    return 12


def checks():
    pair_cases = levels = tilts = models = 0
    for h in range(3, 69):
        for m in range(2, h):
            direct = sum(i % m == j % m for i, j in combinations(range(h), 2))
            assert direct == pair_count(h, m)
            pair_cases += 1
    for q in range(3, 11):
        for h in range(q+2, min(2*q, 15)+1):
            for m in range(q+1, h):
                table = enumerate_sets(q, m, h)
                levels += level_checks(q, m, h, table)
                tilts += moments(q, m, h, table)
                models += 1
    print(f"Passed {pair_cases} pair counts, {levels} level comparisons and "
          f"{tilts} moment bounds across {models} two-modulus models.")


def plot():
    import matplotlib as mpl
    import matplotlib.pyplot as plt
    import numpy as np

    mpl.rcParams.update({"svg.hashsalt": "shift-transition", "font.family": "DejaVu Sans"})
    fig, ax = plt.subplots(figsize=(9.4, 4.5))
    fig.subplots_adjust(left=.115, right=.96, top=.84, bottom=.19)
    fig.text(.058, .916, "The delay exponent as the interval grows past p",
             fontsize=16, color="#162943", weight="bold")
    x = np.linspace(0, 2, 900)**2
    y = 1/(np.sqrt(1+x)+np.sqrt(x))**2
    ax.plot(x, y, lw=2.6, color="#006e79")
    ax.fill_between(x, y, color="#dbefed", alpha=.7)
    for c, label, offset in [(0, "Limit  1", (9, -3)), (.125, "1/8 gap   0.500", (9, 7)),
                             (1, "1 gap   0.172", (8, 10)), (3, "3 gaps   0.072", (4, 10))]:
        v = 1/(np.sqrt(1+c)+np.sqrt(c))**2
        ax.plot(c, v, "o", color="#c75a26", markersize=6)
        ax.annotate(label, (c, v), xytext=offset, textcoords="offset points",
                    color="#162943", fontsize=10)
    ax.set(xlim=(-.04, 4), ylim=(0, 1.08), xticks=range(5))
    ax.set_xlabel("Extra interval length in prime gaps     r / (p − q)", labelpad=9)
    ax.set_ylabel("Leading coefficient relative to W", labelpad=9)
    ax.spines[:].set_visible(False)
    ax.tick_params(length=0, pad=6, colors="#46566c")
    ax.set_axisbelow(True)
    ax.grid(axis="y", color="#dae1e9")
    path = Path(__file__).resolve().parents[1] / "transition.svg"
    fig.savefig(path, metadata={"Date": None})
    path.write_text("".join(line.rstrip() + "\n" for line in path.read_text().splitlines()))
    plt.close(fig)


if __name__ == "__main__":
    checks()
    if "--plot" in argv:
        plot()
