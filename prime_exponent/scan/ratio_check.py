"""Exact checks for RATIOS.md, plus an optional SVG plot of the formulas."""

from fractions import Fraction as F
from pathlib import Path
from sys import argv

from lengths_check import collision


def interior(n, u):
    return n*(n+1)**2 / (8*u**2*(2*u-n-1))


def boundary(m, x):
    return (F(m*(m-1), 2) + min(max(x, 0), m))**2 / (2*m**3*(m-1))


def verify(n, q, p, length):
    u = F(length, q)
    delta = F(p-q, q)
    m = n+1
    x = F(length - m*q, p-q)
    tri = F(n*m, 2)
    z = tri + min(max(x, 0), m)
    cq, cp = collision(length, q), collision(length, p)
    a = q*(cq - F(1, length))/2
    assert a == (n*u - tri + max(u-m, 0)) / u**2
    assert q*(cq-cp) / delta == 2*z / u**2
    # The multipliers include a value different from the asymptotic optimum.
    for t in (F(1), F(5, 3)):
        d = delta*t
        gain = d/2*(cq-cp) - d**2/4*(cq-F(1, length))
        beta = z/(2*t*u**2) - a/4
        assert gain == 2*d**2*beta/q
    return (length > m*q) + (length >= m*p)


def check():
    counts = [0, 0, 0]
    for n in range(1, 10):
        m = n+1
        assert boundary(m, 0) == interior(n, F(m)) == F(m-1, 8*m)
        assert boundary(m, m) == interior(m, F(m)) == F((m+1)**2, 8*m*(m-1))
        for q in range(4, 25):
            for p in range(q+1, q+1+q//3):
                for length in range(n*p, (n+2)*q):
                    counts[verify(n, q, p, length)] += 1
    for x in [F(j, 8) for j in range(-16, 41)]:
        assert boundary(2, x) == (1 + min(max(x, 0), 2))**2/F(16)
    print('Ordered-pair checks for n = 1 through 9')
    print('H <= mq, mq < H < mp, H >= mp:', *counts)
    print('Total:', sum(counts))


def plot():
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1080 472" width="1080" height="472" role="img" aria-labelledby="title desc">',
           '<title id="title">Conditional decay rate for finite ratios</title>',
           '<desc id="desc">Between integers the rate falls. At each integer there is a range of possible limits, shown in orange. The right panel expands the range at 3.</desc>',
           '<rect width="1080" height="472" fill="#f8fafc" rx="16"/>',
           '<g font-family="DejaVu Sans, sans-serif" fill="#183047">']
    teal, orange = '#006e69', '#b54b10'

    def label(x, y, text, size=15, anchor='middle', color='#183047', weight='normal'):
        out.append(f'<text x="{x}" y="{y}" font-size="{size}" text-anchor="{anchor}" fill="{color}" font-weight="{weight}">{text}</text>')

    def line(x, y, xx, yy, color='#cfdae4', width=1):
        out.append(f'<path d="M{x:.1f} {y:.1f} L{xx:.1f} {yy:.1f}" stroke="{color}" stroke-width="{width}"/>')

    def curve(points, color):
        xy = ' '.join(f'{x:.2f},{y:.2f}' for x, y in points)
        out.append(f'<polyline points="{xy}" stroke="{color}" fill="none" stroke-width="3.8" stroke-linejoin="round"/>')

    def dot(x, y, color):
        out.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="4.5" fill="white" stroke="{color}" stroke-width="2.5"/>')

    label(28, 35, 'Exponential decay rate of the expected delay', 22, 'start', weight='bold')
    label(76, 75, 'Across limiting ratios', 17, 'start', teal, 'bold')
    label(764, 75, 'At ratio 3', 17, 'start', orange, 'bold')
    line(679, 60, 679, 446)
    X = lambda u: 76 + 132*(u-1.25)
    Y = lambda v: 386 - 411*v
    for j in range(8):
        y = Y(j/10)
        line(76, y, 637, y)
        label(64, y+5, f'{j/10:.1f}', 14, 'end')
    for u in (1.25, 2, 3, 4, 5, 5.5):
        label(X(u), 409, str(u))
    for n in range(1, 6):
        lo, hi = max(n, 1.25), min(n+1, 5.5)
        us = [lo+(hi-lo)*j/96 for j in range(97)]
        curve([(X(u), Y(interior(n, u))) for u in us], teal)
    for m in range(2, 6):
        a, b = Y(boundary(m, 0)), Y(boundary(m, m))
        line(X(m), a, X(m), b, orange, 3.5)
        dot(X(m), a, orange)
        dot(X(m), b, orange)
    label(356, 443, 'Limiting ratio of H to q', 16)
    xx = lambda x: 763 + 89*x
    yy = lambda v: 386 - 820*v
    for v in (F(0), F(1, 12), F(4, 27), F(25, 108), F(1, 3)):
        y = yy(v)
        line(763, y, 1030, y)
        label(751, float(y)+5, str(v), 14, 'end')
    curve([(xx(j/32), yy(boundary(3, F(j, 32)))) for j in range(97)], orange)
    for j in range(4):
        dot(xx(j), yy(boundary(3, j)), orange)
        label(xx(j), 409, str(j))
    label(896, 443, 'Displacement (H − 3q)/(p − q)', 16)
    out.append('</g></svg>')
    target = Path(__file__).resolve().parents[1] / 'ratio-rates.svg'
    target.write_text('\n'.join(out) + '\n', encoding='utf-8')


if __name__ == '__main__':
    check()
    if '--plot' in argv:
        plot()
