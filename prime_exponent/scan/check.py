"""Find the two least primes 1 modulo 2^(k+1), with elementary certificates.
Uses only Python integer arithmetic. Fails rather than guessing on inconclusive tests.
Run with python3 check.py to regenerate primes.csv and the summary.
"""
import csv
from fractions import Fraction
from math import isqrt
from pathlib import Path

def decide(n):
    for a in range(2, 200):
        if n % a == 0:
            return n == a, a
    if n < 1000000:
        for d in range(200, isqrt(n)+1):
            if n % d == 0:
                return False, d
        return True, 0
    for a in range(2, 200):
        u = pow(a, (n-1)//2, n)
        if u == n-1:
            # For each prime d | n, the order of a modulo d is divisible
            # by the whole 2-part of n-1. Thus d > sqrt(n).
            if ((n-1) & -(n-1))**2 <= n:
                raise ArithmeticError(('insufficient 2-part', n))
            return True, a
        if u*u % n != 1:
            return False, a
    raise ArithmeticError(('inconclusive', n))

def pair(k):
    N = 1 << k
    hit = []
    for j in range(1, 100000):
        confirmed, cert = decide(1+2*N*j)
        if confirmed:
            hit.append((j, cert))
            if len(hit) == 2:
                return hit
    raise ArithmeticError(('search limit', k))

def run():
    rows = []
    for k in range(1, 513):
        (j,b),(l,c) = pair(k)
        N = 1 << k
        q = 1+2*N*j
        y3 = Fraction(q**3, N**4)
        rows.append((k,j,l,l-j,b,c,y3))
    out = Path(__file__).with_name('primes.csv')
    with out.open('w', newline='') as f:
        w = csv.writer(f,lineterminator='\n')
        w.writerow(['k','j_first','j_second','gap_steps','first_base','second_base','q_over_N43_approx'])
        for *row, y3 in rows:
            w.writerow(row+[format(float(y3)**(1/3),'.10g')])
    print('k range: 1..512. Candidates classified:', sum(r[2] for r in rows))
    for lo,hi in [(1,512),(84,512),(128,512),(256,512)]:
        seg=[r for r in rows if lo<=r[0]<=hi]
        k,j,l,g,_,_,y3=max(seg,key=lambda r:r[-1])
        print(f'{lo}..{hi}   maximum q/N^(4/3) approx {float(y3)**(1/3):.10g} at k={k}, j={j}, l={l}, gap={g}')
        print('   count q >= N^(4/3):',sum(r[-1]>=1 for r in seg))
        print('   count 80q <= N^(4/3):',sum(r[-1]*80**3<=1 for r in seg))
    print('Last k with 80q > N^(4/3):',max(r[0] for r in rows if r[-1]*80**3>1))
    print('All comparisons use rational cubes. Ratios in decimal are illustrative.')
if __name__ == '__main__':
    run()
