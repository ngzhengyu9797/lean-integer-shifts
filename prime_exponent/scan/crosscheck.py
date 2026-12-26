"""Optional second calculation. Uses SymPy 1.14 as a consistency check,
not as the source of the primality certificates in check.py."""
from csv import DictReader
from pathlib import Path
from fractions import Fraction
from sympy import isprime

with Path(__file__).with_name("primes.csv").open() as f:
    rows=list(DictReader(f))
assert [int(r["k"]) for r in rows]==list(range(1,513))
extra=[]
for r in rows:
    k=int(r["k"])
    N=1<<k
    i,j=int(r["j_first"]),int(r["j_second"])
    assert j-i==int(r["gap_steps"])
    assert [b for b in range(1,j+1) if isprime(1+2*N*b)]==[i,j]
    if k>=84:
        q=1+2*N*i
        # Cube of the nonconstant term 10^50 L (80 y)^16.
        extra.append((10**150*N*Fraction((80*q)**3,N**4)**16,k))
v,k=max(extra)
assert v<1
print('All 512 pairs agree with the separate SymPy scan.')
print('For 84 <= k <= 512, the nonconstant term of the Lean upper bound is below 1.')
print('Its maximum is approximately', float(v)**(1/3), 'at k =', k)
