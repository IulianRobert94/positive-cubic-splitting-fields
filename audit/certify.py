"""Verify every finite trace certificate using only exact integer arithmetic."""
import json
from math import isqrt
from pathlib import Path
from itertools import combinations

def demand(condition, message):
    if not condition:
        raise ValueError(message)

def arithmetic(t, h):
    s = t + h
    def multiply(a, b, modulus=0):
        v = [0]*5
        for i in range(3):
            for j in range(3):
                v[i+j] += a[i]*b[j]
        for i in (4,3):
            v[i-1] += t*v[i]
            v[i-2] -= s*v[i]
            v[i-3] += v[i]
        return tuple(q % modulus if modulus else q for q in v[:3])
    def power(e, modulus=0):
        a = (0, 1, 0) if e >= 0 else (s,-t,1)
        e = abs(e)
        r = (1,0,0)
        while e:
            if e%2:
                r = multiply(r,a,modulus)
            a = multiply(a,a,modulus)
            e //= 2
        return r
    def trace(v):
        return 3*v[0] + t*v[1] + (t*t-2*s)*v[2]
    return multiply, power, trace

def candidates():
    for h in range(1,121):
        if 120%h: continue
        for t in range(-27,28):
            s=t+h
            discriminant=t*t*s*s-4*s**3-4*t**3-27+18*t*s
            # A monic cubic with constant -1 can have only the rational roots +-1.
            if discriminant<0 and -2-2*t-h!=0:
                yield (t,h)

def verify():
    rows=json.loads(Path(__file__).with_name('modcert.json').read_text())
    demand(len(rows)==len(set((v[0],v[1]) for v in rows)), 'duplicate polynomial')
    demand(set((v[0],v[1]) for v in rows)==set(candidates()), 'missing polynomial')
    pairs=set()
    for t,h,roots,p,o in rows:
        demand(p>=3 and all(p%i for i in range(2,isqrt(p)+1)), 'certificate prime')
        demand(o>0 and len(roots)==len({k%o for k in roots}) and 0 in roots,'classes')
        mul,power,trace=arithmetic(t,h)
        demand(all(trace(power(k))==3 for k in roots), 'integral traces')
        ap=power(o,p*p)
        diff=[ap[0]-1,ap[1],ap[2]]
        demand(all(x%p==0 for x in diff), 'bad period')
        B=tuple(x//p for x in diff)
        demand((trace(B)**2-trace(mul(B,B,p)))%p!=0,'degenerate double root')
        actual={i for i in range(o) if (trace(power(i,p))-3)%p==0}
        demand(actual=={k%o for k in roots}, 'unmatched residue')
        demand(all(trace(mul(power(k,p),B,p))%p for k in roots if k), 'non-simple root')
        parameters=sorted(trace(power(-k))-3 for k in roots if k)
        pairs.update((a,b) for a,b in combinations(parameters,2) if 0<a<b)
    return len(rows),sorted(pairs)

if __name__=='__main__':
    count,pairs=verify()
    print(count,'verified prime certificates')
    print(len(pairs),'positive pairs')
    for pair in pairs: print(*pair)
