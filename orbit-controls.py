"""Negative controls with unchanged graph counts, and small labelled audits."""
from itertools import combinations
from runpy import run_path
import subprocess as sp
from random import Random
from math import comb

if not __debug__:
    raise RuntimeError("Run controls without Python optimization")

def graph6(n, deleted):
    bits = ''.join('0' if (i,j) in deleted else '1' for j in range(1,n) for i in range(j))
    bits += '0'*(-len(bits)%6)
    return chr(63+n) + ''.join(chr(63+int(bits[i:i+6],2)) for i in range(0,len(bits),6)) + '\n'

def audit(rows, want):
    p=sp.run(['./orbit-filter','5','2','4','8','2'],input=''.join(rows),capture_output=True,text=True)
    assert (p.returncode != 0)==bool(want)
    if want:
        assert want in p.stderr,p.stderr
    else:
        assert p.stdout==''.join(rows)
    print(repr(''.join(rows)),want or 'pass')

x=graph6(5,{(0,1),(0,2)})
y=graph6(5,{(1,4),(2,4)})
z=graph6(5,{(0,1),(2,3)})
audit([x,z],'')
audit([x,y],'isomorphic records')
audit([x],'missing records')
audit([x,x[:2]],'record')
audit([x,graph6(5,{(0,1)})],'edge bucket')
audit([x,x[:2]+chr(ord(x[2])+1)+'\n'],'padding')

count=run_path("orbit-count.py")["census"]
assert count(5,2)[8] == 2

rng=Random(338719)
for n in range(2,7):
    N=comb(n,2)
    bins=[[0]*(N+1) for _ in range(n)]
    seen=set()
    pairs=list(combinations(range(n),2))
    for mask in range(1<<N):
        if mask in seen:continue
        degrees=[0]*n
        for i,(a,b) in enumerate(pairs):
            degrees[a]+=(mask>>i)&1
            degrees[b]+=(mask>>i)&1
        for d in range(1+min(degrees)):
            bins[d][mask.bit_count()]+=1
        queue=[mask]
        seen.add(mask)
        for g in queue:
            for a in range(n-1):
                h=g
                for b in range(n):
                    if b in (a,a+1):continue
                    i=pairs.index(tuple(sorted((a,b))))
                    j=pairs.index(tuple(sorted((a+1,b))))
                    if ((g>>i)^(g>>j))&1: h^=(1<<i)|(1<<j)
                if h not in seen:
                    seen.add(h)
                    queue.append(h)
    assert len(seen)==1<<N
    for d,profile in enumerate(bins):
        if d: assert count(n,d)==profile
    print(n, len(seen), sum(bins[0]), "all positive minimum-degree thresholds and edge buckets pass")

for n in range(5,13):
    N=comb(n,2)
    for k in range(8):
        pairs=list(combinations(range(n),2))
        deleted=set(rng.sample(pairs, rng.randrange(3,N-2)))
        def record(order):
            return graph6(n,{tuple(sorted((order[a],order[b]))) for a,b in deleted})
        order=list(range(n))
        original=record(order)
        rng.shuffle(order)
        altered=record(order)
        p=sp.run(['./orbit-filter',str(n),'0',str(n-1),str(N-len(deleted)),'2'],input=original+altered,capture_output=True,text=True)
        assert p.returncode!=0 and 'isomorphic records' in p.stderr,p.stderr
print('64 random relabeling duplicates rejected')
