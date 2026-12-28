#!/usr/bin/env python3
"""Check a graph6 stream as it passes from geng to the repository's verifier."""
from collections import Counter
from functools import cache
from math import comb, factorial, gcd, prod
import os
import subprocess as sp
import sys

# Evaluate the edge enumerator at X. Decode only after exact orbit averaging.
X = 1 << 67

def parts(n, least=1):
    if n == 0:
        yield ()
    for a in range(least, n+1):
        for rest in parts(n-a, a):
            yield (a,) + rest

def z(cycles):
    return prod(a**k * factorial(k) for a, k in Counter(cycles).items())

def internal(a):
    # (orbit size, multiplicity) on one cycle of length a.
    return [(a, (a-1)//2)] + ([(a//2, 1)] if a % 2 == 0 else [])

@cache
def fixed(free, limited):
    if not limited:
        value = 1
        for i, a in enumerate(free):
            for size, copies in internal(a):
                value *= (1 + X**size)**copies
            for b in free[:i]:
                g = gcd(a, b)
                value *= (1 + X**(a*b//g))**g
        return value
    (a, room), *rest = limited
    # Group orbits touching the first limited cycle. A group can debit
    # a second limited cycle, identified by its position in rest.
    groups = [(s, k, -1, 2*s//a) for s, k in internal(a)]
    for b in free:
        g = gcd(a, b)
        groups.append((a*b//g, g, -1, b//g))
    for j, (b, _) in enumerate(rest):
        g = gcd(a, b)
        groups.append((a*b//g, g, j, b//g))

    def visit(i, left):
        if i == len(groups) or left == 0:
            return fixed(free, tuple(sorted(rest)))
        size, copies, j, debit = groups[i]
        cap = min(copies, left // debit)
        if j >= 0:
            b, allowance = rest[j]
            cap = min(cap, allowance // (size//b))
        total = 0
        for t in range(cap+1):
            if j >= 0:
                rest[j] = (b, allowance-t*(size//b))
            cost = t*debit
            total += comb(copies, t) * X**(size*t) * visit(i+1, left-cost)
        if j >= 0:
            rest[j] = (b, allowance)
        return total

    return visit(0, room)

def census(n, degree):
    total = 0
    for i in range(n+1):
        for free in parts(i):
            for bad in parts(n-i):
                weight = factorial(n) // (z(free)*z(bad))
                limits = tuple((a, degree-1) for a in bad)
                total += (-1)**len(bad) * weight * fixed(free, limits)
    total, rem = divmod(total, factorial(n))
    if rem or total < 0:
        raise ValueError("orbit averaging")
    counts = []
    for _ in range(comb(n, 2)+1):
        total, c = divmod(total, X)
        counts.append(c)
    if total:
        raise ValueError("edge degree")
    return counts

def parameters(args):
    q, flag, order, interval = args
    n = int(order)
    low, high = map(int, interval.split(":"))
    if not (q == "-q" and 5 <= n <= 12 and 0 <= low <= high <= comb(n,2)
            and (flag in ("-d2", "-d3") or (n == 12 and flag in ("-D6", "-D7")))):
        raise ValueError("unexpected batch")
    deg = int(flag[2:])
    if flag[1] == "d":
        counts = census(n, deg)
        bounds = n, deg, n-1, low
    else:
        counts = census(n, n-1-deg)[::-1]
        bounds = n, 0, deg, low
    return [*bounds, *counts[low:high+1]]

def main(args):
    batch = parameters(args)
    check = [os.environ["ORBIT_FILTER"], *map(str, batch)]
    with sp.Popen([os.environ["REAL_GENG"], *args], stdout=sp.PIPE) as stream:
        try:
            code = sp.run(check, stdin=stream.stdout).returncode
        finally:
            stream.stdout.close()
        if stream.wait() or code:
            raise RuntimeError("generator or orbit filter failed")

if __name__ == "__main__":
    main(sys.argv[1:])
