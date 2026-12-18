"""Exact integer checks for the price inequalities. Python standard library."""
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import re

G = (
    (10, 14, 16, 18, 19, 20, 23, 21),
    (8, 12, 14, 16, 18, 19, 22, 21),
    (8, 11, 12, 15, 17, 19, 21, 17),
    (8, 11, 12, 13, 14, 16, 20, 17),
    (8, 11, 12, 13, 14, 15, 16, 17),
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check_table():
    source = (Path(__file__).resolve().parents[1] / "src/certificate.hpp").read_text()
    table = source.split("bounds[][8] = {")[1].split("};")[0]
    rows = tuple(tuple(map(int, re.findall(r"\d+", row))) for row in table.splitlines() if row.strip())
    require(G == rows, "table differs between implementations")
    for j, row in enumerate(G):
        for base, cost in zip(G[0], row):
            require(cost + 2*j >= base, "point surcharge")


def savings(m, n):
    high = [-1]*8
    for b in range((m-1)//3+1):
        for s in range(m-3*b):
            for a in range(m-b-s+1):
                if 3*b + s + int(a > 0) >= m:
                    continue
                z = m-b-s-a
                for length in range(b+1):
                    for rho in range(a//2+1):
                        t = a-2*rho
                        j = t if t < 2 else 1 + (t+1)//2
                        if 3*length + j >= m:
                            continue
                        value = 13*m + (n-7)*b + s - z - (b-length)*(n-10) - rho
                        high[b] = max(high[b], value)
    require(max(high) < 23*n+4, "price bound")
    return high


def degrees():
    # An entry (p,q) at a point of the shadow contributes g to the link sum.
    # For p>=13 use row 11, then deduct the global surcharge at the end.
    prices = {p: 1000 for p in range(11, 18)}
    good = {p: 0 for p in prices}
    bounds = (50, 51, 54, 56)
    for ds in combinations_with_replacement(range(5, 13), 13):
        total = sum(ds)
        if total % 2:
            continue
        e = total//2
        # The k largest degrees count each edge at most once,
        # except the at most C(k,2) edges with both endpoints there.
        if any(sum(ds[-k:]) > e + comb(k, 2) for k in range(1, 14)):
            continue
        for p in prices:
            if e < 4*p+8:
                continue
            ok = True
            for q in set(ds):
                child = 2*p+1-q//2
                if child > 30 or (child >= 20 and e-q < bounds[min(child, 23)-20]):
                    ok = False
                    break
            if not ok:
                continue
            good[p] += 1
            g = sum(G[int(p == 12)][q-5] for q in ds)
            if p >= 13:
                g -= 2*(24-p)
            prices[p] = min(prices[p], g)
    require(min(good.values()) > 0 and min(prices.values()) >= 217, "order thirteen")
    return prices, good


def main():
    check_table()
    for m in (22, 23):
        n = m-8
        top = 14*m-2+(n-10)*((m-1)//3)
        require(top < 24*n and top+(m-1)//3 < 23*(n+1), "number of points")
        print("m", m, "upper prices by book count", *savings(m, n))
    require(14*23-2+4*7 == 348 and (348-14*23)//2 == 13, "budget")
    prices, good = degrees()
    print("order 13, admissible degree lists by p", *good.values())
    print("order 13, lower bounds on three times link size", *prices.values())
    for n, blocks, link in ((12, 51, 78), (13, 65, 78), (14, 91, 73)):
        left, right = n*link, (23*comb(n, 4)//blocks)*4
        require(left > right, "packing average")
        print("support", n, "incompatible lower and upper", left, right)


if __name__ == "__main__":
    main()
