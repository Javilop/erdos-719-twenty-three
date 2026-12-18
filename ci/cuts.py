"""Shadow cuts and the residual degree tests, with no external Python packages."""
import argparse
import os
import shlex
import shutil
import subprocess as sp
import tempfile
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from pathlib import Path
from prices import G, require

ROOT = Path(__file__).resolve().parents[1]
# absent pairs, max absent degree, minimum price, inputs, surviving cuts
BATCHES = [
    (17, 7, 20, 7646731, 0), (16, 7, 21, 2884844, 0),
    (13, 7, 22, 119301, 0), (11, 7, 23, 12711, 0),
    (10, 6, 23, 4129, 32), (9, 6, 23, 1389, 263),
    (7, 6, 25, 174, 0), (6, 6, 25, 68, 11), (5, 6, 25, 26, 26),
    (4, 6, 27, 11, 0), (2, 6, 29, 2, 0),
]


def inspect(code, m, d, price):
    require(len(code) == 12 and code[0] == 75 and all(63 <= v <= 126 for v in code), "graph6")
    vertices = set(range(12))
    adj = [vertices - {i} for i in range(12)]
    j = 0
    for v in range(1, 12):
        for u in range(v):
            if (code[1+j//6]-63) & (32 >> (j % 6)):
                adj[u].remove(v)
                adj[v].remove(u)
            j += 1
    deg = list(map(len, adj))
    require(min(deg) >= 11-d and sum(deg) == 2*(66-m), "shadow degree")
    # Independent cut counts on every surviving graph.
    degsum = [0]*2048
    for side in range(1, 2048):
        x = (side & -side).bit_length()-1
        rest = side ^ (1 << x)
        degsum[side] = degsum[rest] + deg[x] - 2*sum((rest >> y) & 1 for y in adj[x])
    require(66-m-max(degsum) >= price, "missed cut")
    row = (price-23)//2
    require(row in (0, 1), "unexpected price")
    base = sum(G[row][q-5] for q in deg)
    if base >= 232:
        return base, 0
    require(row == 0, "unexpected low degree sum")
    # Pick the best single five-neighbour argument. Never add savings
    # from two different choices of the reference vertex.
    extra = 0
    for u in vertices:
        if deg[u] != 5:
            continue
        a = adj[u]
        b = vertices - a - {u}
        if any(y not in adj[x] for x, y in combinations(a, 2)):
            return None  # q=5 requires a clique on the five neighbours
        inside = {x for x in a if deg[x] == 10}
        outside = {x for x in b if deg[x] == 10 and inside <= adj[x]}
        extra = max(extra, min(len(inside)-1, 2*len(outside)))
    require(base + extra >= 232, "low shadow")
    return base, extra


def parse(data, batch):
    m, d, price, count, left = batch
    lines = data.splitlines()
    require(len(lines) == left+1, "graph count")
    require(lines[-1].split() == [b"counts", *(str(x).encode() for x in batch)], "totals")
    require(len(set(lines[:-1])) == left, "duplicate survivor")
    result = [inspect(s, m, d, price) for s in lines[:-1]]
    kept = [v for v in result if v is not None]
    return (*batch, min((a+b for a, b in kept), default="-"),
            result.count(None), sum(b != 0 for a, b in kept))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=3)
    args = parser.parse_args()
    require(args.workers > 0, "positive worker count required")
    geng = os.environ.get("GENG") or shutil.which("nauty-geng") or shutil.which("geng")
    require(geng, "nauty-geng or geng required")
    with tempfile.TemporaryDirectory() as work:
        verifier = str(Path(work) / "cuts")
        sp.run([*shlex.split(os.environ.get("CXX", "c++")), "-std=c++20", "-O3",
                *shlex.split(os.environ.get("CXXFLAGS", "")),
                str(ROOT / "src/cuts.cpp"), "-o", verifier], check=True)

        def one(batch):
            m, d, price, _, _ = batch
            with sp.Popen([geng, "-q", f"-D{d}", "12", f"{m}:{m}"], stdout=sp.PIPE) as stream:
                try:
                    found = sp.run([verifier, str(m), str(d), str(price)],
                                   stdin=stream.stdout, capture_output=True)
                finally:
                    stream.stdout.close()
                code = stream.wait()
                require(code == 0 and found.returncode == 0, f"{batch} {code} {found.stderr[:512]}")
            return parse(found.stdout, batch)

        fail = sp.run([verifier, "5", "6", "25"], input=b"K???\n", capture_output=True, cwd=work)
        require(fail.returncode != 0, "accepted a truncated graph")
        print("absent max-degree price graphs survivors minimum excluded strengthened", flush=True)
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            rows = list(pool.map(one, BATCHES))
        for row in rows:
            print(*row)
        require(sum(x[3] for x in rows) == 10669386, "total count")
        require(sum(x[-2] for x in rows) == 1, "exclusion count")
        require(sum(x[-1] for x in rows) == 2, "strengthening count")
        print("Checked all shadow batches and rejected a truncated graph.")


if __name__ == "__main__":
    main()
