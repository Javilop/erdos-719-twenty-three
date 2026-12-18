#!/usr/bin/env python3
"""Regenerate all graph lists, construct and check witnesses, check exact counts."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import os
import shlex
import shutil
import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parents[1]
# q, minimum degree, first edge count, last edge count, expected graphs
BATCHES = [
    (5, 2, 5, 9, 10), (6, 2, 6, 13, 60), (7, 2, 7, 15, 471),
    (8, 2, 8, 17, 6024), (9, 2, 9, 19, 114993), (10, 2, 10, 21, 2949815),
    (11, 2, 11, 22, 52365623), (12, 2, 12, 16, 95809),
]

def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--order", type=int, choices=range(5, 13))
    args = parser.parse_args()
    require(args.workers > 0, "positive worker count required")
    geng = os.environ.get("GENG") or shutil.which("nauty-geng") or shutil.which("geng")
    require(geng, "nauty-geng or geng required")
    with tempfile.TemporaryDirectory() as work:
        verifier = str(Path(work) / "verify")
        sp.run([*shlex.split(os.environ.get("CXX", "c++")), "-std=c++20", "-O3",
                *shlex.split(os.environ.get("CXXFLAGS", "")),
                str(ROOT / "src/verify.cpp"), "-o", verifier], check=True)

        def one(batch):
            n, degree, low, high, expected = batch
            cmd = [verifier, str(n), str(degree), str(high)]
            with sp.Popen([geng, "-q", f"-d{degree}", str(n), f"{low}:{high}"],
                          stdout=sp.PIPE) as stream:
                try:
                    found = sp.run(cmd, stdin=stream.stdout, capture_output=True)
                finally:
                    stream.stdout.close()
                code = stream.wait()
                require(found.returncode == 0, f"{batch} {found.stderr[:512]}")
                require(code == 0, f"geng exit {code} at {batch}")
                detail = list(map(int, found.stdout.split()))
            require(len(detail) == 10 and detail[:3] == [n,degree,expected] and
                    sum(detail[3:9]) == expected and detail[9] == (2 if n in (9, 10) else 0), f"wrong count at {batch}: {detail}")
            return detail

        # Truncation control. The graph reader must reject an incomplete graph6 line.
        bad = sp.run([verifier, "5", "2", "9"], input=b"D\n", capture_output=True, cwd=work)
        require(bad.returncode != 0, "accepted an incomplete line")
        print("Rejected a truncated graph6 line.")
        take = [b for b in BATCHES if args.order is None or b[0] == args.order]
        count = 0
        print("q delta graphs ordinary k1 k2 k3 k4 k5 structural", flush=True)
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            for detail in pool.map(one, take):
                print(*detail, flush=True)
                count += detail[2]
        if args.order is None:
            require(count == 55532805, "total count")
        print(f"Checked {count} graphs and rejected {3 * len(take)} altered witnesses.")


if __name__ == "__main__":
    main()
