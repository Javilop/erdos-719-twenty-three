"""Assemble an isolated Lean project from the two fixed source trees."""
from pathlib import Path
import hashlib
import json
import re
import subprocess as sp
import sys

TEN = "9a569d9609c84646ce537f1a032d06695bd6745b"
FAMILY = "80037b0feeb191137201a16dc5dbcfb46a0f6cba"
HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "formal"


def check(ok, msg):
    if not ok:
        raise SystemExit(msg)


def endpoint(src, name):
    head = "theorem " + name + " ("
    check(src.count(head) == 1, "Missing or duplicate " + name)
    decl = src.split(head)[1].split(":= by", 1)[0]
    check(decl.count(") :\n    ∀") == 1, "Statement format " + name)
    return "".join(decl.split(") :\n", 1)[1].split())


def source(path, rev, filename):
    # Read the object itself, including when a checkout has unrelated local edits.
    return sp.check_output(["git", "-C", str(path), "show", rev + ":formal/" + filename])


if len(sys.argv) != 4:
    raise SystemExit("usage: assemble.py <twenty-one repo> <tight-families repo> <fresh directory>")
ten, family, out = map(Path, sys.argv[1:])
out.mkdir()
dest = out / "formal"
dest.mkdir()
orig = (OLD / "Bridge.lean").read_text()
across = (HERE / "Across.lean").read_text()
for name in ("cover_twenty_three", "with_local_twenty_three", "with_twenty_three"):
    check(endpoint(orig, name) == endpoint(across, name), "Conclusion mismatch " + name)
    print("Identical conclusion after inputs", name)
for name in ("lean-toolchain", "lake-manifest.json"):
    blob = source(ten, TEN, name)
    check(blob == (OLD / name).read_bytes(), "Dependency mismatch " + name)
    (dest / name).write_bytes(blob)
check((dest / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
      "Toolchain mismatch")

seen, math, shared = set(), set(), set()


def copy_module(mod):
    if mod in seen:
        return
    check(re.fullmatch(r"[a-zA-Z0-9_]+", mod), "Unexpected module " + mod)
    seen.add(mod)
    name = mod + ".lean"
    if mod in ("Across", "TransferAudit"):
        blob = (HERE / name).read_bytes()
    elif mod.startswith("Hereditary"):
        blob = source(family, FAMILY, name)
        if mod == "HereditaryEnd":
            for old, new in [(b"ite_eq_left hn", b"if_pos hn"), (b"ite_eq_right hn", b"if_neg hn")]:
                check(blob.count(old) == 1, "Compatibility rename")
                blob = blob.replace(old, new)
    else:
        blob = source(ten, TEN, name)
        if mod not in ("TenDependencies", "Bridge"):
            check(blob == (OLD / name).read_bytes(), "Different shared file " + name)
            shared.add(mod)
    (dest / name).write_bytes(blob)
    for dep in re.findall(r"^import +(\S+)", blob.decode(), flags=re.M):
        if dep.startswith("Mathlib."):
            math.add(dep)
        else:
            copy_module(dep)


copy_module("TransferAudit")
check({"HereditaryDesigns", "HereditaryEquality", "TenDependencies", "Bridge"} <= seen, "Incomplete proof")
check({"Mixed", "Statement", "Packing", "Numbers", "Divisions", "Nine"} <= shared, "Missing definitions")
check(not (seen & {"TransferTwentyThree", "TwentyThree", "Profile23"}), "Old reduction imported")
check("Inputs23" not in "\n".join(p.read_text() for p in dest.glob("*.lean")), "Unexpected Inputs23")
config = source(ten, TEN, "lakefile.toml").decode().split("roots =", 1)[0]
(dest / "lakefile.toml").write_text(config + "roots = " + json.dumps(sorted(seen)) + "\n")
(dest / "MathlibModules.txt").write_text("".join(m + "\n" for m in sorted(math)))
(out / "ci").mkdir()
(out / "ci/fetch.py").write_bytes((HERE.parent / "ci/fetch.py").read_bytes())
files = sorted(p for p in out.rglob("*") if p.is_file())
index = "".join(hashlib.sha256(p.read_bytes()).hexdigest() + "  " + p.relative_to(out).as_posix()
                + "\n" for p in files)
check(index == (HERE / "project.sha256").read_text(), "Unexpected project contents")
print(len(seen), "modules,", len(shared), "shared files identical,",
      len(math), "direct Mathlib imports. Old reduction absent.")
