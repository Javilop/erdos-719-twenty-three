"""Run in the assembled formal directory with the project's Lean on PATH."""
from pathlib import Path
import re
import subprocess as sp
import tempfile


def check(ok, msg):
    if not ok:
        raise SystemExit(msg)


src = Path("TransferAudit.lean").read_text()
names = re.findall(r"^#print axioms (\w+)$", src, re.M)
check(len(set(names)) == len(names) == 14, "audit list")
cmd = ["lean", "-j1", "-s65536", "-DwarningAsError=true"]
good = sp.check_output(cmd + ["TransferAudit.lean"], text=True, stderr=sp.STDOUT)
expected = ["'Sauer.Links.HereditaryTransfer." + name +
            "' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in names]
check(good.splitlines() == expected, "Unexpected axiom output\n" + good)
print(good.strip(), flush=True)

edits = (
    ("residual price", "C.card ≤ 2*Q.card", "C.card ≤ 1*Q.card"),
    ("full instead of residual", "∀ U ∈ T \\ Q,", "∀ U ∈ T,"),
    ("gap cover price", "tau 3 A ≤ 3 * nup A", "tau 3 A ≤ 2 * nup A"),
    ("four-set packing cap", "c : Limited 24 A", "c : Limited 25 A"),
    ("general-rank cover cap", "Limited 23 A → Paid", "Limited 24 A → Paid"),
    ("local support cap", "Mixed r 23 11", "Mixed r 23 12"),
    ("original decomposition cap", "M.card ≤ 23)", "M.card ≤ 24)"),
    ("extended decomposition cap", "M.card ≤ 24)", "M.card ≤ 25)"),
)
with tempfile.TemporaryDirectory() as work:
    path = Path(work) / "Changed.lean"
    for label, old, new in edits:
        check(src.count(old) == 1, "Edit did not match exactly once: " + label)
        text = src.replace(old, new).split("#print axioms", 1)[0] + "end Sauer.Links.HereditaryTransfer\n"
        path.write_text(text)
        result = sp.run(cmd + [str(path)], text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
        output = result.stdout
        check(result.returncode == 1 and "type mismatch" in output.lower()
              and output.count("error") == 1 and "Changed.lean:" in output,
              "Unexpected result for " + label + "\n" + output[:2000])
        print("Rejected", label, flush=True)
print("All eight statement changes rejected.")
