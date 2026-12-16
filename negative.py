"""Exercise rejection paths with synthetic input. No Lean result is implied."""
import subprocess
import sys
import tempfile
from pathlib import Path

if not __debug__:
    raise SystemExit("Python optimization prohibited")

import verify as v


def rejects(label, operation):
    try:
        operation()
    except ValueError as exc:
        print("REJECT", label, exc)
    else:
        raise RuntimeError("accepted " + label)


def main():
    root = v.ROOT
    ref = (root / "tests/dependencies.txt").read_text(encoding="utf8")
    ax = "AXIOMS #[Classical.choice, propext, Quot.sound]"
    valid = v.TYPE + "\n" + ref + ax + "\n"
    print("Synthetic control using candidate reference")
    v.closure(valid, ref)
    for label, bad in [
        ("missing", valid.replace("DEP SignedWiener.weighted\n", "")),
        ("extra", valid.replace(ax, "DEP Extra\n" + ax)),
        ("substitution", valid.replace("DEP SignedWiener.weighted\n", "DEP Extra\n")),
        ("duplicate", valid.replace(ax, "DEP Acc\n" + ax)),
        ("sorry", valid.replace(ax, "DEP sorryAx\n" + ax)),
        ("extra axiom", valid.replace("Quot.sound]", "Quot.sound, Other]")),
        ("missing axiom", valid.replace("propext, ", "")),
        ("duplicate axiom", valid.replace("propext,", "propext, propext,")),
        ("two reports", valid + ax),
        ("missing report", valid.replace(ax, "")),
        ("type", valid.replace(v.TYPE, v.TYPE + " → False")),
        ("malformed", valid.replace("DEP Acc\n", "DEP  Acc\n")),
    ]:
        rejects(label, lambda: v.closure(bad, ref))
    rejects("short reference", lambda: v.closure(valid, ref.replace("DEP Acc\n", "")))
    rejects("individual axiom", lambda: v.reports("'x' depends on axioms: [Other]", ["x"]))
    rejects("absent report", lambda: v.reports("", ["x"]))
    with tempfile.TemporaryDirectory() as folder:
        d = Path(folder)
        f = d / "sample"
        f.write_bytes(b"before")
        expected = v.snapshot(d)
        m = d / "SOURCES.sha256"
        m.write_bytes(expected)
        v.integrity(d, expected)
        f.write_bytes(b"after")
        rejects("changed source", lambda: v.integrity(d, expected))
        m.write_bytes(v.snapshot(d))
        rejects("changed manifest", lambda: v.integrity(d, expected))
    for file in ("verify.py", "negative.py", "tests/examples.py", "tests/arithmetic.py",
                 "tests/challenge.py", "tests/stress.py"):
        p = subprocess.run([sys.executable, "-O", file], cwd=root, capture_output=True)
        v.require(p.returncode != 0 and b"optimization prohibited" in p.stderr, file)
        print("REJECT optimized", file)
    try:
        v.run(root, sys.executable, "-c", "raise SystemExit(37)")
    except subprocess.CalledProcessError as exc:
        v.require(exc.returncode == 37, "lost child status")
    else:
        raise RuntimeError("ignored failure")
    print("PASS negative controls")


if __name__ == "__main__":
    main()
