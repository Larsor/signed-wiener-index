"""Portable clean build and fail-closed checks for the signed Wiener theorem."""
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

if not __debug__:
    raise SystemExit("Python optimization prohibited")

ROOT = Path(__file__).resolve().parent
TARGET = "SignedWiener.problem1Solved"
TYPE = "TYPE " + TARGET + " : SignedWiener.Problem1"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def snapshot(root):
    files = {}
    for p in root.rglob("*"):
        path = p.relative_to(root)
        if path.parts[0] in {".git", ".lake", "__pycache__"}:
            continue
        require(not p.is_symlink(), f"symlink {path}")
        if p.is_file() and path.as_posix() != "SOURCES.sha256":
            files[path.as_posix()] = hashlib.sha256(p.read_bytes()).hexdigest()
    return "".join(f"{files[n]}  {n}\n" for n in sorted(files)).encode()


def integrity(root, expected):
    require((root / "SOURCES.sha256").read_bytes() == expected, "manifest changed")
    require(snapshot(root) == expected, "source inventory or digest mismatch")
    print("PASS source integrity", root, flush=True)


def run(root, *args):
    print("$", *args, flush=True)
    env = dict(os.environ, PYTHONUTF8="1", NO_COLOR="1")
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "ELAN_TOOLCHAIN", "LEAN_SYSROOT"):
        env.pop(name, None)
    result = subprocess.run(args, cwd=root, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding="utf-8")
    print(result.stdout, end="", flush=True)
    print("exit", result.returncode, flush=True)
    result.check_returncode()
    return result.stdout


def dependencies(text):
    rows = text.splitlines()
    require(rows and all(re.fullmatch(r"DEP \S+", row) for row in rows), "invalid DEP")
    names = {row[4:] for row in rows}
    require(len(rows) == len(names), "duplicate DEP")
    require(TARGET in names and not any("sorryAx" in n for n in names), "target or sorryAx")
    return names


def closure(text, reference):
    rows = text.splitlines()
    require(len(rows) > 2 and rows[0] == TYPE, "missing exact type check")
    match = re.fullmatch(r"AXIOMS #\[([^\]]*)\]", rows[-1])
    require(match and Counter(match[1].split(", ")) == Counter(ALLOWED), "axiom mismatch")
    expected = dependencies(reference)
    actual = dependencies("\n".join(rows[1:-1]))
    require(actual == expected, f"missing {sorted(expected-actual)} extra {sorted(actual-expected)}")
    print("PASS dependency comparison", len(actual), "and exact axiom set")


def reports(text, expected):
    seen = []
    for row in text.splitlines():
        if not row.startswith("'"):
            continue
        match = re.fullmatch(r"'([^']+)' (.*)", row)
        require(match, row)
        name, desc = match.groups()
        seen.append(name)
        axioms = []
        if desc != "does not depend on any axioms":
            match = re.fullmatch(r"depends on axioms: \[(.+)\]", desc)
            require(match, row)
            axioms = match[1].split(", ")
        require(set(axioms) <= ALLOWED and len(set(axioms)) == len(axioms), row)
        if name == TARGET:
            require(set(axioms) == ALLOWED, row)
    require(Counter(seen) == Counter(expected), "axiom report coverage")


def inventory(root):
    expected = []
    for test in ("Audit", "ExtensionAudit", "Proof"):
        for line in (root / f"tests/{test}.lean").read_text(encoding="utf8").splitlines():
            if line.startswith("#print axioms "):
                n = line.split()[-1]
                expected.append(n if n.startswith("SignedWiener.") else "SignedWiener." + n)
    modules = [root / "SignedWiener.lean", *sorted((root / "SignedWiener").glob("*.lean"))]
    thms = set()
    for p in modules + sorted((root / "tests").glob("*.lean")):
        src = p.read_text(encoding="utf8")
        require(not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide)\b", src), p)
        prefix = "SignedWiener." + ("Checks." if p.stem == "Checks" else "")
        thms.update(prefix+n for n in re.findall(r"^(?:@\[simp\] )?theorem (\w+)", src, re.M))
    require(len(modules) == 23 and len(thms) == 194 and thms <= set(expected), "coverage")
    require(len(set(expected)) == 234, "inspection inventory")
    print("23 modules including root, 194 source theorems, 234 distinct audit targets")
    return modules, expected


def build(root):
    modules, expected = inventory(root)
    version = r"\bLean \(version 4\.19\.0,"
    require(re.search(version, run(root, "lean", "--version")), "wrong Lean")
    require("(Lean version 4.19.0)" in run(root, "lake", "--version"), "wrong Lake")
    run(root, "lake", "clean")
    require(re.search(version, run(root, "lake", "env", "lean", "--version")), "Lake Lean")
    log = run(root, "lake", "build")
    for p in modules:
        mod = ".".join(p.relative_to(root).with_suffix("").parts)
        require(re.search(r"Built " + re.escape(mod) + r"\s*$", log, re.M), mod)
    output = [run(root, "lake", "env", "lean", f"tests/{name}.lean")
              for name in ("Audit", "ExtensionAudit", "Proof")]
    reports("\n".join(output), expected)
    print("PASS individual axiom reports")
    observed = run(root, "lake", "env", "lean", "tests/Closure.lean")
    closure(observed, (root / "tests/dependencies.txt").read_text(encoding="utf8"))


def verify():
    print(sys.version, flush=True)
    manifest = (ROOT / "SOURCES.sha256").read_bytes()
    integrity(ROOT, manifest)
    try:
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for row in manifest.decode().splitlines():
                name = row.split("  ", 1)[1]
                p = root / name
                p.parent.mkdir(exist_ok=True, parents=True)
                p.write_bytes((ROOT / name).read_bytes())
            (root / "SOURCES.sha256").write_bytes(manifest)
            integrity(root, manifest)
            try:
                run(root, sys.executable, "-B", "negative.py")
                examples = run(root, sys.executable, "tests/examples.py")
                require(examples == (root / "tests/examples.expected").read_text(), "examples")
                for test in ("arithmetic", "stress", "challenge"):
                    run(root, sys.executable, f"tests/{test}.py")
                build(root)
            finally:
                integrity(root, manifest)
    finally:
        integrity(ROOT, manifest)
    print("PASS clean verification")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf8")
    try:
        verify()
    except subprocess.CalledProcessError as exc:
        raise SystemExit(exc.returncode)
    except FileNotFoundError as exc:
        print(exc, file=sys.stderr)
        raise SystemExit(127)
