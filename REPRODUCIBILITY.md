# Reproducing the formal check

Start from a clean checkout of [the repository](https://github.com/Larsor/signed-wiener-index) or an extracted source archive including hidden files. Record the revision and compare the SHA-256 of `SOURCES.sha256` with a trusted release record. Use `Get-FileHash .\SOURCES.sha256` on Windows or `sha256sum SOURCES.sha256` on Linux. A matching manifest alone does not authenticate its publisher. Keep LF line endings. Verify the distribution hash through a trusted channel before executing code. Use a trusted Elan installation on PATH, the pinned Lean toolchain and standard Python 3.12 or 3.14. Python 3.14 was used on the Windows workstation that reproduced the proof. No additional Lake or Python packages are required. When the pin is already installed, no download is needed. Otherwise provision it with `elan toolchain install leanprover/lean4:v4.19.0` and check the exit status before continuing.

Run from the directory containing lakefile.toml. Remove Python optimization and Lean toolchain overrides. Keep all transcripts private, in a new location outside the source tree. They may reveal local paths and usernames.

## Windows PowerShell

Use a short local path. Select an installed Python version. The example uses the Windows launcher and Python 3.14. Substitute -3.12 if needed. The Python wrapper writes raw output bytes to a new file to avoid console re-encoding of Unicode dependency names.

```powershell
$ErrorActionPreference = 'Stop'
$log = Join-Path (Split-Path -Parent (Get-Location).Path) ("verify-" + [guid]::NewGuid().ToString() + ".log")
py -3.14 -B -c "import subprocess,sys; f=open(sys.argv[1],'xb'); r=subprocess.run([sys.executable,'-B','verify.py'],stdout=f,stderr=subprocess.STDOUT); f.close(); sys.exit(r.returncode)" $log
$status = $LASTEXITCODE
Write-Output $log
Get-Content -LiteralPath $log -Encoding UTF8 -Tail 12
if ($status -ne 0) { throw "Verification failed with exit $status" }
if ((Get-Content -LiteralPath $log -Encoding UTF8 -Tail 1) -ne 'PASS clean verification') { throw 'Incomplete verification' }
```

## Linux Bash

```bash
set -euo pipefail
log=$(mktemp ../verify-XXXXXXXX.log)
printf '%s\n' "$log"
python3 -B verify.py 2>&1 | tee "$log"
test "$(tail -n 1 "$log")" = 'PASS clean verification'
```

## What to check

Require zero exit and a final line of `PASS clean verification`. The verifier checks the manifest before and after work on both the source and a fresh temporary copy. The source manifest omits itself and root .git, .lake and __pycache__ trees. It covers documentation as well as code.

The runner tests rejection paths, runs examples, arithmetic, stress and challenge, checks versions, runs Lake clean and build, and checks all 23 modules. Audit, ExtensionAudit and Proof cover individual axiom reports and the expanded proposition. Closure inspects the theorem record, exact type and transitive dependencies. Inspect the final live traversal for:

- `TYPE SignedWiener.problem1Solved : SignedWiener.Problem1`
- 2,240 distinct DEP lines matching tests/dependencies.txt, regardless of order
- exactly `Classical.choice`, `propext` and `Quot.sound`, with no sorryAx
- successful integrity checks and the final success line

Negative-control output includes deliberate failures and a synthetic positive fixture. Neither indicates a live proof check. For controls alone run `python3 -B negative.py` or `py -3.14 -B negative.py`. A standalone Lake build omits the additional checks.

On any failure preserve the raw log, versions, platform and source manifest digest. Investigate all missing and added names. Do not edit the dependency list, weaken a check or regenerate hashes to make a failed run pass.
