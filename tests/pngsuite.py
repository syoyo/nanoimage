"""Run every PNGSuite image. Only a normal rejection counts as XFAIL."""
from pathlib import Path
import subprocess
import sys

exe, root = map(Path, sys.argv[1:])
passed = failed = rejected = unexpected = 0
for path in sorted(root.rglob("*.png")):
    corrupt = "corrupt" in path.relative_to(root).parts
    try:
        status = subprocess.run([exe, path], stdout=subprocess.DEVNULL,
                                stderr=subprocess.DEVNULL, timeout=8).returncode
    except subprocess.TimeoutExpired:
        status = "timeout"
    if corrupt and status == 1:
        rejected += 1
    elif corrupt and status == 0:
        print("XPASS", path)
        unexpected += 1
    elif status == 0:
        passed += 1
    else:
        print("FAIL", path, status)
        failed += 1
print(f"{passed} passed, {failed} failed, {rejected} xfailed, {unexpected} xpassed")
if not passed or not rejected:
    sys.exit(f"Need valid and corrupt PNGSuite cases under {root}")
sys.exit(bool(failed or unexpected))
