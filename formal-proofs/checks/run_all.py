"""Runs the checks one after the other and prints a table with the result, the time and the memory.
Use:  python run_all.py [--out DIR] [--processes N] [--quick] [numbers ...]
  --out        folder for the outputs (default: out)
  --processes  number of processes for 05 and 09 (default 2); all others use one thread
  --quick      without 05, 06, 07 and 09, which take several minutes each
  numbers      for example 01 04
A check counts as passed if its last line is "RESULT: all checks passed" and its exit code is 0. The last digits of rounding
errors depend on the machine, so the outputs need not agree with expected/ in every digit."""
import argparse
import os
import platform
import subprocess
import sys
import time
from importlib.metadata import version
from pathlib import Path

here = Path(__file__).resolve().parent
ap = argparse.ArgumentParser(); ap.add_argument("--out", default="out"); ap.add_argument("--processes", default="2")
ap.add_argument("--quick", action="store_true"); ap.add_argument("numbers", nargs="*"); a = ap.parse_args()
out = Path(a.out); out.mkdir(parents=True, exist_ok=True)
env = {**os.environ, **{v: "1" for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS")}, "PYTHONDONTWRITEBYTECODE": "1"}
print("Python", platform.python_version(), " ".join(f"{p} {version(p)}" for p in ("numpy", "scipy", "sympy", "mpmath")), platform.system(), platform.machine())
print(f"{'check':<32}{'result':<10}{'wall s':>8}{'CPU s':>8}{'MB':>7}", flush=True); bad = 0
for f in sorted(here.glob("[0-9][0-9]_*.py")):
    no = f.name[:2]
    if (a.numbers and no not in a.numbers) or (a.quick and no in ("05", "06", "07", "09")): continue
    t = time.time()
    with open(out / (f.stem + ".txt"), "w") as o:
        p = subprocess.Popen([sys.executable, f.name] + ([a.processes] if no in ("05", "09") else []), cwd=here, env=env, stdout=o, stderr=subprocess.STDOUT)
        _, st, ru = os.wait4(p.pid, 0); p.returncode = os.waitstatus_to_exitcode(st)
    last = ((out / (f.stem + ".txt")).read_text().strip().splitlines() or [""])[-1]
    ok = p.returncode == 0 and last == "RESULT: all checks passed"; bad += not ok
    print(f"{f.stem:<32}{'passed' if ok else 'FAILED':<10}{time.time() - t:8.0f}{ru.ru_utime + ru.ru_stime:8.0f}{ru.ru_maxrss / (2**20 if sys.platform == 'darwin' else 2**10):7.0f}", flush=True)
sys.exit(bool(bad))
