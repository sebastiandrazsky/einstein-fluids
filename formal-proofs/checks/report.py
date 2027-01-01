"""check(text, ok, detail) prints one line with OK or FAILED; finish() ends the program with exit code 0 or 1."""
import sys
failed = []


def check(text, ok, detail=""):
    print(("OK      " if ok else "FAILED  ") + text + (f"   [{detail}]" if detail != "" else ""), flush=True)
    if not ok:
        failed.append(text)


def finish():
    print("RESULT: all checks passed" if not failed else f"RESULT: {len(failed)} FAILED")
    sys.exit(bool(failed))
