# Records of our runs, 31 December 2026 and 1 January 2027

**Formal part.** Machine: ARM server with 10 cores and 32 GB, a virtual machine with Ubuntu 26.04. Six threads were used, and other jobs
ran at the same time. On 1 January 2027 this package was copied to an empty place, and `THREADS=6 bash verify/verify.sh` was started in
`lean/`. Nothing had been built in this place before. Exit code 0, 13 minutes, all steps passed: 113 main theorems with the three
standard axioms, 152 modules accepted by Lean's kernel, 76167 declarations accepted by nanoda, 5877 declarations searched for gaps.

- `summary.txt`: result of every step, with time and memory.
- `build.txt`: output of the build. It contains warnings about style and names, no errors.
- `checksums.txt`, `axioms.txt`, `nanoda.txt`, `controls.txt`: outputs of the single steps.
- `scan.txt`: search of all declarations in the modules of the project. A gap would be marked OPEN, a new axiom AXIOM, the use of
  another axiom OTHER AXIOM. The line SCANNED gives the number of declarations and modules that were searched.
- `scan_control.txt`: the same search with a planted gap and a planted axiom. Both have to appear here.

nanoda reports "1 pretty printer errors: Unable to print axioms". This concerns the printed list of axioms, not the check. The
last control shows that it rejects an axiom that is not permitted.

Two more tests of the search, with the same files and steps 1 to 3 of `verify.sh`: a private theorem with `sorry` and an axiom were written
into a module of the proof, and in another run one import was left out of the search, so that it saw only 124 modules. Both were reported
as failed, the changed checksum included.

The compiled Mathlib v4.35.0 with its dependencies (7.3 GB) was copied for this run from an existing project whose `lake-manifest.json` has
the same versions. The step `lake exe cache get` was tested separately on 31 December 2026 in a new directory with the manifest of this
package: 9 repositories and 9031 files, exit code 0, 3.5 minutes. elan and Lean 4.35.0 were already installed, so their installation was
not tested.

On a second machine (Intel i7-8809G, 8 threads, 16 GB, Ubuntu 24.04) all modules were built on the same day from the same sources without an
error, in 16 minutes. The other steps were not repeated there with the present package. An earlier version with 74 modules, for paper 1
alone, had passed all six steps on that machine.

**Numerical part.** `checks_runs.txt`: results, times and memory. The outputs are in `../checks/expected/`. On 31 December 2026 the programs
01 to 09 were run a second time on the Intel machine, in a new Python environment: all passed, in 32 minutes. The printed results agree
with `../checks/expected/` except for three numbers of the size of rounding errors in `02_chain.py`. 10 and 11 were added on 1 January
2027. Their expected outputs come from the Intel machine. On the ARM machine, with Python 3.14.4 and numpy 2.5.5, both passed as well, and
apart from the sizes of rounding errors the printed numbers were the same.

Paths of the machine were shortened in the logs. Nothing else was changed. After the run of the formal part only texts were corrected:
`README.md`, `AI_WORK.md`, this file and `lean/THEOREMS.md`, with the checksums. No file that Lean compiles or that `verify.sh` runs was changed.
