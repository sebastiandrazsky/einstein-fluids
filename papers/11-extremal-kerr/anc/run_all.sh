#!/bin/bash
# run_all.sh [JOBS] [WHAT] [NAME ...]
#   JOBS  number of parallel processes (default 2)
#   WHAT  all (default) | program1 | program2 | tests | interval
#   NAME  data files without .json (default: all seven)
# Logs go to results/.  Exit code 0 only if everything that was run is proved and every test is passed.
# The compiler is $CXX (default clang++), the Python is $PYTHON (default python3).
cd "$(dirname "$0")" || exit 2
J=${1:-2}; W=${2:-all}; shift; shift
N=("$@"); [ ${#N[@]} -gt 0 ] || N=(m030a m030b m010 m490 m501 m547 m583)
PY="${PYTHON:-python3} -W ignore"; export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
$PY -c "import numpy, sympy, mpmath" || { echo "the Python modules of requirements.txt are missing for: $PY"; exit 2; }
command -v "${CXX:-clang++}" > /dev/null || { echo "no compiler ${CXX:-clang++}; set CXX, for example CXX=g++"; exit 2; }
mkdir -p results; bad=0
step(){ # name of the log, command: runs it and reports the exit code
  local log=results/$1.log; shift; local t0=$SECONDS; "$@" > "$log" 2>&1; local r=$?
  [ $r = 0 ] && echo "OK     $log ($((SECONDS-t0)) s)" || { echo "FAILED $log (exit code $r)"; bad=1; }; }
has(){ [ "$W" = all ] || [ "$W" = "$1" ]; }
for n in "${N[@]}"; do
  f=data/$n.json
  has program1 && step ${n}_program1 $PY program1/certify.py $f procs=$J
  has program2 && { h=; case $n in m0*) h=--horizon;; esac; step ${n}_program2 $PY program2/run.py $f --jobs $J $h; }
  has tests && { step ${n}_events $PY program1/events.py $f; step ${n}_containment $PY program1/certtest.py $f 12 1; step ${n}_second_reading $PY program1/crosscheck.py $f 400 1; step ${n}_recheck $PY program1/recheck.py $f 1 30 58
    step ${n}_controls $PY program1/controls.py $f
    case $n in m0*) step ${n}_horizon_program1 $PY program1/horizon_check.py $f;; esac; }
done
if has interval; then step interval_test $PY program1/interval.py test data/m030a.json dm=1/2048 N=6; step interval_program1 $PY program1/interval.py data/m030a.json dm=1/2048 slabs=128 slabs_M9_spread=128 procs=$J; fi
[ $bad = 0 ] && echo "EVERYTHING THAT WAS RUN IS PROVED OR PASSED" || echo "SOMETHING FAILED"
exit $bad
