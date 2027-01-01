# Data files and two interval programs for "From Schwarzschild to extremal Kerr by infalling dust"

Version 1.0, 1 January 2027.

## What is proved with this package

The paper constructs a spacetime with dust in which a black hole first has an exactly Schwarzschild apparent horizon of mass m and later an exactly extremal Kerr event horizon of mass M = 1. Its Theorem A needs sixteen inequalities, M1 to M16, between explicit functions. This package proves these inequalities for seven data files. This is part (i) of Theorem B.

| file | m/M | proved by |
|---|---|---|
| `m030a` | 0.3 | programs 1 and 2 |
| `m030b` | 0.3 | programs 1 and 2 |
| `m010` | 0.1 | programs 1 and 2 |
| `m490` | 0.49023... | programs 1 and 2 |
| `m501` | 0.50095... | programs 1 and 2 |
| `m547` | 0.54745... | programs 1 and 2 |
| `m583` | 0.58276... | programs 1 and 2 |
| `m030a` with every real m, \|m - m0\| <= 2^-11, where m0 is the mass in the file | | program 1 only (`interval.py`), part (ii) of Theorem B |

The masses are the exact binary fractions in the data files. "0.3" and "0.1" stand for the floating point numbers nearest to them. Nothing is claimed for masses between those in the table.

`CONDITIONS.md` states the sixteen conditions and the format of the data. It is the same list as in the paper. Whoever checks the package should start there: both programs prove what this list says, and an error in the list would not be seen by either.

The package proves nothing about the other parts of the argument. That the inequalities imply the theorem is proved in the paper, which uses the main theorem of a separate preprint. No human expert has checked either the paper or these programs.

## Requirements

- Python 3.10 or later with the modules in `requirements.txt` (numpy, sympy, mpmath). Used were Python 3.12 and 3.14, numpy 2.5 and 2.6, sympy 1.14, mpmath 1.3.
- a C++17 compiler, clang++ or g++
- about 2 GB of memory per process
- an ordinary 64-bit processor with IEEE arithmetic (tested on x86-64 and ARM)

The figure needs in addition scipy, matplotlib and LaTeX. It is not used in any proof.

## How to run it

In this folder:

    python3 -m venv venv && . venv/bin/activate && pip install -r requirements.txt
    shasum -a 256 -c SHA256SUMS  # are all files complete? (on Linux also: sha256sum -c SHA256SUMS)
    bash run_quick.sh 4          # one file, both programs, with 4 processes
    bash run_all.sh 8            # everything, with 8 processes

The compiler is taken from the variable `CXX` (default `clang++`), the Python from `PYTHON` (default `python3`), for example

    CXX=g++ bash run_quick.sh 4

`run_all.sh` takes a second argument, `program1`, `program2`, `tests` or `interval`, to run only one part, and then names of files, for example `bash run_all.sh 8 program2 m010 m583`. Logs are written to `results/`. The last line says `EVERYTHING THAT WAS RUN IS PROVED OR PASSED` if that is so, and the exit code is then 0.

Single commands:

    python3 program1/certify.py data/m030a.json procs=8
    python3 program2/run.py data/m030a.json --jobs 8

The first one ends with `ALL CONDITIONS M1 TO M16 ARE PROVED for m030a.json`, the second one with `ALL CERTIFIED: m030a`. Both programs keep finished work in `program1/out/` and `program2/out/` and use it again only for the same data, sources and compiler. To start from nothing, remove these two folders.

### Time

Measured with 10 processes on an ARM computer. An older computer can take ten times as long.

| file | program 1 | program 2 with its tests |
|---|---|---|
| `m030a`, `m030b`, `m010` | 20 to 70 s | 80 s |
| `m490`, `m501` | 2 min | 50 s |
| `m547` | 9 min | 2 min |
| `m583` | 23 min | 2 min |
| `m030a` with the interval of masses | 1 to 2 min | |

The tests (`tests`) run with one process and take two to six minutes per file, and 14 minutes for `m583`. Everything together takes about 80 minutes.

## What is in it

| | |
|---|---|
| `CONDITIONS.md` | the conditions M1 to M16, the data format, the constants |
| `data/` | the seven data files; all numbers are hexadecimal floating point numbers, that is exact |
| `program1/` | `cert.cpp` (the box tests) and `certify.py` (the driver); the other files are tests and additional results, see below |
| `program2/` | `ball.h`, `geom.h`, `global.h`, `cert.cpp` (the box tests), `export.py` (exact conversion of the data), `run.py` (the driver); the others are tests |
| `reference/verify_mp.py` | slow computation of all quantities with 50 digits, straight from the definitions; used only by tests |
| `figure/` | the script for the conformal diagram of the paper, and `text_numbers.py` and `margins.py` for the numbers that the paper marks as computed; `margins.py` measures how far M1 to M3 are from being violated (ten to fifteen minutes per file with one process) |
| `records/arm64-clang/` | the logs of a complete run of this package on an ARM computer with clang++, and the full records of program 1, one entry for every piece of the cover |
| `records/x86_64-gcc/` | the same for both programs on an x86-64 computer with g++, without the tests; program 1 was not run there for `m583` |
| `expected_output/` | `run_quick.txt` and `run_all.txt`: what the two scripts print (here `run_all.sh` came after `run_quick.sh`, so it found `m030a` already done); `events.txt`: the output of `program1/events.py` for the seven files; `margins.txt`: the output of `figure/margins.py` (on x86-64; the last digits depend on the computer) |
| `SHA256SUMS` | checksums; `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` |

Additional results, not needed for M1 to M16:

| | |
|---|---|
| `program1/events.py` | radii and times of the events in the table of the paper, and the number T_0 |
| `program1/horizon_check.py`, `program2/horizon_bound.py` | bounds for the distance of the event horizon from r = 2m |
| `program1/interval.py` | all m with \|m - m0\| <= 2^-11 at once, where m0 is the mass in `m030a` |

Tests:

| | |
|---|---|
| `program1/certtest.py`, `program2/validate.py`, `program2/check_extra.py` | values with 50 or more digits must lie in the computed intervals |
| `program1/crosscheck.py`, `program1/second_reading/` | comparison with a separate program that was written from the text of the conditions alone |
| `program1/recheck.py` | the cover by boxes checked again in rational arithmetic, on parts of the shell |
| `program1/controls.py`, `program2/negative.py`, `program2/negative_more.py` | falsified data, constants and formulas; each of them must be refused |
| `program2/innertest.py` | the test for positive matrices against exact arithmetic |
| `program2/symcheck.py` | algebra of the metric, exact |

The numbers of boxes, and the smallest slack in the accepted boxes that the records contain, were the same on both computers. The slack is the smallest value of the bound with which a box was accepted. It is not the distance of a condition from being false, because a box is halved only until its bound is positive. For this distance see `figure/margins.py`. To compare a new record with a stored one, run for example

    python3 program1/compare_records.py program1/out/m030a/main.json records/x86_64-gcc/m030a_program1.json.gz

It must say `missing or not proved in one 0`. We also found `different numbers 0` for all files that were run on both.

## How the proofs work

Every function is enclosed on a box by a polynomial of degree 4 and an interval for the remainder, with bounds for all rounding errors. If an inequality cannot be decided on a box, the box is halved. If all boxes are accepted, the inequality holds on the whole closed set. M13 concerns an ordinary differential equation; it is proved with a broken line below the solution. Statements about single numbers are checked in rational arithmetic.

What has to be trusted: the two drivers and the C++ sources, the compiler, the processor, and for program 1 the exact arithmetic of Python. The compiler must not use fast floating point modes or contract products and sums; the scripts set `-ffp-contract=off`.

What the two programs share: the list of conditions, the way in which the Einstein tensor is put together from the Riemann tensor, the formula for the inverse of a 4x4 matrix, parts of the interval arithmetic and of the test for positive matrices, and the reference values. The charts, the formulas for the metric and its derivatives, the covers and the error bounds are different.

One small difference: the inner edge of the coordinate range is the double nearest to a square root. Program 1 takes this double as exact, and program 2 works with an interval that contains it and the exact square root.

Messages that look like errors but are none: for `m490` and `m501` `events.py` says that T0>=T1. For these two files it is not shown that a late slice lies in the domain of dependence of the first one. The paper says so, and M1 to M16 do not contain this.

## Licence

The code in this package, that is all programs and scripts (the files that end in `.py`, `.cpp`, `.h` and `.sh`), is under the Apache License 2.0, like the code of the repository https://github.com/sebastiandrazsky/einstein-fluids. The text of the licence is in the file `LICENSE` in the main folder of the repository.

The paper has the terms in `papers/LICENSE.md` of the repository. They also hold for the other files of this package: the data files, the records, the texts and the figure.

Copyright 2027 Sebastian Drazsky.
