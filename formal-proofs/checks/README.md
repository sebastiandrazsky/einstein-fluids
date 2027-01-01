# Numerical and symbolic checks

These programs look for errors in formulas and constructions of the papers. They are not proofs. 01 to 09 belong to paper 1 ("A
Nash-Kuiper theorem for perfect fluids in general relativity"), 10 and 11 to Remark 5.8 of paper 2 ("Smooth data, many futures").
Equation and theorem numbers are those of the paper in question. Needed: Python 3.12 or newer (on Debian and Ubuntu also python3-venv). In this directory:

```
python3 -m venv venv
venv/bin/pip install -r requirements.txt        # numpy, scipy, sympy, mpmath in fixed versions
venv/bin/python run_all.py --quick              # 01, 02, 03, 04, 08, 10, 11
venv/bin/python run_all.py                      # all
```

Every program prints lines with OK or FAILED and ends with `RESULT: all checks passed` or the number of failures. The outputs of
our runs are in `expected/`. The size of rounding errors depends on the machine, so the last digits can differ.

| Program | What it checks | Paper | Computing time |
|---|---|---|---|
| `01_algebra.py` | exact algebra: two points of the loop, fluid with a small turbulent pressure, 12 vectors, symbols, static ball, numbers in Sections 2 and 8 | (3.2), (5.1), (5.2), (5.11) to (5.13), (6.1), (9.4) to (9.7), Example 8.3 | 4 s |
| `02_chain.py` | 1 + 14 steps of the iteration at one point with 60 digits, for eight laws | Section 5, (5.3), (5.9), (5.14) | 34 s |
| `03_one_step.py` | one step on a random curved background in four variables with the full Einstein tensor, modes I and II; control with a wrong sign | Lemma 3.1, Proposition 4.2, (4.3), (4.4), (6.14) | 2 s |
| `04_scalar_curvature.py` | linearised scalar curvature, its adjoint, the system along segments, the mean of the quadratic term | Section 6.1, Lemma 6.4 | 7 s |
| `05_operators_3d.py` | the operators S and R in three variables on a curved background | Lemma 6.1(a) | 31 min |
| `06_correction_one_variable.py` | the complete correction of the scalar curvature in mode II, two steps on top of each other, for fields of one variable | Lemmas 6.1, 6.2, 6.6, Proposition 4.2 | 5 min |
| `07_kernel_one_variable.py` | removal of the kernel, for fields of one variable | Lemma 6.4, Proposition 6.5 | 2.5 min |
| `08_mixtures.py` | inequalities for mixtures of fluids, with two controls that have to fail | Lemma 8.1, Proposition 8.2 | 6 s |
| `09_kerr_body.py` | the strict subsolution for a body with the exterior field of the Kerr metric, at 60 points | Theorem F, Section 9 | 3 min |
| `10_singular_sphere.py` | the first singular sphere of the explicit data with strong gravity, with bounds for all errors of the computation | paper 2: Remark 5.8, (4.10), (4.13), Definition 4.3 | 1.7 min |
| `11_shock_with_gravity.py` | the shock that starts there, without error bounds: its strength, and a comparison with a second code of another kind | paper 2: Remark 5.8, (3.8), (4.21) | 1.7 min |

Computing time is processor time in our runs: 01 to 04 and 08 on an Apple M2, the others on an Intel i7-8809G under Linux. Both
machines were busy, so the elapsed time was longer in some cases, and a free machine is faster. No program needs more than 1 GB of
memory (06: 970 MB, 05: 530 MB per process, the others less than 300 MB). 05 and 09 use two processes, `--processes` changes this.
The tables of the runs are in `../records/checks_runs.txt`.

What these checks do not cover: mode II and the removal of the kernel for fields of more than one variable, the convergence of the
whole iteration for functions (02 follows one point), the boundary (Lemmas 5.4 and 5.5), and Theorem G. In 02 the oscillations
are replaced by their limit, a random choice between the two points of (3.2). The bounds at which a check counts as failed were
set by hand after first runs. The printed numbers say more than the word OK.

10 is of another kind than the others. It encloses the exact solution of the equations between explicit bounds, and no error was
found in the bounds by comparison with a finer solution and with arithmetic of 40 digits. Still it is not a proof. It assumes
that the arithmetic follows the IEEE standard and that exp and log of the library have a relative error of at most 8·2^-53. There
is no second program for the bounds. And the step from the computed signs to conditions (C) and (D) of paper 2 uses elementary
arguments that are described at the beginning of the program but not carried out by it. The results agree with the numbers in
Remark 5.8: r in [0.8531, 0.8533] and 2m/r in [0.464, 0.465] in 10; t_* = 0.1372, Λ = 1.021 at t = 0.32, r = 0.90, and 5.5 percent
in 11. No theorem depends on them.

`jets.py` (Taylor series in four variables), `sonic.py` (the equations and the fitted shock for 10 and 11), `enclosure.py` (arithmetic
with error bounds for 10) and `report.py` are used by the other programs.
