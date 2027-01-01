# Formal proofs and numerical checks for two papers on perfect fluids in general relativity

This package belongs to two papers by Sebastian Drazsky:

- paper 1: "A Nash-Kuiper theorem for perfect fluids in general relativity";
- paper 2: "Smooth data, many futures: non-uniqueness after shock formation for the Einstein-Euler equations".

The sequel of paper 2, "Smooth data, many futures II: uniqueness up to the shock, ordinary gases, and data without symmetry", uses
results of both. None of its own theorems is formalised, and this package contains no programs for it. The same is
true of papers 4 to 10 of this repository; its front page says which of them use a step that is proved here. The package contains

- `lean/`: a proof of a part of the theorems in Lean 4, 156 modules, about 57,000 lines;
- `checks/`: eleven Python programs that check formulas, constructions and one example of the papers;
- `records/`: the logs of our own runs;
- `AI_WORK.md`: one page on how the AI system was used, what failed, and what no human has checked;
- `SHA256SUMS`: checksums of all files. Check: `sha256sum -c SHA256SUMS`, on macOS `shasum -a 256 -c SHA256SUMS`.

## What is proved: paper 1

Paper 1 shows that Einstein's equations with a perfect fluid have very many solutions of low regularity (metric C², velocity
continuous). A *strict subsolution* is a smooth metric with a current whose energy tensor is that of a fluid plus a positive
stress. Near every strict subsolution there are exact solutions, and their metrics are C¹-close to the given one.

Formally proved in Lean:

- **Theorem A**: exact solutions near every strict subsolution, for laws of matter in which 3p - ε determines the state. Dust is an
  example. The equations hold at every point, and the particle number is conserved in the sense of distributions. The case that
  nothing depends on x⁰ is included.
- **Theorem C, for the laws of Theorem A**, **Theorem D(a)**, and a part of D(b): what all limits of exact solutions satisfy. The
  form of Theorem C with the hypotheses of the paper is `Closure.theoremC_text`.
- **Theorem E**, the case of Theorem A, with a part of (b): subsolutions that coincide on a given set have solutions that coincide there.
  There is also a family of solutions, with the cardinality of the continuum, that coincide on this set, and no two of them are related by a
  C² isometry of the domain that is the identity there. For dust there is a complete example of the loss of determinism.
- **The boundary** (Lemmas 5.4 and 5.5), for Theorem A with conservation of particles: bounds up to the boundary of the domain, and
  the gluing of an exact solution into a given metric without a layer on the boundary. Example: dust in a part of a homogeneous
  universe with pressure.
- **Theorem B in a restricted form**: every law, radiation included, with exactly the given density, pressure and particle density,
  but only in null coordinates and on domains that are invariant along one coordinate up to a final time.

Not formalised: Theorem 1.1 and Theorem B in general; Theorem A without conservation of particles; Theorem C for other laws, for
instance radiation; Lemma 5.4 for Theorem B; Theorem E in the situation of Theorem B, and common embeddings and the stationary case in
E(b); D(b) without additional hypotheses; D(c), D(d); Propositions 2.4 and 8.2; F (bodies with a given exterior field, for instance
Kerr); G (Einstein-Vlasov). For these there is only the proof in the paper. The exact list, with all restrictions, is in
[lean/THEOREMS.md](lean/THEOREMS.md).

## What is proved: paper 2

Paper 2 shows that smooth data can have a continuum of developments after a shock has formed. Behind the shock one can insert *bursts*:
small regions in which pressure is turned into disordered motion at a low level of regularity. The entropy that the shock has
produced pays for them.

Formally proved in Lean, for a given solution on an open set M ⊂ ℝ⁴ with a given shock:

- **Gases with condition (W), most of Theorem 3.7**: near every shock point there are countably many places for a burst, and for every
  choice of places there is a solution on M with bursts exactly there. It is C¹-close to the given one. Particles are conserved, and
  no entropy is destroyed. If M is connected, no two of these solutions are related by a C² isometry that is the identity on some
  non-empty open set outside the closure of all places. Lemma 3.6 (when (W) holds) is proved, too, and there is an explicit shock in air for which all this
  holds without any hypothesis (`AuditShock2.air_all`).
- **Radiation, a weaker form**: near every shock point of every solution, however weak the shock is, the same with a pressure that can be
  prescribed in every burst within an interval. But a compact set of measure zero, which does not contain the shock point, has to be
  removed from M, and it is not proved that the solutions are not isometric.
- Lemmas on the conservation of energy, momentum and entropy for metrics of class C^{1,1}.

Not formalised: that a shock forms from smooth data, and so Theorems A and C of paper 2; Theorem B of paper 2, which speaks of developments
of data; the amounts of entropy, global hyperbolicity, manifolds other than open sets of ℝ⁴. **No theorem of the introduction of
paper 2 has a complete formal proof.** The exact list is in the second part of [lean/THEOREMS.md](lean/THEOREMS.md).

One more theorem is in none of the papers (third part of the list). Two plane clouds of cold gas (ideal gas, Γ = 4/3) with smooth data fly
towards each other. Their common past is smooth, and after the contact there is a continuum of solutions that differ in the entropy
of the mixed gas. No two of them are isometric near a point of the mixed region (`Data.two_streams_meet`).

## Who has checked this

The proofs, the code and the text were produced by an AI system (Claude, by Anthropic) under the author's direction. **No human
expert has checked them yet.** For the theorems proved in Lean, the computer checks every step of the proof. What a person still has
to check is whether the definitions and statements in Lean say what the papers say. For the other theorems no such check exists.
The numerical programs can find errors; they prove nothing. More in [AI_WORK.md](AI_WORK.md).

## Checking the formal part in five minutes, by reading

1. `lean/THEOREMS.md`, first table: which theorem of paper 1 is which theorem in Lean.
2. `lean/Flex/Basic.lean`, first 30 lines: products, traces, Lorentzian metrics. `lean/Flex/Law.lean`: `Law`, `Law.A`, `Law.StrictAt`.
3. `lean/Flex/Defs.lean`, first 85 lines: Christoffel symbols, Ricci and Einstein tensor, `StrictSub`, test functions.
4. `lean/Flex/Statement.lean`, 50 lines: `Conclusion` and `TheoremA`. This is the whole claim of Theorem A.
5. `records/summary.txt` and `records/axioms.txt`: all theorems use only the three standard axioms of Lean, and `sorryAx`, the mark
   of a gap, does not occur. `records/scan.txt`: the same for every declaration of the project.

For the other theorems these definitions have to be read:

- `Stationary.lean`: `TheoremAStationary`. `LocalVolume.lean`: `IsometryOn`. `LocalDeterminism.lean`: `IsTimeCoord`,
  `InDomainOfDependence`.
- `Closure.lean`: `C1Lim`, `IsFluid`, `Conv`, `IsLimit`, `IsLimitT`, `NonstrictSub`, `WeakL2loc`.
- Boundary: `Law.Cl`, `SCl` in `BoundaryState.lean`; `BoundedBy` in `BoundaryMain.lean`; `C11On`, `Glued` in `BoundaryGlue.lean`;
  `WeakDivFree` in `BoundaryCurrent.lean`; `EdgeBound`, `gluedCurrent`, `Filled`, `Future` in `BoundaryApply.lean`; `divTInt`,
  `WeakDivT`, `fluidT`, `gluedT` in `BoundaryEnergy.lean`.
- Theorem B: `NullG`, `presid`, `PStrict`, `ExactSub`, `ExactConclusion`, `TheoremExact` in `ExactStatement.lean`; `SameCone` in
  `ExactOriented.lean`; `SmoothFluid` in `ExactBackground.lean`.

The files `Sanity.lean`, `Audit2.lean` and `ExactSanity.lean` test the definitions on known metrics.

For paper 2 read the second part of `lean/THEOREMS.md` and these definitions:

- Gases: `Gas`, `Gas.CondW` in `ShockGas.lean`; `GasSolution` in `ShockGlue.lean`; `Behind` in `ShockPoint.lean`; `ShockPoint`, `BurstsAt`
  in `ShockIdeal.lean`; `Member` in `ShockMain.lean`; `C2Iso` in `IsomCov.lean`; `BurstsIsom` in `IsomMain.lean`; then the one statement
  `AuditShock2.air_all`.
- Radiation: `RadSolution`, `RadShockPoint`, `TimeFun` in `RadShockStatement.lean`; `InDomain` in `RadShockDomain.lean`; `Site`, `Member`
  in `RadShockTheorem.lean`; `Burst` in `RadShockBursts.lean`; `BurstsO` in `AuditSecondBursts.lean`.
- The two clouds: `StreamsMeet` in `DataStatement.lean` and the theorem in `DataFinal.lean`.

The files `AuditSmooth1.lean`, `AuditShock2.lean`, `AuditSecondRad.lean`, `AuditSecondData.lean`, `IsomSanity.lean`, `RadShockTest.lean` and
`DataSanity.lean` test these definitions.

## Building the formal part

Needed: git, curl, python3, and Lean's version manager elan (https://lean-lang.org/install). It fetches Lean 4.35.0 by itself.
Mathlib v4.35.0 and its dependencies are fixed by commit in `lake-manifest.json`. From the top directory of the package:

```
cd lean
lake exe cache get            # fetches the compiled Mathlib
bash verify/verify.sh         # all six steps; logs in verify/out
```

`lake build` alone builds the proof and prints the axioms. `verify.sh` also compares checksums; searches all declarations in the
modules of the project, private ones included, for gaps and for axioms other than the three standard ones; replays the 152 modules
with proofs in Lean's kernel (`leanchecker`); checks the main theorems in a second, independent kernel (`nanoda`); and tests that the
search finds planted gaps and that both kernels reject a planted false theorem. All tools belong to the Lean distribution.

Measured on an ARM machine with 10 cores and 32 GB of memory under Linux, with `THREADS=6` and other jobs running: all six steps took 13
minutes. Of this the build took 4 minutes (largest process 7.2 GB of memory), the replay in Lean's kernel 8 minutes (6.2 GB) and the
second kernel 18 seconds (1.2 GB). On an older machine, an Intel i7-8809G with 16 GB and up to 8 threads, the build alone took 16 minutes.
`THREADS` is 2 if nothing is set. Each thread of the build can need up to 7 GB for a moment, most of it for the files of Mathlib that all
threads share. The package needs about 10 GB on the disk: 7.3 GB for Mathlib, 1.5 GB for the build, 0.9 GB in `verify/out`, and about
0.45 GB for the downloaded files in `~/.cache/mathlib`.

## Running the numerical checks

Needed: Python 3.12 or newer (on Debian and Ubuntu also the package python3-venv). From the top directory of the package:

```
cd checks
python3 -m venv venv && venv/bin/pip install -r requirements.txt
venv/bin/python run_all.py --quick       # seven of them, about five minutes
venv/bin/python run_all.py               # all eleven
```

The table of the programs with their times is in [checks/README.md](checks/README.md).

## Limits

- The formal proof of Theorem A follows an earlier text. Method and statements are the same; some constants and decompositions differ
  from those in paper 1.
- In the theorems on paper 1, except for Theorem B, a law in Lean is parametrised by 3p - ε, so radiation is not covered there.
- The complete correction of the scalar curvature (Section 6 of paper 1), on which Theorem B rests, is not formalised, and it was tested
  numerically only for fields of one variable. The restricted form of Theorem B in Lean has another proof. Theorems A and B of paper 2
  rest on the general form of Theorem B of paper 1.
- The velocity is only continuous. Nothing is claimed about smooth fluids, about stability or about the occurrence in nature.

## Licence

Copyright 2027 Sebastian Drazsky. The code (Lean files, Python programs, shell scripts) is under the Apache License 2.0, see [LICENSE](LICENSE). The
texts, tables and logs are under the Creative Commons Attribution 4.0 International licence, see
[LICENSE-CC-BY-4.0.txt](LICENSE-CC-BY-4.0.txt).

Address of this package: https://github.com/sebastiandrazsky/einstein-fluids, folder `formal-proofs`.
