# Smooth data, many futures

**Einstein's equations with a perfect fluid, all conservation laws and the second law do not determine the future of smooth initial data once a shock has
formed. For dust they can even leave open whether a black hole forms.**

General relativity is known as a deterministic theory: fix the present completely, and the equations fix the future. For smooth solutions this is a
theorem. Papers 2 to 5 prove that for fluids it does not extend to the solutions one needs after a shock, or after the contact of two bodies of dust:
there are smooth data with a continuum of futures. Paper 5 needs no symmetry: among data that consist of separate bodies of dust, such data contain a
non-empty open set of data without any symmetry. All these futures have a metric of class $C^{1,1}$ without surface layers, solve Einstein's equations for the
same law of matter, conserve energy and momentum exactly and, for fluids with pressure, obey the second law of thermodynamics.

![One smooth start, three futures: the dust stays, collapses to a black hole, or flies apart](pictures/black_hole_or_not.png)

*Paper 4. Start, density and average motion are computed; the fine, partly very fast motion inside the dust is not drawn.
[Film](pictures/black_hole_or_not.mp4)*

## The results

| | Paper | What is proved |
|---|---|---|
| **1** | [A Nash–Kuiper theorem for perfect fluids in general relativity](papers/1-nash-kuiper/1-nash-kuiper.pdf) (46 pages) | **The engine.** Every smooth metric on an open set of ℝ⁴ whose energy tensor satisfies explicit conditions is a limit, in C¹, of exact perfect-fluid solutions of Einstein's equations, for every barotropic law with ε + p > 0. The solutions have exactly the prescribed density and pressure, and the equations hold at every point. The conditions are also necessary, with ≥ in place of >, for limits in C¹ if the densities converge locally uniformly; for dust and radiation without this hypothesis. As far as we know it is the first convex integration for Einstein's equations with a fluid. |
| **2** | [Smooth data, many futures](papers/2-smooth-data-many-futures/2-smooth-data-many-futures.pdf) (49 pages) | **Shocks end determinism.** There are smooth, complete, asymptotically flat, spherically symmetric data for a radiation fluid that form a shock and then, for a short time, have a continuum of futures, no two of them isometric relative to the initial surface. Such data form an open set among the spherically symmetric data that are fixed outside a shell. Without any symmetry, uniqueness fails at *every* smooth timelike shock surface of a radiation fluid with smooth states on both sides and strictly increasing entropy, and at the shocks of ideal gases with $\frac43\lt\Gamma\lt\frac53$ behind which $c_s^2\lt\frac53-\Gamma$. To our knowledge this is the first such proof for Einstein's equations with a fluid that has pressure. |
| **3** | [Smooth data, many futures II](papers/3-many-futures-II/3-many-futures-II.pdf) (72 pages) | **The exact border.** As long as the fluid is Lipschitz, the future is unique, even among rough solutions and without a common gauge. For the shocks constructed here it stays unique exactly up to the region that the start of the shock can influence. This holds for radiation and other smooth laws p(ε), for all ideal gases of index 1 < Γ < 2 and for the monatomic gas of kinetic theory. Without symmetry, data with many futures are dense, in $W^{2,q}\times W^{1,q}$ for every finite q. |
| **4** | [The same smooth initial data with and without a black hole](papers/4-black-hole-or-not/4-black-hole-or-not.pdf) (28 pages) | **Black hole or not.** There are smooth, complete, asymptotically flat data for dust, without trapped surfaces, that have a future in which no black hole ever forms, futures in which the whole mass collapses to a black hole after any time one likes, and futures in which everything disperses. The data are special: two thin shells that meet at one moment with equal speed. After the contact the dust is not in free fall, part of it is very fast, and the symmetry is lost. This is no counterexample to cosmic censorship. |
| **5** | [Bodies of dust that touch](papers/5-bodies-that-touch/5-bodies-that-touch.pdf) (26 pages) | **An open set, without symmetry.** Among data that consist of separate bodies of dust there is a non-empty open set of smooth data without any symmetry, some of them complete and asymptotically flat, that do not determine the future. The solution is smooth until two of the bodies touch. After that there is a continuum of maximal futures with the same smooth past, no two of them isometric relative to the data, with energy, momentum and rest mass exactly conserved. No region that contains its own past and reaches into the causal future of the contact is common to all maximal futures, and not even the averaged motion is determined. This happens at every regular first contact: the surfaces meet transversally in spacetime, along a spacelike surface, and the relative velocity there has a normal component. To our knowledge it is the first such open set in a class of data that is defined without symmetry. |

Two consequences of paper 1: every stationary, asymptotically flat vacuum field of positive mass, with or without symmetry, is the exact exterior
field of a body of dust, if the body is large enough. And smooth solutions of the Einstein–Vlasov system with particles of one mass and locally bounded
velocities are C¹ limits of dust.

![One smooth start, two futures after a shock](pictures/two_futures.png)

*Paper 2. Start and Future 1 are computed from Einstein's equations. The fine structure of Future 2 illustrates the first steps of the
construction. [Film](pictures/two_futures.mp4)*

## What a computer has checked

[`formal-proofs/`](formal-proofs) contains 156 Lean 4 modules, about 57,000 lines, with 113 main theorems. They use only the three standard axioms of
Lean and contain no gaps. They were built from an empty directory. Lean's own checker (`leanchecker`) replayed every module that contains proofs, and a
second, independent kernel (`nanoda`) checked the main theorems with everything they use. Both rejected a false theorem that was planted as a test.

- **Paper 1:** the main theorem for dust and all other laws determined by 3p − ε, in the form in which the densities are arbitrarily close to the given
  ones, also for stationary fields, with bounds up to the boundary; its converse; solutions that share a past and then differ. For every law, radiation
  included, a restricted form of the theorem with exactly prescribed densities.
- **Paper 2:** most of Theorem 3.7, for a class of gases that includes the ideal gases named above: near every given shock point there are infinitely
  many different solutions that agree outside small sets behind the shock, with an explicit shock in air as an example without hypotheses. For
  radiation a weaker form. That these solutions are futures of initial data is proved only on paper.
- **Papers 4 and 5:** a version of the convex-integration step for dust, with a density arbitrarily close to the prescribed one instead of equal to it, is
  verified in Lean, with bounds up to the boundary and the gluing into the surrounding metric (`theoremA_bounded`, `boundary_step`). That this version
  is sufficient there, the averaged spacetimes, the black hole and everything about the two bodies are proved only on paper.
- **In none of the papers:** two plane clouds of cold gas (ideal gas, Γ = 4/3) with one smooth past meet, and afterwards there is a continuum of
  solutions with conserved particles and non-decreasing entropy, no two of them isometric near the mixed region. This is proved in Lean without
  hypotheses (`Data.two_streams_meet`), locally in time; that the solution before the contact is the only one is not proved.
- **Not formalised:** the general form of Theorem B of paper 1, on which paper 2, the non-uniqueness in paper 3, and papers 4 and 5 rest; the two consequences
  of paper 1 named above; the formation of the shock; every theorem of paper 3; the theorems of papers 4 and 5 as a whole.

[`formal-proofs/lean/THEOREMS.md`](formal-proofs/lean/THEOREMS.md) says for each statement which Lean theorem it is, with every restriction. The
statement of Theorem A for a conserved current fits in one file of 54 lines: [`Statement.lean`](formal-proofs/lean/Flex/Statement.lean).

## Try to break it

All proofs are written out in full. **No human expert has checked them yet.** The proofs, programs and texts were produced with an AI system (Claude
Opus 5.6) under the author's direction and were read by AI sessions that had not written them; [`AI_WORK.md`](formal-proofs/AI_WORK.md) and the last
section of each paper say what they found. This is where a mistake would do the most damage:

1. **Paper 1, Proposition 4.2**, one step of the iteration. The idea of the whole series is here: the metric itself is the potential of the energy tensor.
2. **Paper 1, Section 6**, the exact correction of the scalar curvature. Radiation and prescribed densities need it. It is not formalised.
3. **Paper 2, Sections 4 and 5**, the start of the shock with gravity, the metric of class $C^{1,1}$ there, and the open sets of data.
4. **Paper 3, Section 2**, uniqueness without a common gauge, and the passages that its Section 5 names as read least.
5. **Paper 4, Sections 3 to 8**, the averaged solutions, the black hole, and what the contact changes.
6. **Paper 5, Section 9**, existence and stability for several dusts without symmetry, and the passages that its Section 11 names as read by only one
   session.

If you find an error, or know an earlier result that we missed, please open an issue. We will answer and correct it in public.

## What is not claimed

- The new solutions are rough: in paper 1 the metric is C² and the velocity is only continuous; in papers 2 to 5 the metric is $C^{1,1}$ and the fluid is
  bounded. Before the shock or the contact the solution is smooth and, among smooth solutions, unique, as always.
- The theorems are about ideal fluids without viscosity. Which future nature would choose is open. A further principle may select one.
- In paper 4 the dust is not in free fall after the contact, a part of it moves close to the speed of light, the symmetry is lost, and the data are
  special.
- In paper 5, open means open among data that consist of separate bodies. Nothing is proved about thin matter in the gap between the bodies, and near
  every example there are such data. Near the contact the futures are extremely close to each other, and no size is claimed for later. It is not proved
  that every rough future agrees with the smooth solution up to the contact. If two velocities at one point are allowed, as in the Einstein–Vlasov
  system, the bodies can pass through each other, and the future may well be determined.
- The open sets of data in papers 2 and 3 consist of spherically symmetric data. Without symmetry the data there are dense, not shown to be open, and they
  contain a tiny piece that is exactly spherically symmetric.
- The results on shocks hold for a short time after the shock has formed, without a lower bound for this time.
- Cosmic censorship is not refuted. All futures in paper 4 are globally hyperbolic, and papers 2, 3 and 5 say nothing about extensions beyond a Cauchy horizon.

## Terms and citation

Code: [Apache 2.0](LICENSE). Texts and logs in `formal-proofs/`: CC BY 4.0. Papers: [unchanged copies may be passed on](papers/LICENSE.md); pictures and films: CC BY 4.0.
Citation: [`CITATION.cff`](CITATION.cff).

Sebastian Drazsky, independent researcher, https://sebastiandrazsky.com
