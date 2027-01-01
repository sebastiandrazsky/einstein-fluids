# Which theorems of the papers are formalised

Paper 1 is "A Nash-Kuiper theorem for perfect fluids in general relativity", paper 2 is "Smooth data, many futures: non-uniqueness
after shock formation for the Einstein-Euler equations". The sequel of paper 2, "Smooth data, many futures II", has no formal proofs:
no theorem of it is formalised. Part 3 is a theorem that is in none of these papers.

"Not formalised" means: only the proof in the paper exists. Lean names are in the namespace `Flexibility`, except those that begin
with `AuditShock2` or `AuditSmooth`. Every name in the tables is printed with its axioms by `MainTheorems.lean`, unless it is a
definition or a step of a proof. Exceptions are `c2_near`, `Filled.matter_conserved` and `Closure.trace_limit`. These are proved and were
checked like every module by the build, the search for gaps and Lean's kernel, but they are not in that list and were not given to the
second kernel under their own names.

# Part 1: paper 1

In Lean a law (`Law`) is a triple of functions of the trace t = 3p - ε. This is the case of Theorem A: there s ↦ 3p - ε has a
nonzero derivative, so t can be used as the parameter. |t - t₀| ≤ η stands for |s - s₀| ≤ η₀. Laws with c_s² = 1/3 somewhere,
radiation for instance, are not covered by `Law`. In Part 1 only the theorems in the namespace `Exact` (Theorem B in null
coordinates) hold for every law.

## Main statements

| Paper | Lean | Remarks |
|---|---|---|
| Theorem 1.1 (dust, density exactly n) | only in the restricted form of Theorem B below | `theoremA_oriented` with `Law.dust` has no restriction of the coordinates, but the density is equal to n only up to η |
| Definition 2.1 (law) | `Law` in `Law.lean` | narrower: parameter t = 3p - ε |
| Definition 2.2 (strict subsolution) | `StrictSub` in `Defs.lean`, `Law.StrictAt` in `Law.lean` | with conservation of J; without conservation: not formalised |
| Formula (2.4); exact fluid: A = 0, \|J\| = n | `trace_stress`, `trace_stress_pos_iff`, `fluid_of_stress_zero` | |
| Example 2.3 | `Law.dust`; radiation: `Exact.example_radiation` | a cosmological constant: not written out |
| Theorem A (i), (ii), (iii) | `theoremA`; with the half of the light cone: `theoremA_oriented`; with the sum of the three terms: `Audit2.theoremA_text` | statement: `TheoremA`, `Conclusion` in `Statement.lean`. The bounds are for each component; for the norm of the paper take η = η₀/13, see below |
| Theorem A (iv), independent of x⁰ | `theoremA_stationary`, `theoremA_stationary_oriented`; in the words of the paper: `Audit2.stationary_text` | |
| Theorem A, last sentence (without conservation) | not formalised | |
| Theorem B (all laws, density unchanged) | only in a restricted form: `Exact.exactSolutions_oriented`, `Exact.law_exact`; statement: `TheoremExact`, `ExactSub`, `ExactConclusion` in `ExactStatement.lean` | every law, radiation included, and exactly the given ε, p, n. Restrictions: null coordinates (g₀₀ = g₀₂ = g₀₃ = 0, g₀₁ = -1); Ω contains with x all points x + s∂₀, s ≥ 0, with x⁰ + s < T; the solution exists for x⁰ < T', for every T' < T; the current is conserved; no bounds at the boundary, no stationary solutions. That such coordinates exist near every point is not proved in Lean. The proof is not that of Section 6 |
| Application, named in Section 12 | `Exact.radiation_background`; for the radiation universe, without hypothesis: `Exact.radiationSolutions` | near every smooth radiation solution, in null coordinates on such an Ω, there are radiation solutions with the pressure y⁴p₀, 0 < y < 1 |
| Theorem C | `Closure.theoremC_text` | hypotheses and conclusions of the paper, for the laws of Theorem A only. Time-orientable means here: a continuous timelike field θ is given. Not formalised for other laws, for instance radiation |
| the same, main step | `Closure.theoremA4` | assumes in the structure `Conv` that the limit of the t_n is tr T[g] and lies in I. In the paper this is a conclusion; `Closure.trace_limit` proves it, and `theoremC_text` contains both |
| Text after Theorem C: strict subsolutions are such limits; what limits satisfy | `Closure.weakL2_oriented`, `Closure.limit_law_pair`, `Closure.law_characterisation` | two implications (strict, non-strict), not an equivalence. Assumed: J is continuous (in `law_characterisation` smooth) and timelike, and the velocities u_n are continuous; in `law_characterisation` also tr T[g] ∈ I |
| Theorem D(a) | `Closure.limit_affine_law`, `Closure.limit_affine`, `Closure.limit_dust` | both inequalities |
| Theorem D(b) | partly: `Closure.limit_dust_pair`, `Closure.dust_characterisation` | assumes that the currents converge to a continuous timelike field and that the u_n are continuous. The general form, with the convergence of a subsequence, is not formalised |
| Theorem D(c), D(d) (radiation) | not formalised | |
| Proposition 2.4 | not formalised | |
| Theorem E(a), situation of Theorem A | `Loc.locality`, `Loc.locality_open` | finitely many subsolutions; also independent of x⁰ |
| Theorem E(a), situation of Theorem B | not formalised | |
| Theorem E(b) | partly: `Loc.theoremA2_id`, `Loc.theoremA2`; number of solutions: `Loc.card_index` | isometries of Ω onto itself. Common embeddings, smoothness of s, laws outside Theorem A and the stationary case: not formalised |
| Text after Theorem E: same past, domain of dependence | `Loc.nonuniqueness`, `Loc.same_past`, `Loc.loss_of_determinism`, `Loc.dust_indeterminism` | the last one is a complete example for dust without hypotheses |
| Theorem F (bodies with a given exterior field) | not formalised | |
| Theorem G (Einstein-Vlasov) | not formalised | |

`Audit2.theoremA_text` and `Audit2.stationary_text` are implications with `TheoremA` and `TheoremAStationary` as hypothesis. These
are proved by `theoremA` and `theoremA_stationary`. The two are kept apart so that the check of the wording does not depend on
the proof.

## Lemmas and propositions of the proof

The formal proof follows an earlier text. The method is the same; some constants and the decompositions of the stress differ.

| Paper | Lean | Remarks |
|---|---|---|
| Lemma 3.1 (loops) | `two_points`, `loop_means`, `loop_size`, `loop_moments`, `loop_smooth`, `exists_loopCoeffs` in `Loop.lean` | |
| Proposition 4.2 (one term), mode I, and Lemma 4.3 | `patch_step` (`Patch.lean`), `one_term`, `many_terms` (`Term.lean`), `cov_lower` (`Point.lean`), `exists_patches`, `Dirs.exists_phase` | |
| Lemma 5.1, formula (5.13) | `local_decomp`, `far_decomp`, `twelve`, `near_decomp` | the same numbers of vectors, 44 in part (b) and 12 in (5.13), but other vectors near a fluid and κ_τ = (w + τ)/n² in place of (5.2). Part (a): `G4a_four_squares`; part (b): `G4a_simplex44`; both without the bounds for \|f\| |
| Propositions 5.2 and 5.3 | `master_step` in `Master.lean` | analogue with other constants |
| Section 5.5 (convergence) | `limit_metric`, `limit_fluid`, `limit_potential`, `limit_conserved` (`Limit.lean`), `flexibility` (`Main.lean`) | |
| Lemma 5.4 (bounds up to the boundary), for Theorem A | `theoremA_bounded` in `BoundaryMain.lean`; class C²: `boundary_step`, `c2_near`; independent of x⁰: `boundary_step_stationary` | conserved current only. One function K for all points, laws and data, as in the paper. Norms of the components in the coordinates, not \|·\|_J₀; the hypothesis at x contains in addition \|g₀\|, \|g₀⁻¹\| ≤ K₀, and \|A₀\| ≤ K₀w₀ is not needed; the velocity is bounded by \|u\| ≤ K; the bound for the angle is not stated. For Theorem B: not formalised |
| Lemma 5.5 (no layer on the boundary) | `glue_current`; for the metric and any matter: `glue` in `BoundaryExample.lean` | 𝔧 only has to be locally integrable |
| Both together, named in Section 12 | `boundary_step`, `boundary_step_stationary`; vacuum outside: `fill_vacuum`; example without hypotheses: `dust_ball` | M open, g₀ of class C^{1,1} on M, condition at the edge: `EdgeBound`, result: `Filled`. ∇_aT^{ab} = 0 across the edge: `Filled.matter_conserved`. The example is a cube of dust in spacetime, in a homogeneous universe with pressure |
| ∇_aT^{ab} = 0 for the solutions of Theorem A | `Conclusion.energy_conserved` in `BoundaryEnergy.lean` | in the sense of distributions |
| Section 6 (Lemmas 6.1 to 6.4, Proposition 6.5, Lemma 6.6), mode II of Proposition 4.2 | not formalised | the restricted form of Theorem B in Lean corrects the trace in another way, along null lines |
| Lemmas 7.1 and 7.2 (common steps) | `one_term_family`, `many_terms_family`, `master_step_family`, `tree_solutions` | mode I only; different metrics are distinguished by their volume |
| Lemma 8.1, Proposition 8.2, Example 8.3 | not formalised | |
| Lemmas 9.1 to 9.3 | not formalised | |

## What the definitions leave open

- Bounds as in Theorem A (iii) hold for each component. In the paper |·| is the Euclidean norm of all components. For this norm take
  η = η₀/13: there are 16 components of g - g₀ and 64 of ∂g - ∂g₀, so the sum of the three terms is at most (4 + 8 + 1)η, and |β| ≤ 4η.
- Only ε + p > 0 and n > 0 are assumed of a law. The relation dn/n = dε/(ε + p) is not needed and not used.
- The metric is C² and Einstein's equations hold at every point. The velocity is only continuous, so the conservation of
  particles is stated with test functions.
- `Conclusion` says nothing about the boundary of Ω. The theorems on the boundary (rows for Lemmas 5.4 and 5.5) say it separately.
- `ExactConclusion` holds for x⁰ < T' < T and also says nothing about the boundary.
- `InDomainOfDependence` is defined with differentiable curves. That is a weaker property than the one with all causal curves.
- Whether every non-strict pair (g, J) is a limit is open, in the paper and in Lean.

Two more examples of Theorem B in null coordinates: `Exact.constant_radiation`, radiation with constant pressure near the radiation
universe, and `Exact.radiation_same_values`, a family of radiation solutions on one domain that all have exactly the same pressure and
of which no two have the same metric.

# Part 2: paper 2

The formal proofs cover the construction of bursts behind a given shock (Section 3 of paper 2), for gases with condition (W) and,
with more restrictions, for radiation. They are local: spacetime is an open set M ⊂ ℝ⁴. The formation of a shock from smooth data
(Sections 4 and 5) is not formalised, so **no theorem of the introduction of paper 2 has a complete formal proof**.

## The definitions

| Paper 2 | Lean | Remarks |
|---|---|---|
| the gases of Section 2 | `Shock.Gas` in `ShockGas.lean` | smooth p(ε, n), s(ε, n) on an open set, ε + p > 0, n > 0, positive temperature, first law of thermodynamics |
| Definition 2.1 (solution), gas | `Shock.GasSolution` in `ShockGlue.lean` | M open in ℝ⁴; g of class C^{1,1}; Einstein's equations almost everywhere; at every point a state of the gas or vacuum; particles conserved and entropy production ≥ 0, both with test functions. Of the velocity only g(u,u) = -1 is required, where paper 2 also wants u to be future directed; see below |
| Definition 2.1, radiation | `RadShock.RadSolution` in `RadShockStatement.lean` | with a cosmological constant of any sign; the entropy current is p^{3/4}u. The direction of u as in the row above. Other barotropic fluids: only ε = 3p + 4B (`bag_bursts`) |
| Definition 2.4 (shock point) | `Shock.ShockPoint` in `ShockIdeal.lean`, `RadShock.RadShockPoint` in `RadShockStatement.lean` | more general: ahead of the surface the fluid only has to be continuous, and the surface may be timelike or not |
| Definition 3.5 (condition (W)) | `Shock.Gas.CondW` in `ShockGas.lean` | |

The theorems on bursts state g'(u', u) < 0 in the O_j, for the new metric g', the new velocity u' and the old velocity u. In
`radShock_burstsO` u is timelike for g', too. For gases this is so if η₀ is small, because u is bounded on compact sets; it is not a part of
the statement in Lean. Then u' lies in the same half of the light cone as u, so the new solution is future directed if the given one is.

## Lemma 3.6 and Theorem 3.7 for gases with (W)

| Paper 2 | Lean | Remarks |
|---|---|---|
| Lemma 3.6, first sentence | `Shock.Gas.exists_condW` | s₁ can be chosen arbitrarily near the entropy behind the shock |
| Lemma 3.6, ideal gas | contained in the proofs of `Shock.bursts_ideal`, `Isom.not_isometric_ideal` | 4/3 < Γ < 5/3 and c_s² < 5/3 - Γ behind the shock |
| (W) gives a strict subsolution | `Shock.strictAt_of_condW` | |
| Theorem 3.7 (i), (ii) | `Shock.bursts_at` with the conclusion `Shock.BurstsAt` | see below |
| the same with the hypothesis of Lemma 3.6, for ideal gases, and for air (Γ = 7/5, p < 4n/7 behind the shock) | `Shock.bursts_of_lemma`, `Shock.bursts_ideal`, `Shock.bursts_air` | weaker conclusion `Shock.Bursts`: for some entropy value s₁ between the two sides, which is not named |
| Theorem 3.7 (iv) | `Isom.not_isometric` with the conclusion `Isom.BurstsIsom`; `Isom.not_isometric_of_lemma`, `Isom.not_isometric_ideal`; for two solutions that differ in one set: `Isom.cells_not_isometric` | M connected. It contains (i) and (ii) in the form of `BurstsAt` |
| a family of solutions, no two of which are isometric relative to M∖Q, Q compact | `Shock.continuum_not_isometric` | the isometry also has to carry one energy density into the other. `Isom.not_isometric` does not need this |
| Lemma 2.17, first statement | `Isom.rigid_c11` | for an isometry of one C^{1,1} metric |
| isometries preserve Einstein's tensor, the energy density and the pressure | `Isom.C2Iso.einstein`, `Isom.C2Iso.fluid` | for C² isometries |
| a shock without hypotheses | `Shock.exists_shock`, `Shock.air_shock`, `AuditShock2.air_all` | see below |

`BurstsAt` says: let N be a neighbourhood of the shock point q. There are disjoint non-empty open sets O₀, O₁, … behind the surface,
inside a compact subset of M ∩ N, and a number κ > 0. For every η₀ > 0 and every sequence A of zeros and ones there is a solution on M
for the same gas that is equal to the given one outside the O_j with A_j = 1, with |g_A - g| and |∂g_A - ∂g| at most η₀ for each
component. In these O_j the metric is C², the velocity is continuous and in the same time cone, Einstein's equations hold at every
point, the entropy per particle is s₁, and ε, p and n are lower than before by at least κ. For A ≠ A' there is an O_j in which the
metrics are different near every point. `BurstsIsom` adds: the closures of the O_j are disjoint, and for A ≠ A' there is no C² isometry
that is the identity on a non-empty open set outside the closure of ⋃O_j, or that fixes one point there together with all directions.

`AuditShock2.air_all` has no hypotheses. Ahead of the plane x¹ = 0 there is air (Γ = 7/5) with n = 16, p = 288/85, u¹ = 3/4, behind it
air with n = 35, p = 180/17, u¹ = 12/35. There is a solution on a connected open set M with this shock, and at every point of the plane
in M the conclusions `BurstsAt` and `BurstsIsom` hold with one and the same s₁. This is a shock with given data on both sides, not
one that forms from smooth data.

Not formalised for gases: smoothness of ε and p in the O_j, and n > 0 there; the shape of the O_j and their end, and that they converge
to q; equation (3.12), of which only the entropy s₁ and the bound by κ are stated; the amounts of entropy in (iii); (v).

## Theorem 3.7 for radiation, with restrictions

| Paper 2 | Lean | Remarks |
|---|---|---|
| Theorem 3.7 (i), (ii), all bursts together | `AuditSecond.radShock_burstsO` with the conclusion `AuditSecond.BurstsO` | every shock point of every solution on M; restrictions below |
| one burst | `AuditSecond.radShock_indeterminismO`; `RadShock.radShockLoss`, `RadShock.radShock_continuum` | the second and third for a smaller set M' in place of M |
| weaker forms | `RadShock.radShock_bursts`, `RadShock.radShock_bits` | they do not say that the time functions increase along the fluid. Use `radShock_burstsO` |
| a shock without hypotheses | `AuditSecond.rad_example_burstsO` | |
| ε = 3p + 4B | `RadShock.bag_bursts` | radiation with a cosmological constant in other words |
| different pressure, different metric | `RadShock.pressure_of_metric` | |

`BurstsO` says: let N be a neighbourhood of q. There are points q₀ = q, q₁, … of the surface, open sets O_j behind it with q_j in the
closure, numbers y_j with 0 < y_j < 1, and a compact set Z of measure zero with q ∉ Z, all in a compact subset of M ∩ N. For every η > 0 and
all Y_j ∈ (y_j, 1] there is a solution **on M∖Z** that is equal to the given one outside the O_j with Y_j < 1, has exactly the pressure
Y_j⁴p in O_j and is η-near in C¹. Near q_j there is a time function t_j; in O_j it increases along the old and the new velocity. All these
solutions agree for t_j ≤ 0, and the points of O_j near q_j lie in the domain of dependence of t_j = 0. If Y_j ≠ Y'_j, the two metrics are
different near every point of O_j.

Less than in paper 2: the set Z is removed, where paper 2 has a solution on all of M; the numbers y_j are not explicit, where paper 2
has y_min of (3.8); nothing is said on the end of a burst or on the amounts of entropy; that the solutions are not isometric is not
formalised for radiation.

## Lemmas on entropy and conservation

| Paper 2 | Lean | Remarks |
|---|---|---|
| Lemma 2.2, first two sentences | `weakDivT_c11`; for every `GasSolution`: `AuditSmooth.matter_conserved` | ∇_aT^{ab} = 0 with test functions, T from Einstein's equations |
| Lemma 2.2, last sentence | `RadShock.entropyConserved`; `Exact.entropy_conserved` (without a cosmological constant) | for smooth solutions with radiation. Other fluids and gases: not formalised |
| entropy flux through the sides of a small set behind the shock | `Shock.lens_family` (gas), `RadShock.wedgeFlux` (radiation) | steps of the proofs, for other sets than in paper 2 |
| Lemma 3.4 (no layer on the boundary) | `glue_current` of Part 1; `Shock.glue_solution` puts a solution into a gas solution | |
| Theorem 3.2 and Lemma 3.3 (Theorem B and Lemma 5.4 of paper 1) | see Part 1 | with the bounds at the boundary only for laws with c_s² ≠ 1/3: `theoremA_bounded`, `boundary_step` |

## Tests of the definitions of Part 2

The conclusions are not true for a trivial reason. If the entropy per particle has one value s₀ on M and the velocity is continuous at q,
`BurstsAt` and `BurstsIsom` are false at q for every s₁ ≠ s₀ (`AuditShock2.no_burst_without_shock`, `no_burstIsom_without_shock`). An
example is the part of the shock in air that lies ahead of the shock (`air_without_shock`). In vacuum both are false for every s₁
(`AuditShock2.no_bursts_at_vacuum`). Where the fluid is continuous there is no shock point (`AuditSmooth.no_shockPoint_of_continuous`). For
Γ = 4/3 condition (W) fails (`AuditShock2.condW_false`). Isometries: `Isom.isometricRel_iff`, `Isom.isometricRel_of_diffeo`. Known
spacetimes are solutions in the sense of `RadSolution`: `AuditSecond.smooth_solution`, `universe_solution`, `deSitter_solution`. Domain of
dependence in Minkowski space: `RadShock.mink_domain`, `mink_not_domain`.

## Not formalised in paper 2

- Theorems A and C of the introduction, Theorems 4.7 and 5.3 and everything else in Sections 4 and 5: formation of the shock from
  smooth data, its development, the openness of the set of data.
- Theorem B of the introduction and Corollary 3.8 (developments of data); Theorem 3.7 (iii), (v); Propositions 3.9 and 3.10.
- Manifolds that are not open subsets of ℝ⁴. Cauchy surfaces, global hyperbolicity, developments.
- Lemma 2.17, second statement; the other lemmas and propositions of Section 2 that are not in the tables.
- Section 6, whose theorems are those of the sequel.

# Part 3: two clouds of cold gas that meet (in none of the papers)

| Lean | Content |
|---|---|
| `Data.two_streams_meet` | There are b > 0 and solutions (g_K, f_K), one for every K with 0 < K ≤ 1, on one and the same set \|x⁰\| < b, \|x¹\| + 2x⁰ < 4b, for the ideal gas with Γ = 4/3, cold gas included. Two plane clouds of cold gas with the velocities ∓4/5, with vacuum between them, touch at x⁰ = 0. For x⁰ ≤ 0 all these solutions are equal, and for x⁰ < 0 metric and fluid are C^∞, also at the edges of the clouds. After the contact the gases mix in a thin region, where the entropy variable s = (ε - n)n^{-4/3} is equal to K; cold gas has s = 0, and s is an increasing function of the entropy per particle. For K ≠ K' no C² map from an open set that meets this region preserves the metric. Particles are conserved. For every nondecreasing function F of s the production of F(s) is ≥ 0, and it is not zero if F(0) < F(K) |
| `Data.futures_not_isometric` | the statement on isometries for the whole set |
| `Data.StreamsMeet.no_local_isometry`, `Data.StreamsMeet.entropy_strict` | the two last properties for every family as described by the structure `StreamsMeet` in `DataStatement.lean` |
| `AuditSecond.past_smooth`, `AuditSecond.surface_once`, `AuditSecond.surface_not_cauchy`, `AuditSecond.gas_thermo` | comments on the statement: smoothness before the contact; a causal curve from a point with x⁰ > -b/2 to the past that does not end in this set meets the surface x⁰ = -b/2 exactly once; this surface is not a Cauchy surface of the whole set; the gas obeys the first law |

Limits. The clouds are exactly cold and plane, and the solutions are local in time. The first singularity is the contact of two bodies
and not a shock that forms from a gradient. In the mixing region the metric is C² and the velocity only continuous. It is not proved
that the solution before the contact is the only one.

# Names

In the modules of Part 1 "the paper" is paper 1; comments in the modules of Parts 2 and 3 say "paper 1" or "paper 2". `theoremA2`
and `theoremA4` belong to Theorems E and C; the numbers come from an earlier text. Labels such as (E3), (G4a), (H1), P4, "package 4"
or "part 1c" in comments and lemma names are internal marks of the proof and do not refer to the paper. `TermExact` in
`ExactStatement.lean` is only a statement; it is not proved and not used. `Audit2.lean`, `Sanity.lean` and `ExactSanity.lean` test
the definitions: the Einstein tensors of known metrics, examples of strict subsolutions, and equivalent forms of the statements.

In Parts 2 and 3 the labels P1 to P5 (radiation) and "Package 1" to "Package 5" (clouds) number the parts of a proof. They are explained
at the beginning of `RadShockStatement.lean` and `DataStatement.lean`. The theorems `milestone` and `target` there are implications that
put these parts together. `Shock.continuum_of_solutions` and `Shock.air_continuum` are true but say almost nothing, because two
solutions count as different there even if the fluid differs only at one point. `AuditSmooth.trivial_continuum` proves the same for
every solution, with or without a shock. They should not be quoted. The modules whose names begin with `Audit` were written by sessions of the AI system that had not written the proofs; they
compare the statements with the papers.
