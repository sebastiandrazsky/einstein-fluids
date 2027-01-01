import Flex.Audit2
import Flex.ClosureOriented
import Flex.ClosureText
import Flex.LocalDeterminism
import Flex.BoundaryExample
import Flex.BoundaryStationary
import Flex.ExactBackground
import Flex.AuditShock2
import Flex.AuditSecondBursts
import Flex.AuditSecondData

/-!
# The main theorems and the axioms they use

`lake build MainTheorems` prints one entry for every main theorem named in `THEOREMS.md`. Every entry has to be
`[propext, Classical.choice, Quot.sound]` or a part of this list. `sorryAx` would mean that a proof has a gap.

Part 1 belongs to the paper "A Nash-Kuiper theorem for perfect fluids in general relativity" (paper 1), Part 2 to the paper "Smooth
data, many futures" (paper 2). Part 3 is an additional theorem that is in none of the papers.
-/

/-! # Part 1: paper 1 -/

/-! ## Definitions 2.1 and 2.2: formula (2.4) and the case of an exact fluid -/
#print axioms Flexibility.trace_stress
#print axioms Flexibility.trace_stress_pos_iff
#print axioms Flexibility.fluid_of_stress_zero

/-! ## Theorem A: (i), (ii), (iii); then (iv), the stationary case -/
#print axioms Flexibility.theoremA
#print axioms Flexibility.theoremA_oriented
#print axioms Flexibility.Audit2.theoremA_text
#print axioms Flexibility.theoremA_stationary
#print axioms Flexibility.theoremA_stationary_oriented
#print axioms Flexibility.Audit2.stationary_text

/-! ## Theorem C, and the text after it -/
#print axioms Flexibility.Closure.theoremC_text
#print axioms Flexibility.Closure.theoremA4
#print axioms Flexibility.Closure.weakL2_oriented
#print axioms Flexibility.Closure.limit_law_pair
#print axioms Flexibility.Closure.law_characterisation

/-! ## Theorem D(a), and a part of Theorem D(b) -/
#print axioms Flexibility.Closure.limit_affine_law
#print axioms Flexibility.Closure.limit_affine
#print axioms Flexibility.Closure.limit_dust
#print axioms Flexibility.Closure.limit_dust_pair
#print axioms Flexibility.Closure.dust_characterisation

/-! ## Theorem E(a): locality -/
#print axioms Flexibility.Loc.locality
#print axioms Flexibility.Loc.locality_open

/-! ## Theorem E(b): non-uniqueness, and the remarks after Theorem E -/
#print axioms Flexibility.Loc.theoremA2_id
#print axioms Flexibility.Loc.theoremA2
#print axioms Flexibility.Loc.card_index
#print axioms Flexibility.Loc.nonuniqueness
#print axioms Flexibility.Loc.same_past
#print axioms Flexibility.Loc.loss_of_determinism
#print axioms Flexibility.Loc.dust_indeterminism

/-! ## Lemmas 5.4 and 5.5 for Theorem A: bounds up to the boundary, gluing, conservation of energy and momentum -/
#print axioms Flexibility.theoremA_bounded
#print axioms Flexibility.boundary_step
#print axioms Flexibility.boundary_step_stationary
#print axioms Flexibility.fill_vacuum
#print axioms Flexibility.glue
#print axioms Flexibility.glue_current
#print axioms Flexibility.Conclusion.energy_conserved
#print axioms Flexibility.dust_ball

/-! ## Theorem B in null coordinates -/
#print axioms Flexibility.Exact.exactSolutions
#print axioms Flexibility.Exact.exactSolutions_oriented
#print axioms Flexibility.Exact.law_exact
#print axioms Flexibility.Exact.ExactConclusion.density
#print axioms Flexibility.Exact.ExactConclusion.energy_conserved
#print axioms Flexibility.Exact.radiation_background
#print axioms Flexibility.Exact.radiationSolutions
#print axioms Flexibility.Exact.example_radiation

/-! ## Tests of the definitions -/
#print axioms Flexibility.einstein_const
#print axioms Flexibility.einstein_frw
#print axioms Flexibility.einstein_deSitter
#print axioms Flexibility.einstein_plane
#print axioms Flexibility.strictSub_frw
#print axioms Flexibility.strictSub_plane
#print axioms Flexibility.Audit2.einstein_pg
#print axioms Flexibility.Audit2.einstein_ks
#print axioms Flexibility.Audit2.exists_strictSub
#print axioms Flexibility.Audit2.strictSub_not_fluid
#print axioms Flexibility.Audit2.divDens_eq
#print axioms Flexibility.Audit2.weak_iff_divergence
#print axioms Flexibility.Audit2.solution_integrable

/-! # Part 2: paper 2 -/

/-! ## Lemma 3.6: condition (W); the strict subsolution behind the shock -/
#print axioms Flexibility.Shock.Gas.exists_condW
#print axioms Flexibility.Shock.strictAt_of_condW
#print axioms AuditShock2.condW_false

/-! ## Theorem 3.7 for gases with (W): bursts behind a shock -/
#print axioms Flexibility.Shock.bursts_at
#print axioms Flexibility.Shock.bursts_of_lemma
#print axioms Flexibility.Shock.bursts_ideal
#print axioms Flexibility.Shock.bursts_air
#print axioms Flexibility.Shock.continuum_not_isometric

/-! ## Theorem 3.7(iv) for gases with (W): the solutions are not isometric; Lemma 2.17 -/
#print axioms Flexibility.Isom.not_isometric
#print axioms Flexibility.Isom.not_isometric_of_lemma
#print axioms Flexibility.Isom.not_isometric_ideal
#print axioms Flexibility.Isom.cells_not_isometric
#print axioms Flexibility.Isom.rigid_c11
#print axioms Flexibility.Isom.C2Iso.einstein
#print axioms Flexibility.Isom.C2Iso.fluid

/-! ## An explicit shock in air, without hypotheses -/
#print axioms Flexibility.Shock.exists_shock
#print axioms Flexibility.Shock.air_shock
#print axioms AuditShock2.air_all

/-! ## Theorem 3.7 for radiation, with the restrictions named in `THEOREMS.md` -/
#print axioms Flexibility.AuditSecond.radShock_burstsO
#print axioms Flexibility.AuditSecond.radShock_indeterminismO
#print axioms Flexibility.AuditSecond.rad_example_burstsO
#print axioms Flexibility.RadShock.pressure_of_metric
#print axioms Flexibility.RadShock.radShockLoss
#print axioms Flexibility.RadShock.radShock_continuum
#print axioms Flexibility.RadShock.radShock_bursts
#print axioms Flexibility.RadShock.radShock_bits
#print axioms Flexibility.RadShock.bag_bursts

/-! ## Entropy and conservation: Lemma 2.2, entropy flux, gluing -/
#print axioms Flexibility.weakDivT_c11
#print axioms AuditSmooth.matter_conserved
#print axioms Flexibility.Exact.entropy_conserved
#print axioms Flexibility.RadShock.entropyConserved
#print axioms Flexibility.Shock.lens_family
#print axioms Flexibility.RadShock.wedgeFlux
#print axioms Flexibility.Shock.glue_solution

/-! ## Tests of the definitions of Part 2 -/
#print axioms AuditShock2.no_burst_without_shock
#print axioms AuditShock2.no_burstIsom_without_shock
#print axioms AuditShock2.air_without_shock
#print axioms AuditShock2.no_bursts_at_vacuum
#print axioms AuditSmooth.no_shockPoint_of_continuous
#print axioms Flexibility.Isom.isometricRel_iff
#print axioms Flexibility.Isom.isometricRel_of_diffeo
#print axioms Flexibility.AuditSecond.smooth_solution
#print axioms Flexibility.AuditSecond.universe_solution
#print axioms Flexibility.AuditSecond.deSitter_solution
#print axioms Flexibility.RadShock.mink_domain
#print axioms Flexibility.RadShock.mink_not_domain

/-! ## Further examples of Theorem B of paper 1 in null coordinates -/
#print axioms Flexibility.Exact.constant_radiation
#print axioms Flexibility.Exact.radiation_same_values

/-! # Part 3: two clouds of cold gas that meet (in neither paper) -/
#print axioms Flexibility.Data.two_streams_meet
#print axioms Flexibility.Data.futures_not_isometric
#print axioms Flexibility.Data.StreamsMeet.no_local_isometry
#print axioms Flexibility.Data.StreamsMeet.entropy_strict
#print axioms Flexibility.AuditSecond.past_smooth
#print axioms Flexibility.AuditSecond.surface_once
#print axioms Flexibility.AuditSecond.surface_not_cauchy
#print axioms Flexibility.AuditSecond.gas_thermo
