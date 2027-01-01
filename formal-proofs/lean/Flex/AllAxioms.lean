import Flex.Audit2
import Flex.ClosureOriented
import Flex.LocalDeterminism

/-! The main theorems of the project with the axioms they use. Only `propext`, `Classical.choice` and `Quot.sound` may occur. -/

-- Theorem A, parts 1 to 3 and part 4 (stationary); then with the direction of time
#print axioms Flexibility.theoremA
#print axioms Flexibility.theoremA_stationary
#print axioms Flexibility.theoremA_oriented
#print axioms Flexibility.theoremA_stationary_oriented
-- Theorem E: locality, a continuum of solutions with the same past, loss of determinism, an example without hypotheses
#print axioms Flexibility.Loc.locality_open
#print axioms Flexibility.Loc.locality
#print axioms Flexibility.Loc.nonuniqueness
#print axioms Flexibility.Loc.theoremA2
#print axioms Flexibility.Loc.theoremA2_id
#print axioms Flexibility.Loc.same_past
#print axioms Flexibility.Loc.loss_of_determinism
#print axioms Flexibility.Loc.dust_indeterminism
-- Theorems D and C: what limits of exact solutions satisfy
#print axioms Flexibility.Closure.limit_dust
#print axioms Flexibility.Closure.limit_affine
#print axioms Flexibility.Closure.limit_affine_law
#print axioms Flexibility.Closure.limit_dust_pair
#print axioms Flexibility.Closure.limit_law_pair
#print axioms Flexibility.Closure.theoremA4
#print axioms Flexibility.Closure.weakL2_oriented
#print axioms Flexibility.Closure.dust_characterisation
#print axioms Flexibility.Closure.law_characterisation
