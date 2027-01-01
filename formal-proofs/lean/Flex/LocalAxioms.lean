import Flex.LocalDeterminism

/-! Check: which axioms do the theorems on locality and loss of determinism use? Only `propext`, `Classical.choice` and
`Quot.sound` may occur. -/

open Flexibility Flexibility.Loc

#print axioms locality_open
#print axioms locality
#print axioms tree_solutions
#print axioms nonuniqueness
#print axioms nonuniqueness_ball
#print axioms family_ball
#print axioms theoremA2
#print axioms theoremA2_id
#print axioms same_past
#print axioms mem_domain
#print axioms loss_of_determinism
#print axioms dust_indeterminism
#print axioms card_index
