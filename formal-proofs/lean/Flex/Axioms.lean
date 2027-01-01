import Flex.Stationary
import Flex.Sanity
/-! Check: which axioms do the main theorems and the tests of the definitions use? Two examples apply the theorems to explicit
strict subsolutions. -/

namespace Flexibility

/-- Theorem A applied to the example of `Sanity`: an exact dust solution near a Friedmann universe with pressure. -/
example (η : ℝ) (hη : 0 < η) : exΩ.Nonempty ∧ ∃ g u B, Conclusion std Law.dust exΩ exg exJ (fun _ => η) g u B :=
  ⟨strictSub_frw.2.1, theoremA Law.dust exΩ exg exJ _ strictSub_frw.1 strictSub_frw.2.2 continuousOn_const fun _ _ => hη⟩

/-- Part 4 applied to the static example. -/
example (η : ℝ) (hη : 0 < η) : ∃ (g : Pt 3 → Mat4) (u : Pt 3 → Vec4) (B : Pt 3 → Mat4),
    Conclusion std Law.dust (proj ⁻¹' {y | y 2 ∈ sI}) (fun x => sg (proj x 2)) (fun _ => sJ) (fun _ => η)
      (fun x => g (proj x)) (fun x => u (proj x)) (fun x => B (proj x)) :=
  theoremA_stationary Law.dust {y | y 2 ∈ sI} (fun y => sg (y 2)) (fun _ => sJ) (fun _ => η)
    (strictSub_plane.1.preimage (continuous_apply 2)) strictSub_plane.2.2 continuousOn_const fun _ _ => hη

end Flexibility

#check @Flexibility.theoremA
#print axioms Flexibility.theoremA
#check @Flexibility.theoremA_stationary
#print axioms Flexibility.theoremA_stationary
#print axioms Flexibility.einstein_const
#print axioms Flexibility.einstein_frw
#print axioms Flexibility.einstein_deSitter
#print axioms Flexibility.strictSub_frw
#print axioms Flexibility.einstein_plane
#print axioms Flexibility.strictSub_plane
