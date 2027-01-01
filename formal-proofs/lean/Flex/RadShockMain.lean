import Flex.RadStage
import Flex.RadLimitMain
import Flex.RadStart
import Flex.RadFlux
import Flex.RadShockGlue
import Flex.RadCov
import Flex.RadWedge
import Flex.RadExample
import Flex.RadShockTransfer
import Flex.RadNull

/-!
# Loss of determinism behind every radiation shock (the theorem)

The packages of `RadShockStatement.lean` are proved, so the theorem in null coordinates and the main statement hold without hypotheses.

* `radShockNull : RadShockNull` : the theorem in null coordinates.
* `radShockLoss : RadShockLoss` : the theorem, in any coordinates.
* `radShock_continuum` : in every neighbourhood of a shock point there is a continuum of solutions with the same past.
* `rad_example`, `rad_example_continuum` : a solution to which the theorem applies at every point of a hypersurface. No hypothesis is left.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
open Exact Shock Loc

/-- **The theorem in null coordinates.** -/
theorem radShockNull : RadShockNull :=
  milestone nearStage boundedExact entropyConserved radStart wedgeFlux radGlue wedge

/-- **Loss of determinism behind every radiation shock.** -/
theorem radShockLoss : RadShockLoss :=
  target radShockNull smoothFlow nullCoord_of_smoothFlow einsteinCov radCov pullClose transfer

/-- **A continuum of solutions with the same past, near every shock point of every radiation solution.** -/
theorem radShock_continuum {Λ : ℝ} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} {F : Pt 4 → ℝ}
    {U : Set (Pt 4)} {gb : Pt 4 → Mat4} {pb : Pt 4 → ℝ} {ub : Pt 4 → Vec4} {pa : Pt 4 → ℝ} {ua : Pt 4 → Vec4} {q : Pt 4}
    (hM : IsOpen M) (h : RadSolution Λ M g p u) (hq : q ∈ M) (hs : RadShockPoint g p u F U gb pb ub pa ua q)
    {N : Set (Pt 4)} (hN : N ∈ 𝓝 q) : ∃ (M' : Set (Pt 4)) (t : Pt 4 → ℝ), IsOpen M' ∧ q ∈ M' ∧ M' ⊆ M ∩ N ∧
      TimeFun g M' t ∧ t q = 0 ∧ Cardinal.continuum ≤ Cardinal.mk (SamePast Λ M' g p u t) :=
  (radShockLoss Λ M g p u F U gb pb ub pa ua q hM h hq hs).many hN

/-- **An example without hypotheses.** -/
theorem rad_example : ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4),
    IsOpen M ∧ RadSolution 0 M g p u ∧ ∀ x : Pt 4, x 1 = 0 → x ∈ M ∧ Loss 0 M g p u (fun x => x 1) x :=
  example_loses radShockLoss radExample

end RadShock
end Flexibility
#print axioms Flexibility.RadShock.radShockLoss
#print axioms Flexibility.RadShock.rad_example
