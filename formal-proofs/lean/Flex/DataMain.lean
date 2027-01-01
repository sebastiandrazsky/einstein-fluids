import Flex.DataAssembly
import Flex.DataDust
import Flex.DataStrict
import Flex.DataMetric
import Flex.DataCurrent

/-!
# Two streams meet: smooth data and a continuum of futures

`smoothData : SmoothDataTheorem`, **without hypotheses**. The gas is the ideal gas with `Γ = 4/3`, rest energy 1 per particle, cold gas
included (`coldGas`). Two clouds of exactly cold gas, separated by Minkowski space, approach with the velocities `∓4/5`. Metric and
fluid are `C^∞` until they touch at `x⁰ = x¹ = 0`, and everywhere outside the thin region `|x¹| ≤ (x⁰)²/20`, `x⁰ ≥ 0`. For every
`K ∈ (0, 1]` there is a solution in which the gas has the entropy `K` in this region; all these solutions are equal outside it, in
particular for `x⁰ ≤ 0`. The particles are conserved and the entropy production is `≥ 0`.

`continuum_of_futures`: the metrics of this family form a set with the cardinality of the continuum.

What it does not say: this is the meeting of two streams, not the blow-up of a gradient; the clouds are exactly cold; the result is local
(one chart, some small `b`); in the mixing region the metric is `C²` and the velocity only continuous; uniqueness before the contact is not
proved. Here the metrics are compared in the same coordinates; `DataIso.lean` shows that they are not isometric, and `DataFinal.lean` collects
everything in one theorem.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise Cardinal
noncomputable section
namespace Flexibility
namespace Data
open Shock Loc

/-- The packages 1 to 4 imply the main statement. -/
theorem smoothData_of_packages (h1 : DustStatement) (h2 : StrictStatement) (h3 : MetricStatement) (h4 : CurrentStatement) :
    SmoothDataTheorem := target_of_packages h1 h2 h3 h4 assembly

/-- **The main theorem**: smooth data, a standard gas, and a solution for every entropy `K ∈ (0, 1]` after the contact. -/
theorem smoothData : SmoothDataTheorem :=
  smoothData_of_packages dustStatement strictStatement metricStatement current

/-- For different entropies the metrics are different, already in the mixing region. -/
theorem StreamsMeet.injOn {b : ℝ} (hb : 0 < b) {g : ℝ → Pt 4 → Mat4} {f : ℝ → Fluid} (h : StreamsMeet b g f) :
    Set.InjOn g (Set.Ioc 0 1) := by
  intro K hK K' hK' hg
  by_contra hne
  obtain ⟨x, hx⟩ := wedge_nonempty hb
  exact h.distinct K hK K' hK' hne x hx (Eventually.of_forall fun y => congrFun hg y)

/-- **A continuum of futures**: there are `b > 0` and solutions `(g K, f K)`, `0 < K ≤ 1`, as in `StreamsMeet`. The metrics `g K` form a
set with the cardinality of the continuum, and metric and fluid are the same for all `K` where `x⁰ ≤ 0`. -/
theorem continuum_of_futures : ∃ b > 0, ∃ (g : ℝ → Pt 4 → Mat4) (f : ℝ → Fluid), StreamsMeet b g f ∧
    #(g '' Set.Ioc 0 1) = 𝔠 ∧
    ∀ K ∈ Set.Ioc (0:ℝ) 1, ∀ K' ∈ Set.Ioc (0:ℝ) 1, ∀ x : Pt 4, x 0 ≤ 0 → g K x = g K' x ∧ (f K).ε x = (f K').ε x ∧
      (f K).p x = (f K').p x ∧ (f K).n x = (f K').n x ∧ (f K).s x = (f K').s x ∧ (f K).u x = (f K').u x := by
  obtain ⟨b, hb, g, f, h⟩ := smoothData
  refine ⟨b, hb, g, f, h, ?_, fun K hK K' hK' x hx => h.same K hK K' hK' x fun hw => absurd hw.1 (not_lt.2 hx)⟩
  rw [Cardinal.mk_image_eq_of_injOn _ _ (h.injOn hb), Cardinal.mk_Ioc_real one_pos]

end Data
end Flexibility

#print axioms Flexibility.Data.assembly
#print axioms Flexibility.Data.smoothData
#print axioms Flexibility.Data.continuum_of_futures
