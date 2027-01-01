import Flex.DataMain
import Flex.DataIso
import Flex.DataEntropy
import Flex.DataSanity

/-!
# Two streams meet: the complete theorem

`two_streams_meet`, **without hypotheses**. To `smoothData` (`DataMain.lean`) it adds what follows from the fields of `StreamsMeet`:

* the futures are pairwise not isometric, not even locally (`DataIso.lean`), and there is a continuum of them;
* every nondecreasing function of the entropy variable has production `≥ 0`, and the production is not zero (`DataEntropy.lean`);
* all states are vacuum or gas with `p ≥ 0` and `0 ≤ c_s² < 1/3`, and there is gas in both clouds on the data surface (`DataSanity.lean`).

What it does not say is listed in `THEOREMS.md` and in `DataMain.lean`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise Cardinal
noncomputable section
namespace Flexibility
namespace Data
open Shock Loc Cov

/-- **Smooth data, a standard gas, and a continuum of futures that are different space-times.** There are `b > 0` and solutions `(g K, f K)`,
`0 < K ≤ 1`, of Einstein's equations with the ideal gas `Γ = 4/3` on `slab b`, as described by `StreamsMeet`: metric and fluid are the same and
`C^∞` before the two clouds touch, the particles are conserved, the entropy production is `≥ 0`. In addition: -/
theorem two_streams_meet : ∃ b > 0, ∃ (g : ℝ → Pt 4 → Mat4) (f : ℝ → Fluid), StreamsMeet b g f ∧
    -- 1. the indices form a continuum, and different indices give metrics that are not isometric: no `C²` map from an open set that meets
    -- the mixing region of one solution into the other solution preserves the metric
    #(Set.Ioc (0:ℝ) 1) = 𝔠 ∧
    (∀ K ∈ Set.Ioc (0:ℝ) 1, ∀ K' ∈ Set.Ioc (0:ℝ) 1, K ≠ K' → ∀ (A : Set (Pt 4)) (Ψ : Pt 4 → Pt 4), IsOpen A → A ⊆ slab b →
      (A ∩ wedge).Nonempty → ContDiffOn ℝ 2 Ψ A → (∀ x ∈ A, Ψ x ∈ slab b) → ¬∀ x ∈ A, pull Ψ (g K') x = g K x) ∧
    -- 2. the same metric and the same fluid for `x⁰ ≤ 0`
    (∀ K ∈ Set.Ioc (0:ℝ) 1, ∀ K' ∈ Set.Ioc (0:ℝ) 1, ∀ x : Pt 4, x 0 ≤ 0 → g K x = g K' x ∧ (f K).ε x = (f K').ε x ∧
      (f K).p x = (f K').p x ∧ (f K).n x = (f K').n x ∧ (f K).s x = (f K').s x ∧ (f K).u x = (f K').u x) ∧
    -- 3. the production of every nondecreasing function `F` of the entropy is `≥ 0`, and it is not zero if `F 0 < F K`
    (∀ K ∈ Set.Ioc (0:ℝ) 1, ∀ F : ℝ → ℝ, Monotone F →
      (∀ φ, IsTest (slab b) φ → (∀ x, 0 ≤ φ x) → ∫ x, F ((f K).s x) * ∑ a, dens (g K) (f K).J x a * pd std a φ x ≤ 0) ∧
      (F 0 < F K → ∃ φ, IsTest (slab b) φ ∧ (∀ x, 0 ≤ φ x) ∧
        ∫ x, F ((f K).s x) * ∑ a, dens (g K) (f K).J x a * pd std a φ x < 0)) ∧
    -- 4. off the boundary of the mixing region: vacuum, or gas with `n > 0`, `p ≥ 0`, `ε = n + 3p`, `0 ≤ c_s² < 1/3`
    (∀ K ∈ Set.Ioc (0:ℝ) 1, ∀ x ∈ slab b, x ∈ wedge ∨ x ∉ wedgeC → ((f K).ε x = 0 ∧ (f K).p x = 0 ∧ (f K).n x = 0) ∨
      (0 < (f K).n x ∧ 0 ≤ (f K).p x ∧ (f K).ε x = (f K).n x + 3 * (f K).p x ∧ ((f K).s x = 0 ∨ (f K).s x = K) ∧
        0 ≤ coldGas.cs2 ((f K).ε x, (f K).n x) ∧ coldGas.cs2 ((f K).ε x, (f K).n x) < 1 / 3)) ∧
    -- 5. the data surface `x⁰ = -b/2` meets both clouds and the vacuum between them
    ∀ K ∈ Set.Ioc (0:ℝ) 1, (∃ x ∈ slab b, x 0 = -(b / 2) ∧ 0 < x 1 ∧ 0 < (f K).n x) ∧
      (∃ x ∈ slab b, x 0 = -(b / 2) ∧ x 1 < 0 ∧ 0 < (f K).n x) ∧ ∃ x ∈ slab b, x 0 = -(b / 2) ∧ (f K).n x = 0 := by
  obtain ⟨b, hb, g, f, h⟩ := smoothData
  exact ⟨b, hb, g, f, h, Cardinal.mk_Ioc_real one_pos,
    fun K hK K' hK' hne A Ψ hA hAb hAw hΨ hm => h.no_local_isometry hK hK' hne hA hAb hAw hΨ hm,
    fun K hK K' hK' x hx => h.same K hK K' hK' x fun hw => absurd hw.1 (not_lt.2 hx),
    fun K hK F hF => ⟨fun φ hφ h0 => h.entropy_every hK (hF hK.1.le) hφ h0, fun hlt => h.entropy_strict hb hK hlt⟩,
    fun K hK x hx hw => h.states hK hx hw, fun K hK => h.data_nonempty hb hK⟩

/-- **No two of the futures are isometric**, as one statement on the whole slab. -/
theorem futures_not_isometric : ∃ b > 0, ∃ (g : ℝ → Pt 4 → Mat4) (f : ℝ → Fluid), StreamsMeet b g f ∧
    ∀ K ∈ Set.Ioc (0:ℝ) 1, ∀ K' ∈ Set.Ioc (0:ℝ) 1, (∃ Ψ : Pt 4 → Pt 4, ContDiffOn ℝ 2 Ψ (slab b) ∧ Set.BijOn Ψ (slab b) (slab b) ∧
      ∀ x ∈ slab b, pull Ψ (g K') x = g K x) → K = K' := by
  obtain ⟨b, hb, g, f, h⟩ := smoothData
  exact ⟨b, hb, g, f, h, fun K hK K' hK' hΨ => by_contra fun hne => h.not_isometric hb hK hK' hne hΨ⟩

/-- **The assumptions of the packages can be satisfied**: the background metric and current have the forms that `StrictStatement` requires. -/
theorem forms_exist : MetricForm bG ∧ CurrentForm bj := ⟨(metricStatement dustStatement).1, current.1⟩

/-- The pull-back with the identity is the metric itself, so `pull` is what it should be, and for `K = K'` there is an isometry. -/
theorem pull_id (g : Pt 4 → Mat4) (x : Pt 4) : pull (fun y => y) g x = g x := by
  have h1 : dM (fun y : Pt 4 => y) x = 1 := by
    ext c a
    show pd std a (fun y : Pt 4 => y c) x = _
    rw [pd_std_coord, Matrix.one_apply]
  rw [pull, h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

end Data
end Flexibility
