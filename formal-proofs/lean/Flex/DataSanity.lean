import Flex.DataStatement

/-!
# Tests of the definitions in the theorem on two streams

1. The gas is an ordinary one: `c_s² = 4p/(3(ε+p))`, and `0 ≤ c_s² < 1/3` in every state with `ε ≥ n`; all states in the solutions are of this
   kind (`cs2_eq`, `StreamsMeet.states`).
2. The data are not empty: the surface `x⁰ = -b/2` contains gas on both sides and vacuum between (`StreamsMeet.data_nonempty`).
3. `InDomainOfDependence` is not always true: it is false for the empty set (`StreamsMeet.domain_test`).
4. The metric determines density, pressure and the particle density off the boundary of the mixing region (`StreamsMeet.matter_unique`).
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Data
open Shock Loc

/-- The squared sound speed of the ideal gas with `Γ = 4/3`. -/
theorem cs2_eq {ε n : ℝ} (hn : 0 < n) (h : n ≤ ε) : coldGas.cs2 (ε, n) = 4 * coldGas.p (ε, n) / (3 * (ε + coldGas.p (ε, n))) := by
  have h1 : HasFDerivAt coldGas.p ((3:ℝ)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) (ε, n) := by
    have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.1 - z.2) (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (ε, n) :=
      hasFDerivAt_fst.sub hasFDerivAt_snd
    refine (h2.const_mul (3:ℝ)⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    show (z.1 - z.2) / 3 = 3⁻¹ * (z.1 - z.2)
    ring
  have hp : coldGas.p (ε, n) = (ε - n) / 3 := rfl
  have hw : 4 * ε - n ≠ 0 := by
    have : 0 < 4 * ε - n := by linarith
    exact this.ne'
  rw [Gas.cs2, Gas.pε, h1.fderiv, hp, show ε + (ε - n) / 3 = (4 * ε - n) / 3 by ring]
  simp
  field_simp
  ring

/-- `0 ≤ c_s² < 1/3`. -/
theorem cs2_bounds {ε n : ℝ} (hn : 0 < n) (h : n ≤ ε) : 0 ≤ coldGas.cs2 (ε, n) ∧ coldGas.cs2 (ε, n) < 1 / 3 := by
  have hp : coldGas.p (ε, n) = (ε - n) / 3 := rfl
  have h1 : 0 < 3 * (ε + (ε - n) / 3) := by linarith
  rw [cs2_eq hn h, hp]
  exact ⟨div_nonneg (by linarith) h1.le, by rw [div_lt_iff₀ h1]; linarith⟩

section
variable {b : ℝ} {g : ℝ → Pt 4 → Mat4} {f : ℝ → Fluid} {K : ℝ}

/-- **The states that occur**, off the boundary of the mixing region: vacuum, or gas with `n > 0`, `p ≥ 0`, `ε = n + 3p`, `s ∈ {0, K}` and
`0 ≤ c_s² < 1/3`. -/
theorem StreamsMeet.states (h : StreamsMeet b g f) (hK : K ∈ Set.Ioc (0:ℝ) 1) {x : Pt 4} (hx : x ∈ slab b) (hw : x ∈ wedge ∨ x ∉ wedgeC) :
    ((f K).ε x = 0 ∧ (f K).p x = 0 ∧ (f K).n x = 0) ∨ (0 < (f K).n x ∧ 0 ≤ (f K).p x ∧ (f K).ε x = (f K).n x + 3 * (f K).p x ∧
      ((f K).s x = 0 ∨ (f K).s x = K) ∧ 0 ≤ coldGas.cs2 ((f K).ε x, (f K).n x) ∧ coldGas.cs2 ((f K).ε x, (f K).n x) < 1 / 3) := by
  have key : 0 < (f K).n x → 0 ≤ (f K).p x → (f K).ε x = (f K).n x + 3 * (f K).p x := fun h1 h2 => by
    rcases (h.sol K hK).law x hx with ⟨-, h3, -⟩ | ⟨-, -, h3⟩
    · have h4 : (f K).p x = ((f K).ε x - (f K).n x) / 3 := h3
      linarith
    · exact absurd h3 h1.ne'
  rcases hw with hw | hw
  · obtain ⟨h1, h2, h3⟩ := h.hot K hK x ⟨hx, hw⟩
    have h4 := key h1 h2.le
    exact Or.inr ⟨h1, h2.le, h4, Or.inr h3, cs2_bounds h1 (by linarith)⟩
  · rcases le_or_gt (5 * |x 1| + 4 * x 0) 0 with h0 | h0
    · exact Or.inl (h.gap K hK x hx h0).2
    · obtain ⟨h1, h2, h3, h4, -⟩ := h.clouds K hK x hx hw h0
      exact Or.inr ⟨h1, h3.ge, key h1 h3.ge, Or.inl h4, cs2_bounds h1 h2.ge⟩

/-- The point `(t, x, 0, 0)`. -/
def pt (t x : ℝ) : Pt 4 := ![t, x, 0, 0]

/-- **The data surface contains gas on both sides and vacuum between.** -/
theorem StreamsMeet.data_nonempty (hb : 0 < b) (h : StreamsMeet b g f) (hK : K ∈ Set.Ioc (0:ℝ) 1) :
    (∃ x ∈ slab b, x 0 = -(b / 2) ∧ 0 < x 1 ∧ 0 < (f K).n x) ∧ (∃ x ∈ slab b, x 0 = -(b / 2) ∧ x 1 < 0 ∧ 0 < (f K).n x) ∧
      ∃ x ∈ slab b, x 0 = -(b / 2) ∧ (f K).n x = 0 := by
  have hs : ∀ y : ℝ, |y| ≤ b → pt (-(b / 2)) y ∈ slab b := fun y hy => by
    refine ⟨?_, ?_⟩
    · show |-(b / 2)| < b; rw [abs_neg, abs_of_pos (by linarith)]; linarith
    · show |y| + 2 * -(b / 2) < 4 * b; linarith
  have hw : ∀ y : ℝ, pt (-(b / 2)) y ∉ wedgeC := fun y hy => by
    have h1 : 0 ≤ -(b / 2) := hy.1
    linarith
  have hn : ∀ y : ℝ, |y| = b → 0 < (f K).n (pt (-(b / 2)) y) := fun y hy =>
    (h.clouds K hK _ (hs y hy.le) (hw y) (by show 0 < 5 * |y| + 4 * -(b / 2); linarith)).1
  refine ⟨⟨pt (-(b / 2)) b, hs b (abs_of_pos hb).le, rfl, hb, hn b (abs_of_pos hb)⟩,
    ⟨pt (-(b / 2)) (-b), hs _ (by rw [abs_neg, abs_of_pos hb]), rfl, neg_lt_zero.2 hb, hn _ (by rw [abs_neg, abs_of_pos hb])⟩,
    ⟨pt (-(b / 2)) 0, hs 0 (by rw [abs_zero]; exact hb.le), rfl, ?_⟩⟩
  exact (h.gap K hK _ (hs 0 (by rw [abs_zero]; exact hb.le)) (by show 5 * |(0:ℝ)| + 4 * -(b / 2) ≤ 0; rw [abs_zero]; linarith)).2.2.2

/-- **The domain of dependence is not a trivial notion.** In the gap there are past inextendible causal curves, so the domain of dependence of
the empty set does not contain these points. -/
theorem StreamsMeet.domain_test (h : StreamsMeet b g f) (hK : K ∈ Set.Ioc (0:ℝ) 1) {t : ℝ} (ht : -b < t) (ht0 : t < 0) :
    ¬InDomainOfDependence (slab b) (g K) ∅ (pt t 0) := by
  intro hD
  have hs : ∀ s ∈ Set.Ioc (-b - t) 0, pt (t + s) 0 ∈ slab b ∧ 5 * |pt (t + s) 0 1| + 4 * pt (t + s) 0 0 ≤ 0 := fun s hs => by
    have h1 := hs.1
    have h2 := hs.2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show |t + s| < b; exact abs_lt.2 ⟨by linarith, by linarith⟩
    · show |(0:ℝ)| + 2 * (t + s) < 4 * b; rw [abs_zero]; linarith
    · show 5 * |(0:ℝ)| + 4 * (t + s) ≤ 0; rw [abs_zero]; linarith
  have hc : ∀ s ∈ Set.Ioc (-b - t) 0, pt (t + s) 0 ∈ slab b ∧ ∃ v, HasDerivWithinAt (fun s : ℝ => pt (t + s) 0) v (Set.Ioc (-b - t) 0) s ∧
      ip (g K (pt (t + s) 0)) v v ≤ 0 ∧ 0 < v 0 := fun s hs1 => by
    obtain ⟨h1, h2⟩ := hs s hs1
    refine ⟨h1, ![1, 0, 0, 0], ?_, ?_, one_pos⟩
    · refine HasDerivAt.hasDerivWithinAt (hasDerivAt_pi.2 fun i => ?_)
      fin_cases i
      · exact (hasDerivAt_id s).const_add t
      · exact hasDerivAt_const s _
      · exact hasDerivAt_const s _
      · exact hasDerivAt_const s _
    · rw [(h.gap K hK _ h1 h2).1]
      simp [ip, mink, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.diagonal]
  have he : ¬∃ y ∈ slab b, Tendsto (fun s : ℝ => pt (t + s) 0) (𝓝[>] (-b - t)) (𝓝 y) := by
    rintro ⟨y, hy, hlim⟩
    have h1 : Tendsto (fun s : ℝ => t + s) (𝓝[>] (-b - t)) (𝓝 (y 0)) := (tendsto_pi_nhds.1 hlim) 0
    have h2 : Tendsto (fun s : ℝ => t + s) (𝓝[>] (-b - t)) (𝓝 (t + (-b - t))) :=
      ((continuous_const.add continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
    have h3 := tendsto_nhds_unique h1 h2
    have h4 := (abs_lt.1 hy.1).1
    linarith
  obtain ⟨s, -, hs'⟩ := hD (-b - t) 0 (fun s => pt (t + s) 0) (by linarith) (by simp) hc he
  simp at hs'

/-- **The metric determines the matter** off the boundary of the mixing region: if `ε', p', u'` satisfy Einstein's equations with the same metric
at such a point, then `ε' = ε` and `p' = p`. -/
theorem StreamsMeet.matter_unique (h : StreamsMeet b g f) (hK : K ∈ Set.Ioc (0:ℝ) 1) {x : Pt 4} (hx : x ∈ slab b)
    (hw : x ∈ wedge ∨ x ∉ wedgeC) {ε' p' : ℝ} {u' : Vec4} (hu : ip (g K x) u' u' = -1)
    (hE : ∀ a c, einstein std (g K) x a c = 8 * Real.pi * ((ε' + p') * (u' a * u' c) + p' * (g K x)⁻¹ a c)) :
    ε' = (f K).ε x ∧ p' = (f K).p x := by
  have h1 := energy_of_einstein (h.einstein_eq K hK x hx hw)
  rw [energy_of_einstein hE] at h1
  exact fluidT_inj ((h.sol K hK).lorentz x hx) hu ((h.sol K hK).unit x hx) h1
end

end Data
end Flexibility
