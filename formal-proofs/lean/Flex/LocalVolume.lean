import Mathlib.MeasureTheory.Function.Jacobian
import Flex.Defs

/-!
# The volume is an invariant

`vol g A = ∫_A √|det g| dx`. A differentiable bijection `ψ` of `Ω` with `ψ^* g₂ = g₁` maps volumes to volumes
(`IsometryOn.vol_image`, the change of variables formula). So two metrics with different volume of a set `A ⊆ Ω` are
not related by an isometry that is the identity on `Ω \ A` (`not_isometric`). For `A = Ω` this excludes all isometries.
-/

open Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

/-- The volume `∫_A √|det g| dx` of `A` in the metric `g`. -/
def vol (g : Pt 4 → Mat4) (A : Set (Pt 4)) : ℝ := ∫ x in A, √|(g x).det|

/-- `ψ` is an isometry of `(Ω, g₁)` onto `(Ω, g₂)`: a differentiable bijection of `Ω` with `ψ^* g₂ = g₁`, that is
`∑_{c,d} (g₂)_{cd}(ψ(x)) ∂_a ψ^c ∂_b ψ^d = (g₁)_{ab}(x)`. (Neither `ψ ∈ C¹` nor a property of the inverse map is
required, so the statements that there is no such map are stronger.) -/
structure IsometryOn (Ω : Set (Pt 4)) (g₁ g₂ : Pt 4 → Mat4) (ψ : Pt 4 → Pt 4) : Prop where
  diff : DifferentiableOn ℝ ψ Ω
  bij : Set.BijOn ψ Ω Ω
  pull : ∀ x ∈ Ω, ∀ a b, ∑ c, ∑ d, g₂ (ψ x) c d * (pd std a (fun y => ψ y c) x * pd std b (fun y => ψ y d) x)
    = g₁ x a b

/-- The Jacobian matrix. -/
lemma pd_std_eq {ψ : Pt 4 → Pt 4} {x : Pt 4} (h : DifferentiableAt ℝ ψ x) (a c : Fin 4) :
    pd std a (fun y => ψ y c) x = LinearMap.toMatrix' (fderiv ℝ ψ x : Pt 4 →ₗ[ℝ] Pt 4) c a := by
  rw [LinearMap.toMatrix'_apply, pd, (hasFDerivAt_pi'.1 h.hasFDerivAt c).fderiv]
  simp [std]

/-- The volume density under an isometry. -/
theorem IsometryOn.density {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) {g₁ g₂ : Pt 4 → Mat4} {ψ : Pt 4 → Pt 4}
    (h : IsometryOn Ω g₁ g₂ ψ) {x : Pt 4} (hx : x ∈ Ω) :
    |(fderiv ℝ ψ x).det| * √|(g₂ (ψ x)).det| = √|(g₁ x).det| := by
  have hd := h.diff.differentiableAt (hΩ.mem_nhds hx)
  set D : Mat4 := LinearMap.toMatrix' (fderiv ℝ ψ x : Pt 4 →ₗ[ℝ] Pt 4) with hD
  have h1 : g₁ x = Dᵀ * g₂ (ψ x) * D := by
    ext a b
    rw [← h.pull x hx a b]
    simp only [pd_std_eq hd, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
  have h2 : (fderiv ℝ ψ x).det = D.det := (LinearMap.det_toMatrix' _).symm
  rw [h2, h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show D.det * (g₂ (ψ x)).det * D.det = D.det ^ 2 * (g₂ (ψ x)).det by ring, abs_mul, Real.sqrt_mul (abs_nonneg _),
    abs_of_nonneg (sq_nonneg D.det), Real.sqrt_sq_eq_abs]

/-- **An isometry preserves the volume.** -/
theorem IsometryOn.vol_image {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) {g₁ g₂ : Pt 4 → Mat4} {ψ : Pt 4 → Pt 4}
    (h : IsometryOn Ω g₁ g₂ ψ) {A : Set (Pt 4)} (hA : MeasurableSet A) (hAΩ : A ⊆ Ω) :
    vol g₂ (ψ '' A) = vol g₁ A := by
  unfold vol
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hA (f' := fderiv ℝ ψ) (fun x hx =>
    ((h.diff.differentiableAt (hΩ.mem_nhds (hAΩ hx))).hasFDerivAt).hasFDerivWithinAt) (h.bij.injOn.mono hAΩ)]
  exact setIntegral_congr_fun hA fun x hx => h.density hΩ (hAΩ hx)

/-- A bijection of `Ω` that is the identity outside `A` maps `A` onto `A`. -/
lemma image_eq_of_id {Ω A : Set (Pt 4)} {ψ : Pt 4 → Pt 4} (h : Set.BijOn ψ Ω Ω) (hAΩ : A ⊆ Ω)
    (hid : ∀ x ∈ Ω \ A, ψ x = x) : ψ '' A = A := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_contra hy
    have h1 := h.mapsTo (hAΩ hx)
    have h2 := h.injOn h1 (hAΩ hx) (hid _ ⟨h1, hy⟩)
    exact hy (by rw [h2]; exact hx)
  · intro hy
    obtain ⟨x, hx, rfl⟩ := h.surjOn (hAΩ hy)
    by_cases hxA : x ∈ A
    · exact ⟨x, hxA, rfl⟩
    · rw [hid x ⟨hx, hxA⟩] at hy
      exact absurd hy hxA

/-- **Different volumes: not isometric.** If the volumes of `A ⊆ Ω` differ, there is no isometry of `(Ω, g₁)` onto
`(Ω, g₂)` that is the identity on `Ω \ A`. -/
theorem not_isometric {Ω A : Set (Pt 4)} (hΩ : IsOpen Ω) (hA : MeasurableSet A) (hAΩ : A ⊆ Ω) {g₁ g₂ : Pt 4 → Mat4}
    (hne : vol g₁ A ≠ vol g₂ A) : ¬∃ ψ, IsometryOn Ω g₁ g₂ ψ ∧ ∀ x ∈ Ω \ A, ψ x = x := by
  rintro ⟨ψ, h, hid⟩
  have h1 := h.vol_image hΩ hA hAΩ
  rw [image_eq_of_id h.bij hAΩ hid] at h1
  exact hne h1.symm

end Flexibility
