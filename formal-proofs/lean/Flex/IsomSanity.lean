import Flex.IsomAir

/-!
# Checks of the definitions in `IsomMain.lean`

* `isometricRel_iff`: `IsometricRel M g₁ g₂ Z` says what a textbook says: there is a bijection `ψ` of `M`, `C²` on `M`, with
  `g₂(ψ x)(dψ v, dψ w) = g₁(x)(v, w)` for all `x ∈ M` and all vectors `v, w`, and `ψ = id` on `Z`.
* `isometricRel_of_diffeo`: every `C²` diffeomorphism `ψ` of `M` (with a `C²` inverse) with `ψ^* g₂ = g₁` and `ψ = id` on `Z` gives
  `IsometricRel M g₁ g₂ Z`. So the theorems exclude all these diffeomorphisms.
* `air_item4`: the example in air with this written out (item (iv) of Theorem 3.7 of paper 2).
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Flexibility
namespace Isom
open Shock Loc

lemma fderiv_mulVec' {ψ : Pt 4 → Pt 4} {x : Pt 4} (h : DifferentiableAt ℝ ψ x) (v : Vec4) : fderiv ℝ ψ x v = dM ψ x *ᵥ v := by
  have h1 : dM ψ x = LinearMap.toMatrix' (fderiv ℝ ψ x : Pt 4 →ₗ[ℝ] Pt 4) := by
    ext c a; exact pd_std_eq h a c
  rw [h1, LinearMap.toMatrix'_mulVec]; rfl

theorem isometricRel_iff {M Z : Set (Pt 4)} (hM : IsOpen M) {g₁ g₂ : Pt 4 → Mat4} : IsometricRel M g₁ g₂ Z ↔
    ∃ ψ : Pt 4 → Pt 4, ContDiffOn ℝ 2 ψ M ∧ Set.BijOn ψ M M ∧
      (∀ x ∈ M, ∀ v w : Vec4, ip (g₂ (ψ x)) (fderiv ℝ ψ x v) (fderiv ℝ ψ x w) = ip (g₁ x) v w) ∧ ∀ x ∈ Z, ψ x = x := by
  have hd : ∀ {ψ : Pt 4 → Pt 4}, ContDiffOn ℝ 2 ψ M → ∀ x ∈ M, DifferentiableAt ℝ ψ x := fun h x hx =>
    (h.contDiffAt (hM.mem_nhds hx)).differentiableAt (by simp)
  have hip : ∀ (G Q : Mat4) (v w : Vec4), ip G (Q *ᵥ v) (Q *ᵥ w) = ip (Qᵀ * G * Q) v w := fun G Q v w => by
    rw [ip, ip, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]
  constructor
  · rintro ⟨ψ, h1, h2, h3⟩
    refine ⟨ψ, h1, h2.bij, fun x hx v w => ?_, h3⟩
    rw [fderiv_mulVec' (hd h1 x hx), fderiv_mulVec' (hd h1 x hx), hip, ← pull_matrix h2 hx]
  · rintro ⟨ψ, h1, h2, h3, h4⟩
    refine ⟨ψ, h1, ⟨h1.differentiableOn (by simp), h2, fun x hx a b => ?_⟩, h4⟩
    have h5 := h3 x hx (Pi.single a 1) (Pi.single b 1)
    have h6 : ∀ a c : Fin 4, fderiv ℝ ψ x (Pi.single a 1) c = pd std a (fun y => ψ y c) x := fun a c => by
      rw [pd_std_eq (hd h1 x hx), LinearMap.toMatrix'_apply]; rfl
    rw [ip_eq_sum, ip_eq_sum] at h5
    simp only [h6] at h5
    rw [h5]
    simp [Pi.single_apply]

theorem isometricRel_of_diffeo {M Z : Set (Pt 4)} (hM : IsOpen M) {g₁ g₂ : Pt 4 → Mat4} {ψ φ : Pt 4 → Pt 4} (hψ : ContDiffOn ℝ 2 ψ M)
    (_hφ : ContDiffOn ℝ 2 φ M) (m1 : Set.MapsTo ψ M M) (m2 : Set.MapsTo φ M M) (i1 : ∀ x ∈ M, φ (ψ x) = x) (i2 : ∀ x ∈ M, ψ (φ x) = x)
    (hp : ∀ x ∈ M, ∀ v w : Vec4, ip (g₂ (ψ x)) (fderiv ℝ ψ x v) (fderiv ℝ ψ x w) = ip (g₁ x) v w) (hZ : ∀ x ∈ Z, ψ x = x) :
    IsometricRel M g₁ g₂ Z :=
  (isometricRel_iff hM).2 ⟨ψ, hψ, ⟨m1, fun x hx y hy h => by rw [← i1 x hx, ← i1 y hy, h], fun y hy => ⟨φ y, m2 hy, i2 y hy⟩⟩, hp, hZ⟩

/-- **The example in air, with the isometries written out.** -/
theorem air_item4 : ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid), IsOpen M ∧ IsConnected M ∧ GasSolution air M g f ∧
    ∀ x : Pt 4, x 1 = 0 → x ∈ M ∧ ∀ N ∈ 𝓝 x, ∃ Q ⊆ M ∩ N, IsCompact Q ∧ (M \ Q).Nonempty ∧
      ∀ η₀ > 0, ∃ (gs : (ℕ → Bool) → Pt 4 → Mat4) (fs : (ℕ → Bool) → Fluid),
        (∀ σ, GasSolution air M (gs σ) (fs σ) ∧ (∀ x, x ∉ Q → gs σ x = g x) ∧ ∀ x ∈ M, C1Le std g (gs σ) x η₀) ∧
        ∀ σ σ', σ ≠ σ' → ¬∃ (ψ : Pt 4 → Pt 4) (Z : Set (Pt 4)), ContDiffOn ℝ 2 ψ M ∧ Set.BijOn ψ M M ∧
          (∀ x ∈ M, ∀ v w : Vec4, ip (gs σ' (ψ x)) (fderiv ℝ ψ x v) (fderiv ℝ ψ x w) = ip (gs σ x) v w) ∧
          IsOpen Z ∧ Z.Nonempty ∧ Z ⊆ M \ Q ∧ ∀ x ∈ Z, ψ x = x := by
  obtain ⟨M, g, f, hM, hMc, hS, h⟩ := air_not_isometric_short
  refine ⟨M, g, f, hM, hMc, hS, fun x hx => ⟨(h x hx).1, fun N hN => ?_⟩⟩
  obtain ⟨Q, hQM, hQ, hQn, H⟩ := (h x hx).2 N hN
  refine ⟨Q, hQM, hQ, hQn, fun η₀ hη₀ => ?_⟩
  obtain ⟨gs, fs, h1, h2⟩ := H η₀ hη₀
  refine ⟨gs, fs, fun σ => ⟨(h1 σ).1.1, fun x hx => ((h1 σ).1.2 x hx).1, (h1 σ).2⟩, ?_⟩
  rintro σ σ' hne ⟨ψ, Z, k1, k2, k3, k4, k5, k6, k7⟩
  exact h2 σ σ' hne Z k4 k5 k6 ((isometricRel_iff hM).2 ⟨ψ, k1, k2, k3, k7⟩)

end Isom
end Flexibility

open Flexibility.Isom
#print axioms C2Iso.einstein
#print axioms C2Iso.fluid
#print axioms rigid_c11
#print axioms Cells.good
#print axioms exists_cells
#print axioms family_cells
#print axioms cells_not_isometric
#print axioms member_not_isometric
#print axioms not_isometric
#print axioms BurstsIsom.short
#print axioms not_isometric_of_lemma
#print axioms not_isometric_ideal
#print axioms solution_mono
#print axioms air_not_isometric
#print axioms air_not_isometric_short
#print axioms isometricRel_iff
#print axioms air_item4
