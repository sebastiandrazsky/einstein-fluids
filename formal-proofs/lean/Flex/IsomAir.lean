import Flex.IsomMain
import Flex.ShockAir

/-!
# The shock in air: the solutions are not isometric

`air_not_isometric`: the shock in air of `ShockAir.lean` on a connected open set `M` of `ℝ⁴` (the connected component of the plane `x¹ = 0`).
At every point of the plane the conclusion `BurstsIsom` holds, which contains item (iv) of Theorem 3.7 of paper 2. No hypothesis is left. That
the plane is a shock of the solution is in the proofs here; for a statement that contains it see `AuditShock2.air_all`.
`air_not_isometric_short`: the short form with all definitions of the family written out.
`not_isometric_ideal`: item (iv) for every shock of an ideal gas with `4/3 < Γ < 5/3` and `c_s² < 5/3 - Γ` behind it.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Isom
open Shock

/-- The restriction of a solution to a smaller set is a solution. -/
theorem solution_mono {G : Gas} {M M' : Set (Pt 4)} {g : Pt 4 → Mat4} {f : Fluid} (h : GasSolution G M g f) (hs : M' ⊆ M) :
    GasSolution G M' g f := by
  have hm : volume.restrict M' ≤ volume.restrict M := Measure.restrict_mono_set volume hs
  refine ⟨fun a b => ⟨(h.c11 a b).diff.mono hs, (h.c11 a b).lip.mono hs⟩, fun x hx => h.lorentz x (hs hx), fun x hx => h.unit x (hs hx),
    fun x hx => h.law x (hs hx), h.meas_ε.mono_measure hm, h.meas_p.mono_measure hm, h.meas_n.mono_measure hm, h.meas_s.mono_measure hm,
    h.meas_u.mono_measure hm, fun x hx => ?_, ?_, ⟨fun a => (h.particles.locInt a).mono_set hs, fun φ hφ => ?_⟩, fun φ hφ h0 => ?_⟩
  · obtain ⟨K, r, hr, hK⟩ := h.bdd x (hs hx)
    exact ⟨K, r, hr, fun y hy hyM => hK y hy (hs hyM)⟩
  · filter_upwards [h.einstein_eq] with x hx hxM using hx (hs hxM)
  · exact h.particles.eq φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hs⟩
  · exact h.entropy φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hs⟩ h0

/-- The plane `x¹ = 0` is connected. -/
lemma isPreconnected_plane : IsPreconnected {x : Pt 4 | x 1 = 0} := by
  refine Convex.isPreconnected fun x hx y hy a b _ _ _ => ?_
  have hx' : x 1 = 0 := hx
  have hy' : y 1 = 0 := hy
  show a * x 1 + b * y 1 = 0
  rw [hx', hy']; ring

/-- **Item (iv) for the ideal gas** with `4/3 < Γ < 5/3`: every shock with `c_s² < 5/3 - Γ` behind it. -/
theorem not_isometric_ideal {Γ : ℝ} (hΓ : 1 < Γ) {M : Set (Pt 4)} {g : Pt 4 → Mat4} {f : Fluid} {F : Pt 4 → ℝ} {U : Set (Pt 4)}
    {gb : Pt 4 → Mat4} {zb : Pt 4 → ℝ × ℝ} {ub : Pt 4 → Vec4} {za : Pt 4 → ℝ × ℝ} {ua : Pt 4 → Vec4} {q : Pt 4} (hM : IsOpen M)
    (hMc : IsPreconnected M) (hS : GasSolution (idealGas Γ hΓ) M g f) (hq : q ∈ M)
    (h : ShockPoint (idealGas Γ hΓ) g f F U gb zb ub za ua q) (h1 : 4 / 3 < Γ) (h2 : (idealGas Γ hΓ).cs2 (zb q) < 5 / 3 - Γ) :
    ∃ s₁, (idealGas Γ hΓ).s (za q) < s₁ ∧ s₁ < (idealGas Γ hΓ).s (zb q) ∧ BurstsIsom (idealGas Γ hΓ) M g f F q s₁ :=
  not_isometric_of_lemma hM hMc hS hq h (Or.inl (ideal_cond hΓ h1 h2))

/-- **The example, with item (iv).** There is a solution of Einstein's equations with air on a connected open set `M` of `ℝ⁴` (in the proof:
that of `air_shock`) such that at every point of `M` with `x¹ = 0` the conclusion `BurstsIsom` holds, with one entropy value `s₁` for all
points. -/
theorem air_not_isometric : ∃ s₁, air.s airA < s₁ ∧ s₁ < air.s airB ∧ ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid),
    IsOpen M ∧ IsConnected M ∧ GasSolution air M g f ∧
    ∀ x : Pt 4, x 1 = 0 → x ∈ M ∧ BurstsIsom air M g f (fun x => x 1) x s₁ := by
  obtain ⟨s₁, z', k1, k2, k3⟩ := air.exists_condW airB_mem (Or.inl (ideal_cond (by norm_num) (by norm_num)
    ((ideal_cond_air airB_mem).2 (lt_of_eq_of_lt airB_p (by norm_num [airB]))))) air_entropy
  obtain ⟨M, g, f, gb, zb, ub, za, ua, hM, hS, h⟩ := air_shock
  have h0 : (0 : Pt 4) ∈ M := (h 0 rfl).1
  have hs : connectedComponentIn M 0 ⊆ M := connectedComponentIn_subset M 0
  have hp : {x : Pt 4 | x 1 = 0} ⊆ connectedComponentIn M 0 :=
    isPreconnected_plane.subset_connectedComponentIn (show (0 : Pt 4) 1 = 0 from rfl) fun x hx => (h x hx).1
  refine ⟨s₁, k1, k2, connectedComponentIn M 0, g, f, hM.connectedComponentIn, ⟨⟨0, mem_connectedComponentIn h0⟩,
    isPreconnected_connectedComponentIn⟩, solution_mono hS hs, fun x hx => ⟨hp hx, ?_⟩⟩
  obtain ⟨-, ⟨h2, -, h3, -⟩, h4⟩ := h x hx
  exact not_isometric hM.connectedComponentIn isPreconnected_connectedComponentIn (solution_mono hS hs) (hp hx) h4
    (by rw [h2]; exact k1) (by rw [h3]; exact k2) (by rw [h3]; exact k3)

/-- **The example, short form.** There is a solution `(g, f)` of Einstein's equations with air on a connected open set `M ⊆ ℝ⁴` (in the
proof: that of `air_shock`). For every neighbourhood `N` of every point of `M` with `x¹ = 0` there is a compact set `Q ⊆ M ∩ N` such that for every `η₀ > 0` there are
solutions `(gs σ, fs σ)`, one for each sequence `σ` of zeros and ones, equal to `(g, f)` outside `Q` and `η₀`-near to it in `C¹`, and for
`σ ≠ σ'` there is no `C²` isometry of `(M, gs σ)` onto `(M, gs σ')` that is the identity on some non-empty open subset of `M ∖ Q`. -/
theorem air_not_isometric_short : ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid), IsOpen M ∧ IsConnected M ∧
    GasSolution air M g f ∧ ∀ x : Pt 4, x 1 = 0 → x ∈ M ∧ ∀ N ∈ 𝓝 x, ∃ Q ⊆ M ∩ N, IsCompact Q ∧ (M \ Q).Nonempty ∧
      ∀ η₀ > 0, ∃ (gs : (ℕ → Bool) → Pt 4 → Mat4) (fs : (ℕ → Bool) → Fluid),
        (∀ σ, (gs σ, fs σ) ∈ SolutionsOutside air M g f Q ∧ ∀ x ∈ M, C1Le std g (gs σ) x η₀) ∧
        ∀ σ σ', σ ≠ σ' → ∀ Z : Set (Pt 4), IsOpen Z → Z.Nonempty → Z ⊆ M \ Q → ¬IsometricRel M (gs σ) (gs σ') Z := by
  obtain ⟨s₁, -, -, M, g, f, hM, hMc, hS, h⟩ := air_not_isometric
  refine ⟨M, g, f, hM, hMc, hS, fun x hx => ⟨(h x hx).1, fun N hN => ?_⟩⟩
  obtain ⟨Q, hQM, hQ, H⟩ := (h x hx).2.short hN
  exact ⟨Q, hQM, hQ, (outside_nonempty hM hMc.nonempty hQ fun x hx => (hQM hx).1).2, H⟩

end Isom
end Flexibility
