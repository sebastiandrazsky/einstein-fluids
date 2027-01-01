import Flex.RadShockBursts

/-!
# The bag model `ε = 3p + 4B`

The method needs that `3p - ε` is constant. The barotropic laws with this property are `ε = 3p + 4B` (radiation for `B = 0`; for `B > 0`
the bag model of quark matter). With the pressure `p + B` in place of `p` this is radiation with the cosmological constant `Λ + 8πB`
(`bag_iff`), so the main theorem holds for these laws as well (`bag_bits`, `bag_bursts`).
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
open Exact Shock Loc

/-- The energy density of the bag model as a function of the pressure. -/
def bagE (B p : ℝ) : ℝ := 3 * p + 4 * B

/-- `(p + B)^{3/4}` is the entropy density of this law up to a constant factor: `dn/n = dε/(ε + p)`. -/
theorem bag_entropy_density {B p : ℝ} (h : 0 < p + B) :
    ∃ n' ε' : ℝ, HasDerivAt (fun p => (p + B) ^ (3 / 4 : ℝ)) n' p ∧ HasDerivAt (bagE B) ε' p ∧
      n' * (bagE B p + p) = (p + B) ^ (3 / 4 : ℝ) * ε' := by
  refine ⟨1 * (3 / 4) * (p + B) ^ (3 / 4 - 1 : ℝ), 3, ((hasDerivAt_id p).add_const B).rpow_const (Or.inl h.ne'), ?_, ?_⟩
  · have h1 : HasDerivAt (fun p : ℝ => 3 * p + 4 * B) (3 * 1) p := ((hasDerivAt_id p).const_mul 3).add_const (4 * B)
    rw [mul_one] at h1
    exact h1
  · rw [Real.rpow_sub_one h.ne', bagE]
    have := h.ne'
    field_simp
    ring

/-- **Solutions of Einstein's equations with the law `ε = 3p + 4B`** and a cosmological constant `Λ`, shocks allowed. As
`RadSolution`; the entropy current is `(p + B)^{3/4} u` up to a constant factor. -/
structure BagSolution (B Λ : ℝ) (M : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) : Prop where
  c11 : ∀ a b, C11On (fun x => g x a b) M
  lorentz : ∀ x ∈ M, IsLorentzian (g x)
  unit : ∀ x ∈ M, ip (g x) (u x) (u x) = -1
  nonneg : ∀ x ∈ M, 0 ≤ p x + B
  meas_p : AEStronglyMeasurable p (volume.restrict M)
  meas_u : AEStronglyMeasurable u (volume.restrict M)
  bdd : ∀ x ∈ M, ∃ K : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ M → p y ≤ K ∧ ‖u y‖ ≤ K
  einstein_eq : ∀ᵐ x, x ∈ M → ∀ a b, einstein std g x a b
    = 8 * Real.pi * ((bagE B (p x) + p x) * (u x a * u x b) + p x * (g x)⁻¹ a b) - Λ * (g x)⁻¹ a b
  entropy : ∀ φ, IsTest M φ → (∀ x, 0 ≤ φ x) →
    ∫ x, ∑ a, dens g (entropyVec (fun x => p x + B) u) x a * pd std a φ x ≤ 0

/-- **The bag model is radiation with a shifted cosmological constant.** -/
theorem bag_iff {B Λ : ℝ} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} :
    BagSolution B Λ M g p u ↔ RadSolution (Λ + 8 * Real.pi * B) M g (fun x => p x + B) u := by
  constructor
  · intro h
    refine ⟨h.c11, h.lorentz, h.unit, h.nonneg, h.meas_p.add_const B, h.meas_u, fun x hx => ?_, h.einstein_eq.mono fun x hx hxM a b => ?_,
      h.entropy⟩
    · obtain ⟨K, r, hr, h1⟩ := h.bdd x hx
      exact ⟨K + |B|, r, hr, fun y hy hyM => ⟨add_le_add (h1 y hy hyM).1 (le_abs_self B),
        (h1 y hy hyM).2.trans (le_add_of_nonneg_right (abs_nonneg B))⟩⟩
    · rw [hx hxM a b, bagE]; ring
  · intro h
    refine ⟨h.c11, h.lorentz, h.unit, h.nonneg, ?_, h.meas_u, fun x hx => ?_, h.einstein_eq.mono fun x hx hxM a b => ?_, h.entropy⟩
    · refine (h.meas_p.add_const (-B)).congr (Eventually.of_forall fun x => ?_)
      show p x + B + -B = p x; ring
    · obtain ⟨K, r, hr, h1⟩ := h.bdd x hx
      refine ⟨K + |B|, r, hr, fun y hy hyM => ⟨?_, (h1 y hy hyM).2.trans (le_add_of_nonneg_right (abs_nonneg B))⟩⟩
      have h2 := (h1 y hy hyM).1
      have h3 := neg_abs_le B
      show p y ≤ K + |B|
      linarith
    · rw [hx hxM a b, bagE]; ring

/-- For `B = 0` this is radiation. -/
theorem bag_zero {Λ : ℝ} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} :
    BagSolution 0 Λ M g p u ↔ RadSolution Λ M g p u := by
  rw [bag_iff]; simp only [mul_zero, add_zero]

/-- **Main theorem for `ε = 3p + 4B`**, sequences of zeros and ones. `q` is a shock point (`RadShockPoint` for `p + B`, so the entropy
increases through the surface). The pressure `P` of the new solutions satisfies `P + B = κ_j (p + B)` in the sets with `A_j = 1`. -/
theorem bag_bits {B Λ : ℝ} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} {F : Pt 4 → ℝ}
    {U : Set (Pt 4)} {gb : Pt 4 → Mat4} {pb : Pt 4 → ℝ} {ub : Pt 4 → Vec4} {pa : Pt 4 → ℝ} {ua : Pt 4 → Vec4} {q : Pt 4}
    (hM : IsOpen M) (h : BagSolution B Λ M g p u) (hq : q ∈ M) (hs : RadShockPoint g (fun x => p x + B) u F U gb pb ub pa ua q) :
    Bits (BagSolution B Λ) B M g p u F q := by
  intro N hN
  obtain ⟨O, Q, Z, κ, h1, h2, h3, h4, h5, h6, h7, h8, h9, H⟩ := radShock_bits hM (bag_iff.1 h) hq hs N hN
  refine ⟨O, Q, Z, κ, h1, h2, h3, h4, h5, h6, h7, fun j => ?_, h9, fun η hη => ?_⟩
  · simpa only [add_zero] using h8 j
  obtain ⟨G, P, V, k1, k2⟩ := H η hη
  refine ⟨G, fun A x => P A x - B, V, fun A => ?_, fun A A' hAA => ?_⟩
  · obtain ⟨m1, m2, m3, m4⟩ := k1 A
    refine ⟨bag_iff.2 (by simpa only [sub_add_cancel] using m1), fun x hx => ?_, m3, fun j hA => ⟨(m4 j hA).1, (m4 j hA).2.1, fun x hx => ⟨?_, ((m4 j hA).2.2 x hx).2⟩⟩⟩
    · obtain ⟨e1, e2, e3⟩ := m2 x hx
      exact ⟨e1, by show P A x - B = p x; rw [e2]; ring, e3⟩
    · have e := ((m4 j hA).2.2 x hx).1
      simp only [add_zero] at e
      show P A x - B + B = _
      rw [sub_add_cancel]; exact e
  · obtain ⟨j, hj⟩ := k2 A A' hAA
    exact ⟨j, fun x hx => ⟨fun e => (hj x hx).1 (sub_left_injective e), (hj x hx).2⟩⟩

/-- The statements with the domain of dependence, for `p + B` in place of `p`. By `bag_iff` the solutions in them are solutions for
`ε = 3p + 4B`. -/
theorem bag_bursts {B Λ : ℝ} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} {F : Pt 4 → ℝ}
    {U : Set (Pt 4)} {gb : Pt 4 → Mat4} {pb : Pt 4 → ℝ} {ub : Pt 4 → Vec4} {pa : Pt 4 → ℝ} {ua : Pt 4 → Vec4} {q : Pt 4}
    (hM : IsOpen M) (h : BagSolution B Λ M g p u) (hq : q ∈ M) (hs : RadShockPoint g (fun x => p x + B) u F U gb pb ub pa ua q) :
    Bursts (Λ + 8 * Real.pi * B) M g (fun x => p x + B) u F q := radShock_bursts hM (bag_iff.1 h) hq hs

end RadShock
end Flexibility
#print axioms Flexibility.RadShock.bag_bits
