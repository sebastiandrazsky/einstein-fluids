import Flex.ExactBackground

/-!
# Radiation with constant energy density, pressure and particle density

`constant_sub`, `constant_radiation`: an explicit example of Theorem B of paper 1 in null coordinates in which the prescribed functions `p, w, n` are
constants. The metric is the radiation universe on `a < x⁰ < 2a`, for any `a > 0`. Its pressure `p₀ = radP` falls there from
`p₀(a)` to `2^{-4/3} p₀(a)`. Prescribed are the constants `P = p₀(a)/16`, `ε = 3P`, `n = P^{3/4}`: a radiation fluid with the same
energy density everywhere. The current is `p₀^{3/4} u₀/4`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Exact

/-- The constant pressure `P = p₀(a)/16 = a^{-4/3}/(1152 π)`. -/
def constP (a : ℝ) : ℝ := (1 / 2) ^ 4 * ((72 * Real.pi)⁻¹ * a ^ (-(4 / 3) : ℝ))

lemma constP_pos {a : ℝ} (ha : 0 < a) : 0 < constP a := by
  have := Real.pi_pos; have := Real.rpow_pos_of_pos ha (-(4 / 3)); unfold constP; positivity

/-- The slab `a < x⁰ < b`. -/
def slab (a b : ℝ) : Set (Pt 4) := {x | a < x 0 ∧ x 0 < b}

lemma slab_open (a b : ℝ) : IsOpen (slab a b) :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter (isOpen_lt (continuous_apply 0) continuous_const)

/-- `p₀^{3/4}` is `(72π)^{-3/4}/x⁰`. -/
lemma radP_rpow {x : Pt 4} (hx : 0 < x 0) :
    radP x ^ (3 / 4 : ℝ) = ((72 * Real.pi)⁻¹) ^ (3 / 4 : ℝ) * (x 0)⁻¹ := by
  have := Real.pi_pos
  rw [radP, Real.mul_rpow (by positivity) (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le, ← Real.rpow_neg_one (x 0)]
  norm_num

lemma constP_rpow {a : ℝ} (ha : 0 < a) :
    constP a ^ (3 / 4 : ℝ) = 1 / 8 * (((72 * Real.pi)⁻¹) ^ (3 / 4 : ℝ) * a⁻¹) := by
  have := Real.pi_pos
  have h1 : (((1:ℝ) / 2) ^ 4) ^ (3 / 4 : ℝ) = 1 / 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((4:ℕ):ℝ) * (3 / 4) = ((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  rw [constP, Real.mul_rpow (by positivity) (by positivity), h1, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ha.le, ← Real.rpow_neg_one a]
  norm_num

/-- **The radiation universe on `a < x⁰ < 2a` is a strict subsolution for constant values**: `p = P`, `ε = 3P`, `n = P^{3/4}`
with `P = p₀(a)/16`. -/
theorem constant_sub {a : ℝ} (ha : 0 < a) : ExactSub (slab a (2 * a)) (fun _ => constP a) (fun _ => 4 * constP a)
    (fun _ => constP a ^ (3 / 4 : ℝ)) radG (fun x => (1 / 4 * radP x ^ (3 / 4 : ℝ)) • radU x) := by
  have hπ := Real.pi_pos
  have hP := constP_pos ha
  have hsub : slab a (2 * a) ⊆ {x : Pt 4 | 0 < x 0} := fun x hx => ha.trans hx.1
  have F := radiation_universe_fluid
  have F' : SmoothFluid (slab a (2 * a)) radP (fun x => 4 * radP x) radG radU :=
    ⟨F.smooth_p.mono hsub, F.smooth_w.mono hsub, F.smooth_g.mono hsub, F.smooth_u.mono hsub, fun x hx => F.lorentz x (hsub hx),
      fun x hx => F.unit x (hsub hx), fun x hx => F.einstein_eq x (hsub hx)⟩
  have hp0 : ∀ x ∈ slab a (2 * a), 0 < radP x := fun x hx => P1.radP_pos (hsub hx)
  -- the pressure is larger than `(5/16) p₀(a)`
  have hup : ∀ x ∈ slab a (2 * a), 5 * constP a < radP x := fun x hx => by
    have h1 : (2 * a) ^ (-(4 / 3) : ℝ) < (x 0) ^ (-(4 / 3) : ℝ) :=
      Real.rpow_lt_rpow_of_neg (ha.trans hx.1) hx.2 (by norm_num)
    have h2 : (5 / 16 : ℝ) ≤ 2 ^ (-(4 / 3) : ℝ) := by
      have k1 : ((2:ℝ) ^ (-(4 / 3) : ℝ)) ^ 3 = 1 / 16 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (-(4 / 3) : ℝ) * ((3:ℕ):ℝ) = -((4:ℕ):ℝ) by norm_num,
          Real.rpow_neg (by norm_num), Real.rpow_natCast]
        norm_num
      have k2 : (0:ℝ) < 2 ^ (-(4 / 3) : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
      by_contra hc
      have k3 := pow_lt_pow_left₀ (not_le.1 hc) k2.le (three_ne_zero)
      rw [k1] at k3
      norm_num at k3
    rw [Real.mul_rpow (by norm_num) ha.le] at h1
    have h3 := Real.rpow_pos_of_pos ha (-(4 / 3))
    have h4 : (5 / 16 : ℝ) * a ^ (-(4 / 3) : ℝ) < (x 0) ^ (-(4 / 3) : ℝ) :=
      (mul_le_mul_of_nonneg_right h2 h3.le).trans_lt h1
    have h5 := mul_lt_mul_of_pos_left h4 (show 0 < (72 * Real.pi)⁻¹ by positivity)
    rw [constP, radP]; linarith
  set r : ℝ := ((72 * Real.pi)⁻¹) ^ (3 / 4 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hn1 : ∀ x ∈ slab a (2 * a), constP a ^ (3 / 4 : ℝ) < 1 / 4 * radP x ^ (3 / 4 : ℝ) ∧
      radP x ^ (3 / 4 : ℝ) < 8 * constP a ^ (3 / 4 : ℝ) := fun x hx => by
    have hx0 := hsub hx
    have hx0' : 0 < x 0 := hx0
    rw [constP_rpow ha, radP_rpow hx0]
    have h1 : (2 * a)⁻¹ < (x 0)⁻¹ := (inv_lt_inv₀ (by positivity) hx0').2 hx.2
    have h2 : (x 0)⁻¹ < a⁻¹ := (inv_lt_inv₀ hx0' ha).2 hx.1
    have h3 : (2 * a)⁻¹ = a⁻¹ / 2 := by rw [mul_inv]; ring
    rw [h3] at h1
    have h4 := mul_lt_mul_of_pos_left h1 hr0
    have h5 := mul_lt_mul_of_pos_left h2 hr0
    constructor <;> linarith
  refine background_sub F' (contDiffOn_const.mul (P1.smooth_rho.mono hsub)) contDiffOn_const contDiffOn_const contDiffOn_const
    (fun x hx => entropy_conserved (slab_open _ _) F' hp0 (1 / 4) hx) (fun x _ => by positivity)
    (fun x _ => Real.rpow_pos_of_pos hP _) (fun x _ => by ring) (fun x hx => by have := hup x hx; linarith)
    (fun x hx => (hn1 x hx).1) (fun x hx => ?_)
  -- `4P (ρ/4)² < 16 P n² < (3p₀ + P) n²` for `ρ < 8n`, `5P < p₀`
  obtain ⟨-, h1⟩ := hn1 x hx
  have h2 := hup x hx
  have h3 : 0 < radP x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (hp0 x hx) _
  have hn : 0 < constP a ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hP _
  generalize radP x ^ (3 / 4 : ℝ) = ρ at h1 h3 ⊢
  generalize constP a ^ (3 / 4 : ℝ) = ν at h1 hn ⊢
  have h4 : (1 / 4 * ρ) ^ 2 < (2 * ν) ^ 2 := pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  have h5 := mul_lt_mul_of_pos_left h4 (show 0 < 4 * constP a by positivity)
  have h6 := mul_lt_mul_of_pos_right (show 16 * constP a < 4 * radP x + constP a - radP x by linarith) (pow_pos hn 2)
  calc 4 * constP a * (1 / 4 * ρ) ^ 2 < 4 * constP a * (2 * ν) ^ 2 := h5
    _ = 16 * constP a * ν ^ 2 := by ring
    _ < _ := h6

/-- **An exact radiation fluid with constant energy density near the radiation universe.** For every `a > 0`, every `T' < 2a` and
every continuous `η > 0` there is on `a < x⁰ < T'` an exact solution of Einstein's equations with the constant pressure
`P = p₀(a)/16`, the constant energy density `3P` and the constant particle density `P^{3/4}`, within `η` in `C¹` of the radiation
universe, whose own energy density is not constant. The velocity lies in the time cone of `u₀`. -/
theorem constant_radiation {a T' : ℝ} (ha : 0 < a) (hT : T' < 2 * a) {η : Pt 4 → ℝ} (hη : ContinuousOn η (slab a (2 * a)))
    (hη0 : ∀ x ∈ slab a (2 * a), 0 < η x) :
    ∃ (g : Pt 4 → Mat4) (u : Pt 4 → Vec4) (B : Pt 4 → Mat4),
      ExactConclusion (slab a T') (fun _ => constP a) (fun _ => 4 * constP a) (fun _ => constP a ^ (3 / 4 : ℝ)) radG
        (fun x => (1 / 4 * radP x ^ (3 / 4 : ℝ)) • radU x) η g u B ∧
      ∀ x ∈ slab a T', ip (g x) (u x) (radU x) < 0 := by
  have e : slab a (2 * a) ∩ {x | x 0 < T'} = slab a T' := by
    ext x; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, lt_trans h.2 hT⟩, h.2⟩⟩
  obtain ⟨g, u, B, H, Hc⟩ := exactSolutions_oriented (slab_open a (2 * a)) (T := 2 * a) (fun x hx s hs h => by
    have h1 : (x + s • std 0) 0 = x 0 + s := flow_zero x s
    exact ⟨by rw [h1]; linarith [hx.1], by rw [h1]; exact h⟩) hT (constant_sub ha) hη hη0
  rw [e] at H Hc
  refine ⟨g, u, B, H, fun x hx => ?_⟩
  have h2 := (Hc x hx).2.1
  have h3 : 0 < 1 / 4 * radP x ^ (3 / 4 : ℝ) := by
    have := Real.rpow_pos_of_pos (P1.radP_pos (ha.trans hx.1)) (3 / 4); positivity
  rw [ip_smul_right] at h2
  exact (pos_iff_neg_of_mul_neg h2).1 h3

end Exact
end Flexibility

#print axioms Flexibility.Exact.constant_sub
#print axioms Flexibility.Exact.constant_radiation
