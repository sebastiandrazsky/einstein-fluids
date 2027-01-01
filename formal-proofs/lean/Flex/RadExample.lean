import Flex.RadShockStatement
import Flex.ShockExample

/-!
# A radiation shock that exists

`radExample : RadExample`. From `Shock.exists_shock` for the gas `p = ε/3`, `s = ε^{3/4}/n`. Pressures `11` ahead of the shock and
`63` behind it, velocities `5/6` and `2/5` with respect to the shock, so `u^ξ = 5/√11` and `2/√21`. The particle number of this gas is
an auxiliary quantity: the entropy current `s n u` is `(3p)^{3/4} u`, and a solution with this gas is a radiation solution
(`rad_of_gas`).

In the coordinates of this example the condition on the null direction in `RadShockNull` is not claimed; the example is one for
`RadShockLoss`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
open Exact Shock Loc

/-! ## 1. The gas -/

lemma hasFDerivAt_radS {z : ℝ × ℝ} (h1 : 0 < z.1) (h2 : 0 < z.2) :
    HasFDerivAt (fun z : ℝ × ℝ => z.1 ^ (3 / 4 : ℝ) * z.2⁻¹)
      (z.1 ^ (3 / 4 : ℝ) • (-(z.2 ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        + z.2⁻¹ • ((3 / 4 * z.1 ^ (3 / 4 - 1 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ)) z := by
  have e1 : HasFDerivAt (fun z : ℝ × ℝ => z.1 ^ (3 / 4 : ℝ)) ((3 / 4 * z.1 ^ (3 / 4 - 1 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (Real.hasDerivAt_rpow_const (Or.inl h1.ne')).comp_hasFDerivAt z hasFDerivAt_fst
  have e2 : HasFDerivAt (fun z : ℝ × ℝ => z.2⁻¹) (-(z.2 ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (hasDerivAt_inv h2.ne').comp_hasFDerivAt z hasFDerivAt_snd
  exact e1.mul e2

/-- Radiation as a gas: `p = ε/3`, `s = ε^{3/4}/n`. -/
def radGas : Gas where
  D := {z | 0 < z.1 ∧ 0 < z.2}
  isOpen_D := (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  p z := z.1 / 3
  s z := z.1 ^ (3 / 4 : ℝ) * z.2⁻¹
  smooth_p := (contDiff_fst.div_const _).contDiffOn
  smooth_s := (contDiff_fst.contDiffOn.rpow_const_of_ne fun z hz => hz.1.ne').mul
    (contDiff_snd.contDiffOn.inv fun z hz => hz.2.ne')
  n_pos z hz := hz.2
  w_pos z hz := by have := hz.1; positivity
  temp_pos z hz := by
    have h1 := hz.1; have h2 := hz.2
    rw [(hasFDerivAt_radS h1 h2).fderiv]
    simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    have : 0 < z.1 ^ (3 / 4 - 1 : ℝ) := Real.rpow_pos_of_pos h1 _
    have : 0 < z.2⁻¹ * (3 / 4 * z.1 ^ (3 / 4 - 1 : ℝ) * 1) := by positivity
    simpa using this
  first_law z hz := by
    have h1 := hz.1; have h2 := hz.2
    rw [(hasFDerivAt_radS h1 h2).fderiv]
    simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [Real.rpow_sub_one h1.ne']
    have h1' := h1.ne'; have h2' := h2.ne'
    field_simp
    ring

lemma rad_pε (z : ℝ × ℝ) (v : ℝ × ℝ) : fderiv ℝ radGas.p z v = v.1 / 3 := by
  have h : HasFDerivAt radGas.p ((1 / 3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    refine (hasFDerivAt_fst.const_mul (1 / 3 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    show z.1 / 3 = 1 / 3 * z.1; ring
  rw [h.fderiv]
  simp only [_root_.smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]; ring

lemma rad_cs2 (z : ℝ × ℝ) : radGas.cs2 z = 1 / 3 := by
  rw [Gas.cs2, Gas.pε, rad_pε, rad_pε]; norm_num

/-! ## 2. A solution with this gas is a radiation solution -/

lemma rad_state {ε p n s : ℝ} (h : radGas.At ε p n s) :
    p = ε / 3 ∧ 0 ≤ p ∧ s * n = (3:ℝ) ^ (3 / 4 : ℝ) * p ^ (3 / 4 : ℝ) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have e1 : 0 < ε := h1.1
    have e2 : 0 < n := h1.2
    have h2' : p = ε / 3 := h2
    have h3' : s = ε ^ (3 / 4 : ℝ) * n⁻¹ := h3
    refine ⟨h2', by rw [h2']; positivity, ?_⟩
    rw [h3', mul_assoc, inv_mul_cancel₀ e2.ne', mul_one, h2', ← Real.mul_rpow (by norm_num) (by positivity),
      mul_div_cancel₀ _ (by norm_num)]
  · refine ⟨by rw [h1, h2]; simp, h2.ge, ?_⟩
    rw [h2, h3, Real.zero_rpow (by norm_num)]; simp

/-- **A solution with the gas `p = ε/3` is a radiation solution** without cosmological constant. -/
theorem rad_of_gas {M : Set (Pt 4)} {g : Pt 4 → Mat4} {f : Fluid} (h : GasSolution radGas M g f) :
    RadSolution 0 M g f.p f.u where
  c11 := h.c11
  lorentz := h.lorentz
  unit := h.unit
  nonneg x hx := (rad_state (h.law x hx)).2.1
  meas_p := h.meas_p
  meas_u := h.meas_u
  bdd x hx := by
    obtain ⟨K, r, hr, h1⟩ := h.bdd x hx
    exact ⟨K, r, hr, fun y hy hyM => ⟨(le_abs_self _).trans (h1 y hy hyM).2.1, (h1 y hy hyM).2.2.2.2⟩⟩
  einstein_eq := h.einstein_eq.mono fun x hx hxM a b => by
    rw [hx hxM a b]
    have h1 := (rad_state (h.law x hxM)).1
    have h2 : f.ε x = 3 * f.p x := by rw [h1]; ring
    rw [h2]; ring
  entropy φ hφ hφ0 := by
    have h3 : (0:ℝ) < 3 ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h1 : ∀ x, ∑ a, dens g (entropyVec f.p f.u) x a * pd std a φ x
        = ((3:ℝ) ^ (3 / 4 : ℝ))⁻¹ * (f.s x * ∑ a, dens g f.J x a * pd std a φ x) := fun x => by
      by_cases hx : x ∈ tsupport φ
      · have h2 := (rad_state (h.law x (hφ.2.2 hx))).2.2
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h4 : f.p x ^ (3 / 4 : ℝ) = ((3:ℝ) ^ (3 / 4 : ℝ))⁻¹ * (f.s x * f.n x) := by
          rw [h2, inv_mul_cancel_left₀ h3.ne']
        simp only [dens, entropyVec, Fluid.J, Pi.smul_apply, smul_eq_mul, h4]; ring
      · simp only [pd_eq_zero_of_notMem std hx, mul_zero, Finset.sum_const_zero]
    simp only [h1]
    rw [integral_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 h3).le (h.entropy φ hφ hφ0)

/-! ## 3. The numbers -/

lemma mul_sqrt_eq {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : x ^ 2 * (1 + x ^ 2) = y ^ 2) : x * √(1 + x ^ 2) = y := by
  rw [← Real.sqrt_sq hy, ← h, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]

lemma rpow34_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (3 / 4 : ℝ)) ^ 4 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast]; norm_num

/-- `x^{3/4} a < y^{3/4} b` if the fourth powers satisfy this. -/
lemma rpow34_lt {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (h : x ^ 3 * (a ^ 2) ^ 2 < y ^ 3 * (b ^ 2) ^ 2) :
    x ^ (3 / 4 : ℝ) * a < y ^ (3 / 4 : ℝ) * b := by
  refine lt_of_pow_lt_pow_left₀ 4 (mul_nonneg (Real.rpow_nonneg hy _) hb) ?_
  rw [mul_pow, mul_pow, rpow34_pow hx, rpow34_pow hy, show a ^ 4 = (a ^ 2) ^ 2 by ring, show b ^ 4 = (b ^ 2) ^ 2 by ring]
  exact h

/-- **Package 4b, the example.** -/
theorem radExample : RadExample := by
  set a : ℝ := 5 / √11 with ha
  set b : ℝ := 2 / √21 with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have ha2 : a ^ 2 = 25 / 11 := by rw [ha, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hb2 : b ^ 2 = 4 / 21 := by rw [hb, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsa : a * √(1 + a ^ 2) = 30 / 11 := mul_sqrt_eq ha0 (by norm_num) (by rw [ha2]; norm_num)
  have hsb : b * √(1 + b ^ 2) = 10 / 21 := mul_sqrt_eq hb0 (by norm_num) (by rw [hb2]; norm_num)
  have pA : radGas.p (33, b) = 11 := by show (33:ℝ) / 3 = 11; norm_num
  have pB : radGas.p (189, a) = 63 := by show (189:ℝ) / 3 = 63; norm_num
  obtain ⟨M, g, f, gb, zb, ub, za, ua, hM, hS, H⟩ := exists_shock radGas (zₐ := (33, b)) (z_b := (189, a))
    (show (0:ℝ) < 33 ∧ 0 < b from ⟨by norm_num, hb0⟩) (show (0:ℝ) < 189 ∧ 0 < a from ⟨by norm_num, ha0⟩) ha0 hb0
    (by rw [rad_cs2, ha2]; norm_num) (by rw [rad_cs2, hb2]; norm_num) (by rw [pA, pB, ha2, hb2]; norm_num)
    (by rw [pA, pB, mul_assoc, mul_assoc, hsa, hsb]; norm_num) (mul_comm _ _) (by
      show (33:ℝ) ^ (3 / 4 : ℝ) * b⁻¹ < 189 ^ (3 / 4 : ℝ) * a⁻¹
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_lt_div_iff₀ hb0 ha0]
      exact rpow34_lt (by norm_num) (by norm_num) hb0.le (by rw [ha2, hb2]; norm_num))
  refine ⟨M, g, f.p, f.u, hM, rad_of_gas hS, fun x hx => ?_⟩
  obtain ⟨hxM, ⟨e1, e2, e3, e4⟩, h⟩ := H x hx
  have hd : ∀ v : Pt 4, fderiv ℝ (fun x : Pt 4 => x 1) x v = v 1 := fun v => by
    have h1 : HasFDerivAt (fun x : Pt 4 => x 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt
    rw [h1.fderiv]; rfl
  refine ⟨hxM, M, gb, fun x => (zb x).1 / 3, ub, fun x => (za x).1 / 3, ua, ?_⟩
  have hB := h.behind
  exact {
    isOpen_U := hB.isOpen_U
    mem_U := hB.mem_U
    smooth_F := hB.smooth_F.contDiffOn
    F_q := hx
    smooth_g := hB.smooth_g
    symm_g := hB.symm_g
    smooth_p := (contDiff_fst.comp_contDiffOn hB.smooth_z).div_const _
    smooth_u := hB.smooth_u
    cont_pa := (continuous_fst.comp_continuousOn h.cont_za).div_const _
    cont_ua := h.cont_ua
    eq_b := fun y hy hF => by
      obtain ⟨k1, -, k3⟩ := hB.eq_f y hy hF
      exact ⟨hB.eq_g y hy hF, by rw [(rad_state (hS.law y hy)).1, k1], k3⟩
    eq_a := fun y hy hF => by
      obtain ⟨k1, -, k3⟩ := h.eq_a y hy hF
      exact ⟨by rw [(rad_state (hS.law y hy)).1, k1], k3⟩
    pos := by simp only [e3]; norm_num
    cross := by rw [hd, e4]; exact hb0
    jump := by
      rw [hd, hd, e1, e2, e3, e4]
      exact rpow34_lt (by norm_num) (by norm_num) hb0.le (by rw [ha2, hb2]; norm_num) }

end RadShock
end Flexibility
