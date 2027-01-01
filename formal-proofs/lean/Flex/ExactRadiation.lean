import Flex.ExactNull
import Flex.Sanity

/-!
# Package 1, optional part: the radiation universe is a strict subsolution

`radiationStart : RadiationStart`. With `a = (x⁰)^{1/3}`, `i = a⁻¹`: `R_{00} = (4/9) i⁶`, `R_{01} = -(1/9) i⁴`,
`R_{11} = R_{22} = R_{33} = (1/9) i²`, hence `T = 4p uu + p g⁻¹` with `p = (72π)⁻¹ i⁴`, `u = (a, i, 0, 0)` (`rad_energy`).
-/

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Exact
namespace P1

/-! ## 1. Powers of the coordinate -/

/-- `a = (x⁰)^{1/3}`. -/
def rA (t : ℝ) : ℝ := t ^ (1 / 3 : ℝ)

lemma rA_pos {t : ℝ} (ht : 0 < t) : 0 < rA t := Real.rpow_pos_of_pos ht _

/-- `t^{q/3} = a^q` for integers `q`. -/
lemma rpow_third {t : ℝ} (ht : 0 < t) (q : ℤ) (r : ℝ) (h : r = q / 3) : t ^ r = rA t ^ q := by
  rw [rA, ← Real.rpow_intCast, ← Real.rpow_mul ht.le, h]; congr 1; ring

lemma rpow_a {t : ℝ} (ht : 0 < t) : t ^ (2 / 3 : ℝ) = rA t ^ 2 := by
  rw [rpow_third ht 2 _ (by norm_num)]; norm_cast
lemma rpow_b {t : ℝ} (ht : 0 < t) : t ^ (-(1 / 3) : ℝ) = (rA t)⁻¹ := by
  rw [rpow_third ht (-1) _ (by norm_num)]; simp
lemma rpow_c {t : ℝ} (ht : 0 < t) : t ^ (-(4 / 3) : ℝ) = (rA t)⁻¹ ^ 4 := by
  rw [rpow_third ht (-4) _ (by norm_num), inv_pow, _root_.zpow_neg]; norm_cast
lemma rpow_d {t : ℝ} (ht : 0 < t) : t ^ (-(2 / 3) : ℝ) = (rA t)⁻¹ ^ 2 := by
  rw [rpow_third ht (-2) _ (by norm_num), inv_pow, _root_.zpow_neg]; norm_cast
lemma rpow_e {t : ℝ} (ht : 0 < t) : t ^ (-1 : ℝ) = (rA t)⁻¹ ^ 3 := by
  rw [rpow_third ht (-3) _ (by norm_num), inv_pow, _root_.zpow_neg]; norm_cast
lemma rpow_f {t : ℝ} (ht : 0 < t) : t ^ (-2 : ℝ) = (rA t)⁻¹ ^ 6 := by
  rw [rpow_third ht (-6) _ (by norm_num), inv_pow, _root_.zpow_neg]; norm_cast

/-- Derivative of `c t^r`. -/
lemma deriv_rpow {t : ℝ} (ht : 0 < t) (c r s : ℝ) (hs : r - 1 = s) :
    HasDerivAt (fun t : ℝ => c * t ^ r) (c * (r * t ^ s)) t := by
  have h := (Real.hasDerivAt_rpow_const (p := r) (Or.inl ht.ne')).const_mul c
  rwa [hs] at h

/-! ## 2. The metric -/

/-- The half space `0 < x⁰`. -/
def rΩ : Set (Pt 4) := {x | 0 < x 0}

lemma rΩ_open : IsOpen rΩ := isOpen_lt continuous_const (continuous_apply 0)

lemma radG_eq {x : Pt 4} (hx : 0 < x 0) : radG x = Matrix.of
    ![![0, -1, 0, 0], ![-1, rA (x 0) ^ 2, 0, 0], ![0, 0, rA (x 0) ^ 2, 0], ![0, 0, 0, rA (x 0) ^ 2]] := by
  rw [radG, rpow_a hx]

lemma radG_symm (x : Pt 4) : (radG x).IsSymm := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

lemma radG_null (x : Pt 4) : NullG (radG x) := fun a => by fin_cases a <;> simp [radG]

lemma radG_lorentzian {x : Pt 4} (hx : 0 < x 0) : IsLorentzian (radG x) := by
  refine (null_lorentzian_iff (radG_symm x) (radG_null x)).2 fun a b hab => ?_
  have h := pow_pos (rA_pos hx) 2
  have h1 : radG x 2 2 = rA (x 0) ^ 2 ∧ radG x 2 3 = 0 ∧ radG x 3 3 = rA (x 0) ^ 2 := by rw [radG_eq hx]; simp
  rw [h1.1, h1.2.1, h1.2.2]
  have h2 : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with h | h
    · have := sq_pos_of_ne_zero h; positivity
    · have := sq_pos_of_ne_zero h; positivity
  nlinarith [mul_pos h h2]

/-- The inverse metric. -/
def rGi (a : ℝ) : Mat4 := Matrix.of ![![-a ^ 2, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, a⁻¹ ^ 2, 0], ![0, 0, 0, a⁻¹ ^ 2]]

lemma radG_inv {x : Pt 4} (hx : 0 < x 0) : (radG x)⁻¹ = rGi (rA (x 0)) := by
  have h := (rA_pos hx).ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [radG_eq hx, rGi]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_four, h]

lemma pd_radG {x : Pt 4} (hx : 0 < x 0) (c a b : Fin 4) :
    pd std c (fun y => radG y a b) x = if c = 0 ∧ a = b ∧ a ≠ 0 then 2 / 3 * (rA (x 0))⁻¹ else 0 := by
  have h2 : HasDerivAt (fun t : ℝ => t ^ (2 / 3 : ℝ)) (2 / 3 * (rA (x 0))⁻¹) (x 0) := by
    have := deriv_rpow hx 1 (2 / 3) (-(1 / 3)) (by norm_num)
    rw [rpow_b hx] at this
    simpa using this
  have h3 := pd_time h2 c
  have h4 : ∀ r : ℝ, pd std c (fun _ : Pt 4 => r) x = 0 := fun r => pd_const std c r x
  fin_cases a <;> fin_cases b <;> simp [radG, h3, h4]

/-- The Christoffel symbols: `Γ^0_{ii} = p`, `Γ^0_{01} = -q`, `Γ^1_{ii} = q`, `Γ^2_{02} = Γ^3_{03} = r`. -/
def chrR (p q r : ℝ) (a b c : Fin 4) : ℝ :=
  if a = 0 then (if b = c ∧ b ≠ 0 then p else if (b = 0 ∧ c = 1) ∨ (b = 1 ∧ c = 0) then -q else 0)
  else if a = 1 then (if b = c ∧ b ≠ 0 then q else 0)
  else if (b = a ∧ c = 0) ∨ (c = a ∧ b = 0) then r else 0

lemma christoffel_radG {x : Pt 4} (hx : 0 < x 0) (a b c : Fin 4) : christoffel std radG x a b c
    = chrR (1 / 3 * x 0 ^ (1 / 3 : ℝ)) (1 / 3 * x 0 ^ (-(1 / 3) : ℝ)) (1 / 3 * x 0 ^ (-1 : ℝ)) a b c := by
  have h := (rA_pos hx).ne'
  have h1 : x 0 ^ (1 / 3 : ℝ) = rA (x 0) := rfl
  rw [rpow_b hx, rpow_e hx, h1]
  unfold christoffel
  simp only [pd_radG hx, radG_inv hx, rGi]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Fin.sum_univ_four, chrR] <;> field_simp

lemma pd_chrR {p q r : ℝ → ℝ} {p' q' r' : ℝ} {x : Pt 4} (hp : HasDerivAt p p' (x 0)) (hq : HasDerivAt q q' (x 0))
    (hr : HasDerivAt r r' (x 0)) (e a b c : Fin 4) :
    pd std e (fun y => chrR (p (y 0)) (q (y 0)) (r (y 0)) a b c) x = if e = 0 then chrR p' q' r' a b c else 0 := by
  have h3 : HasDerivAt (fun t => chrR (p t) (q t) (r t) a b c) (chrR p' q' r' a b c) (x 0) := by
    unfold chrR
    split_ifs
    exacts [hp, hq.neg, hasDerivAt_const _ _, hq, hasDerivAt_const _ _, hr, hasDerivAt_const _ _]
  exact pd_time h3 e

/-- The Ricci tensor, `i = (x⁰)^{-1/3}`. -/
def rRic (i : ℝ) : Mat4 := Matrix.of ![![4 / 9 * i ^ 6, -(1 / 9) * i ^ 4, 0, 0], ![-(1 / 9) * i ^ 4, 1 / 9 * i ^ 2, 0, 0],
  ![0, 0, 1 / 9 * i ^ 2, 0], ![0, 0, 0, 1 / 9 * i ^ 2]]

lemma ricci_radG {x : Pt 4} (hx : 0 < x 0) (b c : Fin 4) : ricci std radG x b c = rRic (rA (x 0))⁻¹ b c := by
  have h := (rA_pos hx).ne'
  have hp := deriv_rpow hx (1 / 3) (1 / 3) (-(2 / 3)) (by norm_num)
  have hq := deriv_rpow hx (1 / 3) (-(1 / 3)) (-(4 / 3)) (by norm_num)
  have hr := deriv_rpow hx (1 / 3) (-1) (-2) (by norm_num)
  have h3 : ∀ e a b c, pd std e (fun y => christoffel std radG y a b c) x = _ := fun e a b c =>
    (pd_congr std (Filter.eventually_of_mem (rΩ_open.mem_nhds hx) fun y hy => christoffel_radG hy a b c)).trans
      (pd_chrR hp hq hr e a b c)
  have h1 : x 0 ^ (1 / 3 : ℝ) = rA (x 0) := rfl
  unfold ricci
  simp only [h3, christoffel_radG hx, rpow_b hx, rpow_c hx, rpow_d hx, rpow_e hx, rpow_f hx, h1]
  fin_cases b <;> fin_cases c <;> simp [Fin.sum_univ_four, chrR, rRic] <;> field_simp <;> norm_num

/-! ## 3. The energy tensor -/

lemma radU_eq {x : Pt 4} (hx : 0 < x 0) : radU x = ![rA (x 0), (rA (x 0))⁻¹, 0, 0] := by
  rw [radU, rpow_b hx]; rfl

lemma radP_eq {x : Pt 4} (hx : 0 < x 0) : radP x = (72 * Real.pi)⁻¹ * (rA (x 0))⁻¹ ^ 4 := by rw [radP, rpow_c hx]

lemma radP_pos {x : Pt 4} (hx : 0 < x 0) : 0 < radP x := by
  rw [radP_eq hx]; have := rA_pos hx; have := Real.pi_pos; positivity

lemma radG_apply {x : Pt 4} (hx : 0 < x 0) (a b : Fin 4) : radG x a b = (Matrix.of
    ![![0, -1, 0, 0], ![-1, rA (x 0) ^ 2, 0, 0], ![0, 0, rA (x 0) ^ 2, 0], ![0, 0, 0, rA (x 0) ^ 2]] : Mat4) a b := by
  rw [radG_eq hx]

/-- **`T = 4p uu + p g⁻¹`**: a radiation fluid. -/
theorem rad_energy {x : Pt 4} (hx : 0 < x 0) :
    energy std radG x = (4 * radP x) • dyad (radU x) + radP x • (radG x)⁻¹ := by
  have h := (rA_pos hx).ne'
  have hpi := Real.pi_ne_zero
  have hR : scalarCurv std radG x = 0 := by
    unfold scalarCurv
    simp only [ricci_radG hx, radG_inv hx]
    simp [Fin.sum_univ_four, rGi, rRic]; field_simp; norm_num
  ext a b
  rw [energy, Matrix.smul_apply, einstein, Matrix.of_apply]
  unfold einsteinLow
  simp only [hR, ricci_radG hx, radG_inv hx, radP_eq hx, radU_eq hx, Matrix.add_apply, Matrix.smul_apply, dyad_apply]
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four, rGi, rRic] <;> field_simp <;> norm_num

lemma rad_unit {x : Pt 4} (hx : 0 < x 0) : ip (radG x) (radU x) (radU x) = -1 := by
  have h := (rA_pos hx).ne'
  rw [ip_eq_sum]
  simp only [radG_eq hx, radU_eq hx]
  simp [Fin.sum_univ_four]; field_simp; norm_num

/-- `α uu + β g⁻¹` is positive definite for `α > β > 0`. -/
lemma rad_posDef {x : Pt 4} (hx : 0 < x 0) {α β : ℝ} (hβ : 0 < β) (hα : β < α) :
    (α • dyad (radU x) + β • (radG x)⁻¹).PosDef := by
  have ha := rA_pos hx
  have h := ha.ne'
  have hs : (α • dyad (radU x) + β • (radG x)⁻¹).IsSymm :=
    ((dyad_isSymm _).smul α).add ((inv_isSymm (radG_symm x)).smul β)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hs, fun v hv => ?_⟩
  show 0 < ip _ v v
  rw [ip_eq_sum]
  have h1 : ∑ a, ∑ b, (α • dyad (radU x) + β • (radG x)⁻¹) a b * (v a * v b)
      = (α - β) * (rA (x 0) * v 0 + (rA (x 0))⁻¹ * v 1) ^ 2
        + β * (rA (x 0))⁻¹ ^ 2 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    simp only [radG_inv hx, radU_eq hx, Matrix.add_apply, Matrix.smul_apply, dyad_apply]
    simp [Fin.sum_univ_four, rGi]; field_simp; ring
  rw [h1]
  have h2 : 0 < α - β := sub_pos.2 hα
  have h3 : 0 < β * (rA (x 0))⁻¹ ^ 2 := by positivity
  by_cases h4 : v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0
  · have h5 : v 0 ≠ 0 := fun h5 => hv (funext fun a => by
      fin_cases a
      exacts [h5, h4.1, h4.2.1, h4.2.2])
    rw [h4.1, h4.2.1, h4.2.2]
    have h6 : 0 < (rA (x 0) * v 0) ^ 2 := by positivity
    have := mul_pos h2 h6
    simpa using this
  · have h5 : 0 < v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
      by_contra h6
      exact h4 ⟨by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)],
        by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)],
        by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]⟩
    have := mul_pos h3 h5
    positivity

/-! ## 4. The current -/

/-- `p^{3/4} = κ i³`. -/
lemma radRho {x : Pt 4} (hx : 0 < x 0) :
    radP x ^ (3 / 4 : ℝ) = ((72 * Real.pi)⁻¹) ^ (3 / 4 : ℝ) * (rA (x 0))⁻¹ ^ 3 := by
  have hpi := Real.pi_pos
  rw [radP, Real.mul_rpow (by positivity) (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le, ← rpow_e hx]
  norm_num

lemma radG_sqrt {x : Pt 4} (hx : 0 < x 0) : √|(radG x).det| = rA (x 0) ^ 2 := by
  have h1 : radG x 2 2 = rA (x 0) ^ 2 ∧ radG x 2 3 = 0 ∧ radG x 3 3 = rA (x 0) ^ 2 := by rw [radG_eq hx]; simp
  rw [null_det (radG_symm x) (radG_null x), h1.1, h1.2.1, h1.2.2, abs_neg,
    show rA (x 0) ^ 2 * rA (x 0) ^ 2 - 0 ^ 2 = (rA (x 0) ^ 2) ^ 2 by ring, abs_of_nonneg (by positivity),
    Real.sqrt_sq (by positivity)]

/-- The density of the current `c p^{3/4} u`. -/
lemma rad_dens {x : Pt 4} (hx : 0 < x 0) (c : ℝ) (a : Fin 4) :
    dens radG (fun x => (c * radP x ^ (3 / 4 : ℝ)) • radU x) x a
      = (![c * ((72 * Real.pi)⁻¹) ^ (3 / 4 : ℝ), c * ((72 * Real.pi)⁻¹) ^ (3 / 4 : ℝ) * x 0 ^ (-(2 / 3) : ℝ), 0, 0] : Vec4) a := by
  have h := (rA_pos hx).ne'
  rw [dens, radG_sqrt hx, Pi.smul_apply, radRho hx, radU_eq hx, rpow_d hx, smul_eq_mul]
  fin_cases a <;> simp <;> field_simp

lemma rad_conserved {x : Pt 4} (hx : 0 < x 0) (c : ℝ) :
    divDens std radG (fun x => (c * radP x ^ (3 / 4 : ℝ)) • radU x) x = 0 := by
  have h1 : ∀ a, pd std a (fun y => dens radG (fun x => (c * radP x ^ (3 / 4 : ℝ)) • radU x) y a) x = 0 := fun a => by
    rw [pd_congr std (Filter.eventually_of_mem (rΩ_open.mem_nhds hx) fun y hy => rad_dens hy c a)]
    have h2 := pd_time (deriv_rpow hx (c * ((72 * Real.pi)⁻¹) ^ (3 / 4 : ℝ)) (-(2 / 3)) _ rfl) 1
    have h4 : ∀ r : ℝ, pd std a (fun _ : Pt 4 => r) x = 0 := fun r => pd_const std a r x
    fin_cases a
    · exact h4 _
    · exact h2
    · exact h4 _
    · exact h4 _
  simp only [divDens, h1, Finset.sum_const_zero]

/-! ## 5. Smoothness -/

lemma smooth_rpow (r : ℝ) : ContDiffOn ℝ ∞ (fun x : Pt 4 => x 0 ^ r) rΩ := fun x hx => by
  have h : ContDiffAt ℝ ∞ (fun x : Pt 4 => x 0) x := by fun_prop
  exact (h.rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt

lemma smooth_radP : ContDiffOn ℝ ∞ radP rΩ := contDiffOn_const.mul (smooth_rpow _)

lemma smooth_rho : ContDiffOn ℝ ∞ (fun x => radP x ^ (3 / 4 : ℝ)) rΩ := fun x hx =>
  (smooth_radP x hx).rpow_const_of_ne (radP_pos hx).ne'

lemma smooth_radG : ContDiffOn ℝ ∞ radG rΩ := contDiffOn_mat.2 fun a b => by
  have h1 := smooth_rpow (2 / 3)
  have h2 : ∀ r : ℝ, ContDiffOn ℝ ∞ (fun _ : Pt 4 => r) rΩ := fun r => contDiffOn_const
  fin_cases a <;> fin_cases b <;> simp [radG, h1, h2]

lemma smooth_radU : ContDiffOn ℝ ∞ radU rΩ := contDiffOn_vec.2 fun a => by
  have h1 := smooth_rpow (1 / 3)
  have h3 := smooth_rpow (-(1 / 3))
  have h2 : ∀ r : ℝ, ContDiffOn ℝ ∞ (fun _ : Pt 4 => r) rΩ := fun r => contDiffOn_const
  fin_cases a
  exacts [h1, h3, h2 0, h2 0]

/-! ## 6. The strict subsolution -/

end P1
open P1

/-- **P1d.** -/
theorem radiationStart : RadiationStart := by
  intro y c hy hy1 hc1 hc2
  have hc : 0 < c := (pow_pos hy 3).trans hc1
  have hy4 : y ^ 4 < 1 := pow_lt_one₀ hy.le hy1 (by norm_num)
  refine ⟨contDiffOn_const.mul smooth_radP, contDiffOn_const.mul (contDiffOn_const.mul smooth_radP),
    contDiffOn_const.mul smooth_rho, smooth_radG, (contDiffOn_const.mul smooth_rho).smul smooth_radU,
    fun x hx => rad_conserved hx c, fun x hx => ?_⟩
  have hx' : 0 < x 0 := hx
  have hp := radP_pos hx'
  have hL := radG_lorentzian hx'
  set P := radP x with hP
  set ρ := P ^ (3 / 4 : ℝ) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hp _
  have hJ : ip (radG x) ((c * ρ) • radU x) ((c * ρ) • radU x) = -(c * ρ) ^ 2 := by
    rw [ip_smul_left, ip_smul_right, rad_unit hx']; ring
  refine ⟨hL, radG_null x, ?_, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [rad_energy hx']
    exact ((dyad_isSymm _).smul _).add ((inv_isSymm (radG_symm x)).smul _)
  · rw [rad_energy hx', gtr_add, gtr_smul, gtr_smul, gtr_dyad, rad_unit hx', gtr_inv hL, ← hP]
    simp only [Fintype.card_fin]; push_cast; ring
  · rw [hJ, neg_lt_zero]; positivity
  · have h1 : presid (y ^ 4 * P) (4 * (y ^ 4 * P)) (y ^ 3 * ρ) 0 (radG x) (energy std radG x) ((c * ρ) • radU x)
        = (P * (4 - 4 * c ^ 2 / y ^ 2)) • dyad (radU x) + (P * (1 - y ^ 4)) • (radG x)⁻¹ := by
      rw [presid, rad_energy hx', dyad_smul, ← hP]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [h1]
    refine rad_posDef hx' (mul_pos hp (sub_pos.2 hy4)) (mul_lt_mul_of_pos_left ?_ hp)
    have h2 : 4 * c ^ 2 / y ^ 2 < 3 + y ^ 4 := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  · rw [tlen, hJ, neg_neg, Real.sqrt_sq (by positivity)]
    exact mul_lt_mul_of_pos_right hc1 hρ0

/-- The corollary on the radiation universe follows from Theorem B alone. -/
theorem radiationUniverse_of_theoremExact (h : TheoremExact) : RadiationUniverse := radiationUniverse h radiationStart

end Exact
end Flexibility
