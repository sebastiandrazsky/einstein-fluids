import Flex.DataStatement

/-!
# Package 1 (Dust), part 1: the functions of one variable

* `al = e^{-1/ψ}`, `dal = al'`, `ddal = al''` are smooth, zero for `ψ ≤ 0`; `0 ≤ al < 1`; `dal > 0` for `ψ > 0`.
* `y = dY`, `y' = dV`: `dY' = dV`, `dV' = 1/(2 dY²)`, `dV² = 1 - 1/dY`, `dY ≥ 1`, `dY 0 = 1`, `dV 0 = 0`.
* `dW s = dV s / s` (`1/2` at `s = 0`) is smooth: `dV` is analytic at `0`, so its divided difference is analytic there.
-/

open Matrix Filter Topology
open scoped ContDiff
noncomputable section
namespace Flexibility
namespace Data
namespace Dust

/-! ## 1. The function `α` -/

open Polynomial in
lemma dal_eq : dal = fun p : ℝ => (X ^ 2 : ℝ[X]).eval p⁻¹ * expNegInvGlue p := by
  funext p; simp [dal, al]

open Polynomial in
lemma ddal_eq : ddal = fun p : ℝ => (X ^ 4 - 2 * X ^ 3 : ℝ[X]).eval p⁻¹ * expNegInvGlue p := by
  funext p; simp [ddal, al]

lemma contDiff_al : ContDiff ℝ ∞ al := expNegInvGlue.contDiff

lemma contDiff_dal : ContDiff ℝ ∞ dal := by
  rw [dal_eq]; exact expNegInvGlue.contDiff_polynomial_eval_inv_mul _

lemma contDiff_ddal : ContDiff ℝ ∞ ddal := by
  rw [ddal_eq]; exact expNegInvGlue.contDiff_polynomial_eval_inv_mul _

open Polynomial in
lemma hasDerivAt_al (p : ℝ) : HasDerivAt al (dal p) p := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 p
  have e : al = fun x : ℝ => (1 : ℝ[X]).eval x⁻¹ * expNegInvGlue x := by funext x; simp [al]
  rw [e, dal_eq]
  convert h using 1
  simp

open Polynomial in
lemma hasDerivAt_dal (p : ℝ) : HasDerivAt dal (ddal p) p := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (X ^ 2) p
  rw [dal_eq, ddal_eq]
  convert h using 1
  simp
  left; ring

lemma al_nonpos {p : ℝ} (hp : p ≤ 0) : al p = 0 := expNegInvGlue.zero_of_nonpos hp
lemma dal_nonpos {p : ℝ} (hp : p ≤ 0) : dal p = 0 := by simp [dal, al_nonpos hp]
lemma ddal_nonpos {p : ℝ} (hp : p ≤ 0) : ddal p = 0 := by simp [ddal, al_nonpos hp]
lemma al_nonneg (p : ℝ) : 0 ≤ al p := expNegInvGlue.nonneg p
lemma al_pos {p : ℝ} (hp : 0 < p) : 0 < al p := expNegInvGlue.pos_of_pos hp
lemma dal_pos {p : ℝ} (hp : 0 < p) : 0 < dal p := mul_pos (by positivity) (al_pos hp)

lemma al_lt_one (p : ℝ) : al p < 1 := by
  rcases le_or_gt p 0 with hp | hp
  · rw [al_nonpos hp]; exact one_pos
  · have : al p = Real.exp (-p⁻¹) := by simp [al, expNegInvGlue, not_le.2 hp]
    rw [this, Real.exp_lt_one_iff]
    exact neg_neg_of_pos (inv_pos.2 hp)

lemma one_sub_al_pos (p : ℝ) : 0 < 1 - al p := sub_pos.2 (al_lt_one p)

lemma contDiff_mas : ContDiff ℝ ∞ mas := by
  unfold mas
  exact (((contDiff_const.mul (contDiff_const.sub contDiff_al)).mul contDiff_ddal).sub (contDiff_dal.pow 2)).div_const _

/-! ## 2. The function `y` -/

lemma hasDerivAt_dN (e : ℝ) : HasDerivAt dN (2 * Real.cosh e ^ 2) e := by
  have h := (hasDerivAt_id e).add ((Real.hasDerivAt_sinh e).mul (Real.hasDerivAt_cosh e))
  have h1 := Real.cosh_sq e
  exact h.congr_deriv (by linear_combination -h1)

lemma dN_strictMono : StrictMono dN := by
  refine strictMono_of_deriv_pos fun e => ?_
  rw [(hasDerivAt_dN e).deriv]
  have := Real.cosh_pos e
  positivity

lemma contDiff_dN : ContDiff ℝ ω dN := contDiff_id.add (Real.contDiff_sinh.mul Real.contDiff_cosh)

lemma dN_zero : dN 0 = 0 := by simp [dN]

lemma dN_neg (e : ℝ) : dN (-e) = -dN e := by simp [dN]; ring

lemma le_dN {e : ℝ} (he : 0 ≤ e) : e ≤ dN e := by
  have h1 : 0 ≤ Real.sinh e := Real.sinh_nonneg_iff.2 he
  have := mul_nonneg h1 (Real.cosh_pos e).le
  unfold dN; linarith

lemma dN_surjective : Function.Surjective dN := by
  have hc : Continuous dN := contDiff_dN.continuous
  refine hc.surjective ?_ ?_
  · exact tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun e he => le_dN he) tendsto_id
  · refine tendsto_atBot_mono' _ ((eventually_le_atBot 0).mono fun e he => ?_) tendsto_id
    have h := le_dN (neg_nonneg.2 he)
    rw [dN_neg] at h
    show dN e ≤ e
    linarith

/-- `dN` as a homeomorphism. -/
def dNh : ℝ ≃ₜ ℝ := (dN_strictMono.orderIsoOfSurjective dN dN_surjective).toHomeomorph

lemma dNh_apply (e : ℝ) : dNh e = dN e := rfl

lemma dN_dEta (s : ℝ) : dN (dEta s) = s := Function.rightInverse_invFun dN_surjective s

lemma dNh_symm : (dNh.symm : ℝ → ℝ) = dEta := by
  funext s
  rw [Homeomorph.symm_apply_eq, dNh_apply, dN_dEta]

lemma contDiff_dEta : ContDiff ℝ ω dEta := by
  rw [← dNh_symm]
  refine Homeomorph.contDiff_symm_deriv dNh (f' := fun e => 2 * Real.cosh e ^ 2) (fun e => ?_) hasDerivAt_dN contDiff_dN
  have := Real.cosh_pos e
  positivity

lemma dEta_zero : dEta 0 = 0 := dN_strictMono.injective (by rw [dN_dEta, dN_zero])

lemma hasDerivAt_dEta (s : ℝ) : HasDerivAt dEta (2 * Real.cosh (dEta s) ^ 2)⁻¹ s := by
  have h0 : (2 * Real.cosh (dEta s) ^ 2) ≠ 0 := by have := Real.cosh_pos (dEta s); positivity
  exact (hasDerivAt_dN (dEta s)).of_local_left_inverse contDiff_dEta.continuous.continuousAt h0
    (Eventually.of_forall dN_dEta)

lemma one_le_dY (s : ℝ) : 1 ≤ dY s := one_le_pow₀ (Real.one_le_cosh _)
lemma dY_pos (s : ℝ) : 0 < dY s := one_pos.trans_le (one_le_dY s)
lemma dY_zero : dY 0 = 1 := by simp [dY, dEta_zero]
lemma dV_zero : dV 0 = 0 := by simp [dV, dEta_zero]

/-- `y' = dV`. -/
lemma hasDerivAt_dY (s : ℝ) : HasDerivAt dY (dV s) s := by
  have h := ((Real.hasDerivAt_cosh (dEta s)).comp s (hasDerivAt_dEta s)).pow 2
  have h0 := (Real.cosh_pos (dEta s)).ne'
  refine h.congr_deriv ?_
  rw [dV, Real.tanh_eq_sinh_div_cosh]
  simp only [Function.comp]
  field_simp
  norm_num
  ring

/-- `y'² = 1 - 1/y`. -/
lemma dV_sq (s : ℝ) : dV s ^ 2 * dY s = dY s - 1 := by
  have h0 := (Real.cosh_pos (dEta s)).ne'
  have h1 := Real.cosh_sq (dEta s)
  simp only [dV, dY, Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith

/-- `y'' = 1/(2y²)`. -/
lemma hasDerivAt_dV (s : ℝ) : HasDerivAt dV (2 * dY s ^ 2)⁻¹ s := by
  have h0 := (Real.cosh_pos (dEta s)).ne'
  have h1 := Real.cosh_sq (dEta s)
  have h2 : HasDerivAt Real.tanh ((Real.cosh (dEta s) ^ 2)⁻¹) (dEta s) := by
    have := (Real.hasDerivAt_sinh (dEta s)).div (Real.hasDerivAt_cosh (dEta s)) h0
    have e : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [e]
    convert this using 1
    field_simp
    linarith
  have h := h2.comp s (hasDerivAt_dEta s)
  refine h.congr_deriv ?_
  rw [dY]
  field_simp

lemma contDiff_dY' : ContDiff ℝ ω dY := (Real.contDiff_cosh.comp contDiff_dEta).pow 2

lemma contDiff_dV : ContDiff ℝ ω dV := by
  have e : dV = fun s => Real.sinh (dEta s) / Real.cosh (dEta s) := funext fun s => Real.tanh_eq_sinh_div_cosh _
  rw [e]
  exact (Real.contDiff_sinh.comp contDiff_dEta).div (Real.contDiff_cosh.comp contDiff_dEta) fun s => (Real.cosh_pos _).ne'

lemma contDiff_dY : ContDiff ℝ ∞ dY := contDiff_dY'.of_le le_top

/-! ## 3. The quotient `y'(s)/s` -/

lemma dW_eq_dslope : dW = dslope dV 0 := by
  funext s
  by_cases hs : s = 0
  · subst hs
    rw [dslope_same, (hasDerivAt_dV 0).deriv, dY_zero]
    simp [dW]
  · rw [dslope_of_ne _ hs, slope_def_field, dV_zero]
    simp [dW, hs]

lemma dW_mul (s : ℝ) : dW s * s = dV s := by
  by_cases hs : s = 0
  · subst hs; simp [dV_zero]
  · simp [dW, hs]

lemma contDiff_dW : ContDiff ℝ ∞ dW := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : s = 0
  · subst hs
    obtain ⟨p, hp⟩ := (contDiff_dV.contDiffAt (x := (0:ℝ))).analyticAt
    rw [dW_eq_dslope]
    exact (hp.has_fpower_series_dslope_fslope).analyticAt.contDiffAt
  · have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => dV t / t) s :=
      (contDiff_dV.of_le le_top).contDiffAt.div contDiffAt_id hs
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    exact ite_eq_right ht

end Dust
end Data
end Flexibility
