import Flex.DataStatement

/-!
# Package 4 (Current), part 1: the profile functions `al, dal, ddal, mas, Mas`

Smoothness, derivatives, signs and simple bounds near `0`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Flexibility
namespace Data
namespace Cur

/-! ## 1. `al, dal, ddal` -/

lemma al_nonneg (p : ℝ) : 0 ≤ al p := expNegInvGlue.nonneg p
lemma al_zero {p : ℝ} (hp : p ≤ 0) : al p = 0 := expNegInvGlue.zero_of_nonpos hp
lemma al_pos {p : ℝ} (hp : 0 < p) : 0 < al p := expNegInvGlue.pos_of_pos hp
lemma al_eq {p : ℝ} (hp : 0 < p) : al p = Real.exp (-p⁻¹) := by simp [al, expNegInvGlue, not_le.2 hp]
lemma al_mono : Monotone al := expNegInvGlue.monotone

lemma dal_zero {p : ℝ} (hp : p ≤ 0) : dal p = 0 := by simp [dal, al_zero hp]
lemma ddal_zero {p : ℝ} (hp : p ≤ 0) : ddal p = 0 := by simp [ddal, al_zero hp]
lemma dal_nonneg (p : ℝ) : 0 ≤ dal p := mul_nonneg (by positivity) (al_nonneg p)
lemma dal_pos {p : ℝ} (hp : 0 < p) : 0 < dal p := mul_pos (by positivity) (al_pos hp)

lemma al_contDiff : ContDiff ℝ ∞ al := expNegInvGlue.contDiff

lemma dal_poly : dal = fun p => (Polynomial.X ^ 2 : Polynomial ℝ).eval p⁻¹ * expNegInvGlue p := by
  funext p; simp [dal, al]

lemma ddal_poly : ddal = fun p => (Polynomial.X ^ 4 - 2 * Polynomial.X ^ 3 : Polynomial ℝ).eval p⁻¹ * expNegInvGlue p := by
  funext p; simp [ddal, al]

lemma dal_contDiff : ContDiff ℝ ∞ dal := by
  rw [dal_poly]; exact expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) _

lemma ddal_contDiff : ContDiff ℝ ∞ ddal := by
  rw [ddal_poly]; exact expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) _

lemma al_deriv (p : ℝ) : HasDerivAt al (dal p) p := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 p
  rw [show al = fun p => (1 : Polynomial ℝ).eval p⁻¹ * expNegInvGlue p by funext p; simp [al]]
  convert h using 1
  simp [dal, al]

lemma dal_deriv (p : ℝ) : HasDerivAt dal (ddal p) p := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (Polynomial.X ^ 2) p
  rw [dal_poly]
  convert h using 1
  simp only [ddal, al, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.derivative_X_pow, Polynomial.eval_C]
  push_cast
  ring

/-- `al p ≤ 720 p⁶`. -/
lemma al_le6 (p : ℝ) : al p ≤ 720 * p ^ 6 := by
  rcases le_or_gt p 0 with hp | hp
  · rw [al_zero hp]; positivity
  · have h1 := Real.pow_div_factorial_le_exp p⁻¹ (by positivity) 6
    rw [al_eq hp, Real.exp_neg]
    have h2 : (0:ℝ) < p⁻¹ ^ 6 / (Nat.factorial 6 : ℝ) := by positivity
    calc (Real.exp p⁻¹)⁻¹ ≤ (p⁻¹ ^ 6 / (Nat.factorial 6 : ℝ))⁻¹ := inv_anti₀ h2 h1
      _ = 720 * p ^ 6 := by
        have : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
        rw [this]; field_simp

lemma dal_le4 (p : ℝ) : dal p ≤ 720 * p ^ 4 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [dal]
  · calc dal p ≤ p⁻¹ ^ 2 * (720 * p ^ 6) := mul_le_mul_of_nonneg_left (al_le6 p) (by positivity)
      _ = 720 * p ^ 4 := by field_simp

lemma ddal_le2 {p : ℝ} (h1 : |p| ≤ 1) : |ddal p| ≤ 2160 * p ^ 2 := by
  rcases le_or_gt p 0 with hp | hp
  · rw [ddal_zero hp, abs_zero]; positivity
  · have hp1 : p ≤ 1 := (abs_le.1 h1).2
    have h3 : |p⁻¹ ^ 4 - 2 * p⁻¹ ^ 3| ≤ 3 * p⁻¹ ^ 4 := by
      have h4 : 1 ≤ p⁻¹ := (one_le_inv₀ hp).2 hp1
      have h5 : p⁻¹ ^ 3 ≤ p⁻¹ ^ 4 := pow_le_pow_right₀ h4 (by norm_num)
      have h6 : 0 < p⁻¹ ^ 3 := by positivity
      rw [abs_le]; constructor <;> linarith
    calc |ddal p| = |p⁻¹ ^ 4 - 2 * p⁻¹ ^ 3| * al p := by rw [ddal, abs_mul, abs_of_nonneg (al_nonneg p)]
      _ ≤ (3 * p⁻¹ ^ 4) * (720 * p ^ 6) := mul_le_mul h3 (al_le6 p) (al_nonneg p) (by positivity)
      _ = 2160 * p ^ 2 := by field_simp; norm_num

/-- `al p ≤ e^{-4} < 1/2` for `p ≤ 1/4`. -/
lemma al_lt_half {p : ℝ} (hp : p ≤ 1 / 4) : al p < 1 / 2 := by
  refine (al_mono hp).trans_lt ?_
  rw [al_eq (by norm_num), show -(1 / 4 : ℝ)⁻¹ = -4 by norm_num, Real.exp_neg]
  have h1 := Real.add_one_le_exp (4:ℝ)
  rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

lemma al_le_one (p : ℝ) : al p ≤ 1 := by
  rcases le_or_gt p 0 with hp | hp
  · rw [al_zero hp]; norm_num
  · rw [al_eq hp]; exact Real.exp_le_one_iff.2 (by simpa using hp.le)

/-! ## 2. `mas` and `Mas` -/

/-- `I(p) = ∫₀^p α'²`. -/
def Iq (p : ℝ) : ℝ := ∫ q in (0:ℝ)..p, dal q ^ 2

lemma Mas_eq (p : ℝ) : Mas p = (2 * (1 - al p) * dal p + Iq p) / (8 * Real.pi) := rfl

lemma Iq_deriv (p : ℝ) : HasDerivAt Iq (dal p ^ 2) p := by
  have hc : Continuous fun q => dal q ^ 2 := (dal_contDiff.continuous).pow 2
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma Iq_contDiff : ContDiff ℝ ∞ Iq := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun p => (Iq_deriv p).differentiableAt, ?_⟩
  rw [show deriv Iq = fun p => dal p ^ 2 from funext fun p => (Iq_deriv p).deriv]
  exact dal_contDiff.pow 2

lemma mas_contDiff : ContDiff ℝ ∞ mas := by
  unfold mas
  exact (((contDiff_const.mul (contDiff_const.sub al_contDiff)).mul ddal_contDiff).sub (dal_contDiff.pow 2)).div_const _

lemma Mas_contDiff : ContDiff ℝ ∞ Mas := by
  rw [show Mas = fun p => (2 * (1 - al p) * dal p + Iq p) / (8 * Real.pi) from funext Mas_eq]
  exact (((contDiff_const.mul (contDiff_const.sub al_contDiff)).mul dal_contDiff).add Iq_contDiff).div_const _

lemma Mas_deriv (p : ℝ) : HasDerivAt Mas (mas p) p := by
  rw [show Mas = fun p => (2 * (1 - al p) * dal p + Iq p) / (8 * Real.pi) from funext Mas_eq]
  have h := (((((al_deriv p).const_sub 1).const_mul 2).mul (dal_deriv p)).add (Iq_deriv p)).div_const (8 * Real.pi)
  convert h using 1
  simp only [mas]; ring

lemma mas_zero {p : ℝ} (hp : p ≤ 0) : mas p = 0 := by simp [mas, dal_zero hp, ddal_zero hp]

lemma Iq_zero {p : ℝ} (hp : p ≤ 0) : Iq p = 0 := by
  unfold Iq
  rw [intervalIntegral.integral_symm, intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
  · simp
  · intro q hq
    rw [Set.uIcc_of_le hp] at hq
    simp [dal_zero hq.2]

lemma Mas_zero {p : ℝ} (hp : p ≤ 0) : Mas p = 0 := by simp [Mas_eq, dal_zero hp, Iq_zero hp]

lemma Iq_nonneg (p : ℝ) : 0 ≤ Iq p := by
  rcases le_or_gt p 0 with hp | hp
  · rw [Iq_zero hp]
  · exact intervalIntegral.integral_nonneg hp.le fun q _ => sq_nonneg _

/-- `I(p) ≤ 720 p α(p)` for `0 ≤ p ≤ 1`. (Not sharp.) -/
lemma Iq_le {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) : Iq p ≤ 720 * p * al p := by
  have hb : ∀ q ∈ Set.Icc 0 p, dal q ^ 2 ≤ 720 * al p := fun q hq => by
    have hq1 : q ≤ 1 := hq.2.trans h1
    rcases hq.1.eq_or_lt with h0 | h0
    · rw [← h0]; simpa [dal] using al_nonneg p
    · have h2 : dal q ^ 2 = q⁻¹ ^ 4 * al q * al q := by simp only [dal]; ring
      have h3 : q⁻¹ ^ 4 * al q ≤ 720 := by
        calc q⁻¹ ^ 4 * al q ≤ q⁻¹ ^ 4 * (720 * q ^ 6) := mul_le_mul_of_nonneg_left (al_le6 q) (by positivity)
          _ = 720 * q ^ 2 := by field_simp
          _ ≤ 720 := by nlinarith [pow_le_one₀ (n := 2) h0.le hq1]
      rw [h2]
      exact mul_le_mul h3 (al_mono hq.2) (al_nonneg q) (by norm_num)
  have hc : Continuous fun q => dal q ^ 2 := (dal_contDiff.continuous).pow 2
  calc Iq p ≤ ∫ _ in (0:ℝ)..p, 720 * al p :=
        intervalIntegral.integral_mono_on hp (hc.intervalIntegrable _ _) (by simp) hb
    _ = 720 * p * al p := by rw [intervalIntegral.integral_const]; simp; ring

lemma mas_pos {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1 / 4) : 0 < mas p := by
  have h2 := al_lt_half h1
  have h3 := al_pos hp
  have h4 : 4 ≤ p⁻¹ := by rw [le_inv_comm₀ (by norm_num) hp]; linarith
  have h5 : 0 < p⁻¹ ^ 3 := by positivity
  have h6 : 0 < p⁻¹ ^ 4 := by positivity
  have h7 : 2 * p⁻¹ ^ 3 ≤ p⁻¹ ^ 4 / 2 := by nlinarith [mul_le_mul_of_nonneg_right h4 h5.le]
  refine div_pos ?_ (by positivity)
  have h8 : 2 * (1 - al p) * ddal p - dal p ^ 2
      = al p * (2 * (1 - al p) * (p⁻¹ ^ 4 - 2 * p⁻¹ ^ 3) - p⁻¹ ^ 4 * al p) := by simp only [ddal, dal]; ring
  rw [h8]
  refine mul_pos h3 ?_
  have h9 : (1 - al p) * p⁻¹ ^ 4 ≤ 2 * (1 - al p) * (p⁻¹ ^ 4 - 2 * p⁻¹ ^ 3) := by
    nlinarith [mul_le_mul_of_nonneg_left h7 (show (0:ℝ) ≤ 1 - al p by linarith)]
  nlinarith

lemma mas_nonneg {p : ℝ} (h1 : p ≤ 1 / 4) : 0 ≤ mas p := by
  rcases le_or_gt p 0 with hp | hp
  · rw [mas_zero hp]
  · exact (mas_pos hp h1).le

lemma Mas_pos {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1 / 4) : 0 < Mas p := by
  rw [Mas_eq]
  have h2 := al_lt_half h1
  refine div_pos (add_pos_of_pos_of_nonneg (mul_pos (by linarith) (dal_pos hp)) (Iq_nonneg p)) (by positivity)

/-- `|mas p| ≤ 10⁶ p²` and `|Mas p| ≤ 10⁶ p⁴` for `|p| ≤ 1`. -/
lemma mas_bound {p : ℝ} (h1 : |p| ≤ 1) : |mas p| ≤ 1000000 * p ^ 2 := by
  have hpi : 1 ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
  have h2 : |2 * (1 - al p) * ddal p - dal p ^ 2| ≤ 1000000 * p ^ 2 := by
    have hp2 : p ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
    have a1 := ddal_le2 h1
    have a2 := dal_le4 p
    have a3 : dal p ^ 2 ≤ 518400 * p ^ 2 := by
      calc dal p ^ 2 ≤ (720 * p ^ 4) ^ 2 := pow_le_pow_left₀ (dal_nonneg p) a2 2
        _ = 518400 * p ^ 2 * (p ^ 2) ^ 3 := by ring
        _ ≤ 518400 * p ^ 2 * 1 := by gcongr; exact pow_le_one₀ (by positivity) hp2
        _ = _ := by ring
    have a4 : |2 * (1 - al p) * ddal p| ≤ 2 * (2160 * p ^ 2) := by
      rw [abs_mul]
      refine mul_le_mul ?_ a1 (abs_nonneg _) (by norm_num)
      rw [abs_of_nonneg (by linarith [al_le_one p])]; linarith [al_nonneg p]
    calc _ ≤ |2 * (1 - al p) * ddal p| + |dal p ^ 2| := abs_sub _ _
      _ ≤ 2 * (2160 * p ^ 2) + 518400 * p ^ 2 := add_le_add a4 (by rwa [abs_of_nonneg (sq_nonneg _)])
      _ ≤ _ := by nlinarith [sq_nonneg p]
  rw [mas, abs_div, abs_of_pos (show 0 < 8 * Real.pi by positivity), div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg (2 * (1 - al p) * ddal p - dal p ^ 2), sq_nonneg p]

lemma Mas_bound {p : ℝ} (h1 : |p| ≤ 1) : |Mas p| ≤ 1000000 * p ^ 4 := by
  rcases le_or_gt p 0 with hp | hp
  · rw [Mas_zero hp, abs_zero]; positivity
  have hp1 : p ≤ 1 := (abs_le.1 h1).2
  have hpi : 1 ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
  have a1 := dal_le4 p
  have a2 := Iq_le hp.le hp1
  have a3 : 720 * p * al p ≤ 518400 * p ^ 4 := by
    calc 720 * p * al p ≤ 720 * p * (720 * p ^ 6) := by gcongr; exact al_le6 p
      _ = 518400 * p ^ 4 * p ^ 3 := by ring
      _ ≤ 518400 * p ^ 4 * 1 := by gcongr; exact pow_le_one₀ hp.le hp1
      _ = _ := by ring
  have h0 : 0 ≤ 2 * (1 - al p) * dal p + Iq p :=
    add_nonneg (mul_nonneg (by linarith [al_le_one p]) (dal_nonneg p)) (Iq_nonneg p)
  have h2 : 2 * (1 - al p) * dal p + Iq p ≤ 1000000 * p ^ 4 := by
    have : 2 * (1 - al p) * dal p ≤ 2 * (720 * p ^ 4) :=
      mul_le_mul (by linarith [al_nonneg p]) a1 (dal_nonneg p) (by norm_num)
    nlinarith [pow_pos hp 4]
  rw [Mas_eq, abs_div, abs_of_pos (show 0 < 8 * Real.pi by positivity), div_le_iff₀ (by positivity), abs_of_nonneg h0]
  nlinarith [pow_pos hp 4]

end Cur
end Data
end Flexibility
