import Flex.BoundaryCurrent

/-!
# Entropy flux: a region that the fluid enters at the shock and leaves at a later surface

`w` is a vector density with nonnegative divergence in the sense of distributions. `F` is a smooth function; the
surface `{F = 0}` is the shock. For a point `q` and `δ > 0` the **lens** is the set

  `lens F q δ = {x | 0 < F x, F x + |x - q|² < δ}`, `|x - q|² = ∑ (x_i - q_i)²`,

a set behind the shock, bounded by a piece of the shock and by the later surface `F + |x - q|² = δ`. If `w` points
towards the lens ahead of the shock with the opposite sign and leaves it through the later surface, in the precise sense
of `lens_remove`, then `w` with its values in the lens replaced by `0` still has nonnegative divergence. In the
application `w = (s - s_*) √|g| n u`, `s` the entropy per particle: ahead of the shock `s ≤ s_*`, behind it `s ≥ s_*`.
No coordinates adapted to the flow are used, and no regularity of `w`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Flexibility
namespace Shock

variable {m : ℕ}

/-- `∂_a w^a ≥ 0` in the sense of distributions on `M`: `w` is locally integrable and `∫ w^a ∂_a φ ≤ 0` for all test
functions `φ ≥ 0`. -/
structure WeakDivNonneg (M : Set (Pt m)) (w : Pt m → Pt m) : Prop where
  locInt : LocallyIntegrableOn w M
  le : ∀ φ, IsTest M φ → (∀ x, 0 ≤ φ x) → ∫ x, fderiv ℝ φ x (w x) ≤ 0

/-! ## The square of the distance -/

/-- `∑ (x_i - q_i)²`. -/
def sqd (q x : Pt m) : ℝ := ∑ i, (x i - q i) ^ 2

lemma sqd_contDiff (q : Pt m) : ContDiff ℝ ∞ (sqd q) := by unfold sqd; fun_prop

lemma sqd_nonneg (q x : Pt m) : 0 ≤ sqd q x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma norm_sq_le_sqd (q x : Pt m) : ‖x - q‖ ^ 2 ≤ sqd q x := by
  have h1 : ‖x - q‖ ≤ √(sqd q x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => (x i - q i) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))
  calc ‖x - q‖ ^ 2 ≤ √(sqd q x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = _ := Real.sq_sqrt (sqd_nonneg q x)

lemma sqd_self (q : Pt m) : sqd q q = 0 := by simp [sqd]

lemma sqd_fderiv (q x v : Pt m) : fderiv ℝ (sqd q) x v = ∑ i, 2 * (x i - q i) * v i := by
  have h : HasFDerivAt (sqd q) (∑ i, (2 * (x i - q i)) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i)) x := by
    unfold sqd
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have h1 : HasFDerivAt (fun x : Pt m => x i - q i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).hasFDerivAt.sub_const _
    simpa using h1.pow 2
  rw [h.fderiv]; simp

lemma abs_sqd_fderiv_le (q x v : Pt m) : |fderiv ℝ (sqd q) x v| ≤ 2 * m * ‖x - q‖ * ‖v‖ := by
  rw [sqd_fderiv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ i ∈ Finset.univ, |2 * (x i - q i) * v i| ≤ 2 * ‖x - q‖ * ‖v‖ := fun i _ => by
    rw [abs_mul, abs_mul, abs_two]
    have h1 : |x i - q i| ≤ ‖x - q‖ := norm_le_pi_norm (x - q) i
    have h2 : |v i| ≤ ‖v‖ := norm_le_pi_norm v i
    gcongr
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans (le_of_eq ?_)
  simp; ring

/-- The lens behind the surface `F = 0` at the point `q`. -/
def lens (F : Pt m → ℝ) (q : Pt m) (δ : ℝ) : Set (Pt m) := {x | 0 < F x ∧ F x + sqd q x < δ}

lemma lens_isOpen {F : Pt m → ℝ} (hF : Continuous F) (q : Pt m) (δ : ℝ) : IsOpen (lens F q δ) :=
  (isOpen_lt continuous_const hF).inter (isOpen_lt (hF.add (sqd_contDiff q).continuous) continuous_const)

lemma lens_sqd {F : Pt m → ℝ} {q x : Pt m} {δ : ℝ} (h : x ∈ lens F q δ) : sqd q x < δ := by
  have := h.1; have := h.2; linarith

/-! ## The profile -/

/-- A smooth function that is near `y` for `y > 0` and near `-k y` for `y < 0`. -/
def prof (k ε y : ℝ) : ℝ := (1 - k) / 2 * y + (k + 1) / 2 * √(y ^ 2 + ε ^ 2)
def prof' (k ε y : ℝ) : ℝ := (1 - k) / 2 + (k + 1) / 2 * (y / √(y ^ 2 + ε ^ 2))

lemma prof_hasDerivAt (k : ℝ) {ε : ℝ} (hε : 0 < ε) (y : ℝ) : HasDerivAt (prof k ε) (prof' k ε y) y := by
  have h0 : y ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + ε ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).add_const (ε ^ 2)
  have h2 := (h1.sqrt h0).const_mul ((k + 1) / 2)
  have h3 : HasDerivAt (prof k ε) _ y := ((hasDerivAt_id y).const_mul ((1 - k) / 2)).add h2
  convert h3 using 1
  have h4 : √(y ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  unfold prof'; field_simp

lemma prof_contDiff (k : ℝ) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (prof k ε) := by
  have h : ContDiff ℝ ∞ fun y : ℝ => √(y ^ 2 + ε ^ 2) := ContDiff.sqrt (by fun_prop) fun y => by positivity
  exact (contDiff_const.mul contDiff_id).add (contDiff_const.mul h)

lemma prof_continuous (k ε : ℝ) : Continuous (prof k ε) := by unfold prof; fun_prop

lemma abs_ratio_le (y ε : ℝ) : |y / √(y ^ 2 + ε ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq_eq_abs]
  exact div_le_one_of_le₀ (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])) (Real.sqrt_nonneg _)

lemma abs_prof'_le {k : ℝ} (hk : 1 ≤ k) (ε y : ℝ) : |prof' k ε y| ≤ 2 * k := by
  unfold prof'
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonpos (by linarith : (1 - k) / 2 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ (k + 1) / 2)]
  nlinarith [abs_ratio_le y ε, abs_nonneg (y / √(y ^ 2 + ε ^ 2))]

lemma prof_zero_pos (k : ℝ) {y : ℝ} (hy : 0 < y) : prof k 0 y = y := by
  unfold prof; rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hy.le]; ring
lemma prof_zero_neg (k : ℝ) {y : ℝ} (hy : y < 0) : prof k 0 y = -(k * y) := by
  unfold prof; rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg hy]; ring
lemma prof'_zero_pos (k : ℝ) {y : ℝ} (hy : 0 < y) : prof' k 0 y = 1 := by
  unfold prof'; rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hy.le, div_self hy.ne']; ring
lemma prof'_zero_neg (k : ℝ) {y : ℝ} (hy : y < 0) : prof' k 0 y = -k := by
  unfold prof'
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg hy, div_neg, div_self hy.ne]; ring

lemma tendsto_sqrt_eps (y : ℝ) :
    Tendsto (fun n : ℕ => √(y ^ 2 + (1 / ((n:ℝ) + 1)) ^ 2)) atTop (𝓝 √(y ^ 2 + 0 ^ 2)) :=
  ((Real.continuous_sqrt.comp (by fun_prop : Continuous fun ε : ℝ => y ^ 2 + ε ^ 2)).tendsto 0).comp
    tendsto_one_div_add_atTop_nhds_zero_nat

lemma tendsto_prof (k y : ℝ) : Tendsto (fun n : ℕ => prof k (1 / ((n:ℝ) + 1)) y) atTop (𝓝 (prof k 0 y)) :=
  tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_sqrt_eps y))

lemma tendsto_prof' (k : ℝ) {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun n : ℕ => prof' k (1 / ((n:ℝ) + 1)) y) atTop (𝓝 (prof' k 0 y)) :=
  tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.div (tendsto_sqrt_eps y)
    (Real.sqrt_pos.2 (by positivity)).ne'))

/-! ## The step function -/

/-- The derivative of `Real.smoothTransition`. -/
def stp (y : ℝ) : ℝ := deriv Real.smoothTransition y

lemma stp_hasDerivAt (y : ℝ) : HasDerivAt Real.smoothTransition (stp y) y :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) y).hasDerivAt

lemma stp_continuous : Continuous stp := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)

lemma stp_nonneg (y : ℝ) : 0 ≤ stp y := Real.smoothTransition.monotone.deriv_nonneg

lemma stp_of_nonpos {y : ℝ} (hy : y ≤ 0) : stp y = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun z => by
    rw [Real.smoothTransition.zero_of_nonpos hy]; exact Real.smoothTransition.nonneg z)

lemma stp_of_one_le {y : ℝ} (hy : 1 ≤ y) : stp y = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun z => by
    rw [Real.smoothTransition.one_of_one_le hy]; exact Real.smoothTransition.le_one z)

lemma stp_bdd : ∃ H, 0 ≤ H ∧ ∀ y, stp y ≤ H := by
  obtain ⟨H, hH⟩ := isCompact_Icc.exists_bound_of_continuousOn (stp_continuous.continuousOn (s := Set.Icc (0:ℝ) 1))
  refine ⟨max H 0, le_max_right _ _, fun y => ?_⟩
  rcases le_total y 0 with h | h
  · rw [stp_of_nonpos h]; exact le_max_right _ _
  · rcases le_total y 1 with h' | h'
    · exact ((le_abs_self _).trans (hH y ⟨h, h'⟩)).trans (le_max_left _ _)
    · rw [stp_of_one_le h']; exact le_max_right _ _

/-! ## One lens -/

/-- The cutoff function: near `1` in the lens, near `0` outside. -/
def cut (F : Pt m → ℝ) (q : Pt m) (δ k ε : ℝ) (x : Pt m) : ℝ :=
  Real.smoothTransition (k * (δ - sqd q x - prof k ε (F x)))

/-- Its derivative in the direction `v`. -/
def cut' (F : Pt m → ℝ) (q : Pt m) (δ k ε : ℝ) (x v : Pt m) : ℝ :=
  stp (k * (δ - sqd q x - prof k ε (F x))) * (k * (-fderiv ℝ (sqd q) x v - prof' k ε (F x) * fderiv ℝ F x v))

section cut
variable {F : Pt m → ℝ} (hF : ContDiff ℝ ∞ F) (q : Pt m) (δ k : ℝ)
include hF

lemma cut_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (cut F q δ k ε) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul
    ((contDiff_const.sub (sqd_contDiff q)).sub ((prof_contDiff k hε).comp hF)))

lemma cut_continuous (ε : ℝ) : Continuous (cut F q δ k ε) :=
  Real.smoothTransition.continuous.comp (continuous_const.mul
    ((continuous_const.sub (sqd_contDiff q).continuous).sub ((prof_continuous k ε).comp hF.continuous)))

lemma cut_fderiv {ε : ℝ} (hε : 0 < ε) (x v : Pt m) : fderiv ℝ (cut F q δ k ε) x v = cut' F q δ k ε x v := by
  have h1 : HasFDerivAt (sqd q) (fderiv ℝ (sqd q) x) x := ((sqd_contDiff q).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt F (fderiv ℝ F x) x := (hF.differentiable (by simp) x).hasFDerivAt
  have h3 := ((h1.const_sub δ).sub ((prof_hasDerivAt k hε (F x)).comp_hasFDerivAt x h2)).const_mul k
  have h4 := (stp_hasDerivAt (k * (δ - sqd q x - prof k ε (F x)))).comp_hasFDerivAt x h3
  have h5 : HasFDerivAt (cut F q δ k ε) _ x := h4
  rw [h5.fderiv]
  simp only [cut', _root_.smul_apply, _root_.sub_apply, _root_.neg_apply,
    smul_eq_mul]

end cut

lemma cut_mem (F : Pt m → ℝ) (q : Pt m) (δ k ε : ℝ) (x : Pt m) : 0 ≤ cut F q δ k ε x ∧ cut F q δ k ε x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma abs_one_sub_cut_le (F : Pt m → ℝ) (q : Pt m) (δ k ε : ℝ) (x : Pt m) : |1 - cut F q δ k ε x| ≤ 1 := by
  have h := cut_mem F q δ k ε x
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

/-- **The sign.** In the limit `ε = 0` the derivative of the cutoff function along `w` is nonpositive. -/
lemma cut'_nonpos {F : Pt m → ℝ} {q x v : Pt m} {δ k c : ℝ} (hk : 1 ≤ k) (hc0 : 0 ≤ c) (hc : 2 * m * √δ ≤ c)
    (hx : F x ≠ 0) (h1 : sqd q x < δ → F x < 0 → fderiv ℝ F x v ≤ -(c * ‖v‖))
    (h2 : sqd q x < δ → 0 < F x → c * ‖v‖ ≤ fderiv ℝ F x v) : cut' F q δ k 0 x v ≤ 0 := by
  have hk0 : 0 < k := by linarith
  unfold cut'
  by_cases hs : sqd q x < δ
  · refine mul_nonpos_of_nonneg_of_nonpos (stp_nonneg _) (mul_nonpos_of_nonneg_of_nonpos hk0.le ?_)
    have h3 : |fderiv ℝ (sqd q) x v| ≤ c * ‖v‖ := by
      refine (abs_sqd_fderiv_le q x v).trans (mul_le_mul_of_nonneg_right (le_trans ?_ hc) (norm_nonneg _))
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.le_sqrt_of_sq_le ?_
      exact (norm_sq_le_sqd q x).trans hs.le
    have h4 := (abs_le.1 h3).1
    have h5 : 0 ≤ c * ‖v‖ := by positivity
    rcases lt_or_gt_of_ne hx with h | h
    · rw [prof'_zero_neg k h]
      have := h1 hs h
      nlinarith
    · rw [prof'_zero_pos k h]
      have := h2 hs h
      linarith
  · have h3 : k * (δ - sqd q x - prof k 0 (F x)) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos hk0.le ?_
      have h4 : 0 ≤ prof k 0 (F x) := by
        rcases lt_or_gt_of_ne hx with h | h
        · rw [prof_zero_neg k h]; nlinarith
        · rw [prof_zero_pos k h]; exact h.le
      linarith [not_lt.1 hs]
    rw [stp_of_nonpos h3, zero_mul]

/-- The limit `k → ∞` of the cutoff function is the indicator function of the lens. -/
lemma tendsto_cut {F : Pt m → ℝ} {q x : Pt m} {δ : ℝ} (hx : F x ≠ 0) :
    Tendsto (fun n : ℕ => cut F q δ ((n:ℝ) + 1) 0 x) atTop (𝓝 ((lens F q δ).indicator (fun _ => 1) x)) := by
  have hn : ∀ n : ℕ, (0:ℝ) < (n:ℝ) + 1 := fun n => by positivity
  have hs := sqd_nonneg q x
  rcases lt_or_gt_of_ne hx with h | h
  · have h1 : x ∉ lens F q δ := fun h' => (h'.1.trans h).false
    rw [Set.indicator_of_notMem h1]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (δ / (-F x))
    filter_upwards [eventually_ge_atTop N] with n hn'
    have h2 : (N:ℝ) ≤ n := by exact_mod_cast hn'
    rw [div_lt_iff₀ (by linarith)] at hN
    symm
    refine Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hn n).le ?_)
    rw [prof_zero_neg _ h]
    nlinarith
  · by_cases h1 : F x + sqd q x < δ
    · rw [Set.indicator_of_mem (show x ∈ lens F q δ from ⟨h, h1⟩)]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (δ - sqd q x - F x))
      filter_upwards [eventually_ge_atTop N] with n hn'
      have h2 : (N:ℝ) ≤ n := by exact_mod_cast hn'
      rw [div_lt_iff₀ (by linarith)] at hN
      symm
      refine Real.smoothTransition.one_of_one_le ?_
      rw [prof_zero_pos _ h]
      nlinarith
    · rw [Set.indicator_of_notMem (show x ∉ lens F q δ from fun h' => h1 h'.2)]
      refine tendsto_const_nhds.congr fun n => ?_
      symm
      refine Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hn n).le ?_)
      rw [prof_zero_pos _ h]
      linarith [not_lt.1 h1]

/-- The analytic core: `w₀` is integrable, `φ ≥ 0` a test function. -/
lemma lens_core {F φ : Pt m → ℝ} {q : Pt m} {δ c : ℝ} {w₀ : Pt m → Pt m} (hF : ContDiff ℝ ∞ F)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x) (hw : Integrable w₀)
    (hoff : ∀ x, x ∉ tsupport φ → w₀ x = 0) (hc0 : 0 ≤ c) (hc : 2 * m * √δ ≤ c)
    (hnull : ∀ᵐ x, w₀ x ≠ 0 → sqd q x < δ → F x ≠ 0)
    (h1 : ∀ᵐ x, sqd q x < δ → F x < 0 → fderiv ℝ F x (w₀ x) ≤ -(c * ‖w₀ x‖))
    (h2 : ∀ᵐ x, sqd q x < δ → 0 < F x → c * ‖w₀ x‖ ≤ fderiv ℝ F x (w₀ x))
    (key : ∀ χ : Pt m → ℝ, ContDiff ℝ ∞ χ → (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      ∫ x, fderiv ℝ (fun y => φ y * (1 - χ y)) x (w₀ x) ≤ 0) :
    ∫ x, fderiv ℝ φ x ((lens F q δ)ᶜ.indicator w₀ x) ≤ 0 := by
  obtain ⟨H, hH0, hH⟩ := stp_bdd
  have hK : IsCompact (tsupport φ) := hφc
  have hDφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hDF : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hDP : Continuous (fderiv ℝ (sqd q)) := (sqd_contDiff q).continuous_fderiv (by simp)
  obtain ⟨Cφ, hCφ⟩ := hK.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨CD, hCD⟩ := hK.exists_bound_of_continuousOn hDφ.continuousOn
  obtain ⟨CF, hCF⟩ := hK.exists_bound_of_continuousOn hDF.continuousOn
  obtain ⟨CP, hCP⟩ := hK.exists_bound_of_continuousOn hDP.continuousOn
  have meas : ∀ A : Pt m → (Pt m →L[ℝ] ℝ), Continuous A → AEStronglyMeasurable (fun x => A x (w₀ x)) volume :=
    fun A hA => (ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂ hw.1 hA.aestronglyMeasurable
  have hDw : ∀ x, |fderiv ℝ φ x (w₀ x)| ≤ CD * ‖w₀ x‖ := fun x => by
    by_cases hx : x ∈ tsupport φ
    · exact ((fderiv ℝ φ x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hCD x hx) (norm_nonneg _))
    · rw [hoff x hx]; simp
  have hbd : Integrable fun x => CD * ‖w₀ x‖ := hw.norm.const_mul _
  -- the two integrands
  set I₁ : ℝ → ℝ → Pt m → ℝ := fun k ε x => (1 - cut F q δ k ε x) * fderiv ℝ φ x (w₀ x) with hI₁
  set I₂ : ℝ → ℝ → Pt m → ℝ := fun k ε x => φ x * cut' F q δ k ε x (w₀ x) with hI₂
  have mI₁ : ∀ k ε, AEStronglyMeasurable (I₁ k ε) volume := fun k ε =>
    ((continuous_const.sub (cut_continuous hF q δ k ε)).aestronglyMeasurable).mul (meas _ hDφ)
  have bI₁ : ∀ k ε x, ‖I₁ k ε x‖ ≤ CD * ‖w₀ x‖ := fun k ε x => by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_one_sub_cut_le _ _ _ _ _ _)).trans (hDw x)
  have iI₁ : ∀ k ε, Integrable (I₁ k ε) := fun k ε => hbd.mono' (mI₁ k ε) (Eventually.of_forall (bI₁ k ε))
  have mI₂ : ∀ k ε, 0 < ε → AEStronglyMeasurable (I₂ k ε) volume := fun k ε hε => by
    have h3 : (fun x => φ x * fderiv ℝ (cut F q δ k ε) x (w₀ x)) = I₂ k ε := by
      ext x; rw [cut_fderiv hF q δ k hε]
    rw [← h3]
    exact hφ.continuous.aestronglyMeasurable.mul
      (meas _ ((cut_contDiff hF q δ k hε).continuous_fderiv (by simp)))
  have bI₂ : ∀ k, 1 ≤ k → ∀ ε x, ‖I₂ k ε x‖ ≤ Cφ * (H * (k * (CP + 2 * k * CF))) * ‖w₀ x‖ := fun k hk ε x => by
    by_cases hx : x ∈ tsupport φ
    · have a1 : |φ x| ≤ Cφ := hCφ x hx
      have a2 : |fderiv ℝ (sqd q) x (w₀ x)| ≤ CP * ‖w₀ x‖ :=
        ((fderiv ℝ (sqd q) x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hCP x hx) (norm_nonneg _))
      have a3 : |fderiv ℝ F x (w₀ x)| ≤ CF * ‖w₀ x‖ :=
        ((fderiv ℝ F x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hCF x hx) (norm_nonneg _))
      have a4 : |-fderiv ℝ (sqd q) x (w₀ x) - prof' k ε (F x) * fderiv ℝ F x (w₀ x)|
          ≤ CP * ‖w₀ x‖ + 2 * k * (CF * ‖w₀ x‖) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, abs_mul]
        have h5 := abs_prof'_le hk ε (F x)
        gcongr
      have a5 : |cut' F q δ k ε x (w₀ x)| ≤ H * (k * (CP * ‖w₀ x‖ + 2 * k * (CF * ‖w₀ x‖))) := by
        unfold cut'
        rw [abs_mul, abs_mul, abs_of_nonneg (stp_nonneg _), abs_of_nonneg (by linarith : 0 ≤ k)]
        have := hH (k * (δ - sqd q x - prof k ε (F x)))
        gcongr
      have hCφ0 : 0 ≤ Cφ := (abs_nonneg _).trans a1
      simp only [hI₂, Real.norm_eq_abs, abs_mul]
      calc |φ x| * |cut' F q δ k ε x (w₀ x)| ≤ Cφ * (H * (k * (CP * ‖w₀ x‖ + 2 * k * (CF * ‖w₀ x‖)))) := by gcongr
        _ = _ := by ring
    · simp only [hI₂, image_eq_zero_of_notMem_tsupport hx, hoff x hx]; simp
  have iI₂ : ∀ k, 1 ≤ k → ∀ ε, 0 < ε → Integrable (I₂ k ε) := fun k hk ε hε =>
    (hw.norm.const_mul _).mono' (mI₂ k ε hε) (Eventually.of_forall (bI₂ k hk ε))
  -- the inequality for `ε > 0`
  have step : ∀ k, 1 ≤ k → ∀ ε, 0 < ε → ∫ x, I₁ k ε x ≤ ∫ x, I₂ k ε x := fun k hk ε hε => by
    have h3 := key (cut F q δ k ε) (cut_contDiff hF q δ k hε) (cut_mem F q δ k ε)
    have h4 : ∀ x, fderiv ℝ (fun y => φ y * (1 - cut F q δ k ε y)) x (w₀ x) = I₁ k ε x - I₂ k ε x := fun x => by
      have a1 := (hφ.differentiable (by simp) x).hasFDerivAt
      have a2 := ((cut_contDiff hF q δ k hε).differentiable (by simp) x).hasFDerivAt
      have a3 := a1.mul (a2.const_sub 1)
      have a4 : HasFDerivAt (fun y => φ y * (1 - cut F q δ k ε y)) _ x := a3
      rw [a4.fderiv]
      simp only [hI₁, hI₂, ← cut_fderiv hF q δ k hε]
      simp; ring
    simp only [h4] at h3
    rw [integral_sub (iI₁ k ε) (iI₂ k hk ε hε)] at h3
    linarith
  have hne : ∀ᵐ x, w₀ x = 0 ∨ δ ≤ sqd q x ∨ F x ≠ 0 := by
    filter_upwards [hnull] with x hx
    by_cases a : w₀ x = 0
    · exact Or.inl a
    · by_cases b : sqd q x < δ
      · exact Or.inr (Or.inr (hx a b))
      · exact Or.inr (Or.inl (not_lt.1 b))
  have hεn : ∀ n : ℕ, (0:ℝ) < 1 / ((n:ℝ) + 1) := fun n => by positivity
  -- `ε → 0`
  have step2 : ∀ k, 1 ≤ k → ∫ x, I₁ k 0 x ≤ 0 := fun k hk => by
    have t1 : Tendsto (fun n : ℕ => ∫ x, I₁ k (1 / ((n:ℝ) + 1)) x) atTop (𝓝 (∫ x, I₁ k 0 x)) := by
      refine tendsto_integral_of_dominated_convergence _ (fun n => mI₁ k _) hbd
        (fun n => Eventually.of_forall (bI₁ k _)) (Eventually.of_forall fun x => ?_)
      refine Tendsto.mul (tendsto_const_nhds.sub ?_) tendsto_const_nhds
      exact (Real.smoothTransition.continuous.tendsto _).comp
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_prof k (F x))))
    have t2 : Tendsto (fun n : ℕ => ∫ x, I₂ k (1 / ((n:ℝ) + 1)) x) atTop (𝓝 (∫ x, min (I₂ k 0 x) 0)) := by
      refine tendsto_integral_of_dominated_convergence _ (fun n => mI₂ k _ (hεn n))
        (hw.norm.const_mul (Cφ * (H * (k * (CP + 2 * k * CF))))) (fun n => Eventually.of_forall (bI₂ k hk _)) ?_
      filter_upwards [hne, h1, h2] with x hx h1x h2x
      have harg : ∀ y, Tendsto (fun n : ℕ => stp (k * (δ - sqd q x - prof k (1 / ((n:ℝ) + 1)) y))) atTop
          (𝓝 (stp (k * (δ - sqd q x - prof k 0 y)))) := fun y => (stp_continuous.tendsto _).comp
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_prof k y)))
      by_cases hF0 : F x = 0
      · have h0 : ∀ ε, 0 ≤ ε → I₂ k ε x = 0 := fun ε hε => by
          rcases hx with h | h | h
          · simp [hI₂, cut', h]
          · have h5 : k * (δ - sqd q x - prof k ε (F x)) ≤ 0 := by
              refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
              have : 0 ≤ prof k ε (F x) := by
                rw [hF0]; unfold prof
                rw [mul_zero, zero_add]
                exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
              linarith
            simp [hI₂, cut', stp_of_nonpos h5]
          · exact absurd hF0 h
        rw [h0 0 le_rfl, min_self]
        exact tendsto_const_nhds.congr fun n => (h0 _ (hεn n).le).symm
      · have hs : I₂ k 0 x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hφ0 x) (cut'_nonpos hk hc0 hc hF0 h1x h2x)
        rw [min_eq_left hs]
        refine tendsto_const_nhds.mul ((harg (F x)).mul (tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_)))
        exact (tendsto_prof' k hF0).mul tendsto_const_nhds
    have h3 := le_of_tendsto_of_tendsto' t1 t2 fun n => step k hk _ (hεn n)
    exact h3.trans (integral_nonpos fun x => min_le_right _ _)
  -- `k → ∞`
  have t3 : Tendsto (fun n : ℕ => ∫ x, I₁ ((n:ℝ) + 1) 0 x) atTop
      (𝓝 (∫ x, fderiv ℝ φ x ((lens F q δ)ᶜ.indicator w₀ x))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => mI₁ _ _) hbd
      (fun n => Eventually.of_forall (bI₁ _ _)) ?_
    filter_upwards [hne] with x hx
    have hind : fderiv ℝ φ x ((lens F q δ)ᶜ.indicator w₀ x)
        = (1 - (lens F q δ).indicator (fun _ => (1:ℝ)) x) * fderiv ℝ φ x (w₀ x) := by
      by_cases h : x ∈ lens F q δ
      · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (by simpa using h)]; simp
      · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (by simpa using h)]; simp
    rw [hind]
    by_cases hF0 : F x = 0
    · rcases hx with h | h | h
      · simp [hI₁, h]
      · have h5 : ∀ n : ℕ, cut F q δ ((n:ℝ) + 1) 0 x = 0 := fun n => by
          refine Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
          have : prof ((n:ℝ) + 1) 0 (F x) = 0 := by rw [hF0]; simp [prof]
          rw [this]; linarith
        have h6 : x ∉ lens F q δ := fun h' => by have := h'.1; rw [hF0] at this; exact lt_irrefl _ this
        simp only [hI₁, h5, Set.indicator_of_notMem h6]
        exact tendsto_const_nhds
      · exact absurd hF0 h
    · exact (tendsto_const_nhds.sub (tendsto_cut hF0)).mul tendsto_const_nhds
  exact le_of_tendsto' t3 fun n => step2 _ (by have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith)

/-- **One lens.** `w` has nonnegative divergence on `M`; near `q`, ahead of the surface `F = 0`, `w` points away from
it, `dF(w) ≤ -c|w|`, and behind the surface also away from it, `dF(w) ≥ c|w|`. The number `δ` is so small that
`2m√δ ≤ c`. If `w` is replaced by `0` in the lens, the divergence remains nonnegative. -/
theorem lens_remove {M : Set (Pt m)} {w : Pt m → Pt m} (hw : WeakDivNonneg M w) {F : Pt m → ℝ} (hF : ContDiff ℝ ∞ F)
    {q : Pt m} {δ c : ℝ} (hc0 : 0 ≤ c) (hc : 2 * m * √δ ≤ c)
    (hnull : ∀ᵐ x, x ∈ M → sqd q x < δ → F x ≠ 0)
    (h1 : ∀ᵐ x, x ∈ M → sqd q x < δ → F x < 0 → fderiv ℝ F x (w x) ≤ -(c * ‖w x‖))
    (h2 : ∀ᵐ x, x ∈ M → sqd q x < δ → 0 < F x → c * ‖w x‖ ≤ fderiv ℝ F x (w x)) :
    WeakDivNonneg M ((lens F q δ)ᶜ.indicator w) := by
  have hO := lens_isOpen hF.continuous q δ
  refine ⟨fun x hx => ?_, fun φ hφ hφ0 => ?_⟩
  · obtain ⟨t, ht, h3⟩ := hw.locInt x hx
    exact ⟨t, ht, h3.indicator hO.measurableSet.compl⟩
  obtain ⟨φ1, φ2, φ3⟩ := hφ
  have hK : IsCompact (tsupport φ) := φ2
  set w₀ := (tsupport φ).indicator w with hw₀
  have hi : Integrable w₀ := (hw.locInt.integrableOn_compact_subset φ3 hK).integrable_indicator hK.measurableSet
  have hD : ∀ ψ : Pt m → ℝ, tsupport ψ ⊆ tsupport φ → ∀ x v, fderiv ℝ ψ x ((tsupport φ).indicator v x)
      = fderiv ℝ ψ x (v x) := fun ψ hψ x v => by
    by_cases hx : x ∈ tsupport φ
    · rw [Set.indicator_of_mem hx]
    · have h3 : fderiv ℝ ψ x = 0 := by
        have h4 : x ∉ tsupport (fderiv ℝ ψ) := fun h => hx (hψ (tsupport_fderiv_subset ℝ h))
        exact image_eq_zero_of_notMem_tsupport h4
      rw [h3]; simp
  have h4 := lens_core (q := q) (δ := δ) (c := c) (w₀ := w₀) hF φ1 φ2 hφ0 hi
    (fun x hx => Set.indicator_of_notMem hx _) hc0 hc ?_ ?_ ?_ ?_
  · refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))) h4
    have h5 : (lens F q δ)ᶜ.indicator w₀ x = (tsupport φ).indicator ((lens F q δ)ᶜ.indicator w) x := by
      rw [hw₀, Set.indicator_indicator, Set.indicator_indicator, Set.inter_comm]
    simp only [h5]
    exact (hD φ subset_rfl x _).symm
  · filter_upwards [hnull] with x hx h5 h6
    refine hx (φ3 ?_) h6
    by_contra h7; exact h5 (Set.indicator_of_notMem h7 _)
  · filter_upwards [h1] with x hx h5 h6
    by_cases h7 : x ∈ tsupport φ
    · rw [hw₀, Set.indicator_of_mem h7]; exact hx (φ3 h7) h5 h6
    · rw [hw₀, Set.indicator_of_notMem h7]; simp
  · filter_upwards [h2] with x hx h5 h6
    by_cases h7 : x ∈ tsupport φ
    · rw [hw₀, Set.indicator_of_mem h7]; exact hx (φ3 h7) h5 h6
    · rw [hw₀, Set.indicator_of_notMem h7]; simp
  · intro χ hχ hχ01
    have hs : tsupport (fun y => φ y * (1 - χ y)) ⊆ tsupport φ := closure_mono fun x hx h => hx (by simp [h])
    have h5 := hw.le (fun y => φ y * (1 - χ y))
      ⟨φ1.mul (contDiff_const.sub hχ), φ2.mul_right, hs.trans φ3⟩
      fun x => mul_nonneg (hφ0 x) (by linarith [(hχ01 x).2])
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))) h5
    exact hD _ hs x w

/-! ## Many lenses -/

/-- **Countably many lenses.** The balls `|x - q_j|² < δ_j` are disjoint, and every lens satisfies the assumptions of
`lens_remove`. Then `w` can be replaced by `0` in any subfamily of the lenses. -/
theorem lens_family {M : Set (Pt m)} {w : Pt m → Pt m} (hw : WeakDivNonneg M w) {F : Pt m → ℝ} (hF : ContDiff ℝ ∞ F)
    {q : ℕ → Pt m} {δ : ℕ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ j, 2 * m * √(δ j) ≤ c)
    (hdis : ∀ i j, i ≠ j → ∀ x, sqd (q i) x < δ i → ¬sqd (q j) x < δ j)
    (hnull : ∀ᵐ x, x ∈ M → (∃ j, sqd (q j) x < δ j) → F x ≠ 0)
    (h1 : ∀ᵐ x, x ∈ M → (∃ j, sqd (q j) x < δ j) → F x < 0 → fderiv ℝ F x (w x) ≤ -(c * ‖w x‖))
    (h2 : ∀ᵐ x, x ∈ M → (∃ j, sqd (q j) x < δ j) → 0 < F x → c * ‖w x‖ ≤ fderiv ℝ F x (w x)) (A : Set ℕ) :
    WeakDivNonneg M ((⋃ j ∈ A, lens F (q j) (δ j))ᶜ.indicator w) := by
  have hO : ∀ A : Set ℕ, IsOpen (⋃ j ∈ A, lens F (q j) (δ j)) := fun A =>
    isOpen_biUnion fun j _ => lens_isOpen hF.continuous _ _
  -- finitely many
  have hfin : ∀ S : Finset ℕ, WeakDivNonneg M ((⋃ j ∈ (S : Set ℕ), lens F (q j) (δ j))ᶜ.indicator w) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hw
    | insert i S hi ih =>
      have hval : ∀ x, sqd (q i) x < δ i → (⋃ j ∈ (S : Set ℕ), lens F (q j) (δ j))ᶜ.indicator w x = w x := fun x hx => by
        refine Set.indicator_of_mem ?_ _
        simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        intro j hj hxj
        exact hdis i j (fun h => hi (by rw [h]; exact_mod_cast hj)) x hx (lens_sqd hxj)
      have h3 := lens_remove ih hF (q := q i) (δ := δ i) hc0 (hc i)
        (by filter_upwards [hnull] with x hx a b using hx a ⟨i, b⟩)
        (by filter_upwards [h1] with x hx a b e; rw [hval x b]; exact hx a ⟨i, b⟩ e)
        (by filter_upwards [h2] with x hx a b e; rw [hval x b]; exact hx a ⟨i, b⟩ e)
      have h4 : (⋃ j ∈ ((insert i S : Finset ℕ) : Set ℕ), lens F (q j) (δ j))ᶜ
          = (lens F (q i) (δ i))ᶜ ∩ (⋃ j ∈ (S : Set ℕ), lens F (q j) (δ j))ᶜ := by
        rw [Finset.coe_insert, Set.biUnion_insert, Set.compl_union]
      rw [h4, ← Set.indicator_indicator]
      exact h3
  refine ⟨fun x hx => ?_, fun φ hφ hφ0 => ?_⟩
  · obtain ⟨t, ht, h3⟩ := hw.locInt x hx
    exact ⟨t, ht, h3.indicator (hO A).measurableSet.compl⟩
  classical
  have hK : IsCompact (tsupport φ) := hφ.2.1
  have hsupp : ∀ (v : Pt m → Pt m) x, fderiv ℝ φ x ((tsupport φ).indicator v x) = fderiv ℝ φ x (v x) := fun v x => by
    by_cases hx : x ∈ tsupport φ
    · rw [Set.indicator_of_mem hx]
    · have h3 : fderiv ℝ φ x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_fderiv_subset ℝ h))
      rw [h3]; simp
  have hDφ : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
  obtain ⟨CD, hCD⟩ := hK.exists_bound_of_continuousOn hDφ.continuousOn
  have hwi : Integrable ((tsupport φ).indicator w) :=
    (hw.locInt.integrableOn_compact_subset hφ.2.2 hK).integrable_indicator hK.measurableSet
  let S : ℕ → Finset ℕ := fun n => (Finset.range n).filter (· ∈ A)
  set W : Set (Pt m) → Pt m → ℝ := fun U x => fderiv ℝ φ x (Uᶜ.indicator w x) with hW
  have hWm : ∀ U, IsOpen U → AEStronglyMeasurable (W U) volume := fun U hU => by
    have h3 : W U = fun x => fderiv ℝ φ x (Uᶜ.indicator ((tsupport φ).indicator w) x) := by
      ext x
      simp only [hW]
      rw [← hsupp (Uᶜ.indicator w) x, Set.indicator_indicator, Set.indicator_indicator, Set.inter_comm]
    rw [h3]
    exact (ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂
      (hwi.1.indicator hU.measurableSet.compl) hDφ.aestronglyMeasurable
  have hWb : ∀ U x, ‖W U x‖ ≤ CD * ‖(tsupport φ).indicator w x‖ := fun U x => by
    by_cases hx : x ∈ tsupport φ
    · rw [Set.indicator_of_mem hx]
      refine ((fderiv ℝ φ x).le_opNorm _).trans ?_
      have h3 : ‖Uᶜ.indicator w x‖ ≤ ‖w x‖ := norm_indicator_le_norm_self _ _
      have h4 := hCD x hx
      have h5 : 0 ≤ CD := (norm_nonneg _).trans h4
      gcongr
    · simp only [hW, ← hsupp (Uᶜ.indicator w) x, Set.indicator_of_notMem hx]; simp
  have hlim : Tendsto (fun n => ∫ x, W (⋃ j ∈ ((S n : Finset ℕ) : Set ℕ), lens F (q j) (δ j)) x) atTop
      (𝓝 (∫ x, W (⋃ j ∈ A, lens F (q j) (δ j)) x)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => hWm _ (hO _)) (hwi.norm.const_mul CD)
      (fun n => Eventually.of_forall (hWb _)) (Eventually.of_forall fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : x ∈ ⋃ j ∈ A, lens F (q j) (δ j)
    · obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx
      filter_upwards [eventually_gt_atTop j] with n hn
      have h3 : x ∈ ⋃ j ∈ ((S n : Finset ℕ) : Set ℕ), lens F (q j) (δ j) :=
        Set.mem_iUnion₂.2 ⟨j, by simp [S, hn, hj], hxj⟩
      simp only [hW]
      rw [Set.indicator_of_notMem (by simpa using hx), Set.indicator_of_notMem (by simpa using h3)]
    · refine Eventually.of_forall fun n => ?_
      have h3 : x ∉ ⋃ j ∈ ((S n : Finset ℕ) : Set ℕ), lens F (q j) (δ j) := fun h => by
        obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 h
        exact hx (Set.mem_iUnion₂.2 ⟨j, by simp [S] at hj; exact hj.2, hxj⟩)
      simp only [hW]
      rw [Set.indicator_of_mem (Set.mem_compl hx), Set.indicator_of_mem (Set.mem_compl h3)]
  exact le_of_tendsto' hlim fun n => (hfin (S n)).le φ hφ hφ0

end Shock
end Flexibility
