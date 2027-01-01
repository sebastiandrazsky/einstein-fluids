import Flex.RadShockStatement

/-!
# Entropy flux through the two walls of a wedge

`wedgeFlux : WedgeFlux` (Package 3a of `RadShockStatement.lean`). `S` has nonnegative divergence, `Sb` is a `C¹` field, equal to `S`
and divergence-free behind the surface `F = 0`. Then `(1-θ) Sb` in the wedge `{0 < F < h}` and `S` elsewhere has nonnegative
divergence, if `S - (1-θ) Sb` points away from the wedge ahead of `F = 0` and `Sb` leaves the wedge through `F = h`.

The proof is that of `lens_core` in `ShockFlux.lean`, with a general function `h` and with the term that contains the divergence of
`Sb` ahead of the surface; this term vanishes in the limit `k → ∞`, where the cut-off function becomes the indicator function of the
wedge. Nothing is assumed about the edge `F = h = 0`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
open Exact Shock Loc

/-! ## The cut-off function -/

section cut
variable {m : ℕ}

/-- The wedge `{0 < F < h}`. -/
def wdg (F h : Pt m → ℝ) : Set (Pt m) := {x | 0 < F x ∧ F x < h x}

/-- The cut-off function: near `1` in the wedge, near `0` outside. -/
def wcut (F h : Pt m → ℝ) (k ε : ℝ) (x : Pt m) : ℝ := Real.smoothTransition (k * (h x - prof k ε (F x)))

/-- Its derivative in the direction `v`. -/
def wcut' (F h : Pt m → ℝ) (k ε : ℝ) (x v : Pt m) : ℝ :=
  stp (k * (h x - prof k ε (F x))) * (k * (fderiv ℝ h x v - prof' k ε (F x) * fderiv ℝ F x v))

variable {F h : Pt m → ℝ}

lemma wdg_isOpen (hF : Continuous F) (hh : Continuous h) : IsOpen (wdg F h) :=
  (isOpen_lt continuous_const hF).inter (isOpen_lt hF hh)

lemma wcut_contDiff (hF : ContDiff ℝ ∞ F) (hh : ContDiff ℝ ∞ h) (k : ℝ) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (wcut F h k ε) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (hh.sub ((prof_contDiff k hε).comp hF)))

lemma wcut_continuous (hF : ContDiff ℝ ∞ F) (hh : ContDiff ℝ ∞ h) (k ε : ℝ) : Continuous (wcut F h k ε) :=
  Real.smoothTransition.continuous.comp (continuous_const.mul
    (hh.continuous.sub ((prof_continuous k ε).comp hF.continuous)))

lemma wcut_fderiv (hF : ContDiff ℝ ∞ F) (hh : ContDiff ℝ ∞ h) (k : ℝ) {ε : ℝ} (hε : 0 < ε) (x v : Pt m) :
    fderiv ℝ (wcut F h k ε) x v = wcut' F h k ε x v := by
  have h1 : HasFDerivAt h (fderiv ℝ h x) x := (hh.differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt F (fderiv ℝ F x) x := (hF.differentiable (by simp) x).hasFDerivAt
  have h3 := (h1.sub ((prof_hasDerivAt k hε (F x)).comp_hasFDerivAt x h2)).const_mul k
  have h4 := (stp_hasDerivAt (k * (h x - prof k ε (F x)))).comp_hasFDerivAt x h3
  have h5 : HasFDerivAt (wcut F h k ε) _ x := h4
  rw [h5.fderiv]
  simp only [wcut', _root_.smul_apply, _root_.sub_apply, smul_eq_mul]

lemma wcut_mem (F h : Pt m → ℝ) (k ε : ℝ) (x : Pt m) : 0 ≤ wcut F h k ε x ∧ wcut F h k ε x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- **The sign.** In the limit `ε = 0` the derivative of the cut-off function along `v` is nonpositive. -/
lemma wcut'_nonpos {x v : Pt m} {k c C : ℝ} (hk : 1 ≤ k) (hkc : C ≤ k * c) (hx : F x ≠ 0)
    (h0 : |fderiv ℝ h x v| ≤ C * ‖v‖) (h1 : F x < 0 → fderiv ℝ F x v ≤ -(c * ‖v‖))
    (h2 : 0 < F x → fderiv ℝ h x v ≤ fderiv ℝ F x v) : wcut' F h k 0 x v ≤ 0 := by
  have hk0 : 0 < k := by linarith
  refine mul_nonpos_of_nonneg_of_nonpos (stp_nonneg _) (mul_nonpos_of_nonneg_of_nonpos hk0.le ?_)
  have h4 := (abs_le.1 h0).2
  rcases lt_or_gt_of_ne hx with h | h
  · rw [prof'_zero_neg k h]
    have h5 := mul_le_mul_of_nonneg_left (h1 h) hk0.le
    have h6 : C * ‖v‖ ≤ k * c * ‖v‖ := mul_le_mul_of_nonneg_right hkc (norm_nonneg _)
    linarith
  · rw [prof'_zero_pos k h]
    have := h2 h
    linarith

/-- The limit `k → ∞` of the cut-off function is the indicator function of the wedge. -/
lemma tendsto_wcut {x : Pt m} (hx : F x ≠ 0) :
    Tendsto (fun n : ℕ => wcut F h ((n:ℝ) + 1) 0 x) atTop (𝓝 ((wdg F h).indicator (fun _ => 1) x)) := by
  have hn : ∀ n : ℕ, (0:ℝ) < (n:ℝ) + 1 := fun n => by positivity
  rcases lt_or_gt_of_ne hx with hF | hF
  · rw [Set.indicator_of_notMem (show x ∉ wdg F h from fun h' => (h'.1.trans hF).false)]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (h x / (-F x))
    filter_upwards [eventually_ge_atTop N] with n hn'
    have h2 : (N:ℝ) ≤ n := by exact_mod_cast hn'
    rw [div_lt_iff₀ (by linarith)] at hN
    symm
    refine Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hn n).le ?_)
    rw [prof_zero_neg _ hF]
    nlinarith
  · by_cases h1 : F x < h x
    · rw [Set.indicator_of_mem (show x ∈ wdg F h from ⟨hF, h1⟩)]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (h x - F x))
      filter_upwards [eventually_ge_atTop N] with n hn'
      have h2 : (N:ℝ) ≤ n := by exact_mod_cast hn'
      rw [div_lt_iff₀ (by linarith)] at hN
      symm
      refine Real.smoothTransition.one_of_one_le ?_
      rw [prof_zero_pos _ hF]
      nlinarith
    · rw [Set.indicator_of_notMem (show x ∉ wdg F h from fun h' => h1 h'.2)]
      refine tendsto_const_nhds.congr fun n => ?_
      symm
      refine Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hn n).le ?_)
      rw [prof_zero_pos _ hF]
      linarith [not_lt.1 h1]

/-! ## The limits `ε → 0`, `k → ∞` -/

/-- The analytic core. `w₀` is the difference of the two fields, `a` and `b` are the two integrands. -/
lemma wedge_core {φ : Pt m → ℝ} {c C : ℝ} {w₀ : Pt m → Pt m} {a b : Pt m → ℝ} (hF : ContDiff ℝ ∞ F) (hh : ContDiff ℝ ∞ h)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x) (hw : Integrable w₀)
    (hoff : ∀ x, x ∉ tsupport φ → w₀ x = 0) (ha : Integrable a) (hb : Integrable b)
    (hboff : ∀ x, x ∉ tsupport φ → b x = 0) (hc : 0 < c) (hnull : ∀ᵐ x, x ∈ tsupport φ → F x ≠ 0)
    (h0 : ∀ x, |fderiv ℝ h x (w₀ x)| ≤ C * ‖w₀ x‖) (h1 : ∀ x, F x < 0 → fderiv ℝ F x (w₀ x) ≤ -(c * ‖w₀ x‖))
    (h2 : ∀ x, 0 < F x → fderiv ℝ h x (w₀ x) ≤ fderiv ℝ F x (w₀ x))
    (key : ∀ χ : Pt m → ℝ, ContDiff ℝ ∞ χ → (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      ∫ x, (a x - χ x * b x) ≤ ∫ x, φ x * fderiv ℝ χ x (w₀ x)) :
    ∫ x, (a x - (wdg F h).indicator b x) ≤ 0 := by
  obtain ⟨H, hH0, hH⟩ := stp_bdd
  have hK : IsCompact (tsupport φ) := hφc
  have hDF : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hDP : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  obtain ⟨Cφ, hCφ⟩ := hK.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨CF, hCF⟩ := hK.exists_bound_of_continuousOn hDF.continuousOn
  obtain ⟨CP, hCP⟩ := hK.exists_bound_of_continuousOn hDP.continuousOn
  have meas : ∀ A : Pt m → (Pt m →L[ℝ] ℝ), Continuous A → AEStronglyMeasurable (fun x => A x (w₀ x)) volume :=
    fun A hA => (ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂ hw.1 hA.aestronglyMeasurable
  have hbd : Integrable fun x => |a x| + |b x| := ha.abs.add hb.abs
  set I₁ : ℝ → ℝ → Pt m → ℝ := fun k ε x => a x - wcut F h k ε x * b x with hI₁
  set I₂ : ℝ → ℝ → Pt m → ℝ := fun k ε x => φ x * wcut' F h k ε x (w₀ x) with hI₂
  have mI₁ : ∀ k ε, AEStronglyMeasurable (I₁ k ε) volume := fun k ε =>
    ha.1.sub ((wcut_continuous hF hh k ε).aestronglyMeasurable.mul hb.1)
  have bI₁ : ∀ k ε x, ‖I₁ k ε x‖ ≤ |a x| + |b x| := fun k ε x => by
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    have h3 := wcut_mem F h k ε x
    rw [abs_mul, abs_of_nonneg h3.1]
    exact mul_le_of_le_one_left (abs_nonneg _) h3.2
  have mI₂ : ∀ k ε, 0 < ε → AEStronglyMeasurable (I₂ k ε) volume := fun k ε hε => by
    have h3 : (fun x => φ x * fderiv ℝ (wcut F h k ε) x (w₀ x)) = I₂ k ε := by
      ext x; rw [wcut_fderiv hF hh k hε]
    rw [← h3]
    exact hφ.continuous.aestronglyMeasurable.mul (meas _ ((wcut_contDiff hF hh k hε).continuous_fderiv (by simp)))
  have bI₂ : ∀ k, 1 ≤ k → ∀ ε x, ‖I₂ k ε x‖ ≤ Cφ * (H * (k * (CP + 2 * k * CF))) * ‖w₀ x‖ := fun k hk ε x => by
    by_cases hx : x ∈ tsupport φ
    · have a1 : |φ x| ≤ Cφ := hCφ x hx
      have a2 : |fderiv ℝ h x (w₀ x)| ≤ CP * ‖w₀ x‖ :=
        ((fderiv ℝ h x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hCP x hx) (norm_nonneg _))
      have a3 : |fderiv ℝ F x (w₀ x)| ≤ CF * ‖w₀ x‖ :=
        ((fderiv ℝ F x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hCF x hx) (norm_nonneg _))
      have a4 : |fderiv ℝ h x (w₀ x) - prof' k ε (F x) * fderiv ℝ F x (w₀ x)|
          ≤ CP * ‖w₀ x‖ + 2 * k * (CF * ‖w₀ x‖) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
        have h5 := abs_prof'_le hk ε (F x)
        gcongr
      have a5 : |wcut' F h k ε x (w₀ x)| ≤ H * (k * (CP * ‖w₀ x‖ + 2 * k * (CF * ‖w₀ x‖))) := by
        unfold wcut'
        rw [abs_mul, abs_mul, abs_of_nonneg (stp_nonneg _), abs_of_nonneg (by linarith : 0 ≤ k)]
        have := hH (k * (h x - prof k ε (F x)))
        gcongr
      have hCφ0 : 0 ≤ Cφ := (abs_nonneg _).trans a1
      simp only [hI₂, Real.norm_eq_abs, abs_mul]
      calc |φ x| * |wcut' F h k ε x (w₀ x)| ≤ Cφ * (H * (k * (CP * ‖w₀ x‖ + 2 * k * (CF * ‖w₀ x‖)))) := by gcongr
        _ = _ := by ring
    · simp only [hI₂, image_eq_zero_of_notMem_tsupport hx, hoff x hx]; simp
  have step : ∀ k, ∀ ε, 0 < ε → ∫ x, I₁ k ε x ≤ ∫ x, I₂ k ε x := fun k ε hε => by
    have h3 := key (wcut F h k ε) (wcut_contDiff hF hh k hε) (wcut_mem F h k ε)
    simp only [wcut_fderiv hF hh k hε] at h3
    exact h3
  have hne : ∀ᵐ x, (w₀ x = 0 ∧ b x = 0) ∨ F x ≠ 0 := by
    filter_upwards [hnull] with x hx
    by_cases h3 : x ∈ tsupport φ
    · exact Or.inr (hx h3)
    · exact Or.inl ⟨hoff x h3, hboff x h3⟩
  have hεn : ∀ n : ℕ, (0:ℝ) < 1 / ((n:ℝ) + 1) := fun n => by positivity
  -- `ε → 0`
  have step2 : ∀ k, 1 ≤ k → C ≤ k * c → ∫ x, I₁ k 0 x ≤ 0 := fun k hk hkc => by
    have t1 : Tendsto (fun n : ℕ => ∫ x, I₁ k (1 / ((n:ℝ) + 1)) x) atTop (𝓝 (∫ x, I₁ k 0 x)) := by
      refine tendsto_integral_of_dominated_convergence _ (fun n => mI₁ k _) hbd
        (fun n => Eventually.of_forall (bI₁ k _)) (Eventually.of_forall fun x => ?_)
      refine tendsto_const_nhds.sub (Tendsto.mul ?_ tendsto_const_nhds)
      exact (Real.smoothTransition.continuous.tendsto _).comp
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_prof k (F x))))
    have t2 : Tendsto (fun n : ℕ => ∫ x, I₂ k (1 / ((n:ℝ) + 1)) x) atTop (𝓝 (∫ x, min (I₂ k 0 x) 0)) := by
      refine tendsto_integral_of_dominated_convergence _ (fun n => mI₂ k _ (hεn n))
        (hw.norm.const_mul (Cφ * (H * (k * (CP + 2 * k * CF))))) (fun n => Eventually.of_forall (bI₂ k hk _)) ?_
      filter_upwards [hne] with x hx
      rcases hx with hx | hF0
      · have h3 : ∀ ε, I₂ k ε x = 0 := fun ε => by simp [hI₂, wcut', hx.1]
        simp only [h3, min_self]
        exact tendsto_const_nhds
      · have harg : Tendsto (fun n : ℕ => stp (k * (h x - prof k (1 / ((n:ℝ) + 1)) (F x)))) atTop
            (𝓝 (stp (k * (h x - prof k 0 (F x))))) := (stp_continuous.tendsto _).comp
          (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_prof k (F x))))
        have hs : I₂ k 0 x ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hφ0 x) (wcut'_nonpos hk hkc hF0 (h0 x) (h1 x) (h2 x))
        rw [min_eq_left hs]
        refine tendsto_const_nhds.mul (harg.mul (tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_)))
        exact (tendsto_prof' k hF0).mul tendsto_const_nhds
    have h3 := le_of_tendsto_of_tendsto' t1 t2 fun n => step k _ (hεn n)
    exact h3.trans (integral_nonpos fun x => min_le_right _ _)
  -- `k → ∞`
  have t3 : Tendsto (fun n : ℕ => ∫ x, I₁ ((n:ℝ) + 1) 0 x) atTop (𝓝 (∫ x, (a x - (wdg F h).indicator b x))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => mI₁ _ _) hbd
      (fun n => Eventually.of_forall (bI₁ _ _)) ?_
    filter_upwards [hne] with x hx
    have hind : (wdg F h).indicator b x = (wdg F h).indicator (fun _ => (1:ℝ)) x * b x := by
      by_cases h3 : x ∈ wdg F h
      · rw [Set.indicator_of_mem h3, Set.indicator_of_mem h3, one_mul]
      · rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem h3, zero_mul]
    rw [hind]
    rcases hx with hx | hF0
    · simp only [hI₁, hx.2, mul_zero]; exact tendsto_const_nhds
    · exact tendsto_const_nhds.sub ((tendsto_wcut hF0).mul tendsto_const_nhds)
  refine le_of_tendsto t3 ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (C / c)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h3 : (N:ℝ) ≤ n := by exact_mod_cast hn
  refine step2 _ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) ?_
  rw [div_lt_iff₀ hc] at hN
  nlinarith

end cut

/-! ## The theorem -/

/-- A continuous form with compact support, applied to a locally integrable field, is integrable. -/
lemma int_clm {M K : Set (Pt 4)} {v : Pt 4 → Pt 4} (hv : LocallyIntegrableOn v M) (hK : IsCompact K) (hKM : K ⊆ M)
    {A : Pt 4 → (Pt 4 →L[ℝ] ℝ)} (hA : Continuous A) (h0 : ∀ x, x ∉ K → A x = 0) : Integrable fun x => A x (v x) := by
  have h1 : Integrable (K.indicator v) := (hv.integrableOn_compact_subset hKM hK).integrable_indicator hK.measurableSet
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hA.continuousOn
  have h2 : ∀ x, A x (v x) = A x (K.indicator v x) := fun x => by
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
    · rw [h0 x hx]; simp
  simp only [h2]
  refine (h1.norm.const_mul C).mono'
    ((ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂ h1.1 hA.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))
  · rw [h0 x hx, Set.indicator_of_notMem hx]; simp

/-- Integration by parts for a `C¹` field. -/
lemma int_div {A : Set (Pt 4)} (hA : IsOpen A) {V : Pt 4 → Pt 4} (hV : ContDiffOn ℝ 1 V A) {ψ : Pt 4 → ℝ} (hψ : IsTest A ψ) :
    Integrable (fun x => (∑ a, pd std a (fun y => V y a) x) * ψ x) ∧
      ∫ x, fderiv ℝ ψ x (V x) = -∫ x, (∑ a, pd std a (fun y => V y a) x) * ψ x := by
  have hVa : ∀ a : Fin 4, ContDiffOn ℝ 1 (fun y => V y a) A := fun a => contDiffOn_pi.1 hV a
  have hd : ∀ a : Fin 4, ContinuousOn (pd std a fun y => V y a) A := fun a => by
    have h : ContDiffOn ℝ ((0 : ℕ) + 1) (fun y => V y a) A := (hVa a).of_le (by norm_num)
    exact (contDiffOn_pd_nat std hA 0 h a).continuousOn
  have i1 : ∀ a : Fin 4, Integrable fun x => pd std a (fun y => V y a) x * ψ x := fun a =>
    Closure.int_mul hA (hd a) hψ.1.continuous hψ.2.1 hψ.2.2
  have i2 : ∀ a : Fin 4, Integrable fun x => V x a * pd std a ψ x := fun a => by
    obtain ⟨t1, t2, t3⟩ := Closure.test_pd std hψ a
    exact Closure.int_mul hA (hVa a).continuousOn t1 t2 t3
  simp only [Finset.sum_mul, Shock.fderiv_eq_sum_pd]
  refine ⟨integrable_finsetSum _ fun a _ => i1 a, ?_⟩
  rw [integral_finsetSum _ fun a _ => i1 a, integral_finsetSum _ fun a _ => i2 a, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [Closure.integral_pd_mul std hA (hVa a) hψ a, neg_neg]

lemma fderiv_off_tsupport {ψ : Pt 4 → ℝ} {K : Set (Pt 4)} (h : tsupport ψ ⊆ K) {x : Pt 4} (hx : x ∉ K) : fderiv ℝ ψ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hx (h (tsupport_fderiv_subset ℝ h'))

/-- **P3a. The flux through the two walls of a wedge.** -/
theorem wedgeFlux : WedgeFlux := by
  intro A F h S Sb θ c C hA hF hh hθ0 hθ1 hc hS hSb hb hnull hC h1 h2
  have hWo : IsOpen (wdg F h) := wdg_isOpen hF.continuous hh.continuous
  have hSbi : LocallyIntegrableOn Sb A := hSb.continuousOn.locallyIntegrableOn hA.measurableSet
  show WeakDivNonneg A (mix (wdg F h) (fun x => (1 - θ) • Sb x) S)
  refine ⟨fun x hx => ?_, fun φ hφ hφ0 => ?_⟩
  · obtain ⟨t, ht, h3⟩ := hS.locInt x hx
    obtain ⟨t', ht', h4⟩ := hSbi x hx
    refine ⟨t ∩ t', inter_mem ht ht', ?_⟩
    classical
    have h5 : IntegrableOn (fun x => (1 - θ) • Sb x) (t ∩ t') := (h4.mono_set Set.inter_subset_right).smul (1 - θ)
    have h6 : Integrable ((wdg F h).piecewise (fun x => (1 - θ) • Sb x) S) (volume.restrict (t ∩ t')) :=
      Integrable.piecewise hWo.measurableSet.nullMeasurableSet (Integrable.integrableOn h5)
        (Integrable.integrableOn (h3.mono_set Set.inter_subset_left))
    refine Integrable.congr h6 (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ wdg F h
    · rw [mix_on hy, Set.piecewise_eq_of_mem _ _ _ hy]
    · rw [mix_off hy, Set.piecewise_eq_of_notMem _ _ _ hy]
  set K := tsupport φ with hKdef
  have hK : IsCompact K := hφ.2.1
  have hKA : K ⊆ A := hφ.2.2
  set D : Pt 4 → ℝ := fun x => ∑ a, pd std a (fun y => Sb y a) x with hD
  set V : Pt 4 → Pt 4 := fun x => S x - (1 - θ) • Sb x with hV
  have hVi : LocallyIntegrableOn V A := hS.locInt.sub (hSbi.smul (1 - θ))
  have hDφ : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
  have o1 : ∀ x, x ∉ K → fderiv ℝ φ x = 0 := fun x hx => fderiv_off_tsupport subset_rfl hx
  have o2 : ∀ x, x ∉ K → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have ia : Integrable fun x => fderiv ℝ φ x (S x) := int_clm hS.locInt hK hKA hDφ o1
  have ib : Integrable fun x => fderiv ℝ φ x (V x) - (1 - θ) * (D x * φ x) :=
    (int_clm hVi hK hKA hDφ o1).sub ((int_div hA hSb hφ).1.const_mul _)
  have hw : Integrable (K.indicator V) := (hVi.integrableOn_compact_subset hKA hK).integrable_indicator hK.measurableSet
  have main := wedge_core (F := F) (h := h) (φ := φ) (c := c) (C := C) (w₀ := K.indicator V) hF hh hφ.1 hφ.2.1 hφ0 hw
    (fun x hx => Set.indicator_of_notMem hx _) ia ib (fun x hx => by simp only [o1 x hx, o2 x hx]; simp) hc
    (by filter_upwards [hnull] with x hx hxK using hx (hKA hxK)) ?_ ?_ ?_ ?_
  · refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))) main
    show fderiv ℝ φ x (mix (wdg F h) (fun x => (1 - θ) • Sb x) S x) = _
    by_cases hx : x ∈ wdg F h
    · rw [mix_on hx, Set.indicator_of_mem hx]
      by_cases hxK : x ∈ K
      · have h3 : D x = 0 := (hb x (hKA hxK) hx.1).2
        simp only [h3, hV, map_sub]; ring
      · simp only [o1 x hxK, o2 x hxK]; simp
    · rw [mix_off hx, Set.indicator_of_notMem hx, sub_zero]
  · intro x
    by_cases hxK : x ∈ K
    · exact ((fderiv ℝ h x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC x (hKA hxK)) (norm_nonneg _))
    · rw [Set.indicator_of_notMem hxK]; simp
  · intro x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]; exact h1 x (hKA hxK) hx
    · rw [Set.indicator_of_notMem hxK]; simp
  · intro x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
      have h3 : V x = θ • Sb x := by
        simp only [hV, (hb x (hKA hxK) hx).1]; rw [sub_smul, one_smul]; abel
      rw [h3, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h2 x (hKA hxK) hx) hθ0
    · rw [Set.indicator_of_notMem hxK]; simp
  · intro χ hχ hχ01
    have s1 : tsupport (fun y => φ y * (1 - χ y)) ⊆ K := closure_mono fun x hx h => hx (by simp [h])
    have s2 : tsupport (fun y => φ y * χ y) ⊆ K := closure_mono fun x hx h => hx (by simp [h])
    have t1 : IsTest A fun y => φ y * (1 - χ y) :=
      ⟨hφ.1.mul (contDiff_const.sub hχ), hφ.2.1.mul_right, s1.trans hKA⟩
    have t2 : IsTest A fun y => φ y * χ y := ⟨hφ.1.mul hχ, hφ.2.1.mul_right, s2.trans hKA⟩
    have e1 := hS.le _ t1 fun x => mul_nonneg (hφ0 x) (by linarith [(hχ01 x).2])
    obtain ⟨i4, e2⟩ := int_div hA hSb t2
    have i1 : Integrable fun x => fderiv ℝ (fun y => φ y * (1 - χ y)) x (S x) :=
      int_clm hS.locInt hK hKA (t1.1.continuous_fderiv (by simp)) fun x hx => fderiv_off_tsupport s1 hx
    have i2 : Integrable fun x => fderiv ℝ (fun y => φ y * χ y) x (Sb x) :=
      int_clm hSbi hK hKA (t2.1.continuous_fderiv (by simp)) fun x hx => fderiv_off_tsupport s2 hx
    have i3 : Integrable fun x => fderiv ℝ φ x (S x) - χ x * (fderiv ℝ φ x (V x) - (1 - θ) * (D x * φ x)) := by
      refine ia.sub (ib.bdd_mul (c := 1) hχ.continuous.aestronglyMeasurable (Eventually.of_forall fun x => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (hχ01 x).1]; exact (hχ01 x).2
    have d1 : ∀ x v, fderiv ℝ (fun y => φ y * (1 - χ y)) x v = (1 - χ x) * fderiv ℝ φ x v - φ x * fderiv ℝ χ x v := fun x v => by
      have a1 := (hφ.1.differentiable (by simp) x).hasFDerivAt
      have a2 := (hχ.differentiable (by simp) x).hasFDerivAt
      have a4 : HasFDerivAt (fun y => φ y * (1 - χ y)) _ x := a1.mul (a2.const_sub 1)
      rw [a4.fderiv]
      simp; ring
    have d2 : ∀ x v, fderiv ℝ (fun y => φ y * χ y) x v = χ x * fderiv ℝ φ x v + φ x * fderiv ℝ χ x v := fun x v => by
      have a1 := (hφ.1.differentiable (by simp) x).hasFDerivAt
      have a2 := (hχ.differentiable (by simp) x).hasFDerivAt
      have a4 : HasFDerivAt (fun y => φ y * χ y) _ x := a1.mul a2
      rw [a4.fderiv]
      simp; ring
    have e3 : ∀ x, φ x * fderiv ℝ χ x (K.indicator V x)
        = (fderiv ℝ φ x (S x) - χ x * (fderiv ℝ φ x (V x) - (1 - θ) * (D x * φ x)))
          - (fderiv ℝ (fun y => φ y * (1 - χ y)) x (S x)
            + (1 - θ) * (fderiv ℝ (fun y => φ y * χ y) x (Sb x) + D x * (φ x * χ x))) := fun x => by
      have h3 : φ x * fderiv ℝ χ x (K.indicator V x) = φ x * fderiv ℝ χ x (V x) := by
        by_cases hxK : x ∈ K
        · rw [Set.indicator_of_mem hxK]
        · rw [o2 x hxK, zero_mul, zero_mul]
      rw [h3, d1, d2]
      simp only [hV, map_sub, map_smul, smul_eq_mul]
      ring
    have j1 : Integrable fun x => fderiv ℝ (fun y => φ y * χ y) x (Sb x) + D x * (φ x * χ x) := i2.add i4
    have j2 : Integrable fun x => (1 - θ) * (fderiv ℝ (fun y => φ y * χ y) x (Sb x) + D x * (φ x * χ x)) := j1.const_mul _
    have j3 : Integrable fun x => fderiv ℝ (fun y => φ y * (1 - χ y)) x (S x)
        + (1 - θ) * (fderiv ℝ (fun y => φ y * χ y) x (Sb x) + D x * (φ x * χ x)) := i1.add j2
    have j4 : ∫ x, (fderiv ℝ (fun y => φ y * χ y) x (Sb x) + D x * (φ x * χ x)) = 0 := by
      rw [integral_add i2 i4, e2, neg_add_cancel]
    simp only [e3]
    rw [integral_sub i3 j3, integral_add i1 j2, integral_const_mul, j4, mul_zero, add_zero]
    linarith

end RadShock
end Flexibility
