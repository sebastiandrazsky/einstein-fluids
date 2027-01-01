import Flex.BoundaryGlue

/-!
# Lemma 5.5: no layer of the current on the boundary

`j₀` is a density of a current on `M` that is conserved in the sense of distributions, `j` a density with `j = j₀`
outside `Ω`, and inside `Ω` one has `j^a - j₀^a = ∂_b B^{ab}` in the sense of distributions on `Ω`, with a continuous
antisymmetric `B`, `|B| ≤ dist(x, Ωᶜ)²`. Then the same formula holds on `M` with `B = 0` outside `Ω`
(`glue_potential`), and `j` is conserved on `M` (`glue_conserved`). The boundary of `Ω` is an arbitrary closed set.
-/

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ContDiff Matrix.Norms.Elementwise Convolution
noncomputable section
namespace Flexibility

variable {m : ℕ}

/-! ## Cutoff functions with a bound for the gradient -/

lemma cutoff_profile {d d' k : ℝ} (hk : 0 < k) :
    |min 1 (max 0 (k * d - 2)) - min 1 (max 0 (k * d' - 2))| ≤ k * |d - d'| := by
  have h1 : |min 1 (max 0 (k * d - 2)) - min 1 (max 0 (k * d' - 2))| ≤ |(k * d - 2) - (k * d' - 2)| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
  refine h1.trans (le_of_eq ?_)
  rw [show (k * d - 2) - (k * d' - 2) = k * (d - d') by ring, abs_mul, abs_of_pos hk]

/-- A smooth cutoff function `χ` with values in `[0,1]`, zero within the distance `1/k` of the closed set `C`, one at
distances larger than `4/k`, with gradient at most `k`. -/
theorem exists_bdry_cutoff (C : Set (Pt m)) {k : ℝ} (hk : 0 < k) :
    ∃ χ : Pt m → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, Metric.infDist x C ≤ 1 / k → χ x = 0) ∧
      (∀ x, 4 / k < Metric.infDist x C → χ x = 1) ∧ ∀ x, ‖fderiv ℝ χ x‖ ≤ k := by
  set F : Pt m → ℝ := fun x => min 1 (max 0 (k * Metric.infDist x C - 2)) with hF
  have hFL : ∀ x y, |F x - F y| ≤ k * ‖x - y‖ := fun x y => by
    refine (cutoff_profile hk).trans (mul_le_mul_of_nonneg_left ?_ hk.le)
    have h1 := (Metric.lipschitz_infDist_pt C).dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at h1
    exact h1
  have hFc : Continuous F := by
    have := Metric.continuous_infDist_pt C
    fun_prop
  have hF01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1 := fun x => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  let φ : ContDiffBump (0 : Pt m) := ⟨1 / (2 * k), 1 / k, by positivity, by
    rw [div_lt_div_iff₀ (by positivity) hk]; linarith⟩
  have hφ : ContDiff ℝ ∞ (φ.normed volume) := φ.contDiff_normed
  have hφs : HasCompactSupport (φ.normed (volume : Measure (Pt m))) := φ.hasCompactSupport_normed
  have hint : ∀ x, Integrable fun t => φ.normed volume t * F (x - t) := fun x => by
    refine Continuous.integrable_of_hasCompactSupport (hφ.continuous.mul (by fun_prop)) ?_
    exact hφs.mul_right
  set χ : Pt m → ℝ := fun x => ∫ t, φ.normed volume t * F (x - t) with hχ
  have hχc : ContDiff ℝ ∞ χ := by
    have h1 : ContDiff ℝ ∞ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) :=
      hφs.contDiff_convolution_left (n := ⊤) _ hφ hFc.locallyIntegrable
    exact h1
  have hconst : ∀ x c, (∀ y ∈ Metric.ball x (1 / k), F y = c) → χ x = c := fun x c h => by
    have h1 : ∀ t, φ.normed volume t * F (x - t) = φ.normed volume t * c := fun t => by
      by_cases ht : t ∈ Metric.ball (0 : Pt m) (1 / k)
      · rw [h (x - t) (by rw [Metric.mem_ball, dist_eq_norm] at ht ⊢; simpa using ht)]
      · have h2 : φ.normed volume t = 0 := by
          have h3 : t ∉ Function.support (φ.normed volume) := by rw [φ.support_normed_eq]; exact ht
          simpa using h3
        rw [h2, zero_mul, zero_mul]
    simp only [hχ, h1]
    rw [integral_mul_const, φ.integral_normed, one_mul]
  have hball : ∀ x y, y ∈ Metric.ball x (1 / k) → |Metric.infDist y C - Metric.infDist x C| < 1 / k := fun x y hy => by
    have h1 := (Metric.lipschitz_infDist_pt C).dist_le_mul y x
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    exact h1.trans_lt hy
  refine ⟨χ, hχc, fun x => ⟨?_, ?_⟩, fun x hx => ?_, fun x hx => ?_, fun x => ?_⟩
  · exact integral_nonneg fun t => mul_nonneg (φ.nonneg_normed t) (hF01 _).1
  · have h1 : χ x ≤ ∫ t, φ.normed volume t :=
      integral_mono (hint x) φ.integrable_normed fun t =>
        mul_le_of_le_one_right (φ.nonneg_normed t) (hF01 _).2
    rwa [φ.integral_normed] at h1
  · refine hconst x 0 fun y hy => ?_
    have h1 := (abs_lt.1 (hball x y hy)).2
    have h2 : k * Metric.infDist y C ≤ 2 := by
      have h3 : Metric.infDist y C ≤ 2 / k := by
        have : (2:ℝ) / k = 1 / k + 1 / k := by ring
        linarith
      calc k * Metric.infDist y C ≤ k * (2 / k) := by gcongr
        _ = 2 := by field_simp
    simp only [hF]
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  · refine hconst x 1 fun y hy => ?_
    have h1 := (abs_lt.1 (hball x y hy)).1
    have h2 : 3 ≤ k * Metric.infDist y C := by
      have h3 : 3 / k ≤ Metric.infDist y C := by
        have : (4:ℝ) / k = 3 / k + 1 / k := by ring
        linarith
      calc (3:ℝ) = k * (3 / k) := by field_simp
        _ ≤ k * Metric.infDist y C := by gcongr
    simp only [hF]
    rw [min_eq_left (le_max_of_le_right (by linarith))]
  · have h1 : LipschitzWith k.toNNReal χ := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.coe_toNNReal k hk.le, Real.dist_eq, dist_eq_norm]
      simp only [hχ]
      rw [← integral_sub (hint x) (hint y), ← Real.norm_eq_abs]
      have h2 : ‖∫ t, (φ.normed volume t * F (x - t) - φ.normed volume t * F (y - t))‖
          ≤ ∫ t, φ.normed volume t * (k * ‖x - y‖) := by
        refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _) (Eventually.of_forall fun t => ?_)
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed t), Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
        simpa using hFL (x - t) (y - t)
      rwa [integral_mul_const, φ.integral_normed, one_mul] at h2
    have h3 := norm_fderiv_le_of_lipschitz ℝ h1 (x₀ := x)
    rwa [Real.coe_toNNReal k hk.le] at h3

/-! ## Integrability -/

/-- A locally integrable function times a continuous function with compact support in `M`. -/
lemma locInt_mul {M : Set (Pt m)} {f ψ : Pt m → ℝ} (hf : LocallyIntegrableOn f M) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ M) : Integrable fun x => f x * ψ x := by
  have h1 : IntegrableOn (fun x => f x * ψ x) (tsupport ψ) :=
    (hf.integrableOn_compact_subset hs hc).mul_continuousOn hψ.continuousOn hc
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h1
  by_contra h
  exact hx (by simp only [image_eq_zero_of_notMem_tsupport h, mul_zero])

/-- `f` is continuous on `Ω` and bounded on `Ω` near every point of `M`: then its extension by zero is locally
integrable on `M`. -/
lemma locInt_indicator {M Ω : Set (Pt m)} (hΩ : IsOpen Ω) {f : Pt m → ℝ} (hf : ContinuousOn f Ω)
    (hb : ∀ x ∈ M, ∃ K : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ Ω → |f y| ≤ K) :
    LocallyIntegrableOn (Ω.indicator f) M := by
  intro x hx
  obtain ⟨K, r, hr, hK⟩ := hb x hx
  refine ⟨Metric.ball x r, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr), ?_⟩
  have h1 : AEStronglyMeasurable (Ω.indicator f) (volume : Measure (Pt m)) :=
    (aestronglyMeasurable_indicator_iff hΩ.measurableSet).2 (hf.aestronglyMeasurable hΩ.measurableSet)
  refine Measure.integrableOn_of_bounded (M := max K 0) measure_ball_lt_top.ne h1 ?_
  refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun y hy => ?_)
  by_cases hyΩ : y ∈ Ω
  · rw [Set.indicator_of_mem hyΩ, Real.norm_eq_abs]; exact (hK y hy hyΩ).trans (le_max_left _ _)
  · rw [Set.indicator_of_notMem hyΩ, norm_zero]; exact le_max_right _ _

/-! ## Extension of the potential by zero -/

variable (P : Fin 4 → Pt m)

/-- `|B(x)| ≤ dist(x, Ωᶜ)²`. -/
def Flat0 (Ω : Set (Pt m)) (B : Pt m → ℝ) : Prop := ∀ x ∈ Ω, ∀ y, y ∉ Ω → |B x| ≤ ‖x - y‖ ^ 2

lemma flat0_infDist {Ω : Set (Pt m)} (hΩ : IsOpen Ω) (hne : (Ωᶜ).Nonempty) {B : Pt m → ℝ} (hB : Flat0 Ω B)
    {x : Pt m} (hx : x ∈ Ω) : |B x| ≤ Metric.infDist x Ωᶜ ^ 2 := by
  obtain ⟨y, hy, h1⟩ := hΩ.isClosed_compl.exists_infDist_eq_dist hne x
  rw [h1, dist_eq_norm]; exact hB x hx y hy

/-- **No layer.** `D = ∂_b B^b` in the sense of distributions on `Ω`, `B` continuous with `|B| ≤ dist(x, Ωᶜ)²`, `D`
locally integrable on `M` (extended by zero). Then `D = ∂_b B^b` in the sense of distributions on `M`, with `D` and
`B` extended by zero. -/
theorem extend_potential {M Ω : Set (Pt m)} (hΩ : IsOpen Ω) {D : Pt m → ℝ} {B : Fin 4 → Pt m → ℝ}
    (hD : LocallyIntegrableOn (Ω.indicator D) M) (hBc : ∀ b, ContinuousOn (B b) Ω) (hB : ∀ b, Flat0 Ω (B b))
    (hEq : ∀ φ, IsTest Ω φ → ∫ x, D x * φ x = -∫ x, ∑ b, B b x * pd P b φ x) {φ : Pt m → ℝ} (hφ : IsTest M φ) :
    ∫ x, Ω.indicator D x * φ x = -∫ x, ∑ b, Ω.indicator (B b) x * pd P b φ x := by
  obtain ⟨hφ1, hφ2, hφ3⟩ := hφ
  rcases Set.eq_empty_or_nonempty Ωᶜ with he | hne
  · have hu : Ω = Set.univ := Set.compl_empty_iff.1 he
    simp only [hu, Set.indicator_univ]
    exact hEq φ ⟨hφ1, hφ2, by rw [hu]; exact Set.subset_univ _⟩
  -- the derivatives of `φ`
  have hpd : ∀ b, Continuous (pd P b φ) ∧ HasCompactSupport (pd P b φ) := fun b =>
    ⟨(I6a_test P (Ω := M) ⟨hφ1, hφ2, hφ3⟩ b).1, (I6a_test P (Ω := M) ⟨hφ1, hφ2, hφ3⟩ b).2.1⟩
  -- `B` extended by zero is locally integrable
  have hBi : ∀ b, LocallyIntegrableOn (Ω.indicator (B b)) Set.univ := fun b => by
    refine locInt_indicator hΩ (hBc b) fun x _ => ?_
    obtain ⟨y, hy⟩ := hne
    refine ⟨(1 + ‖x - y‖) ^ 2, 1, one_pos, fun z hz hzΩ => (hB b z hzΩ y hy).trans ?_⟩
    have h1 : ‖z - y‖ ≤ 1 + ‖x - y‖ := by
      have h2 := norm_add_le (z - x) (x - y)
      rw [sub_add_sub_cancel] at h2
      rw [Metric.mem_ball, dist_eq_norm] at hz
      linarith
    gcongr
  choose χ h1 h2 h3 h4 h5 using fun n : ℕ => exists_bdry_cutoff (Ωᶜ) (k := (n:ℝ) + 1) (by positivity)
  have hdist : ∀ x ∈ Ω, 0 < Metric.infDist x Ωᶜ := fun x hx =>
    (hΩ.isClosed_compl.notMem_iff_infDist_pos hne).1 (by simpa using hx)
  -- `φ χ_n` is a test function on `Ω`
  have htest : ∀ n, IsTest Ω fun x => φ x * χ n x := fun n => by
    refine ⟨hφ1.mul (h1 n), hφ2.mul_right, ?_⟩
    have h6 : IsClosed {x : Pt m | 1 / ((n:ℝ) + 1) ≤ Metric.infDist x Ωᶜ} :=
      isClosed_le continuous_const (Metric.continuous_infDist_pt _)
    refine (closure_minimal (fun x hx => ?_) h6).trans fun x hx => ?_
    · by_contra h7
      exact hx (by simp only [h3 n x (not_le.1 h7).le, mul_zero])
    · by_contra h7
      have h8 : Metric.infDist x Ωᶜ = 0 := Metric.infDist_zero_of_mem h7
      have h9 : 1 / ((n:ℝ) + 1) ≤ Metric.infDist x Ωᶜ := hx
      rw [h8] at h9
      have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      linarith
  have hpdm : ∀ n b x, pd P b (fun x => φ x * χ n x) x = pd P b φ x * χ n x + φ x * pd P b (χ n) x := fun n b x =>
    pd_mul P ((hφ1.differentiable (by simp)) x) (((h1 n).differentiable (by simp)) x)
  -- the total integrand
  set G : ℕ → Pt m → ℝ := fun n x => Ω.indicator D x * φ x * χ n x
    + ∑ b, (Ω.indicator (B b) x * pd P b φ x * χ n x + Ω.indicator (B b) x * φ x * pd P b (χ n) x) with hG
  set G' : Pt m → ℝ := fun x => Ω.indicator D x * φ x + ∑ b, Ω.indicator (B b) x * pd P b φ x with hG'
  have hDφ : Integrable fun x => Ω.indicator D x * φ x := locInt_mul hD hφ1.continuous hφ2 hφ3
  have hBφ : ∀ b, Integrable fun x => Ω.indicator (B b) x * pd P b φ x := fun b =>
    locInt_mul (hBi b) (hpd b).1 (hpd b).2 (Set.subset_univ _)
  have hBφ' : ∀ b, Integrable fun x => Ω.indicator (B b) x * φ x := fun b =>
    locInt_mul (hBi b) hφ1.continuous hφ2 (Set.subset_univ _)
  have hχm : ∀ n, Continuous (χ n) := fun n => (h1 n).continuous
  have hdχ : ∀ n b, Continuous (pd P b (χ n)) := fun n b =>
    ((h1 n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdχb : ∀ n b x, |pd P b (χ n) x| ≤ ((n:ℝ) + 1) * ‖P b‖ := fun n b x =>
    ((fderiv ℝ (χ n) x).le_opNorm (P b)).trans (mul_le_mul_of_nonneg_right (h5 n x) (norm_nonneg _))
  have hi1 : ∀ n, Integrable fun x => Ω.indicator D x * φ x * χ n x := fun n =>
    hDφ.mul_bdd (c := 1) (hχm n).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h2 n x).1]; exact (h2 n x).2)
  have hi2 : ∀ n b, Integrable fun x => Ω.indicator (B b) x * pd P b φ x * χ n x := fun n b =>
    (hBφ b).mul_bdd (c := 1) (hχm n).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h2 n x).1]; exact (h2 n x).2)
  have hi3 : ∀ n b, Integrable fun x => Ω.indicator (B b) x * φ x * pd P b (χ n) x := fun n b =>
    (hBφ' b).mul_bdd (c := ((n:ℝ) + 1) * ‖P b‖) (hdχ n b).aestronglyMeasurable
      (Eventually.of_forall fun x => hdχb n b x)
  have hGi : ∀ n, Integrable (G n) := fun n =>
    (hi1 n).add (integrable_finsetSum _ fun b _ => (hi2 n b).add (hi3 n b))
  -- its integral vanishes
  have hzero : ∀ n, ∫ x, G n x = 0 := fun n => by
    have h6 := hEq _ (htest n)
    have h7 : ∀ x, D x * (φ x * χ n x) = Ω.indicator D x * φ x * χ n x := fun x => by
      by_cases hx : x ∈ Ω
      · rw [Set.indicator_of_mem hx]; ring
      · rw [h3 n x (by rw [Metric.infDist_zero_of_mem hx]; positivity)]; ring
    have h8 : ∀ x, ∑ b, B b x * pd P b (fun x => φ x * χ n x) x = ∑ b, (Ω.indicator (B b) x * pd P b φ x * χ n x
        + Ω.indicator (B b) x * φ x * pd P b (χ n) x) := fun x => by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hx : x ∈ Ω
      · rw [hpdm, Set.indicator_of_mem hx]; ring
      · have h9 : pd P b (fun x => φ x * χ n x) x = 0 := by
          have h10 : x ∉ tsupport fun x => φ x * χ n x := fun h => hx ((htest n).2.2 h)
          have h11 : fderiv ℝ (fun x => φ x * χ n x) x = 0 := by
            have := image_eq_zero_of_notMem_tsupport (f := fderiv ℝ fun x => φ x * χ n x)
              (fun h => h10 (tsupport_fderiv_subset ℝ h))
            exact this
          unfold pd; rw [h11]; rfl
        rw [h9, Set.indicator_of_notMem hx]; ring
    simp only [h7, h8] at h6
    simp only [hG]
    have h9 : Integrable fun x => ∑ b, (Ω.indicator (B b) x * pd P b φ x * χ n x
        + Ω.indicator (B b) x * φ x * pd P b (χ n) x) := integrable_finsetSum _ fun b _ => (hi2 n b).add (hi3 n b)
    rw [integral_add (hi1 n) h9, h6]
    ring
  -- the layer: `|B φ ∂χ_n|` is at most `16 |P b| |φ| / (n+1)`
  have hlayer : ∀ n b x, |Ω.indicator (B b) x * φ x * pd P b (χ n) x| ≤ 16 * ‖P b‖ * |φ x| / ((n:ℝ) + 1) := by
    intro n b x
    have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
    by_cases hx : x ∈ Ω
    · by_cases h6 : 4 / ((n:ℝ) + 1) < Metric.infDist x Ωᶜ
      · have h7 : pd P b (χ n) x = 0 := by
          have h8 : χ n =ᶠ[𝓝 x] fun _ => 1 := by
            have h9 : IsOpen {x : Pt m | 4 / ((n:ℝ) + 1) < Metric.infDist x Ωᶜ} :=
              isOpen_lt continuous_const (Metric.continuous_infDist_pt _)
            filter_upwards [h9.mem_nhds h6] with y hy using h4 n y hy
          rw [pd_congr P h8, pd_const]
        rw [h7, mul_zero, abs_zero]; positivity
      · rw [Set.indicator_of_mem hx, abs_mul, abs_mul]
        have h7 : |B b x| ≤ (4 / ((n:ℝ) + 1)) ^ 2 := (flat0_infDist hΩ hne (hB b) hx).trans
          (pow_le_pow_left₀ Metric.infDist_nonneg (not_lt.1 h6) 2)
        calc |B b x| * |φ x| * |pd P b (χ n) x| ≤ (4 / ((n:ℝ) + 1)) ^ 2 * |φ x| * (((n:ℝ) + 1) * ‖P b‖) := by
              gcongr; exact hdχb n b x
          _ = _ := by field_simp; ring
    · rw [Set.indicator_of_notMem hx, zero_mul, zero_mul, abs_zero]; positivity
  -- the limit
  have hlim : Tendsto (fun n => ∫ x, G n x) atTop (𝓝 (∫ x, G' x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => |Ω.indicator D x * φ x| + ∑ b, (|Ω.indicator (B b) x * pd P b φ x| + 16 * ‖P b‖ * |φ x|))
      (fun n => (hGi n).aestronglyMeasurable) ?_ (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · refine hDφ.abs.add (integrable_finsetSum _ fun b _ => (hBφ b).abs.add ?_)
      exact ((hφ1.continuous.integrable_of_hasCompactSupport hφ2).abs).const_mul _
    · have hχ1 : |χ n x| ≤ 1 := by rw [abs_of_nonneg (h2 n x).1]; exact (h2 n x).2
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ =>
        (abs_add_le _ _).trans (add_le_add ?_ ((hlayer n b x).trans ?_)))))
      · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hχ1
      · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hχ1
      · exact div_le_self (by positivity) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    · have h6 : ∀ f : ℝ, (x ∉ Ω → f = 0) → Tendsto (fun n => f * χ n x) atTop (𝓝 f) := fun f hf => by
        by_cases hx : x ∈ Ω
        · have h7 : ∀ᶠ n : ℕ in atTop, f * χ n x = f := by
            obtain ⟨N, hN⟩ := exists_nat_gt (4 / Metric.infDist x Ωᶜ)
            filter_upwards [eventually_ge_atTop N] with n hn
            have h8 : (N:ℝ) ≤ n := by exact_mod_cast hn
            rw [h4 n x, mul_one]
            rw [div_lt_iff₀ (by positivity)]
            rw [div_lt_iff₀ (hdist x hx)] at hN
            nlinarith [hdist x hx]
          exact tendsto_nhds_of_eventually_eq h7
        · rw [hf hx]; simp
      have h7 : ∀ b, Tendsto (fun n => Ω.indicator (B b) x * φ x * pd P b (χ n) x) atTop (𝓝 0) := fun b => by
        refine squeeze_zero_norm (fun n => hlayer n b x) ?_
        exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      refine (h6 _ fun hx => by rw [Set.indicator_of_notMem hx, zero_mul]).add (tendsto_finsetSum _ fun b _ => ?_)
      have h8 := (h6 (Ω.indicator (B b) x * pd P b φ x) fun hx => by
        rw [Set.indicator_of_notMem hx, zero_mul]).add (h7 b)
      rwa [add_zero] at h8
  have hfin : ∫ x, G' x = 0 := tendsto_nhds_unique hlim (by simp only [hzero]; exact tendsto_const_nhds)
  simp only [hG'] at hfin
  rw [integral_add hDφ (integrable_finsetSum _ fun b _ => hBφ b)] at hfin
  linarith

/-! ## Conservation -/

/-- The density `j` is conserved on `M` in the sense of distributions: it is locally integrable and
`∫ j^a ∂_a φ = 0` for all test functions. -/
structure WeakDivFree (M : Set (Pt m)) (j : Pt m → Vec4) : Prop where
  locInt : ∀ a, LocallyIntegrableOn (fun x => j x a) M
  eq : ∀ φ, IsTest M φ → ∫ x, ∑ a, j x a * pd P a φ x = 0

lemma isTest_pd {M : Set (Pt m)} {φ : Pt m → ℝ} (hφ : IsTest M φ) (a : Fin 4) : IsTest M (pd P a φ) := by
  have h := I6a_test P hφ a
  refine ⟨?_, h.2.1, h.2.2⟩
  exact contDiffOn_univ.1 (contDiffOn_pd P isOpen_univ hφ.1.contDiffOn a)

/-- **Lemma 5.5: the current.** `j₀` is conserved on `M`; `j = j₀` outside `Ω`; on `Ω`,
`j^a - j₀^a = ∂_b B^{ab}` in the sense of distributions with `B` continuous, antisymmetric and `|B| ≤ dist(x, Ωᶜ)²`;
and `j` is locally integrable on `M`. Then `j^a - j₀^a = ∂_b B^{ab}` on `M`, `B` extended by zero, and `j` is conserved
on `M`. -/
theorem glue_conserved {M Ω : Set (Pt m)} (hΩ : IsOpen Ω) {j₀ j : Pt m → Vec4} {B : Pt m → Mat4}
    (h₀ : WeakDivFree P M j₀) (hoff : ∀ x, x ∉ Ω → j x = j₀ x) (hj : ∀ a, LocallyIntegrableOn (fun x => j x a) M)
    (hBc : ContinuousOn B Ω) (hBa : ∀ x a b, B x a b = -B x b a) (hB : ∀ a b, Flat0 Ω fun x => B x a b)
    (hEq : ∀ φ, IsTest Ω φ → ∀ a, ∫ x, (j x a - j₀ x a) * φ x = -∫ x, ∑ b, B x a b * pd P b φ x) :
    (∀ φ, IsTest M φ → ∀ a, ∫ x, (j x a - j₀ x a) * φ x
      = -∫ x, ∑ b, Ω.indicator (fun x => B x a b) x * pd P b φ x) ∧ WeakDivFree P M j := by
  have hBc' : ∀ a b, ContinuousOn (fun x => B x a b) Ω := fun a b x hx => tendsto_entry (hBc x hx) a b
  have hind : ∀ a, Ω.indicator (fun x => j x a - j₀ x a) = fun x => j x a - j₀ x a := fun a => by
    ext x
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hoff x hx, sub_self]
  have hloc : ∀ a, LocallyIntegrableOn (fun x => j x a - j₀ x a) M := fun a => (hj a).sub (h₀.locInt a)
  have key : ∀ φ, IsTest M φ → ∀ a, ∫ x, (j x a - j₀ x a) * φ x
      = -∫ x, ∑ b, Ω.indicator (fun x => B x a b) x * pd P b φ x := fun φ hφ a => by
    have h1 := extend_potential P (M := M) hΩ (D := fun x => j x a - j₀ x a) (B := fun b x => B x a b)
      (by rw [hind]; exact hloc a) (hBc' a) (hB a) (fun φ hφ => hEq φ hφ a) hφ
    rw [hind] at h1
    exact h1
  refine ⟨key, hj, fun φ hφ => ?_⟩
  have hi : ∀ (f : Pt m → ℝ), LocallyIntegrableOn f M → ∀ a, Integrable fun x => f x * pd P a φ x := fun f hf a =>
    have h := isTest_pd P hφ a
    locInt_mul hf h.1.continuous h.2.1 h.2.2
  have h2 : ∫ x, ∑ a, (j x a - j₀ x a) * pd P a φ x = 0 := by
    rw [integral_finsetSum _ fun a _ => hi _ (hloc a) a]
    simp only [fun a => key _ (isTest_pd P hφ a) a]
    rw [Finset.sum_neg_distrib, neg_eq_zero]
    have hBi : ∀ a b, Integrable fun x => Ω.indicator (fun x => B x a b) x * pd P b (pd P a φ) x := fun a b => by
      rcases Set.eq_empty_or_nonempty Ωᶜ with he | hne
      · have hu : Ω = Set.univ := Set.compl_empty_iff.1 he
        have h := isTest_pd P (isTest_pd P hφ a) b
        have hc : Continuous fun x => B x a b := by
          have := hBc' a b; rw [hu] at this; exact continuousOn_univ.1 this
        simp only [hu, Set.indicator_univ]
        exact (hc.mul h.1.continuous).integrable_of_hasCompactSupport h.2.1.mul_left
      · have h := isTest_pd P (isTest_pd P hφ a) b
        refine locInt_mul (M := Set.univ) (locInt_indicator hΩ (hBc' a b) fun x _ => ?_) h.1.continuous h.2.1
          (Set.subset_univ _)
        obtain ⟨y, hy⟩ := hne
        refine ⟨(1 + ‖x - y‖) ^ 2, 1, one_pos, fun z hz hzΩ => (hB a b z hzΩ y hy).trans ?_⟩
        have h1 : ‖z - y‖ ≤ 1 + ‖x - y‖ := by
          have h2 := norm_add_le (z - x) (x - y)
          rw [sub_add_sub_cancel] at h2
          rw [Metric.mem_ball, dist_eq_norm] at hz
          linarith
        gcongr
    rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hBi a b]
    have h3 : ∀ x, ∑ a, ∑ b, Ω.indicator (fun x => B x a b) x * pd P b (pd P a φ) x = 0 := fun x => by
      have h4 : ∑ a, ∑ b, Ω.indicator (fun x => B x a b) x * pd P b (pd P a φ) x
          = -∑ a, ∑ b, Ω.indicator (fun x => B x a b) x * pd P b (pd P a φ) x := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [pd_comm P (hφ.1.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (a := b) (b := a)]
        by_cases hx : x ∈ Ω
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hBa x a b]; ring
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; ring
      linarith
    simp only [h3, integral_zero]
  have h5 := h₀.eq φ hφ
  have h6 : ∀ x, ∑ a, j x a * pd P a φ x = ∑ a, (j x a - j₀ x a) * pd P a φ x + ∑ a, j₀ x a * pd P a φ x := fun x => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [h6]
  rw [integral_add (integrable_finsetSum _ fun a _ => hi _ (hloc a) a)
    (integrable_finsetSum _ fun a _ => hi _ (h₀.locInt a) a), h2, h5, add_zero]

end Flexibility
