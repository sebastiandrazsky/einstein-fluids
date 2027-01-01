import Flex.DataStatement

/-!
# Two tools for the background metric (second half of `Data.MetricStatement`)

1. `C11On.paste`: finitely many `C²` functions on an open set `M`, each used on a closed set; if at the common points of two of the
   closed sets values and first derivatives agree, the pasted function is `C^{1,1}`. Nothing is assumed about the shape of the closed
   sets; cusps are allowed. The proof uses `lipschitzOn_of_pointwise`: on a convex set, a function whose pointwise Lipschitz constant
   is `≤ K` everywhere is `K`-Lipschitz.
2. `fl_contDiff`: `t⁻ⁿ α(4t/3) h(t, x/σ(t))` (`0` for `t ≤ 0`) is `C^k` for every `k` on the whole `(t,x)`-plane, if `h` is smooth with
   compact support. So the metric of the mixing region has a smooth extension through the contact point.
-/

open Filter Topology Set Asymptotics
open scoped ContDiff NNReal
noncomputable section
namespace Flexibility

section paste
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
/-- **Pointwise to uniform.** -/
theorem lipschitzOn_of_pointwise {S : Set E} (hS : Convex ℝ S) {D : E → F} {K : ℝ≥0}
    (h : ∀ p ∈ S, ∀ᶠ q in 𝓝[S] p, ‖D q - D p‖ ≤ K * ‖q - p‖) : LipschitzOnWith K D S := by
  have hc : ContinuousOn D S := fun p hp => by
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun q => (K:ℝ) * ‖q - p‖) (𝓝[S] p) (𝓝 0) := by
      have h2 : Continuous fun q : E => (K:ℝ) * ‖q - p‖ := by fun_prop
      have h3 := h2.tendsto p
      simp only [sub_self, norm_zero, mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (h p hp) h1
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
  set γ : ℝ → E := fun s => z + s • (y - z) with hγ
  have hγc : Continuous γ := by fun_prop
  have hγS : ∀ s ∈ Icc (0:ℝ) 1, γ s ∈ S := fun s hs => by
    have := hS.add_smul_sub_mem hz hy hs
    exact this
  have hγd : ∀ s s', γ s' - γ s = (s' - s) • (y - z) := fun s s' => by simp only [hγ]; module
  set T : Set ℝ := {s | ‖D (γ s) - D (γ 0)‖ ≤ K * (s * ‖y - z‖)} with hT
  have hsub : Icc (0:ℝ) 1 ⊆ T := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ ?_
    · have h1 : ContinuousOn (fun s => ‖D (γ s) - D (γ 0)‖ - K * (s * ‖y - z‖)) (Icc 0 1) :=
        ((hc.comp hγc.continuousOn hγS).sub continuousOn_const).norm.sub (by fun_prop)
      have h2 := h1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0:ℝ)))
      convert h2 using 1
      ext s
      simp only [hT, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic, sub_nonpos]
      tauto
    · simp [hT]
    · rintro s ⟨hs, hs0, hs1⟩ s₁ hs₁
      have h1 := h (γ s) (hγS s ⟨hs0, hs1.le⟩)
      have h2 : Tendsto γ (𝓝[>] s) (𝓝[S] γ s) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(hγc.tendsto s).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioc_mem_nhdsGT hs1] with s' hs'
        exact hγS s' ⟨hs0.trans hs'.1.le, hs'.2⟩
      obtain ⟨s', h3, h4⟩ := ((h2.eventually h1).and (Ioc_mem_nhdsGT hs₁)).exists
      refine ⟨s', ?_, h4⟩
      have h5 : 0 ≤ s' - s := sub_nonneg.2 h4.1.le
      rw [hγd, norm_smul, Real.norm_of_nonneg h5] at h3
      have h6 : ‖D (γ s) - D (γ 0)‖ ≤ K * (s * ‖y - z‖) := hs
      show ‖D (γ s') - D (γ 0)‖ ≤ K * (s' * ‖y - z‖)
      calc ‖D (γ s') - D (γ 0)‖ = ‖(D (γ s') - D (γ s)) + (D (γ s) - D (γ 0))‖ := by congr 1; abel
        _ ≤ K * ((s' - s) * ‖y - z‖) + K * (s * ‖y - z‖) := (norm_add_le _ _).trans (add_le_add h3 h6)
        _ = _ := by ring
  have h1 := hsub (right_mem_Icc.2 zero_le_one)
  have h2 : γ 1 = y := by simp [hγ]
  have h3 : γ 0 = z := by simp [hγ]
  simp only [hT, mem_ofPred_eq, h2, h3, one_mul] at h1
  rwa [dist_eq_norm, dist_eq_norm]

/-- **Pasting in `C^{1,1}`.** -/
theorem C11On.paste {ι : Type*} [Fintype ι] {M : Set E} (hM : IsOpen M) {G : E → F} {C : ι → Set E} (hC : ∀ i, IsClosed (C i))
    (hcov : ∀ x ∈ M, ∃ i, x ∈ C i) {A : ι → E → F} (hA : ∀ i, ContDiffOn ℝ 2 (A i) M) (hG : ∀ i, ∀ x ∈ M, x ∈ C i → G x = A i x)
    (hd : ∀ i j, ∀ x ∈ M, x ∈ C i → x ∈ C j → fderiv ℝ (A i) x = fderiv ℝ (A j) x) : C11On G M := by
  have hnear : ∀ x, ∀ᶠ y in 𝓝 x, ∀ i, y ∈ C i → x ∈ C i := fun x => eventually_all.2 fun i => by
    by_cases hx : x ∈ C i
    · exact Eventually.of_forall fun _ _ => hx
    · filter_upwards [(hC i).isOpen_compl.mem_nhds hx] with y hy h; exact absurd h hy
  have hAd : ∀ i, ∀ x ∈ M, HasFDerivAt (A i) (fderiv ℝ (A i) x) x := fun i x hx =>
    (((hA i).contDiffAt (hM.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hder : ∀ i, ∀ x ∈ M, x ∈ C i → HasFDerivAt G (fderiv ℝ (A i) x) x := fun i x hx hi => by
    rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
    intro c hc
    have h1 : ∀ᶠ y in 𝓝 x, ∀ j, x ∈ C j → ‖A j y - A j x - fderiv ℝ (A j) x (y - x)‖ ≤ c * ‖y - x‖ :=
      eventually_all.2 fun j => by
        have := (isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 (hAd j x hx))) hc
        filter_upwards [this] with y hy _ using hy
    filter_upwards [h1, hnear x, hM.mem_nhds hx] with y h2 h3 h4
    obtain ⟨j, hj⟩ := hcov y h4
    have h5 := h2 j (h3 j hj)
    rwa [hG j y h4 hj, hG j x hx (h3 j hj), hd i j x hx hi (h3 j hj)]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi⟩ := hcov x hx
    exact (hder i x hx hi).differentiableAt.differentiableWithinAt
  · have h1 : ∀ i, ∃ K : ℝ≥0, ∃ t ∈ 𝓝 x, LipschitzOnWith K (fderiv ℝ (A i)) t := fun i =>
      (((hA i).contDiffAt (hM.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
    choose K t ht hL using h1
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_all.2 ht).and (hM.mem_nhds hx))
    refine ⟨∑ i, K i, Metric.ball x r, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr), ?_⟩
    refine lipschitzOn_of_pointwise (convex_ball x r) fun p hp => ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hnear p), self_mem_nhdsWithin] with q h2 hq
    have hqM := (hr' q hq).2
    obtain ⟨i, hi⟩ := hcov q hqM
    rw [(hder i q hqM hi).fderiv, (hder i p (hr' p hp).2 (h2 i hi)).fderiv]
    have h3 := (hL i).dist_le_mul q ((hr' q hq).1 i) p ((hr' p hp).1 i)
    rw [dist_eq_norm, dist_eq_norm] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact_mod_cast Finset.single_le_sum (f := K) (fun _ _ => zero_le) (Finset.mem_univ i)

lemma C11On.mono {G : E → F} {M N : Set E} (h : C11On G M) (hN : N ⊆ M) : C11On G N := ⟨h.diff.mono hN, h.lip.mono hN⟩

lemma C11On.const (c : F) (M : Set E) : C11On (fun _ : E => c) M :=
  ⟨differentiableOn_const c, fun x _ => ⟨0, univ, univ_mem, by simp⟩⟩

lemma C11On.const_add {G : E → F} {M : Set E} (h : C11On G M) (c : F) : C11On (fun x => c + G x) M := by
  refine ⟨h.diff.const_add c, ?_⟩
  have : fderiv ℝ (fun x => c + G x) = fderiv ℝ G := by ext1 x; exact fderiv_const_add c
  rw [this]; exact h.lip

/-- Composition with a linear map. -/
lemma C11On.comp_clm {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {G : E → F} {M : Set E} (hM : IsOpen M) (h : C11On G M)
    (L : E' →L[ℝ] E) : C11On (fun x => G (L x)) (L ⁻¹' M) := by
  have hd : ∀ x ∈ L ⁻¹' M, HasFDerivAt (fun x => G (L x)) ((fderiv ℝ G (L x)).comp L) x := fun x hx =>
    ((h.diff (L x) hx).differentiableAt (hM.mem_nhds hx)).hasFDerivAt.comp x L.hasFDerivAt
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, fun x hx => ?_⟩
  obtain ⟨K, t, ht, hL⟩ := h.lip hx
  rw [hM.nhdsWithin_eq hx] at ht
  refine ⟨K * ‖L‖₊ * ‖L‖₊, L ⁻¹' (t ∩ M), mem_nhdsWithin_of_mem_nhds
    (L.continuous.continuousAt.preimage_mem_nhds (inter_mem ht (hM.mem_nhds hx))), LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  rw [(hd y hy.2).fderiv, (hd z hz.2).fderiv, dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.sub_comp]
  have h1 := hL.dist_le_mul _ hy.1 _ hz.1
  rw [dist_eq_norm, dist_eq_norm, ← map_sub] at h1
  calc ‖(fderiv ℝ G (L y) - fderiv ℝ G (L z)).comp L‖ ≤ ‖fderiv ℝ G (L y) - fderiv ℝ G (L z)‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (K * (‖L‖ * ‖y - z‖)) * ‖L‖ :=
      mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left (L.le_opNorm _) K.2)) (norm_nonneg _)
    _ = _ := by push_cast; ring
end paste

namespace Data

/-! ## Functions that are flat at `t = 0` -/

/-- `t⁻ⁿ α(4t/3)`. -/
def wt (n : ℕ) (t : ℝ) : ℝ := t⁻¹ ^ n * al (4 / 3 * t)
/-- `t⁻ⁿ α(4t/3) h(t, x/σ(t))`. -/
def fl (n : ℕ) (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := wt n p.1 * h (p.1, p.2 / sig p.1)

lemma wt_nonpos (n : ℕ) {t : ℝ} (ht : t ≤ 0) : wt n t = 0 := by
  unfold wt al; rw [expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]

lemma wt_shift (n : ℕ) (t : ℝ) : wt n t = t ^ 2 * wt (n + 2) t := by
  rcases le_or_gt t 0 with h | h
  · rw [wt_nonpos n h, wt_nonpos _ h, mul_zero]
  · unfold wt
    have h1 : t ^ 2 * t⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ h.ne', one_pow]
    rw [pow_add]; linear_combination (-(t⁻¹ ^ n * al (4 / 3 * t))) * h1

lemma wt_continuous (n : ℕ) : Continuous (wt n) := by
  have h1 := (expNegInvGlue.continuous_polynomial_eval_inv_mul (Polynomial.C ((4 / 3 : ℝ) ^ n) * Polynomial.X ^ n)).comp
    (continuous_const.mul continuous_id : Continuous fun t : ℝ => 4 / 3 * t)
  refine h1.congr fun t => ?_
  show Polynomial.eval (4 / 3 * t)⁻¹ (Polynomial.C ((4 / 3 : ℝ) ^ n) * Polynomial.X ^ n) * expNegInvGlue (4 / 3 * t) = wt n t
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]; rfl

lemma wt_hasDerivAt (n : ℕ) {t : ℝ} (ht : 0 < t) : HasDerivAt (wt n) (3 / 4 * wt (n + 2) t - n * wt (n + 1) t) t := by
  have h1 : HasDerivAt (fun s : ℝ => s⁻¹ ^ n * Real.exp (-(4 / 3 * s)⁻¹))
      ((n * t⁻¹ ^ (n - 1) * (-(t ^ 2)⁻¹)) * Real.exp (-(4 / 3 * t)⁻¹)
        + t⁻¹ ^ n * (Real.exp (-(4 / 3 * t)⁻¹) * (4 / 3 / (4 / 3 * t) ^ 2))) t := by
    have h2 := (hasDerivAt_inv ht.ne').pow n
    have h3 : HasDerivAt (fun s : ℝ => -(4 / 3 * s)⁻¹) (4 / 3 / (4 / 3 * t) ^ 2) t := by
      have h4 : HasDerivAt (fun s : ℝ => 4 / 3 * s) (4 / 3) t := by simpa using (hasDerivAt_id t).const_mul (4 / 3 : ℝ)
      refine (h4.inv (by positivity)).neg.congr_deriv ?_
      ring
    exact h2.mul h3.exp
  have h5 : ∀ {s : ℝ}, 0 < s → al (4 / 3 * s) = Real.exp (-(4 / 3 * s)⁻¹) := fun {s} hs => by
    have : 0 < 4 / 3 * s := by linarith
    simp only [al, expNegInvGlue, not_le.2 this, ite_false]
  have h6 : wt n =ᶠ[𝓝 t] fun s : ℝ => s⁻¹ ^ n * Real.exp (-(4 / 3 * s)⁻¹) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    unfold wt; rw [h5 hs]
  refine (h1.congr_of_eventuallyEq h6).congr_deriv ?_
  unfold wt; rw [h5 ht]
  generalize Real.exp (-(4 / 3 * t)⁻¹) = e
  have ht' := ht.ne'
  have h7 : (4 / 3 / (4 / 3 * t) ^ 2 : ℝ) = 3 / 4 * t⁻¹ ^ 2 := by field_simp
  have h8 : (t ^ 2)⁻¹ = t⁻¹ ^ 2 := (inv_pow t 2).symm
  rw [h7, h8]
  rcases n with _ | n
  · simp; ring
  · simp only [Nat.add_sub_cancel]; ring

/-- The operations that occur in the derivatives. -/
def opt (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ h q (1, 0)
def opz (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ h q (0, 1)
def opw (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := q.2 * fderiv ℝ h q (0, 1)

/-- The derivative of `fl n h`. -/
def dfl (n : ℕ) (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (3 / 4 * fl (n + 2) h p + fl n (opt h) p - n * fl (n + 1) h p - 2 * fl (n + 1) (opw h) p) • ContinuousLinearMap.fst ℝ ℝ ℝ
    + (20 * fl (n + 2) (opz h) p) • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma fl_nonpos (n : ℕ) (h : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p.1 ≤ 0) : fl n h p = 0 := by
  unfold fl; rw [wt_nonpos n hp, zero_mul]

lemma dfl_nonpos (n : ℕ) (h : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p.1 ≤ 0) : dfl n h p = 0 := by
  simp only [dfl, fl_nonpos _ _ hp]; simp

lemma hasFDerivAt_zet {p : ℝ × ℝ} (hp : 0 < p.1) : HasFDerivAt (fun p : ℝ × ℝ => p.2 / sig p.1)
    ((-(2 * (p.2 / sig p.1) / p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (20 / p.1 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasDerivAt (fun t : ℝ => 20 * (t ^ 2)⁻¹) (-(40 / p.1 ^ 3)) p.1 := by
    refine (((hasDerivAt_pow 2 p.1).inv (by positivity)).const_mul 20).congr_deriv ?_
    have := hp.ne'; field_simp; norm_num; ring
  have h2 := (h1.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).mul (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have h3 : (fun p : ℝ × ℝ => p.2 / sig p.1) = fun p : ℝ × ℝ => 20 * (p.1 ^ 2)⁻¹ * p.2 := by
    ext q; unfold sig; rw [div_div_eq_mul_div]; ring
  rw [h3]
  refine h2.congr_fderiv ?_
  have := hp.ne'
  ext
  · simp [sig]; field_simp; ring
  · simp [div_eq_mul_inv]

theorem fl_hasFDerivAt (n : ℕ) {h : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ ∞ h) (h2 : HasCompactSupport h) (p : ℝ × ℝ) :
    HasFDerivAt (fl n h) (dfl n h p) p := by
  rcases lt_trichotomy p.1 0 with hp | hp | hp
  · rw [dfl_nonpos n h hp.le]
    refine (hasFDerivAt_const (0:ℝ) p).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q hq
    exact fl_nonpos n h (le_of_lt hq)
  · rw [dfl_nonpos n h hp.le]
    obtain ⟨C, hC⟩ := h1.continuous.bounded_above_of_compact_support h2
    have h3 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, ‖wt (n + 2) q.1‖ < ‖wt (n + 2) p.1‖ + 1 :=
      (((wt_continuous (n + 2)).comp continuous_fst).norm.continuousAt (x := p)).eventually (gt_mem_nhds (lt_add_one _))
    refine IsBigO.hasFDerivAt (n := 2) (IsBigO.of_bound ((‖wt (n + 2) p.1‖ + 1) * C) ?_) one_lt_two
    filter_upwards [h3] with q hq
    have h4 : ‖q.1‖ ≤ ‖q - p‖ := by
      have h5 := norm_fst_le (q - p)
      rwa [Prod.fst_sub, hp, sub_zero] at h5
    have h6 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    rw [fl, wt_shift, norm_mul, norm_mul, norm_pow, norm_pow, norm_norm]
    calc ‖q.1‖ ^ 2 * ‖wt (n + 2) q.1‖ * ‖h (q.1, q.2 / sig q.1)‖ ≤ ‖q - p‖ ^ 2 * (‖wt (n + 2) p.1‖ + 1) * C := by
          gcongr; exact hC _
      _ = _ := by ring
  · have h3 := (wt_hasDerivAt n hp).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have h4 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).prodMk (hasFDerivAt_zet hp)
    have h5 : HasFDerivAt h (fderiv ℝ h (p.1, p.2 / sig p.1)) (p.1, p.2 / sig p.1) :=
      ((h1.differentiable (by simp)) _).hasFDerivAt
    have h6 := h3.mul (h5.comp p h4)
    refine h6.congr_fderiv ?_
    have hl : ∀ (l : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ), l (a, b) = a * l (1, 0) + b * l (0, 1) := fun l a b => by
      rw [show ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) by simp, map_add, map_smul, map_smul]; simp
    have hp' := hp.ne'
    have e1 : wt (n + 1) p.1 = wt n p.1 / p.1 := by unfold wt; rw [pow_succ, div_eq_mul_inv]; ring
    have e2 : wt (n + 2) p.1 = wt n p.1 / p.1 ^ 2 := by unfold wt; rw [pow_add, div_eq_mul_inv _ (p.1 ^ 2), ← inv_pow]; ring
    ext
    · simp only [dfl, fl, opt, opz, opw, Function.comp, ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, mul_one, mul_zero, add_zero]
      rw [hl, e1, e2]; field_simp; ring
    · simp only [dfl, fl, opt, opz, opw, Function.comp, ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, mul_one, mul_zero, zero_add, add_zero]
      rw [hl, e2]; field_simp; ring

/-- **The flat functions are smooth on the whole plane.** -/
theorem fl_contDiff (k : ℕ) : ∀ (n : ℕ) (h : ℝ × ℝ → ℝ), ContDiff ℝ ∞ h → HasCompactSupport h → ContDiff ℝ k (fl n h) := by
  induction k with
  | zero => intro n h h1 h2
            exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun p => (fl_hasFDerivAt n h1 h2 p).continuousAt)
  | succ k ih =>
    intro n h h1 h2
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨dfl n h, ?_, fl_hasFDerivAt n h1 h2⟩
    have hf : ContDiff ℝ ∞ (fderiv ℝ h) := h1.fderiv_right (by simp)
    have c1 : ContDiff ℝ ∞ (opt h) := hf.clm_apply contDiff_const
    have c2 : ContDiff ℝ ∞ (opz h) := hf.clm_apply contDiff_const
    have c3 : ContDiff ℝ ∞ (opw h) := contDiff_snd.mul c2
    have s1 : HasCompactSupport (opt h) := h2.fderiv_apply ℝ (1, 0)
    have s2 : HasCompactSupport (opz h) := h2.fderiv_apply ℝ (0, 1)
    have s3 : HasCompactSupport (opw h) := s2.mul_left (f := fun q : ℝ × ℝ => q.2)
    exact (((((contDiff_const.mul (ih _ _ h1 h2)).add (ih _ _ c1 s1)).sub (contDiff_const.mul (ih _ _ h1 h2))).sub
      (contDiff_const.mul (ih _ _ c3 s3))).smul contDiff_const).add ((contDiff_const.mul (ih _ _ c2 s2)).smul contDiff_const)

end Data
end Flexibility
