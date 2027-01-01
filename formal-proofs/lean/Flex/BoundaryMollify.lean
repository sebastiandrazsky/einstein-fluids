import Flex.BoundaryApply
import Flex.BoundaryBianchi

/-!
# Boundary step, part 4b: smooth approximation of a metric of class `C^{1,1}`

`approx_metric`: near a compact set a metric of class `C^{1,1}` is a limit of smooth metrics; the metrics and their first
derivatives converge, the second derivatives stay bounded and converge almost everywhere.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise NNReal Convolution
noncomputable section
namespace Flexibility

variable {m : ℕ}

/-! ## Lipschitz functions -/

/-- The product of locally Lipschitz functions. -/
lemma locLip_mul {f h : Pt m → ℝ} {S : Set (Pt m)} (hf : LocallyLipschitzOn S f) (hh : LocallyLipschitzOn S h) :
    LocallyLipschitzOn S fun x => f x * h x := by
  intro x hx
  obtain ⟨K₁, t₁, ht₁, h1⟩ := hf hx
  obtain ⟨K₂, t₂, ht₂, h2⟩ := hh hx
  have c1 := (hf.continuousOn x hx).abs.eventually (gt_mem_nhds (show |f x| < |f x| + 1 by linarith))
  have c2 := (hh.continuousOn x hx).abs.eventually (gt_mem_nhds (show |h x| < |h x| + 1 by linarith))
  set A := |f x| + 1 with hA
  set B := |h x| + 1 with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨⟨A * K₂ + B * K₁, by positivity⟩, t₁ ∩ t₂ ∩ ({y | |f y| < A} ∩ {y | |h y| < B}),
    inter_mem (inter_mem ht₁ ht₂) (inter_mem c1 c2), LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  have e1 := h1.dist_le_mul y hy.1.1 z hz.1.1
  have e2 := h2.dist_le_mul y hy.1.2 z hz.1.2
  have e3 : |f y| ≤ A := (show |f y| < A from hy.2.1).le
  have e4 : |h z| ≤ B := (show |h z| < B from hz.2.2).le
  rw [Real.dist_eq] at e1 e2 ⊢
  show |f y * h y - f z * h z| ≤ (A * K₂ + B * K₁) * dist y z
  have e5 : f y * h y - f z * h z = f y * (h y - h z) + h z * (f y - f z) := by ring
  rw [e5]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have e6 := mul_le_mul e3 e2 (abs_nonneg _) hA0
  have e7 := mul_le_mul e4 e1 (abs_nonneg _) hB0
  linarith

/-- A locally Lipschitz function with compact support is Lipschitz. -/
lemma lip_of_compact {w : Pt m → ℝ} (h : LocallyLipschitz w) (hc : HasCompactSupport w) : ∃ C : ℝ≥0, LipschitzWith C w := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : Pt m)
  obtain ⟨C, hC⟩ := (h.locallyLipschitzOn (s := Metric.closedBall (0 : Pt m) (R + 1))).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous h.continuous
  have h0 : ∀ x, x ∉ Metric.closedBall (0 : Pt m) R → w x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hR h)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have key : ∀ x y, x ∈ Metric.closedBall (0 : Pt m) R → dist (w x) (w y) ≤ max (C:ℝ) B * dist x y := fun x y hx => by
    by_cases hy : y ∈ Metric.closedBall (0 : Pt m) (R + 1)
    · exact (hC.dist_le_mul x (Metric.closedBall_subset_closedBall (by linarith) hx) y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    · have h1 : w y = 0 := h0 y fun h => hy (Metric.closedBall_subset_closedBall (by linarith) h)
      have h2 : 1 ≤ dist x y := by
        rw [Metric.mem_closedBall] at hx hy
        have := dist_triangle y x 0
        rw [dist_comm y x] at this
        linarith
      rw [h1, dist_zero_right]
      calc ‖w x‖ ≤ B := hB x
        _ ≤ max (C:ℝ) B * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (hB0.trans (le_max_right _ _))
  refine ⟨⟨max (C:ℝ) B, hB0.trans (le_max_right _ _)⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  show dist (w x) (w y) ≤ max (C:ℝ) B * dist x y
  by_cases hx : x ∈ Metric.closedBall (0 : Pt m) R
  · exact key x y hx
  · by_cases hy : y ∈ Metric.closedBall (0 : Pt m) R
    · rw [dist_comm, dist_comm x y]; exact key y x hy
    · rw [h0 x hx, h0 y hy, dist_self]
      exact mul_nonneg (hB0.trans (le_max_right _ _)) dist_nonneg

variable (P : Fin 4 → Pt m)

lemma pd_bound {w : Pt m → ℝ} {C : ℝ≥0} (h : LipschitzWith C w) (a : Fin 4) (x : Pt m) : |pd P a w x| ≤ C * ‖P a‖ := by
  have h1 := norm_fderiv_le_of_lipschitz ℝ h (x₀ := x)
  exact ((fderiv ℝ w x).le_opNorm (P a)).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

/-! ## Mollification -/

/-- `∫ φ(t) w(x - t) dt`. -/
def moll (φ : ContDiffBump (0 : Pt m)) (w : Pt m → ℝ) (x : Pt m) : ℝ := ∫ t, φ.normed volume t * w (x - t)

variable (φ : ContDiffBump (0 : Pt m))

lemma moll_smooth {w : Pt m → ℝ} (hw : LocallyIntegrable w) : ContDiff ℝ ∞ (moll φ w) := by
  have h1 : ContDiff ℝ ∞ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) :=
    (φ.hasCompactSupport_normed (μ := (volume : Measure (Pt m)))).contDiff_convolution_left (n := ⊤) _ φ.contDiff_normed hw
  exact h1

lemma moll_bound {w : Pt m → ℝ} {B : ℝ} (hw : ∀ x, |w x| ≤ B) (x : Pt m) : |moll φ w x| ≤ B := by
  have h1 : ‖∫ t, φ.normed volume t * w (x - t)‖ ≤ ∫ t, φ.normed volume t * B := by
    refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _) (Eventually.of_forall fun t => ?_)
    rw [norm_mul, Real.norm_of_nonneg (φ.nonneg_normed t), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hw _) (φ.nonneg_normed t)
  rwa [integral_mul_const, φ.integral_normed, one_mul] at h1

lemma moll_close {w : Pt m → ℝ} {C : ℝ≥0} (hw : LipschitzWith C w) (x : Pt m) : |moll φ w x - w x| ≤ C * φ.rOut := by
  have h1 := φ.dist_normed_convolution_le (μ := (volume : Measure (Pt m))) (g := w) (x₀ := x) (ε := C * φ.rOut)
    hw.continuous.aestronglyMeasurable fun y hy =>
      (hw.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hy).le C.coe_nonneg)
  exact h1

/-- Derivative of the mollification of a Lipschitz function. -/
lemma moll_pd {w : Pt m → ℝ} {C : ℝ≥0} (hw : LipschitzWith C w) (a : Fin 4) (x : Pt m) :
    pd P a (moll φ w) x = moll φ (pd P a w) x := by
  set k := φ.normed (volume : Measure (Pt m)) with hk
  have hkc : Continuous k := φ.continuous_normed
  have hks : HasCompactSupport k := φ.hasCompactSupport_normed
  have hint : ∀ y, Integrable fun t => k t * w (y - t) := fun y =>
    Continuous.integrable_of_hasCompactSupport (hkc.mul (hw.continuous.comp (by fun_prop))) hks.mul_right
  have hae : ∀ᵐ t : Pt m, DifferentiableAt ℝ w (x - t) := by
    have h1 := hw.ae_differentiableAt (μ := (volume : Measure (Pt m)))
    exact (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae h1
  have hm : Measurable fun t => fderiv ℝ w (x - t) := (measurable_fderiv ℝ w).comp (measurable_const.sub measurable_id)
  have h := hasFDerivAt_integral_of_dominated_loc_of_lip (μ := (volume : Measure (Pt m))) (𝕜 := ℝ)
    (F := fun y t => k t * w (y - t)) (F' := fun t => k t • fderiv ℝ w (x - t)) (x₀ := x) (s := Set.univ)
    (bound := fun t => k t * C) Filter.univ_mem (Eventually.of_forall fun y => (hint y).aestronglyMeasurable) (hint x)
    (hkc.measurable.smul hm).aestronglyMeasurable
    (Eventually.of_forall fun t => LipschitzOnWith.of_dist_le_mul fun y _ z _ => by
      have h1 := hw.dist_le_mul (y - t) (z - t)
      rw [dist_sub_right] at h1
      rw [Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq, Real.coe_nnabs, abs_mul, abs_of_nonneg C.coe_nonneg, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    (φ.integrable_normed.mul_const _)
    (hae.mono fun t ht => by
      have h1 : HasFDerivAt (fun y => w (y - t)) (fderiv ℝ w (x - t)) x := by
        have h2 := HasFDerivAt.comp (g := w) x (f := fun y => y - t) ht.hasFDerivAt ((hasFDerivAt_id x).sub_const t)
        rwa [ContinuousLinearMap.comp_id] at h2
      exact h1.const_mul (k t))
  have h2 : pd P a (moll φ w) x = (∫ t, k t • fderiv ℝ w (x - t)) (P a) := by
    unfold pd; rw [show moll φ w = fun y => ∫ t, k t * w (y - t) from rfl, h.2.fderiv]
  rw [h2, ContinuousLinearMap.integral_apply h.1]
  rfl

/-- The mollifiers of radius `1/(n+1)`. -/
def bump (n : ℕ) : ContDiffBump (0 : Pt m) := ⟨1 / (2 * ((n:ℝ) + 1)), 1 / ((n:ℝ) + 1), by positivity, by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; have : (0:ℝ) < (n:ℝ) + 1 := by positivity
  linarith⟩

lemma bump_out (n : ℕ) : (bump n : ContDiffBump (0 : Pt m)).rOut = 1 / ((n:ℝ) + 1) := rfl

lemma bump_tendsto : Tendsto (fun n => (bump n : ContDiffBump (0 : Pt m)).rOut) atTop (𝓝 0) := by
  simp only [bump_out]; exact tendsto_one_div_add_atTop_nhds_zero_nat

lemma moll_ae {w : Pt m → ℝ} (hw : LocallyIntegrable w) : ∀ᵐ x, Tendsto (fun n => moll (bump n) w x) atTop (𝓝 (w x)) := by
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := (volume : Measure (Pt m)))
    (φ := fun n => (bump n : ContDiffBump (0 : Pt m))) (K := 2) bump_tendsto
    (Eventually.of_forall fun n => by
      show 1 / ((n:ℝ) + 1) ≤ 2 * (1 / (2 * ((n:ℝ) + 1)))
      have h0 : (0:ℝ) < (n:ℝ) + 1 := by positivity
      exact le_of_eq (by field_simp)) hw
  exact h

lemma tendsto_moll {w : Pt m → ℝ} {C : ℝ≥0} (hw : LipschitzWith C w) (x : Pt m) :
    Tendsto (fun n => moll (bump n) w x) atTop (𝓝 (w x)) := by
  have h1 : Tendsto (fun n => (C:ℝ) * (bump n : ContDiffBump (0 : Pt m)).rOut) atTop (𝓝 0) := by
    simpa using (bump_tendsto (m := m)).const_mul (C:ℝ)
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => moll_close (bump n) hw x) h1)

/-! ## The cutoff of a function of class `C^{1,1}` -/

lemma C11On.lip0 {M : Set (Pt m)} (hM : IsOpen M) {f : Pt m → ℝ} (h : C11On f M) : LocallyLipschitzOn M f := by
  intro x hx
  obtain ⟨K, t, ht, h1⟩ := (((h.contDiffOn hM).contDiffAt (hM.mem_nhds hx)).of_le le_rfl).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, h1⟩

lemma C11On.lip1 {M : Set (Pt m)} {f : Pt m → ℝ} (h : C11On f M) (a : Fin 4) : LocallyLipschitzOn M (pd P a f) := by
  intro x hx
  obtain ⟨K, t, ht, h1⟩ := h.lip hx
  refine ⟨K * ‖P a‖₊, t, ht, LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  have h2 := h1.dist_le_mul y hy z hz
  rw [dist_eq_norm] at h2 ⊢
  have h3 : pd P a f y - pd P a f z = (fderiv ℝ f y - fderiv ℝ f z) (P a) := rfl
  rw [h3]
  refine ((fderiv ℝ f y - fderiv ℝ f z).le_opNorm (P a)).trans ?_
  push_cast
  calc ‖fderiv ℝ f y - fderiv ℝ f z‖ * ‖P a‖ ≤ K * dist y z * ‖P a‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = _ := by ring

/-- `v = χ f` with a cutoff function `χ` with support in `M`: `v` and its first derivatives are Lipschitz. -/
lemma cutoff_lip {M : Set (Pt m)} (hM : IsOpen M) {f χ : Pt m → ℝ} (h : C11On f M) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ M) :
    ∃ C : ℝ≥0, LipschitzWith C (fun x => χ x * f x) ∧ ∀ a, LipschitzWith C (pd P a fun x => χ x * f x) := by
  have hloc : ∀ {w : Pt m → ℝ}, LocallyLipschitzOn M w → (∀ x, x ∉ tsupport χ → w =ᶠ[𝓝 x] fun _ => 0) →
      LocallyLipschitz w := fun {w} h1 h2 x => by
    by_cases hx : x ∈ M
    · obtain ⟨K, t, ht, h3⟩ := h1 hx
      exact ⟨K, t, by rwa [hM.nhdsWithin_eq hx] at ht, h3⟩
    · refine ⟨0, {y | w y = 0}, h2 x fun h => hx (hs h), LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
      rw [show w y = 0 from hy, show w z = 0 from hz]; simp
  have hz : ∀ x, x ∉ tsupport χ → (fun x => χ x * f x) =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    rw [hy]; simp
  have hcv : HasCompactSupport fun x => χ x * f x := hc.mul_right
  have hχ1 : LocallyLipschitz χ := (hχ.of_le (by norm_cast)).locallyLipschitz
  have hχ2 : ∀ a, LocallyLipschitz (pd P a χ) := fun a =>
    ((contDiffOn_univ.1 (contDiffOn_pd P isOpen_univ hχ.contDiffOn a)).of_le (by norm_cast)).locallyLipschitz
  obtain ⟨C₀, h0⟩ := lip_of_compact (hloc (locLip_mul hχ1.locallyLipschitzOn (h.lip0 hM)) hz) hcv
  have h1 : ∀ a, ∃ C : ℝ≥0, LipschitzWith C (pd P a fun x => χ x * f x) := fun a => by
    refine lip_of_compact (hloc ?_ fun x hx => ?_) (hcv.fderiv_apply ℝ (P a))
    · have h2 : LocallyLipschitzOn M fun x => pd P a χ x * f x + χ x * pd P a f x := by
        have e1 := locLip_mul (hχ2 a).locallyLipschitzOn (h.lip0 hM)
        have e2 := locLip_mul hχ1.locallyLipschitzOn (h.lip1 P a)
        intro x hx
        obtain ⟨K₁, t₁, ht₁, k1⟩ := e1 hx
        obtain ⟨K₂, t₂, ht₂, k2⟩ := e2 hx
        exact ⟨K₁ + K₂, t₁ ∩ t₂, inter_mem ht₁ ht₂, (k1.mono Set.inter_subset_left).add (k2.mono Set.inter_subset_right)⟩
      intro x hx
      obtain ⟨K, t, ht, k⟩ := h2 hx
      refine ⟨K, t ∩ M, inter_mem ht self_mem_nhdsWithin, fun y hy z hz => ?_⟩
      have e : ∀ y ∈ M, pd P a (fun x => χ x * f x) y = pd P a χ y * f y + χ y * pd P a f y := fun y hy =>
        pd_mul P (hχ.contDiffAt.differentiableAt (by simp)) ((h.diff y hy).differentiableAt (hM.mem_nhds hy))
      rw [e y hy.2, e z hz.2]
      exact k hy.1 hz.1
    · filter_upwards [(hz x hx).eventuallyEq_nhds] with y hy
      rw [pd_congr P hy, pd_const]
  choose C₁ hC₁ using h1
  refine ⟨C₀ + ∑ a, C₁ a, h0.weaken le_self_add, fun a => (hC₁ a).weaken ?_⟩
  exact (Finset.single_le_sum (f := C₁) (fun _ _ => zero_le) (Finset.mem_univ a)).trans le_add_self

/-! ## The energy tensor as a function of the 2-jet -/

/-- `energy_eq_jet` at a point where the first derivatives are differentiable. -/
theorem energy_eq_jet' {g : Pt m → Mat4} {x : Pt m} (hg : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x)
    (h2 : ∀ f a b, DifferentiableAt ℝ (pd P f fun y => g y a b) x) (hd : (g x).det ≠ 0) :
    energy P g x = jetT (g x) (j1 P g x) (j2 P g x) := by
  have h1 : DifferentiableAt ℝ g x := differentiableAt_pi.2 fun a => differentiableAt_pi.2 fun b => hg a b
  have key : ∀ e a b c, pd P e (fun y => christoffel P g y a b c) x = jetDChr (g x) (j1 P g x) (j2 P g x) e a b c := by
    intro e a b c
    have hinv := fun a d => pd_inv P h1 hd e a d
    have h3 : ∀ d, DifferentiableAt ℝ (fun y => pd P b (fun y => g y d c) y + pd P c (fun y => g y d b) y
        - pd P d (fun y => g y b c) y) x := fun d => ((h2 _ _ _).fun_add (h2 _ _ _)).fun_sub (h2 _ _ _)
    unfold christoffel
    rw [pd_const_mul P _ (DifferentiableAt.fun_sum fun d _ => (hinv a d).1.fun_mul (h3 d)),
      pd_sum P _ fun d _ => (hinv a d).1.fun_mul (h3 d), jetDChr]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [pd_mul P (hinv a d).1 (h3 d), pd_sub P ((h2 _ _ _).fun_add (h2 _ _ _)) (h2 _ _ _),
      pd_add P (h2 _ _ _) (h2 _ _ _), (hinv a d).2]
    rfl
  have hr : ∀ b c, ricci P g x b c = jetRic (g x) (j1 P g x) (j2 P g x) b c := fun b c => by
    unfold ricci jetRic
    simp only [key]
    rfl
  unfold energy jetT einOfRic einstein einsteinLow scalarCurv
  simp only [hr]

/-! ## The approximation -/

/-- **Smooth approximation of a metric of class `C^{1,1}`** near a compact set `K ⊆ M`. The 2-jets of the smooth
metrics `G n` stay in a compact set of jets with `det ≠ 0` and converge almost everywhere on `K`. -/
theorem approx_metric {M K : Set (Pt m)} (hM : IsOpen M) (hK : IsCompact K) (hKM : K ⊆ M) {g : Pt m → Mat4}
    (hg : ∀ a b, C11On (fun x => g x a b) M) (hs : ∀ x ∈ M, (g x).IsSymm) (hd : ∀ x ∈ M, (g x).det ≠ 0) :
    ∃ (G : ℕ → Pt m → Mat4) (C : Set (Mat4 × Jet1 × Jet2)), (∀ n, ContDiff ℝ ∞ (G n)) ∧ (∀ n x, (G n x).IsSymm) ∧
      IsCompact C ∧ (∀ z ∈ C, z.1.det ≠ 0) ∧ (∀ n, ∀ x ∈ K, (G n x, j1 P (G n) x, j2 P (G n) x) ∈ C) ∧
      ∀ᵐ x, x ∈ K → Tendsto (fun n => (G n x, j1 P (G n) x, j2 P (G n) x)) atTop (𝓝 (g x, j1 P g x, j2 P g x)) ∧
        energy P g x = jetT (g x) (j1 P g x) (j2 P g x) := by
  obtain ⟨χ, c1, -, c3, c4, V, hV, hKV, c5⟩ := exists_cutoff hK hM hKM
  let v : Fin 4 → Fin 4 → Pt m → ℝ := fun a b x => χ x * g x a b
  choose C₀ hC₀ hC₁ using fun a b => cutoff_lip P hM (hg a b) c1 c3 c4
  let G : ℕ → Pt m → Mat4 := fun n x => Matrix.of fun a b => moll (bump n) (v a b) x
  have hvloc : ∀ a b, LocallyIntegrable (v a b) := fun a b => (hC₀ a b).continuous.locallyIntegrable
  have hGs : ∀ n, ContDiff ℝ ∞ (G n) := fun n =>
    contDiff_pi.2 fun a => contDiff_pi.2 fun b => moll_smooth (bump n) (hvloc a b)
  have hsym : ∀ n x, (G n x).IsSymm := fun n x => by
    refine Matrix.IsSymm.ext fun a b => ?_
    have h1 : v b a = v a b := by
      ext y
      by_cases hy : y ∈ tsupport χ
      · show χ y * g y b a = χ y * g y a b
        rw [(hs y (c4 hy)).apply a b]
      · show χ y * g y b a = χ y * g y a b
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
    show moll (bump n) (v b a) x = moll (bump n) (v a b) x
    rw [h1]
  -- the jets of `v` are the jets of `g` on `K`
  have hvg : ∀ x ∈ K, ∀ a b, (fun y => g y a b) =ᶠ[𝓝 x] v a b := fun x hx a b => by
    filter_upwards [hV.mem_nhds (hKV hx)] with y hy
    show g y a b = χ y * g y a b
    rw [c5 y hy, one_mul]
  have hvg1 : ∀ x ∈ K, ∀ d a b, pd P d (fun y => g y a b) =ᶠ[𝓝 x] pd P d (v a b) := fun x hx d a b => by
    filter_upwards [(hvg x hx a b).eventuallyEq_nhds] with y hy using pd_congr P hy
  have hG1 : ∀ n d a b, pd P d (fun y => G n y a b) = moll (bump n) (pd P d (v a b)) := fun n d a b =>
    funext fun x => moll_pd P (bump n) (hC₀ a b) d x
  have hG2 : ∀ n c d a b, pd P c (pd P d fun y => G n y a b) = moll (bump n) (pd P c (pd P d (v a b))) :=
    fun n c d a b => by rw [hG1]; exact funext fun x => moll_pd P (bump n) (hC₁ a b d) c x
  -- a common Lipschitz constant and bounds
  set Λ : ℝ≥0 := ∑ a, ∑ b, C₀ a b with hΛ
  have hΛ1 : ∀ a b, C₀ a b ≤ Λ := fun a b =>
    (Finset.single_le_sum (f := fun b => C₀ a b) (fun _ _ => zero_le) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, C₀ a b) (fun _ _ => zero_le) (Finset.mem_univ a))
  set p : ℝ := ∑ a, ‖P a‖ with hp
  have hp1 : ∀ a, ‖P a‖ ≤ p := fun a => Finset.single_le_sum (f := fun a => ‖P a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  have hp0 : 0 ≤ p := (norm_nonneg _).trans (hp1 0)
  have hb2 : ∀ c d a b x, |pd P c (pd P d (v a b)) x| ≤ Λ * p := fun c d a b x =>
    (pd_bound P (hC₁ a b d) c x).trans (mul_le_mul (NNReal.coe_le_coe.2 (hΛ1 a b)) (hp1 c) (norm_nonneg _) Λ.coe_nonneg)
  -- the compact set of jets
  let J : Pt m → Mat4 × Jet1 := fun x => (g x, j1 P g x)
  have hJc : ContinuousOn J K := by
    have h1 : ContinuousOn g M := continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => (hg a b).diff.continuousOn
    have h2 : ContinuousOn (j1 P g) M := continuousOn_pi.2 fun d => continuousOn_pi.2 fun a => continuousOn_pi.2 fun b =>
      ((hg a b).lip1 P d).continuousOn
    exact (h1.prodMk h2).mono hKM
  have hopen : IsOpen {z : Mat4 × Jet1 | z.1.det ≠ 0} :=
    isOpen_ne_fun ((continuous_id.matrix_det).comp continuous_fst) continuous_const
  obtain ⟨δ, hδ, hδ'⟩ := (hK.image_of_continuousOn hJc).exists_cthickening_subset_open hopen
    (by rintro _ ⟨x, hx, rfl⟩; exact hd x (hKM hx))
  have hcomp : IsCompact (Metric.cthickening δ (J '' K)) := (hK.image_of_continuousOn hJc).cthickening
  let C : Set (Mat4 × Jet1 × Jet2) := {z | (z.1, z.2.1) ∈ Metric.cthickening δ (J '' K) ∧
    z.2.2 ∈ Metric.closedBall (0 : Jet2) (Λ * p)}
  have hC : IsCompact C := by
    have h1 : C = (fun w : (Mat4 × Jet1) × Jet2 => (w.1.1, w.1.2, w.2)) ''
        (Metric.cthickening δ (J '' K) ×ˢ Metric.closedBall (0 : Jet2) (Λ * p)) := by
      ext ⟨a, b, c⟩
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨((a, b), c), ⟨h1, h2⟩, rfl⟩
      · rintro ⟨⟨⟨a', b'⟩, c'⟩, ⟨h1, h2⟩, h3⟩
        simp only [Prod.mk.injEq] at h3
        obtain ⟨rfl, rfl, rfl⟩ := h3
        exact ⟨h1, h2⟩
    rw [h1]
    exact (hcomp.prod (isCompact_closedBall _ _)).image (by fun_prop)
  -- closeness of the first jets
  have hdist : ∀ n, ∀ x ∈ K, dist ((G n x, j1 P (G n) x) : Mat4 × Jet1) (J x) ≤ Λ * (1 / ((n:ℝ) + 1)) := fun n x hx => by
    have h0 : 0 ≤ (Λ:ℝ) * (1 / ((n:ℝ) + 1)) := by positivity
    have hle : ∀ a b, (C₀ a b : ℝ) * (bump n : ContDiffBump (0 : Pt m)).rOut ≤ Λ * (1 / ((n:ℝ) + 1)) := fun a b =>
      mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hΛ1 a b)) (by rw [bump_out]; positivity)
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · refine (dist_pi_le_iff h0).2 fun a => (dist_pi_le_iff h0).2 fun b => ?_
      show |moll (bump n) (v a b) x - g x a b| ≤ _
      rw [show g x a b = v a b x from (hvg x hx a b).self_of_nhds]
      exact (moll_close (bump n) (hC₀ a b) x).trans (hle a b)
    · refine (dist_pi_le_iff h0).2 fun d => (dist_pi_le_iff h0).2 fun a => (dist_pi_le_iff h0).2 fun b => ?_
      show |pd P d (fun y => G n y a b) x - pd P d (fun y => g y a b) x| ≤ _
      rw [hG1, (hvg1 x hx d a b).self_of_nhds]
      exact (moll_close (bump n) (hC₁ a b d) x).trans (hle a b)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n, N ≤ n → (Λ:ℝ) * (1 / ((n:ℝ) + 1)) ≤ δ := by
    have h1 : Tendsto (fun n : ℕ => (Λ:ℝ) * (1 / ((n:ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (Λ:ℝ)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hδ))
    exact ⟨N, fun n hn => (hN n hn).le⟩
  refine ⟨fun n => G (n + N), C, fun n => hGs _, fun n => hsym _, hC, fun z hz => hδ' hz.1, fun n x hx => ⟨?_, ?_⟩, ?_⟩
  · exact Metric.mem_cthickening_of_dist_le _ (J x) δ _ ⟨x, hx, rfl⟩ ((hdist (n + N) x hx).trans (hN _ (Nat.le_add_left _ _)))
  · have h0 : 0 ≤ (Λ:ℝ) * p := by positivity
    rw [Metric.mem_closedBall]
    refine (dist_pi_le_iff h0).2 fun c => (dist_pi_le_iff h0).2 fun d => (dist_pi_le_iff h0).2 fun a =>
      (dist_pi_le_iff h0).2 fun b => ?_
    show dist (pd P c (pd P d fun y => G (n + N) y a b) x) 0 ≤ _
    rw [Real.dist_eq, sub_zero, hG2]
    exact moll_bound _ (hb2 c d a b) x
  · -- convergence almost everywhere
    have hm2 : ∀ c d a b, LocallyIntegrable (pd P c (pd P d (v a b))) := fun c d a b => by
      have h1 : Measurable (pd P c (pd P d (v a b))) := measurable_fderiv_apply_const ℝ _ _
      refine (locallyIntegrable_const (Λ * p : ℝ)).mono h1.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      exact hb2 c d a b x
    have a1 : ∀ᵐ x, ∀ c d a b, Tendsto (fun n => moll (bump n) (pd P c (pd P d (v a b))) x) atTop
        (𝓝 (pd P c (pd P d (v a b)) x)) :=
      ae_all_iff.2 fun c => ae_all_iff.2 fun d => ae_all_iff.2 fun a => ae_all_iff.2 fun b => moll_ae (hm2 c d a b)
    have a2 : ∀ᵐ x, ∀ d a b, DifferentiableAt ℝ (pd P d (v a b)) x :=
      ae_all_iff.2 fun d => ae_all_iff.2 fun a => ae_all_iff.2 fun b => (hC₁ a b d).ae_differentiableAt
    filter_upwards [a1, a2] with x h1 h2 hx
    refine ⟨?_, ?_⟩
    · have hsh := tendsto_add_atTop_nat N
      refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
      · refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
        rw [show g x a b = v a b x from (hvg x hx a b).self_of_nhds]
        exact (tendsto_moll (hC₀ a b) x).comp hsh
      · refine tendsto_pi_nhds.2 fun d => tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
        show Tendsto (fun n => pd P d (fun y => G (n + N) y a b) x) atTop (𝓝 (pd P d (fun y => g y a b) x))
        rw [(hvg1 x hx d a b).self_of_nhds]
        simp only [hG1]
        exact (tendsto_moll (hC₁ a b d) x).comp hsh
      · refine tendsto_pi_nhds.2 fun c => tendsto_pi_nhds.2 fun d => tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
        show Tendsto (fun n => pd P c (pd P d fun y => G (n + N) y a b) x) atTop (𝓝 (pd P c (pd P d fun y => g y a b) x))
        rw [pd_congr P (hvg1 x hx d a b)]
        simp only [hG2]
        exact (h1 c d a b).comp hsh
    · refine energy_eq_jet' P (fun a b => ((hg a b).diff x (hKM hx)).differentiableAt (hM.mem_nhds (hKM hx)))
        (fun f a b => (h2 f a b).congr_of_eventuallyEq (hvg1 x hx f a b)) (hd x (hKM hx))

end Flexibility
