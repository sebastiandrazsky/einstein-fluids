import Flex.ShockMain

/-!
# Gluing at the plane `x¹ = 0`

`half A B` is `A` for `x¹ < 0` and `B` for `x¹ ≥ 0`.

* `C11On.half`: if `A`, `B` are smooth and agree with their first derivatives on the plane, the glued function is `C^{1,1}`.
* `half_weak`: two conserved currents with equal flux through the plane give a conserved current.
* `half_entropy`: if the flux goes from `x¹ < 0` to `x¹ > 0` and `s₋ ≤ s₊`, the entropy production is nonnegative.
-/

open Matrix MeasureTheory Filter Topology Set
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Shock

/-- `A` for `x¹ < 0`, `B` for `x¹ ≥ 0`. -/
def half {E : Type*} (A B : Pt 4 → E) (x : Pt 4) : E := if x 1 < 0 then A x else B x

section
variable {E : Type*} {A B : Pt 4 → E} {x : Pt 4}
lemma half_neg (h : x 1 < 0) : half A B x = A x := ite_eq_left h
lemma half_pos (h : 0 ≤ x 1) : half A B x = B x := ite_eq_right (not_lt.2 h)
lemma half_eventually_neg (h : x 1 < 0) : half A B =ᶠ[𝓝 x] A :=
  ((continuous_apply 1).continuousAt.eventually (gt_mem_nhds h)).mono fun _ hy => half_neg hy
lemma half_eventually_pos (h : 0 < x 1) : half A B =ᶠ[𝓝 x] B :=
  ((continuous_apply 1).continuousAt.eventually (lt_mem_nhds h)).mono fun _ hy => half_pos (le_of_lt hy)
end

lemma plane_null : ∀ᵐ x : Pt 4, x 1 ≠ 0 := by
  have h := level_null (m := 4) (F := fun x => x 1) (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1) isOpen_univ convex_univ (v := std 1) fun x _ => by
    have h1 : HasFDerivAt (fun x : Pt 4 => x 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt
    rw [h1.fderiv]; simp [std]
  exact h.mono fun x hx => hx (mem_univ x)

/-! ## Regularity -/

section
variable {E : Type*} [NormedAddCommGroup E] {A B : Pt 4 → E} {M : Set (Pt 4)}

/-- Two functions that are Lipschitz near `x` and agree on the plane give a function that is Lipschitz near `x`. -/
lemma half_lipschitz {x : Pt 4} (hA : ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K A t) (hB : ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K B t)
    (h0 : ∀ᶠ y in 𝓝 x, y 1 = 0 → A y = B y) : ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K (half A B) t := by
  obtain ⟨K₁, t₁, ht₁, h1⟩ := hA
  obtain ⟨K₂, t₂, ht₂, h2⟩ := hB
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 (h0.and (Filter.inter_mem ht₁ ht₂))
  refine ⟨max K₁ K₂, Metric.ball x r, Metric.ball_mem_nhds x hr, LipschitzOnWith.of_dist_le_mul ?_⟩
  have h1' := (h1.weaken (le_max_left K₁ K₂)).mono fun y hy => (hr' y hy).2.1
  have h2' := (h2.weaken (le_max_right K₁ K₂)).mono fun y hy => (hr' y hy).2.2
  have key : ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r, y 1 < 0 → 0 ≤ z 1 →
      dist (A y) (B z) ≤ ↑(max K₁ K₂) * dist y z := fun y hy z hz hy0 hz0 => by
    have hd : 0 < z 1 - y 1 := by linarith
    set s := -y 1 / (z 1 - y 1) with hs
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hd.le
    have hs1 : s ≤ 1 := (div_le_one hd).2 (by linarith)
    set p := AffineMap.lineMap y z s with hp
    have hpb : p ∈ Metric.ball x r := (convex_ball x r).lineMap_mem hy hz ⟨hs0, hs1⟩
    have hp1 : p 1 = 0 := by
      have : p 1 = y 1 + s * (z 1 - y 1) := by rw [hp, AffineMap.lineMap_apply]; simp; ring
      rw [this, hs]; field_simp; ring
    have e1 := h1'.dist_le_mul y hy p hpb
    have e2 := h2'.dist_le_mul p hpb z hz
    have e3 : dist y p + dist p z = dist y z := by
      rw [hp, dist_left_lineMap, dist_lineMap_right, Real.norm_of_nonneg hs0, Real.norm_of_nonneg (by linarith)]; ring
    calc dist (A y) (B z) ≤ dist (A y) (A p) + dist (A p) (B z) := dist_triangle _ _ _
      _ = dist (A y) (A p) + dist (B p) (B z) := by rw [(hr' p hpb).1 hp1]
      _ ≤ ↑(max K₁ K₂) * dist y p + ↑(max K₁ K₂) * dist p z := add_le_add e1 e2
      _ = _ := by rw [← mul_add, e3]
  intro y hy z hz
  rcases lt_or_ge (y 1) 0 with a | a <;> rcases lt_or_ge (z 1) 0 with b | b
  · rw [half_neg a, half_neg b]; exact h1'.dist_le_mul y hy z hz
  · rw [half_neg a, half_pos b]; exact key y hy z hz a b
  · rw [half_pos a, half_neg b, dist_comm, dist_comm y z]; exact key z hz y hy b a
  · rw [half_pos a, half_pos b]; exact h2'.dist_le_mul y hy z hz

/-- The glued function is measurable. -/
lemma half_meas (hM : MeasurableSet M) (hA : ContinuousOn A M) (hB : ContinuousOn B M) :
    AEStronglyMeasurable (half A B) (volume.restrict M) := by
  have hs : MeasurableSet {x : Pt 4 | x 1 < 0} := measurableSet_lt (measurable_pi_apply 1) measurable_const
  have h := AEStronglyMeasurable.piecewise (f := A) (g := B) (μ := volume.restrict M) hs.nullMeasurableSet
    ((hA.aestronglyMeasurable hM).mono_measure Measure.restrict_le_self)
    ((hB.aestronglyMeasurable hM).mono_measure Measure.restrict_le_self)
  refine h.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x 1 < 0
  · rw [half_neg hx, Set.piecewise_eq_of_mem {x : Pt 4 | x 1 < 0} _ _ hx]
  · rw [half_pos (not_lt.1 hx), Set.piecewise_eq_of_notMem {x : Pt 4 | x 1 < 0} _ _ hx]

/-- The glued function is locally bounded. -/
lemma half_bdd {x : Pt 4} (hA : ContinuousAt A x) (hB : ContinuousAt B x) : ∃ K : ℝ, ∀ᶠ y in 𝓝 x, ‖half A B y‖ ≤ K := by
  refine ⟨max (‖A x‖ + 1) (‖B x‖ + 1), ?_⟩
  filter_upwards [hA.norm.eventually (gt_mem_nhds (lt_add_one _)), hB.norm.eventually (gt_mem_nhds (lt_add_one _))]
    with y h1 h2
  rcases lt_or_ge (y 1) 0 with a | a
  · rw [half_neg a]; exact h1.le.trans (le_max_left _ _)
  · rw [half_pos a]; exact h2.le.trans (le_max_right _ _)
end

/-- **`C^{1,1}` across the plane.** -/
theorem C11On.half {M : Set (Pt 4)} (hM : IsOpen M) {A B : Pt 4 → ℝ} (hA : ContDiffOn ℝ ∞ A M) (hB : ContDiffOn ℝ ∞ B M)
    (h0 : ∀ x ∈ M, x 1 = 0 → A x = B x) (h1 : ∀ x ∈ M, x 1 = 0 → fderiv ℝ A x = fderiv ℝ B x) :
    C11On (Shock.half A B) M := by
  have dA : ∀ x ∈ M, HasFDerivAt A (fderiv ℝ A x) x := fun x hx =>
    ((hA.contDiffAt (hM.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have dB : ∀ x ∈ M, HasFDerivAt B (fderiv ℝ B x) x := fun x hx =>
    ((hB.contDiffAt (hM.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hd : ∀ x ∈ M, HasFDerivAt (Shock.half A B) (Shock.half (fderiv ℝ A) (fderiv ℝ B) x) x := fun x hx => by
    rcases lt_trichotomy (x 1) 0 with a | a | a
    · rw [half_neg a]; exact (dA x hx).congr_of_eventuallyEq (half_eventually_neg a)
    · rw [half_pos a.ge]
      have e : ({y : Pt 4 | y 1 ≤ 0} ∪ {y | 0 ≤ y 1}) = univ := by ext y; simpa using le_total (y 1) 0
      rw [← hasFDerivWithinAt_univ, ← e]
      refine HasFDerivWithinAt.union ?_ ?_
      · rw [← h1 x hx a]
        refine (dA x hx).hasFDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [half_pos a.ge, h0 x hx a])
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hM.mem_nhds hx)] with y hy hyM
        rcases (show y 1 ≤ 0 from hy).lt_or_eq with c | c
        · exact half_neg c
        · rw [half_pos c.ge, h0 y hyM c]
      · exact (dB x hx).hasFDerivWithinAt.congr (fun y hy => half_pos hy) (half_pos a.ge)
    · rw [half_pos a.le]; exact (dB x hx).congr_of_eventuallyEq (half_eventually_pos a)
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, fun x hx => ?_⟩
  have l : ∀ {f : Pt 4 → ℝ}, ContDiffOn ℝ ∞ f M → ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K (fderiv ℝ f) t := fun hf =>
    ((hf.fderiv_of_isOpen (m := 1) hM (by simp)).contDiffAt (hM.mem_nhds hx)).exists_lipschitzOnWith
  obtain ⟨K, t, ht, h2⟩ := half_lipschitz (l hA) (l hB) (eventually_of_mem (hM.mem_nhds hx) h1)
  refine ⟨K, t ∩ M, inter_mem (mem_nhdsWithin_of_mem_nhds ht) self_mem_nhdsWithin, fun y hy z hz => ?_⟩
  rw [(hd y hy.2).fderiv, (hd z hz.2).fderiv]
  exact h2 hy.1 hz.1

/-! ## Currents -/

section
variable {M : Set (Pt 4)} {φ : Pt 4 → ℝ}

/-- `∑ w^a ∂_a φ`. -/
def pair (w : Pt 4 → Vec4) (φ : Pt 4 → ℝ) (x : Pt 4) : ℝ := ∑ a, w x a * pd std a φ x

lemma pair_int (hM : IsOpen M) {w : Pt 4 → Vec4} (hw : ∀ a, ContinuousOn (fun x => w x a) M) (hφ : IsTest M φ) :
    Integrable (pair w φ) := integrable_finsetSum _ fun a _ => by
  obtain ⟨t1, t2, t3⟩ := Closure.test_pd std hφ a
  exact Closure.int_mul hM (hw a) t1 t2 t3

/-- A smooth current with divergence zero is conserved in the sense of distributions. -/
lemma pair_zero (hM : IsOpen M) {w : Pt 4 → Vec4} (hw : ∀ a, ContDiffOn ℝ ∞ (fun x => w x a) M)
    (hd : ∀ x ∈ M, ∑ a, pd std a (fun y => w y a) x = 0) (hφ : IsTest M φ) : ∫ x, pair w φ x = 0 := by
  have hi1 : ∀ a, Integrable fun x => pd std a (fun y => w y a) x * φ x := fun a =>
    Closure.int_mul hM (contDiffOn_pd std hM (hw a) a).continuousOn hφ.1.continuous hφ.2.1 hφ.2.2
  have hi2 : ∀ a, Integrable fun x => w x a * pd std a φ x := fun a => by
    obtain ⟨t1, t2, t3⟩ := Closure.test_pd std hφ a
    exact Closure.int_mul hM (hw a).continuousOn t1 t2 t3
  unfold pair
  rw [integral_finsetSum _ fun a _ => hi2 a]
  have h2 : ∀ a, ∫ x, w x a * pd std a φ x = -∫ x, pd std a (fun y => w y a) x * φ x := fun a => by
    rw [Closure.integral_pd_mul std hM ((hw a).of_le (by simp)) hφ a, neg_neg]
  simp only [h2, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ fun a _ => hi1 a, neg_eq_zero]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  simp only [← Finset.sum_mul, Pi.zero_apply]
  by_cases hx : x ∈ M
  · rw [hd x hx, zero_mul]
  · have : φ x = 0 := by by_contra h; exact hx (hφ.2.2 (subset_tsupport φ h))
    rw [this, mul_zero]

/-- The smooth step function in the direction `x¹`. -/
def stepx (k : ℝ) (x : Pt 4) : ℝ := Real.smoothTransition (k * x 1)

lemma stepx_contDiff (k : ℝ) : ContDiff ℝ ∞ (stepx k) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1))

lemma pd_stepx (k : ℝ) (x : Pt 4) (a : Fin 4) : pd std a (stepx k) x = if a = 1 then k * stp (k * x 1) else 0 := by
  have h1 : HasDerivAt (fun t => Real.smoothTransition (k * t)) (k * stp (k * x 1)) (x 1) := by
    have h := (stp_hasDerivAt (k * x 1)).comp (x 1) ((hasDerivAt_id (x 1)).const_mul k)
    refine h.congr_deriv ?_
    ring
  exact pd_coord 1 h1 a

/-- The flux through the plane, smeared out. -/
lemma pair_step (hM : IsOpen M) {w : Pt 4 → Vec4} (hw : ∀ a, ContDiffOn ℝ ∞ (fun x => w x a) M)
    (hd : ∀ x ∈ M, ∑ a, pd std a (fun y => w y a) x = 0) (hφ : IsTest M φ) (k : ℝ) :
    ∫ x, stepx k x * pair w φ x = -∫ x, w x 1 * φ x * (k * stp (k * x 1)) := by
  have hs := stepx_contDiff k
  have ht : IsTest M fun x => φ x * stepx k x := ⟨hφ.1.mul hs, hφ.2.1.mul_right, (tsupport_mul_subset_left).trans hφ.2.2⟩
  have h1 := pair_zero hM hw hd ht
  have h2 : ∀ x, pair w (fun x => φ x * stepx k x) x = stepx k x * pair w φ x + w x 1 * φ x * (k * stp (k * x 1)) := fun x => by
    have h3 : ∀ a, pd std a (fun x => φ x * stepx k x) x = pd std a φ x * stepx k x + φ x * pd std a (stepx k) x := fun a => by
      unfold pd
      rw [fderiv_fun_mul (hφ.1.differentiable (by simp) x) (hs.differentiable (by simp) x)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring
    unfold pair
    simp only [h3, pd_stepx, Fin.sum_univ_four]
    simp; ring
  simp only [h2] at h1
  have i1 : Integrable fun x => stepx k x * pair w φ x := by
    have := integrable_finsetSum (μ := (volume : Measure (Pt 4))) Finset.univ fun a _ => by
      obtain ⟨t1, t2, t3⟩ := Closure.test_pd std hφ a
      exact Closure.int_mul hM (F := fun x => w x a * stepx k x) ((hw a).continuousOn.mul hs.continuous.continuousOn) t1 t2 t3
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [pair, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have i2 : Integrable fun x => w x 1 * φ x * (k * stp (k * x 1)) := by
    have h4 : Continuous fun x : Pt 4 => k * stp (k * x 1) :=
      continuous_const.mul (stp_continuous.comp (continuous_const.mul (continuous_apply 1)))
    refine (Closure.int_mul hM (F := fun x => w x 1 * (k * stp (k * x 1))) ((hw 1).continuousOn.mul h4.continuousOn)
      hφ.1.continuous hφ.2.1 hφ.2.2).congr (Eventually.of_forall fun x => ?_)
    show _ * _ = _; ring
  rw [integral_add i1 i2] at h1
  linarith

/-- The part `x¹ > 0`. -/
def up (f : Pt 4 → ℝ) (x : Pt 4) : ℝ := if 0 < x 1 then f x else 0

lemma tendsto_stepx (x : Pt 4) (c : ℝ) : Tendsto (fun n : ℕ => stepx n x * c) atTop (𝓝 (if 0 < x 1 then c else 0)) := by
  by_cases hx : 0 < x 1
  · rw [ite_eq_left hx]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / x 1)] with n hn
    rw [stepx, Real.smoothTransition.one_of_one_le ((div_le_iff₀ hx).1 hn), one_mul]
  · rw [ite_eq_right hx]
    refine tendsto_const_nhds.congr fun n => ?_
    rw [stepx, Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (not_lt.1 hx)), zero_mul]

lemma tendsto_up {f : Pt 4 → ℝ} (hf : Integrable f) :
    Tendsto (fun n : ℕ => ∫ x, stepx n x * f x) atTop (𝓝 (∫ x, up f x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => (stepx_contDiff n).continuous.aestronglyMeasurable.mul hf.1) hf.norm
    (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => tendsto_stepx x (f x))
  rw [norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [stepx, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _

lemma up_int {f : Pt 4 → ℝ} (hf : Integrable f) : Integrable (up f) := by
  have h := hf.indicator (s := {x : Pt 4 | 0 < x 1}) (measurableSet_lt measurable_const (measurable_pi_apply 1))
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Set.indicator, up, Set.mem_ofPred_eq]

/-- Two conserved currents on the two sides of the plane `x¹ = 0`. -/
structure TwoSides (M : Set (Pt 4)) (w v : Pt 4 → Vec4) : Prop where
  isOpen : IsOpen M
  sw : ∀ a, ContDiffOn ℝ ∞ (fun x => w x a) M
  sv : ∀ a, ContDiffOn ℝ ∞ (fun x => v x a) M
  dw : ∀ x ∈ M, ∑ a, pd std a (fun y => w y a) x = 0
  dv : ∀ x ∈ M, ∑ a, pd std a (fun y => v y a) x = 0
  flux : ∃ ρ : Pt 4 → ℝ, ContinuousOn ρ M ∧ ∀ x ∈ M, v x 1 - w x 1 = x 1 * ρ x
  pos : ∀ x ∈ M, 0 ≤ v x 1

namespace TwoSides
variable {w v : Pt 4 → Vec4}

lemma up_eq (h : TwoSides M w v) (hφ : IsTest M φ) : ∫ x, up (pair v φ) x = ∫ x, up (pair w φ) x := by
  have iw := pair_int h.isOpen (fun a => (h.sw a).continuousOn) hφ
  have iv := pair_int h.isOpen (fun a => (h.sv a).continuousOn) hφ
  obtain ⟨ρ, hρ, hf⟩ := h.flux
  obtain ⟨H, hH, hH'⟩ := stp_bdd
  have hb : ∀ y, |y * stp y| ≤ H := fun y => by
    rcases le_total y 0 with a | a
    · rw [stp_of_nonpos a]; simpa using hH
    · rcases le_total y 1 with b | b
      · rw [abs_mul, abs_of_nonneg a, abs_of_nonneg (stp_nonneg y)]
        nlinarith [hH' y, stp_nonneg y]
      · rw [stp_of_one_le b]; simpa using hH
  have hi : Integrable fun x => ρ x * φ x := Closure.int_mul h.isOpen hρ hφ.1.continuous hφ.2.1 hφ.2.2
  have h1 : Tendsto (fun n : ℕ => ∫ x, ρ x * φ x * (n * x 1 * stp (n * x 1))) atTop (𝓝 (∫ _ : Pt 4, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖ρ x * φ x‖ * H) (fun n => hi.1.mul ?_) (hi.norm.mul_const H)
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · have c1 : Continuous fun x : Pt 4 => (n:ℝ) * x 1 := continuous_const.mul (continuous_apply 1)
      exact (c1.mul (stp_continuous.comp c1)).aestronglyMeasurable
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      by_cases hx : 0 < x 1
      · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / x 1)] with n hn
        rw [stp_of_one_le ((div_le_iff₀ hx).1 hn)]; ring
      · refine Eventually.of_forall fun n => ?_
        show (0:ℝ) = ρ x * φ x * (n * x 1 * stp (n * x 1))
        rw [stp_of_nonpos (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (not_lt.1 hx))]; ring
  have h2 := (tendsto_up iv).sub (tendsto_up iw)
  have h4 : ∀ n : ℕ, (∫ x, stepx n x * pair v φ x) - (∫ x, stepx n x * pair w φ x)
      = -∫ x, ρ x * φ x * (n * x 1 * stp (n * x 1)) := fun n => by
    have c : Continuous fun x : Pt 4 => (n:ℝ) * stp (n * x 1) :=
      continuous_const.mul (stp_continuous.comp (continuous_const.mul (continuous_apply 1)))
    have i : ∀ {w : Pt 4 → Vec4}, ContDiffOn ℝ ∞ (fun x => w x 1) M →
        Integrable fun x => w x 1 * φ x * ((n:ℝ) * stp (n * x 1)) := fun {w} hw =>
      (Closure.int_mul h.isOpen (F := fun x => w x 1 * ((n:ℝ) * stp (n * x 1))) (hw.continuousOn.mul c.continuousOn)
        hφ.1.continuous hφ.2.1 hφ.2.2).congr (Eventually.of_forall fun x => by show _ * _ = _; ring)
    rw [pair_step h.isOpen h.sv h.dv hφ, pair_step h.isOpen h.sw h.dw hφ, ← neg_add', neg_inj, ← sub_eq_add_neg,
      ← integral_sub (i (h.sv 1)) (i (h.sw 1))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ M
    · show v x 1 * φ x * _ - w x 1 * φ x * _ = _
      linear_combination (φ x * (n * stp (n * x 1))) * hf x hx
    · have : φ x = 0 := by by_contra h; exact hx (hφ.2.2 (subset_tsupport φ h))
      simp [this]
  simp only [h4] at h2
  have h5 := tendsto_nhds_unique h2 h1.neg
  simp only [integral_zero, neg_zero] at h5
  linarith

lemma pair_half {φ : Pt 4 → ℝ} : ∀ᵐ x, pair (half w v) φ x = pair w φ x + (up (pair v φ) x - up (pair w φ) x) := by
  filter_upwards [plane_null] with x hx
  rcases lt_or_gt_of_ne hx with a | a
  · simp only [pair, up, half_neg a, ite_eq_right (not_lt.2 a.le)]; ring
  · simp only [pair, up, half_pos a.le, ite_eq_left a]; ring

/-- **The glued current is conserved.** -/
theorem half_weak (h : TwoSides M w v) (hφ : IsTest M φ) : ∫ x, ∑ a, half w v x a * pd std a φ x = 0 := by
  have iw := pair_int h.isOpen (fun a => (h.sw a).continuousOn) hφ
  have iv := pair_int h.isOpen (fun a => (h.sv a).continuousOn) hφ
  have h1 := integral_congr_ae (pair_half (w := w) (v := v) (φ := φ))
  rw [integral_add iw (g := fun x => up (pair v φ) x - up (pair w φ) x) ((up_int iv).sub (up_int iw)), integral_sub (up_int iv) (up_int iw), h.up_eq hφ,
    pair_zero h.isOpen h.sw h.dw hφ, sub_self, add_zero] at h1
  exact h1

/-- **The entropy production is nonnegative.** -/
theorem half_entropy (h : TwoSides M w v) (hφ : IsTest M φ) (h0 : ∀ x, 0 ≤ φ x) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) :
    ∫ x, half (fun _ => s₀) (fun _ => s₁) x * ∑ a, half w v x a * pd std a φ x ≤ 0 := by
  have iw := pair_int h.isOpen (fun a => (h.sw a).continuousOn) hφ
  have iv := pair_int h.isOpen (fun a => (h.sv a).continuousOn) hφ
  have ih : Integrable (pair (half w v) φ) := (iw.add ((up_int iv).sub (up_int iw))).congr (by
    filter_upwards [pair_half (w := w) (v := v) (φ := φ)] with x hx using hx.symm)
  have h1 : ∀ᵐ x, half (fun _ => s₀) (fun _ => s₁) x * pair (half w v) φ x
      = s₀ * pair (half w v) φ x + (s₁ - s₀) * up (pair v φ) x := by
    filter_upwards [plane_null] with x hx
    rcases lt_or_gt_of_ne hx with a | a
    · simp only [up, half_neg a, ite_eq_right (not_lt.2 a.le)]; ring
    · simp only [pair, up, half_pos a.le, ite_eq_left a]; ring
  have h2 : ∫ x, up (pair v φ) x ≤ 0 := by
    refine le_of_tendsto (tendsto_up iv) (Eventually.of_forall fun n => ?_)
    rw [pair_step h.isOpen h.sv h.dv hφ, neg_nonpos]
    refine integral_nonneg fun x => ?_
    by_cases hx : x ∈ M
    · exact mul_nonneg (mul_nonneg (h.pos x hx) (h0 x)) (mul_nonneg n.cast_nonneg (stp_nonneg _))
    · have : φ x = 0 := by by_contra h; exact hx (hφ.2.2 (subset_tsupport φ h))
      simp [this]
  have h3 := integral_congr_ae h1
  have h4 : ∫ x, pair (half w v) φ x = 0 := h.half_weak hφ
  rw [integral_add (ih.const_mul s₀) ((up_int iv).const_mul _), integral_const_mul, integral_const_mul, h4, mul_zero,
    zero_add] at h3
  refine (le_of_eq h3).trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) h2)

end TwoSides
end

end Shock
end Flexibility
