import Flex.BoundaryEnergy
import Flex.Sanity
import Flex.Audit2

/-!
# Boundary step, part 5: corollaries and an example without hypotheses

* `glue`: gluing for arbitrary metrics and matter tensors (Lemma 5.5 for the metric);
* `glue_current`: Lemma 5.5 of the paper; `c2_near`: the last statement of Lemma 5.4 near single boundary points;
* `edgeBound_of_strict`, `fill_strict`: if `(g₀, J₀)` is a strict subsolution on a neighbourhood of `closure Ω ∩ M`, there is no
  condition at the boundary;
* `fill_vacuum`, `fill_vacuum_flat`: matter in `Ω`, vacuum outside, the solution is `C²` and Einstein's equations hold everywhere;
* `fill_every_law`: for every law and every trace `t₁` there is such a situation;
* `dust_ball`: a ball of dust in a Friedmann universe with positive pressure. No hypotheses.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

variable {m : ℕ} (P : Fin 4 → Pt m)

/-- `WeakDivT` depends on `T` only almost everywhere. -/
lemma WeakDivT.congr_ae {M : Set (Pt m)} {g T T' : Pt m → Mat4} (h : WeakDivT P M g T) (hT : ∀ᵐ x, x ∈ M → T x = T' x) :
    WeakDivT P M g T' := by
  intro φ hφ e
  obtain ⟨h1, h2⟩ := h φ hφ e
  have h3 : divTInt P g T φ e =ᵐ[volume] divTInt P g T' φ e := by
    filter_upwards [hT] with x hx
    by_cases hxM : x ∈ M
    · simp only [divTInt, hx hxM]
    · have hxs : x ∉ tsupport φ := fun h => hxM (hφ.2.2 h)
      have h5 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxs
      have h6 : ∀ c, pd P c φ x = 0 := fun c => by
        rw [pd_congr P (notMem_tsupport_iff_eventuallyEq.1 hxs)]; exact pd_const P c 0 x
      simp only [divTInt, h5, h6, mul_zero, Finset.sum_const_zero, add_zero]
  exact ⟨h1.congr h3, by rw [← integral_congr_ae h3]; exact h2⟩

/-! ## Gluing in general -/

/-- **Gluing without a layer.** `g₀` is a Lorentzian metric of class `C^{1,1}` on the open set `M`, `Ω ⊆ M` is open. `g = g₀` outside
`Ω`; on `Ω` both are `C²`, `|g - g₀|` and `|∂g - ∂g₀|` are at most the square of the distance to the complement of `Ω`, and the
second derivatives of `g - g₀` are bounded on `Ω` near every point of `M`. If `G[g] = 8π T` on `Ω` and `G[g₀] = 8π T₀` at almost
every point of `M ∖ Ω`, then, with `T' = T` on `Ω` and `T' = T₀` outside:

1. `g` is Lorentzian and `C^{1,1}` on `M`;
2. `G[g] = 8π T'` at every point of `Ω`, at every point of `M ∖ Ω` at which `G[g₀] = 8π T₀`, and at almost every point of `M`;
3. `∇_a T'^{ab} = 0` on `M` in the sense of distributions. -/
theorem glue (hP : Dirs P) {M Ω : Set (Pt m)} (hM : IsOpen M) {g₀ g : Pt m → Mat4} (hG : Glued P Ω g₀ g)
    (h₀ : ∀ a b, C11On (fun x => g₀ x a b) M) (hl₀ : ∀ x ∈ M, IsLorentzian (g₀ x)) (hl : ∀ x ∈ Ω, IsLorentzian (g x))
    (hb : ∀ x ∈ M, ∃ K : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ Ω → D2Le P g₀ g y K) {T T₀ : Pt m → Mat4}
    (hT : ∀ x ∈ Ω, einstein P g x = (8 * Real.pi) • T x)
    (hT₀ : ∀ᵐ x, x ∈ M → x ∉ Ω → einstein P g₀ x = (8 * Real.pi) • T₀ x) :
    (∀ x ∈ M, IsLorentzian (g x)) ∧ (∀ a b, C11On (fun x => g x a b) M) ∧
      (∀ x ∈ M, x ∉ Ω → einstein P g x = einstein P g₀ x) ∧
      (∀ᵐ x, x ∈ M → einstein P g x = (8 * Real.pi) • (open Classical in if x ∈ Ω then T x else T₀ x)) ∧
      WeakDivT P M g fun x => open Classical in if x ∈ Ω then T x else T₀ x := by
  classical
  have h1 : ∀ x ∈ M, IsLorentzian (g x) := fun x hx => by
    by_cases hxΩ : x ∈ Ω
    · exact hl x hxΩ
    · rw [hG.off x hxΩ]; exact hl₀ x hx
  have h2 := hG.c11 hP hM h₀ hb
  have h3 : ∀ x ∈ M, x ∉ Ω → einstein P g x = einstein P g₀ x := fun x hx hxΩ => by
    have h4 : ContDiffAt ℝ 1 g₀ x := contDiffAt_pi.2 fun a => contDiffAt_pi.2 fun b =>
      ((h₀ a b).contDiffOn hM).contDiffAt (hM.mem_nhds hx)
    exact (hG.einstein_off hxΩ h4 (hl₀ x hx).isUnit_det.ne_zero).1
  have h5 : ∀ᵐ x, x ∈ M → einstein P g x = (8 * Real.pi) • (if x ∈ Ω then T x else T₀ x) := by
    filter_upwards [hT₀] with x hx hxM
    by_cases hxΩ : x ∈ Ω
    · rw [ite_eq_left hxΩ, hT x hxΩ]
    · rw [ite_eq_right hxΩ, h3 x hxM hxΩ, hx hxM hxΩ]
  refine ⟨h1, h2, h3, h5, ?_⟩
  exact (weakDivT_c11 P hM h2 (fun x hx => (h1 x hx).symm) fun x hx => (h1 x hx).isUnit_det.ne_zero).congr_ae P (by
    filter_upwards [h5] with x hx hxM
    have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [energy, hx hxM, smul_smul, inv_mul_cancel₀ h8, one_smul])

/-- **Lemma 5.5 of the paper.** `j₀` is continuous on the open set `M`, vanishes outside `Ω ⊆ M` and is conserved on `M`;
`β` is continuous and antisymmetric on `Ω` with `|β| ≤ K dist(x, Ωᶜ)²`; `j = j₀ + ∂_b β^{ab}` on `Ω` in the sense of
distributions; `j`, extended by zero, is locally integrable on `M` (for instance continuous on `Ω` and locally bounded). Then
`j` is conserved on `M`, and `j - j₀ = ∂_b (1_Ω β^{ab})` on `M`. -/
theorem glue_current {M Ω : Set (Pt m)} (hM : IsOpen M) (hΩ : IsOpen Ω) {j₀ j : Pt m → Vec4} {β : Pt m → Mat4} {K : ℝ}
    (hc : ContinuousOn j₀ M) (h₀ : ∀ x, x ∉ Ω → j₀ x = 0) (hd : ∀ φ, IsTest M φ → ∫ x, ∑ a, j₀ x a * pd P a φ x = 0)
    (hj0 : ∀ x, x ∉ Ω → j x = 0) (hj : ∀ a, LocallyIntegrableOn (fun x => j x a) M)
    (hβc : ContinuousOn β Ω) (hβa : ∀ x a b, β x a b = -β x b a)
    (hβ : ∀ x ∈ Ω, ∀ y, y ∉ Ω → ∀ a b, |β x a b| ≤ K * ‖x - y‖ ^ 2)
    (hEq : ∀ φ, IsTest Ω φ → ∀ a, ∫ x, (j x a - j₀ x a) * φ x = -∫ x, ∑ b, β x a b * pd P b φ x) :
    WeakDivFree P M j ∧ ∀ φ, IsTest M φ → ∀ a, ∫ x, (j x a - j₀ x a) * φ x
      = -∫ x, ∑ b, Ω.indicator (fun x => β x a b) x * pd P b φ x := by
  -- scale `β` to the constant 1
  set c := (max K 1)⁻¹ with hcdef
  have hm : 0 < max K 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hc0 : 0 < c := inv_pos.2 hm
  have hcm : max K 1 * c = 1 := mul_inv_cancel₀ hm.ne'
  have hw : WeakDivFree P M j₀ :=
    ⟨fun a => ((continuous_apply a).comp_continuousOn hc).locallyIntegrableOn hM.measurableSet, hd⟩
  have hw' : WeakDivFree P M fun x => c • j₀ x := by
    refine ⟨fun a => (hw.locInt a).smul c, fun φ hφ => ?_⟩
    have h1 : ∀ x, ∑ a, (c • j₀ x) a * pd P a φ x = c * ∑ a, j₀ x a * pd P a φ x := fun x => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
    simp only [h1]
    rw [integral_const_mul, hw.eq φ hφ, mul_zero]
  have key := glue_conserved P (M := M) hΩ (j₀ := fun x => c • j₀ x) (j := fun x => c • j x) (B := fun x => c • β x) hw'
    (fun x hx => by show c • j x = c • j₀ x; rw [hj0 x hx, h₀ x hx]) (fun a => (hj a).smul c) (hβc.const_smul c)
    (fun x a b => by
      show c * β x a b = -(c * β x b a)
      rw [hβa x a b]; ring)
    (fun a b x hx y hy => by
      show |c * β x a b| ≤ _
      rw [abs_mul, abs_of_pos hc0]
      have h1 := hβ x hx y hy a b
      have h2 : K * ‖x - y‖ ^ 2 ≤ max K 1 * ‖x - y‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      calc c * |β x a b| ≤ c * (max K 1 * ‖x - y‖ ^ 2) := mul_le_mul_of_nonneg_left (h1.trans h2) hc0.le
        _ = max K 1 * c * ‖x - y‖ ^ 2 := by ring
        _ = _ := by rw [hcm, one_mul])
    (fun φ hφ a => by
      have h1 : ∀ x, ((c • j x) a - (c • j₀ x) a) * φ x = c * ((j x a - j₀ x a) * φ x) := fun x => by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      have h2 : ∀ x, ∑ b, (c • β x) a b * pd P b φ x = c * ∑ b, β x a b * pd P b φ x := fun x => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
      show ∫ x, ((c • j x) a - (c • j₀ x) a) * φ x = -∫ x, ∑ b, (c • β x) a b * pd P b φ x
      simp only [h1, h2]
      rw [integral_const_mul, integral_const_mul, hEq φ hφ a, mul_neg])
  have hinv : ∀ {A B : ℝ}, c * A = c * B → A = B := fun h => mul_left_cancel₀ hc0.ne' h
  refine ⟨⟨hj, fun φ hφ => hinv ?_⟩, fun φ hφ a => hinv ?_⟩
  · rw [mul_zero, ← key.2.eq φ hφ, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show c * ∑ a, j x a * pd P a φ x = ∑ a, (c • j x) a * pd P a φ x
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  · have h1 := key.1 φ hφ a
    rw [mul_neg, ← integral_const_mul, ← integral_const_mul]
    have h2 : ∀ x, c * ((j x a - j₀ x a) * φ x) = ((c • j x) a - (c • j₀ x) a) * φ x := fun x => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    have h3 : ∀ x, c * ∑ b, Ω.indicator (fun x => β x a b) x * pd P b φ x
        = ∑ b, Ω.indicator (fun x => (c • β x) a b) x * pd P b φ x := fun x => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hx : x ∈ Ω
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Matrix.smul_apply, smul_eq_mul, mul_assoc]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul, mul_zero]
    simp only [h2, h3]
    exact h1

/-- **`C²` near single boundary points.** For the solution `g` of `boundary_step` (the hypotheses `hG`, `hB` are parts of its
conclusion, for a set `M` that may be larger) and an open `M'` such that `g₀` is `C²` on `M'` and, at the points of `M' ∖ Ω`, the condition
at the boundary holds and `w₀ → 0`: `g` is `C²` on `M'`. -/
theorem c2_near (hP : Dirs P) {K : ℝ → ℝ} (hK : IsConst K) {L : Law} {M' Ω : Set (Pt m)} (hM' : IsOpen M')
    {g₀ g : Pt m → Mat4} {J₀ u : Pt m → Vec4} (hG : Glued P Ω g₀ g) (hB : ∀ x ∈ Ω, BoundedBy P L K g₀ J₀ g u x)
    (hg₀ : ContDiffOn ℝ 2 g₀ M') (hE : EdgeBound P L M' Ω g₀ J₀)
    (hw : ∀ x ∈ M', x ∉ Ω → Tendsto (fun y => L.w (trT P g₀ y)) (𝓝[Ω] x) (𝓝 0)) : ContDiffOn ℝ 2 g M' := by
  refine hG.c2 hP hM' hg₀ fun x hx hxΩ ε hε => ?_
  obtain ⟨K₀, k1, r, hr, k2⟩ := hE x hx hxΩ
  have h4 : 0 < K K₀ := by have := hK.2 K₀; linarith
  have h1 : ∀ᶠ y in 𝓝[Ω] x, L.w (trT P g₀ y) < ε / K K₀ := (hw x hx hxΩ).eventually (gt_mem_nhds (div_pos hε h4))
  obtain ⟨r', hr', h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨min r r', by positivity, fun y hy hyΩ c d a b => ?_⟩
  obtain ⟨c1, -, -⟩ := k2 y (Metric.ball_subset_ball (min_le_left _ _) hy) hyΩ
  have h3 : L.w (trT P g₀ y) < ε / K K₀ := h2 ⟨Metric.ball_subset_ball (min_le_right _ _) hy, hyΩ⟩
  refine ((hB y hyΩ K₀ k1 c1).1 c d a b).trans ?_
  calc K K₀ * L.w (trT P g₀ y) ≤ K K₀ * (ε / K K₀) := mul_le_mul_of_nonneg_left h3.le h4.le
    _ = ε := by field_simp

/-! ## The hypotheses of the boundary step for smooth data -/

/-- `C²` functions are of class `C^{1,1}`. -/
lemma c11_of_contDiffOn {M : Set (Pt m)} (hM : IsOpen M) {f : Pt m → ℝ} (hf : ContDiffOn ℝ 2 f M) : C11On f M := by
  refine ⟨hf.differentiableOn two_ne_zero, fun x hx => ?_⟩
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := (hf.contDiffAt (hM.mem_nhds hx)).fderiv_right (by norm_num)
  obtain ⟨K, t, ht, h⟩ := h1.exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, h⟩

lemma c11_metric {M : Set (Pt m)} (hM : IsOpen M) {g : Pt m → Mat4} (hg : ContDiffOn ℝ 2 g M) (a b : Fin 4) :
    C11On (fun x => g x a b) M :=
  c11_of_contDiffOn hM fun x hx => (contDiffWithinAt_pi.1 (contDiffWithinAt_pi.1 (hg x hx) a) b)

/-- A smooth conserved current is conserved in the sense of distributions. -/
lemma weakDivFree_dens {M : Set (Pt m)} (hM : IsOpen M) {g : Pt m → Mat4} {J : Pt m → Vec4} (hg : ContDiffOn ℝ ∞ g M)
    (hJ : ContDiffOn ℝ ∞ J M) (hd : ∀ x ∈ M, (g x).det ≠ 0) (hdiv : ∀ x ∈ M, divDens P g J x = 0) :
    WeakDivFree P M (dens g J) := by
  have hs : ContDiffOn ℝ ∞ (dens g J) M := contDiffOn_vec.2 fun a => contDiffOn_dens hg hJ hd a
  exact ⟨fun a => (contDiffOn_vec.1 hs a).continuousOn.locallyIntegrableOn hM.measurableSet,
    (Audit2.weak_iff_divergence hM hs).2 hdiv⟩

/-- **Extension by zero.** `(g₀, J₀)` is smooth on the open set `Ω`, `∇J₀ = 0` there, and `√|g₀| |J₀| ≤ C dist(x, Ωᶜ)²`. Then the density,
extended by zero, is conserved in the sense of distributions on every open `M`. -/
lemma weakDivFree_extend {M Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g₀ : Pt m → Mat4} {J₀ : Pt m → Vec4} (hg : ContDiffOn ℝ ∞ g₀ Ω)
    (hJ : ContDiffOn ℝ ∞ J₀ Ω) (hd : ∀ x ∈ Ω, (g₀ x).det ≠ 0) (hdiv : ∀ x ∈ Ω, divDens P g₀ J₀ x = 0) {C : ℝ}
    (hC : ∀ x ∈ Ω, ∀ y, y ∉ Ω → ∀ a, |dens g₀ J₀ x a| ≤ C * ‖x - y‖ ^ 2) :
    WeakDivFree P M fun x => open Classical in if x ∈ Ω then dens g₀ J₀ x else 0 := by
  classical
  have hw := weakDivFree_dens P hΩ hg hJ hd hdiv
  have hcont : ∀ a, ContinuousOn (fun x => dens g₀ J₀ x a) Ω := fun a => (contDiffOn_dens hg hJ hd a).continuousOn
  have hind : ∀ a, (fun x => (if x ∈ Ω then dens g₀ J₀ x else 0 : Vec4) a) = Ω.indicator fun x => dens g₀ J₀ x a := fun a => by
    ext x
    by_cases hx : x ∈ Ω
    · rw [ite_eq_left hx, Set.indicator_of_mem hx]
    · rw [ite_eq_right hx, Set.indicator_of_notMem hx]; rfl
  set c := (max C 1)⁻¹ with hcdef
  have hm : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hc0 : 0 < c := inv_pos.2 hm
  have hcm : c * max C 1 = 1 := inv_mul_cancel₀ hm.ne'
  constructor
  · intro a
    have h1 : LocallyIntegrableOn (Ω.indicator fun x => dens g₀ J₀ x a) M := by
      refine locInt_indicator hΩ (hcont a) fun x _ => ?_
      by_cases hx : x ∈ Ω
      · have h2 : ∀ᶠ y in 𝓝 x, |dens g₀ J₀ y a| < |dens g₀ J₀ x a| + 1 :=
          ((hcont a).continuousAt (hΩ.mem_nhds hx)).abs.eventually (gt_mem_nhds (by linarith))
        obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
        exact ⟨_, r, hr, fun y hy _ => (h3 y hy).le⟩
      · refine ⟨max C 1 * 1 ^ 2, 1, one_pos, fun y hy hyΩ => (hC y hyΩ x hx a).trans ?_⟩
        rw [Metric.mem_ball, dist_eq_norm] at hy
        exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (norm_nonneg _) hy.le 2) (by positivity) hm.le
    rw [← hind] at h1
    convert h1
  · intro φ hφ
    have h1 := extend_potential P (M := M) hΩ (D := fun _ => 0) (B := fun b x => c * dens g₀ J₀ x b)
      (by
        rw [show Ω.indicator (fun _ : Pt m => (0:ℝ)) = fun _ => 0 from Set.indicator_zero ℝ Ω]
        exact (integrable_zero (Pt m) ℝ volume).locallyIntegrable.locallyIntegrableOn M)
      (fun b => continuousOn_const.mul (hcont b))
      (fun b x hx y hy => by
        rw [abs_mul, abs_of_pos hc0]
        calc c * |dens g₀ J₀ x b| ≤ c * (max C 1 * ‖x - y‖ ^ 2) := mul_le_mul_of_nonneg_left
              ((hC x hx y hy b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) hc0.le
          _ = c * max C 1 * ‖x - y‖ ^ 2 := by ring
          _ = _ := by rw [hcm, one_mul])
      (fun φ hφ => by
        have h2 := hw.eq φ hφ
        have h3 : ∀ x, ∑ b, c * dens g₀ J₀ x b * pd P b φ x = c * ∑ b, dens g₀ J₀ x b * pd P b φ x := fun x => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
        simp only [h3, zero_mul, integral_zero]
        rw [integral_const_mul, h2, mul_zero, neg_zero]) hφ
    have h4 : ∀ x, ∑ b, Ω.indicator (fun x => c * dens g₀ J₀ x b) x * pd P b φ x
        = c * ∑ b, (if x ∈ Ω then dens g₀ J₀ x else 0 : Vec4) b * pd P b φ x := fun x => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hx : x ∈ Ω
      · rw [Set.indicator_of_mem hx, ite_eq_left hx, mul_assoc]
      · rw [Set.indicator_of_notMem hx, ite_eq_right hx]; simp
    simp only [h4, Set.indicator_zero, zero_mul, integral_zero] at h1
    rw [integral_const_mul] at h1
    have h5 : c * ∫ x, ∑ b, (if x ∈ Ω then dens g₀ J₀ x else 0 : Vec4) b * pd P b φ x = c * 0 := by linarith
    have h6 := mul_left_cancel₀ hc0.ne' h5
    convert h6

/-- **No condition at the boundary** if the subsolution is strict near the points of `closure Ω` in `M`. -/
lemma edgeBound_of_strict {L : Law} {M Ω Ω₁ : Set (Pt m)} (hΩ₁ : IsOpen Ω₁) (hcl : M ∩ closure Ω ⊆ Ω₁)
    {g₀ : Pt m → Mat4} {J₀ : Pt m → Vec4} (h : StrictSub P L Ω₁ g₀ J₀) : EdgeBound P L M Ω g₀ J₀ := by
  intro x hx _
  by_cases hc : x ∈ closure Ω
  · obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ₁.mem_nhds (hcl ⟨hx, hc⟩))
    obtain ⟨K₀, _, k1, _, k2⟩ := cl_compact P hΩ₁ h (isCompact_closedBall x r) hr'
    exact ⟨K₀, k1, r, hr, fun y hy _ => by
      obtain ⟨c1, c2, -⟩ := k2 y (Metric.ball_subset_closedBall hy)
      exact ⟨c1, c2.w_le, c2.n_le⟩⟩
  · obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl x hc
    exact ⟨1, le_rfl, r, hr, fun y hy hyΩ => absurd (subset_closure hyΩ) (hr' hy)⟩

/-- A strict subsolution on `Ω₁` is one on every open subset. -/
lemma StrictSub.mono {L : Law} {Ω Ω₁ : Set (Pt m)} {g₀ : Pt m → Mat4} {J₀ : Pt m → Vec4} (h : StrictSub P L Ω₁ g₀ J₀)
    (hs : Ω ⊆ Ω₁) : StrictSub P L Ω g₀ J₀ :=
  ⟨h.smooth_g.mono hs, h.smooth_J.mono hs, fun x hx => h.lorentz x (hs hx), fun x hx => h.conserved x (hs hx),
    fun x hx => h.strict x (hs hx)⟩

/-- **Filling an open subset.** `(g₀, J₀)` is smooth on the open set `M` with `∇J₀ = 0`, `g₀` Lorentzian; `Ω ⊆ M` is any open set
such that `(g₀, J₀)` is a strict subsolution on a neighbourhood `Ω₁` of the points of `closure Ω` in `M`. Then `Ω` can be filled
with the fluid of law `L`, arbitrarily close to `g₀`, and nothing changes outside `Ω`. The boundary of `Ω` may be any closed set. -/
theorem fill_strict (hP : Dirs P) : ∃ K : ℝ → ℝ, IsConst K ∧ ∀ (L : Law) (M Ω Ω₁ : Set (Pt m)) (g₀ : Pt m → Mat4)
    (J₀ : Pt m → Vec4) (η : Pt m → ℝ), IsOpen M → IsOpen Ω → Ω ⊆ M → IsOpen Ω₁ → Ω ⊆ Ω₁ → M ∩ closure Ω ⊆ Ω₁ →
    ContDiffOn ℝ ∞ g₀ M → ContDiffOn ℝ ∞ J₀ M → (∀ x ∈ M, IsLorentzian (g₀ x)) → (∀ x ∈ M, divDens P g₀ J₀ x = 0) →
    StrictSub P L Ω₁ g₀ J₀ → ContinuousOn η Ω → (∀ x ∈ Ω, 0 < η x) →
    ∃ g u B, Filled P L M Ω g₀ (dens g₀ J₀) η g u B ∧ (∀ x ∈ Ω, BoundedBy P L K g₀ J₀ g u x) ∧
      WeakDivT P M g (energy P g) ∧ Future Ω g₀ J₀ g u := by
  obtain ⟨K, hK, h⟩ := boundary_step P hP
  refine ⟨K, hK, ?_⟩
  intro L M Ω Ω₁ g₀ J₀ η hM hΩ hΩM hΩ₁ hs hcl hg hJ hl hd hst hη hη0
  obtain ⟨g, u, B, h1, h2, h4, -⟩ := h L M Ω g₀ J₀ (dens g₀ J₀) η hM hΩ hΩM (hst.mono P hs)
    (c11_metric hM (hg.of_le two_le_infty)) hl
    (weakDivFree_dens P hM hg hJ (fun x hx => (hl x hx).isUnit_det.ne_zero) hd) (fun _ _ _ => rfl)
    (edgeBound_of_strict P hΩ₁ hcl hst) hη hη0
  exact ⟨g, u, B, h1, h2, h1.energy_conserved hM, h4⟩

/-- **Matter in `Ω`, vacuum outside.** This is the form that the applications with a vacuum exterior use. `g₀` is a `C²`
Lorentzian metric on the open set `M`, `G[g₀] = 0` at every point of `M ∖ Ω`, and `(g₀, J₀)` is a strict subsolution on `Ω`. The density
`√|g₀| J₀`, extended by zero, is conserved on `M`. At the boundary: `|g₀⁻¹|`, `|J₀|/n₀`, `|A₀|/tr A₀` are locally bounded and
`w₀ → 0` (`EdgeBound` and the limit). Then there is a metric `g` of class `C²` on `M`, equal to `g₀` outside `Ω`, arbitrarily close to
`g₀` with its first derivatives, such that Einstein's equations `G[g] = 8π T` hold at **every** point of `M`, with `T` the perfect
fluid of law `L` in `Ω` and `T = 0` outside; and `∇_a(n u^a) = 0`, `∇_a T^{ab} = 0` on `M` in the sense of distributions, with
`n u` extended by zero. The velocity is bounded near every point of `M` (`BoundedBy`). -/
theorem fill_vacuum (hP : Dirs P) (L : Law) {M Ω : Set (Pt m)} (hM : IsOpen M) (hΩ : IsOpen Ω) (hΩM : Ω ⊆ M)
    {g₀ : Pt m → Mat4} {J₀ : Pt m → Vec4} (hg₀ : ContDiffOn ℝ 2 g₀ M) (hl : ∀ x ∈ M, IsLorentzian (g₀ x))
    (hv : ∀ x ∈ M, x ∉ Ω → einstein P g₀ x = 0) (h : StrictSub P L Ω g₀ J₀)
    (hj : WeakDivFree P M fun x => open Classical in if x ∈ Ω then dens g₀ J₀ x else 0) (hE : EdgeBound P L M Ω g₀ J₀)
    (hw : ∀ x ∈ M, x ∉ Ω → Tendsto (fun y => L.w (trT P g₀ y)) (𝓝[Ω] x) (𝓝 0)) {η : Pt m → ℝ} (hη : ContinuousOn η Ω)
    (hη0 : ∀ x ∈ Ω, 0 < η x) :
    ∃ g u B, Filled P L M Ω g₀ (fun x => open Classical in if x ∈ Ω then dens g₀ J₀ x else 0) η g u B ∧ ContDiffOn ℝ 2 g M ∧
      (∀ x ∈ M, einstein P g x = (8 * Real.pi) • gluedT P L Ω 0 g u x) ∧
      WeakDivT P M g (gluedT P L Ω 0 g u) ∧ Future Ω g₀ J₀ g u ∧
      ∃ K, IsConst K ∧ ∀ x ∈ Ω, BoundedBy P L K g₀ J₀ g u x := by
  classical
  obtain ⟨K, hK, hb⟩ := boundary_step P hP
  obtain ⟨g, u, B, h1, h5, h4, h3⟩ := hb L M Ω g₀ J₀ (fun x => if x ∈ Ω then dens g₀ J₀ x else 0) η hM hΩ hΩM h (c11_metric hM hg₀) hl
    (by convert hj) (fun x hx a => by rw [ite_eq_left hx]) hE hη hη0
  have h1' : Filled P L M Ω g₀ (fun x => open Classical in if x ∈ Ω then dens g₀ J₀ x else 0) η g u B := by convert h1
  refine ⟨g, u, B, h1', h3 hg₀ hw, fun x hx => ?_, h1.matter_conserved hM (Eventually.of_forall fun x hx hxΩ => ?_), h4, K, hK, h5⟩
  · by_cases hxΩ : x ∈ Ω
    · rw [gluedT, ite_eq_left hxΩ]
      ext a b
      rw [h1.einstein_in x hxΩ a b]; rfl
    · rw [gluedT, ite_eq_right hxΩ, h1.einstein_out x hx hxΩ, hv x hx hxΩ, Pi.zero_apply, smul_zero]
  · rw [hv x hx hxΩ, Pi.zero_apply, smul_zero]

/-- `fill_vacuum` for data that vanish at the boundary like the square of the distance: then the conservation of the extended current
is not a hypothesis. -/
theorem fill_vacuum_flat (hP : Dirs P) (L : Law) {M Ω : Set (Pt m)} (hM : IsOpen M) (hΩ : IsOpen Ω) (hΩM : Ω ⊆ M)
    {g₀ : Pt m → Mat4} {J₀ : Pt m → Vec4} (hg₀ : ContDiffOn ℝ 2 g₀ M) (hl : ∀ x ∈ M, IsLorentzian (g₀ x))
    (hv : ∀ x ∈ M, x ∉ Ω → einstein P g₀ x = 0) (h : StrictSub P L Ω g₀ J₀) {C : ℝ}
    (hC : ∀ x ∈ Ω, ∀ y, y ∉ Ω → ∀ a, |dens g₀ J₀ x a| ≤ C * ‖x - y‖ ^ 2) (hE : EdgeBound P L M Ω g₀ J₀)
    (hw : ∀ x ∈ M, x ∉ Ω → Tendsto (fun y => L.w (trT P g₀ y)) (𝓝[Ω] x) (𝓝 0)) {η : Pt m → ℝ} (hη : ContinuousOn η Ω)
    (hη0 : ∀ x ∈ Ω, 0 < η x) :
    ∃ g u B, Filled P L M Ω g₀ (fun x => open Classical in if x ∈ Ω then dens g₀ J₀ x else 0) η g u B ∧ ContDiffOn ℝ 2 g M ∧
      (∀ x ∈ M, einstein P g x = (8 * Real.pi) • gluedT P L Ω 0 g u x) ∧
      WeakDivT P M g (gluedT P L Ω 0 g u) ∧ Future Ω g₀ J₀ g u ∧
      ∃ K, IsConst K ∧ ∀ x ∈ Ω, BoundedBy P L K g₀ J₀ g u x :=
  fill_vacuum P hP L hM hΩ hΩM hg₀ hl hv h (weakDivFree_extend P hΩ h.smooth_g h.smooth_J
    (fun x hx => (h.lorentz x hx).isUnit_det.ne_zero) h.conserved hC) hE hw hη hη0

/-! ## Examples without hypotheses -/

/-- **Every law.** For every law `L` and every `t₁ ∈ I` there are a neighbourhood `M` of `0` in `ℝ⁴` and a smooth Lorentzian metric `g₀` on
`M` with `t[g₀](0) = t₁` that is at no point of `M` a solution for `L` with any velocity, such that every open `Ω ⊆ M` can be filled:
for every positive continuous `η` on `Ω` there is a metric `g` of class `C^{1,1}` on `M`, equal to `g₀` outside `Ω`, `η`-close to `g₀` in `Ω`, an
exact solution for the law `L` in `Ω`, without a layer on the boundary, with the conservation laws on `M`. -/
theorem fill_every_law (L : Law) {t₁ : ℝ} (ht₁ : t₁ ∈ L.I) :
    ∃ (M : Set (Pt 4)) (g₀ : Pt 4 → Mat4) (J₀ : Pt 4 → Vec4), IsOpen M ∧ (0 : Pt 4) ∈ M ∧ ContDiffOn ℝ ∞ g₀ M ∧
      trT std g₀ 0 = t₁ ∧
      (∀ x ∈ M, ∀ u : Vec4, ¬∀ a b, einstein std g₀ x a b = 8 * Real.pi *
        ((L.ε (trT std g₀ x) + L.p (trT std g₀ x)) * (u a * u b) + L.p (trT std g₀ x) * (g₀ x)⁻¹ a b)) ∧
      ∀ (Ω : Set (Pt 4)) (η : Pt 4 → ℝ), IsOpen Ω → Ω ⊆ M → ContinuousOn η Ω → (∀ x ∈ Ω, 0 < η x) →
        ∃ g u B, Filled std L M Ω g₀ (dens g₀ J₀) η g u B ∧ WeakDivT std M g (energy std g) ∧ Future Ω g₀ J₀ g u := by
  obtain ⟨M, g₀, J₀, h1, h2, h3, h4⟩ := Audit2.exists_strictSub L ht₁
  obtain ⟨K, -, h5⟩ := fill_strict std dirs_std
  refine ⟨M, g₀, J₀, h1, h2, h3.smooth_g, h4, fun x hx u => Audit2.strictSub_not_fluid h3 hx u, ?_⟩
  intro Ω η hΩ hs hη hη0
  obtain ⟨g, u, B, e1, -, e2, e3⟩ := h5 L M Ω M g₀ J₀ η h1 hΩ hs h1 hs Set.inter_subset_left h3.smooth_g h3.smooth_J h3.lorentz
    h3.conserved h3 hη hη0
  exact ⟨g, u, B, e1, e2, e3⟩

/-- `|x| ≤ 1/500` (maximum norm) lies in the set on which the Friedmann metric `exg` is a strict subsolution for dust. -/
lemma ball_exΩ : Metric.closedBall (0 : Pt 4) (1 / 500) ⊆ exΩ := by
  intro x hx
  have h1 : |x 0| ≤ 1 / 500 := by
    have h2 := (dist_pi_le_iff (by norm_num)).1 hx 0
    rwa [Real.dist_eq, Pi.zero_apply, sub_zero] at h2
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  set t := x 0
  have ht2 : t ^ 2 ≤ 1 / 250000 := by nlinarith
  have hH1 : exH t ≤ 1 / 250 := by unfold exH; nlinarith [sq_nonneg t]
  have hH2 : -(1 / 240) ≤ exH t := by unfold exH; nlinarith [sq_nonneg t]
  have hN1 : 5 / 2 * (1 - 3 / 500) ≤ exN t := by
    unfold exN
    have := Real.add_one_le_exp (-(3 / 2 * exH t))
    linarith
  have hN2 : exN t ≤ 5 / 2 * (160 / 159) := by
    unfold exN
    have e1 := Real.add_one_le_exp (3 / 2 * exH t)
    have e2 : Real.exp (-(3 / 2 * exH t)) = (Real.exp (3 / 2 * exH t))⁻¹ := Real.exp_neg _
    have e3 : (159 / 160 : ℝ) ≤ Real.exp (3 / 2 * exH t) := by linarith
    have e4 : (Real.exp (3 / 2 * exH t))⁻¹ ≤ (159 / 160 : ℝ)⁻¹ := inv_anti₀ (by norm_num) e3
    rw [e2]
    calc 5 / 2 * (Real.exp (3 / 2 * exH t))⁻¹ ≤ 5 / 2 * (159 / 160 : ℝ)⁻¹ := by linarith
      _ = _ := by norm_num
  have hU1 : exU t ≤ 2 + 4 / 625 := by unfold exU; linarith
  have hU2 : 2 - 4 / 625 ≤ exU t := by unfold exU; linarith
  have hS1 : exU t ^ 2 ≤ (2 + 4 / 625) ^ 2 := by nlinarith
  have hS2 : (2 - 4 / 625) ^ 2 ≤ exU t ^ 2 := by nlinarith
  have hM : exM t = 3 * exU t ^ 2 - 48 / 5 := by unfold exM exQ; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 0 < exQ t
    unfold exQ; linarith
  · show 0 < exM t
    rw [hM]; linarith
  · show exM t < exN t
    rw [hM]; linarith
  · show exN t ^ 2 < exM t * (3 / 4 * exU t ^ 2)
    have e1 : exN t ^ 2 ≤ (5 / 2 * (160 / 159)) ^ 2 := pow_le_pow_left₀ (by linarith) hN2 2
    have e2 : (23 / 10 : ℝ) ≤ exM t := by rw [hM]; linarith
    have e3 : (29 / 10 : ℝ) ≤ 3 / 4 * exU t ^ 2 := by linarith
    calc exN t ^ 2 ≤ (5 / 2 * (160 / 159)) ^ 2 := e1
      _ < 23 / 10 * (29 / 10) := by norm_num
      _ ≤ _ := mul_le_mul e2 e3 (by norm_num) (by linarith)

/-- The trace of the energy tensor of a `C²` metric is continuous. -/
lemma trT_cont {U : Set (Pt m)} (hU : IsOpen U) {g : Pt m → Mat4} (hg : ContDiffOn ℝ 2 g U) (hd : ∀ x ∈ U, (g x).det ≠ 0) :
    ContinuousOn (trT P g) U := by
  intro x hx
  have h1 : ∀ y ∈ U, ∀ a b, ContDiffAt ℝ 2 (fun z => g z a b) y := fun y hy a b =>
    B1_entry2 (hg.contDiffAt (hU.mem_nhds hy)) a b
  have hj1 : ContinuousAt (j1 P g) x := tendsto_pi_nhds.2 fun d => tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b =>
    (B1_pd_differentiableAt P (h1 x hx a b) d).continuousAt
  have hj2 : ContinuousAt (j2 P g) x := tendsto_pi_nhds.2 fun c => tendsto_pi_nhds.2 fun d => tendsto_pi_nhds.2 fun a =>
    tendsto_pi_nhds.2 fun b => by
      have h2 : ContDiffAt ℝ 1 (fderiv ℝ fun z => g z a b) x := (h1 x hx a b).fderiv_right (by norm_num)
      have h3 : ContDiffAt ℝ 1 (pd P d fun z => g z a b) x := h2.clm_apply contDiffAt_const
      have h4 : ContDiffAt ℝ 0 (fderiv ℝ (pd P d fun z => g z a b)) x := h3.fderiv_right (by norm_num)
      exact (h4.continuousAt).clm_apply continuousAt_const
  have hgc : ContinuousAt g x := (hg.contDiffAt (hU.mem_nhds hx)).continuousAt
  have h5 : ContinuousAt (fun y => jetT (g y) (j1 P g y) (j2 P g y)) x :=
    ContinuousAt.comp (g := fun z : Mat4 × Jet1 × Jet2 => jetT z.1 z.2.1 z.2.2) (f := fun y => (g y, j1 P g y, j2 P g y))
      (jetT_continuousAt (z := (g x, j1 P g x, j2 P g x)) (hd x hx)) (hgc.prodMk (hj1.prodMk hj2))
  have h6 : ContinuousAt (fun y => gtr (g y) (jetT (g y) (j1 P g y) (j2 P g y))) x := by
    unfold gtr
    exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => (tendsto_entry hgc a b).mul (tendsto_entry h5 a b)
  refine (h6.congr ?_).continuousWithinAt
  filter_upwards [hU.mem_nhds hx] with y hy
  rw [trT, energy_eq_jet P (hg.contDiffAt (hU.mem_nhds hy)) (hd y hy)]

/-- The matter of the Friedmann metric `exg = -dt² + e^{h(t)} (dx² + dy² + dz²)`, `h = 2t - (8/5)t²`: a perfect fluid at rest with
energy density `¾h'²/8π` and pressure `(16/5 - ¾h'²)/8π`. -/
def friedT (x : Pt 4) : Mat4 := Matrix.of fun a b =>
  (8 * Real.pi)⁻¹ * ((3 / 4 * exU (x 0) ^ 2 + exQ (x 0)) * (if a = 0 ∧ b = 0 then 1 else 0) + exQ (x 0) * (exg x)⁻¹ a b)

lemma einstein_exg (x : Pt 4) : einstein std exg x = (8 * Real.pi) • friedT x := by
  have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : einstein std exg x = (8 * Real.pi) • energy std exg x := by
    rw [energy, smul_smul, mul_inv_cancel₀ h8, one_smul]
  rw [h1]
  congr 1
  have h2 : (exg x)⁻¹ = _ := frwE_inv (exH (x 0))
  rw [ex_energy]
  ext a b
  simp only [friedT, h2, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  fin_cases a <;> fin_cases b <;> simp [mul_comm]

lemma exg_smooth : ContDiff ℝ ∞ exg := by
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
  have h1 : ContDiff ℝ ∞ fun x : Pt 4 => Real.exp (exH (x 0)) := by unfold exH; fun_prop
  by_cases hab : a = b
  · subst hab
    fin_cases a
    · simpa [exg, frw, frwE] using contDiff_const
    all_goals simpa [exg, frw, frwE] using h1
  · simpa [exg, frw, frwE, hab] using contDiff_const

lemma exJ_smooth : ContDiff ℝ ∞ exJ := by
  refine contDiff_pi.2 fun a => ?_
  by_cases ha : a = 0
  · subst ha
    simp only [exJ, Pi.single_eq_same, exN, exH]; fun_prop
  · simpa [exJ, ha] using contDiff_const

/-- **A ball of dust in a Friedmann universe with pressure (no hypotheses).** Let `exg = -dt² + e^{h(t)}(dx² + dy² + dz²)` on `ℝ⁴`,
`h = 2t - (8/5)t²`, a perfect fluid at rest whose pressure is positive for `|t| ≤ 1/500`. Let `B = {|x| < r}`, `r ≤ 1/500`, and let
`η` be positive and continuous on `B`. There are a metric `g` on `ℝ⁴`, a density `ρ` and a velocity `u` such that

1. `g = exg` outside `B`; `g` is Lorentzian and of class `C^{1,1}` on `ℝ⁴`; `|g - exg|, |∂g - ∂exg| ≤ η` in `B`;
2. in `B`: `g` is `C²`, `ρ > 0` and `u` are continuous, `g(u,u) = -1`, `g(u, ∂_t) < 0`, and `G^{ab}[g] = 8π ρ u^a u^b`: exact dust, without pressure;
   `u` and `ρ u` are bounded on `B`;
3. `g` is twice differentiable at every point of `ℝ⁴`, and at every point outside `B`, points of the boundary included,
   `G[g] = 8π T₀` with the matter `T₀` of `exg`;
4. the rest mass is conserved on `ℝ⁴`: `∫ j^a ∂_a φ = 0` for all test functions, with `j = √|g| ρ u` in `B` and
   `j = √|exg| J₀ = (8π)⁻¹ (5/2) e_0` outside;
5. energy and momentum are conserved on `ℝ⁴`: `∇_a T^{ab} = 0` in the sense of distributions, `T = ρ u u` in `B`, `T = T₀` outside. -/
theorem dust_ball {r : ℝ} (hr : r ≤ 1 / 500) {η : Pt 4 → ℝ} (hη : ContinuousOn η (Metric.ball 0 r))
    (hη0 : ∀ x ∈ Metric.ball (0 : Pt 4) r, 0 < η x) :
    ∃ (g : Pt 4 → Mat4) (ρ : Pt 4 → ℝ) (u : Pt 4 → Vec4),
      ((∀ x, x ∉ Metric.ball (0 : Pt 4) r → g x = exg x) ∧ (∀ x, IsLorentzian (g x)) ∧
        (∀ a b, C11On (fun x => g x a b) Set.univ) ∧ ∀ x ∈ Metric.ball (0 : Pt 4) r, C1Le std exg g x (η x)) ∧
      (ContDiffOn ℝ 2 g (Metric.ball 0 r) ∧ ContinuousOn ρ (Metric.ball 0 r) ∧ ContinuousOn u (Metric.ball 0 r) ∧
        (∀ x ∈ Metric.ball (0 : Pt 4) r, 0 < ρ x ∧ ip (g x) (u x) (u x) = -1 ∧ ip (g x) (u x) (Pi.single 0 1) < 0 ∧
          ∀ a b, einstein std g x a b = 8 * Real.pi * (ρ x * (u x a * u x b))) ∧
        ∃ C : ℝ, ∀ x ∈ Metric.ball (0 : Pt 4) r, VLe (u x) C ∧ VLe (ρ x • u x) C) ∧
      ((∀ x a b, DifferentiableAt ℝ (fun y => g y a b) x ∧ ∀ d, DifferentiableAt ℝ (pd std d fun y => g y a b) x) ∧
        (∀ x, x ∉ Metric.ball (0 : Pt 4) r → einstein std g x = (8 * Real.pi) • friedT x) ∧
        ∀ x ∈ Metric.closedBall (0 : Pt 4) (1 / 500), 0 < exQ (x 0)) ∧
      WeakDivFree std Set.univ (fun x a => open Classical in if x ∈ Metric.ball (0 : Pt 4) r then √|(g x).det| * (ρ x * u x a)
        else if a = 0 then (8 * Real.pi)⁻¹ * (5 / 2) else 0) ∧
      WeakDivT std Set.univ g (fun x => open Classical in if x ∈ Metric.ball (0 : Pt 4) r then
        Matrix.of (fun a b => ρ x * (u x a * u x b)) else friedT x) := by
  classical
  have hcb : Metric.closedBall (0 : Pt 4) r ⊆ exΩ := (Metric.closedBall_subset_closedBall hr).trans ball_exΩ
  have hst : StrictSub std Law.dust exΩ exg exJ := strictSub_frw.2.2
  obtain ⟨K, hK, h⟩ := fill_strict std dirs_std
  have hd0 : ∀ x ∈ (Set.univ : Set (Pt 4)), divDens std exg exJ x = 0 := fun x _ => by
    have h1 : ∀ a, (fun y => dens exg exJ y a) = fun _ => if a = 0 then (8 * Real.pi)⁻¹ * (5 / 2) else 0 :=
      fun a => funext fun y => ex_dens y a
    simp only [divDens, h1, pd_const, Finset.sum_const_zero]
  obtain ⟨g, u, B, h1, h2, h3, h6⟩ := h Law.dust Set.univ (Metric.ball 0 r) exΩ exg exJ η isOpen_univ Metric.isOpen_ball
    (Set.subset_univ _) exΩ_isOpen (Metric.ball_subset_closedBall.trans hcb)
    (Set.inter_subset_right.trans (Metric.closure_ball_subset_closedBall.trans hcb)) exg_smooth.contDiffOn exJ_smooth.contDiffOn
    (fun x _ => frwE_lorentzian _) hd0 hst hη hη0
  have hcur : ∀ x a, dens g (current std Law.dust g u) x a = √|(g x).det| * (-trT std g x * u x a) := fun _ _ => rfl
  refine ⟨g, fun x => -trT std g x, u, ⟨h1.off, fun x => h1.lorentz x (Set.mem_univ x), h1.c11, fun x hx => (h1.close x hx).1⟩,
    ⟨h1.metric_C2, (trT_cont std Metric.isOpen_ball h1.metric_C2 fun x _ =>
      (h1.lorentz x (Set.mem_univ x)).isUnit_det.ne_zero).neg, h1.velocity_cont, fun x hx => ⟨?_, h1.unit x hx, ?_, fun a b => ?_⟩, ?_⟩,
    ⟨fun x a b => h1.twice_differentiable (fun a b => ?_) a b, fun x hx => ?_, fun x hx => (ball_exΩ hx).1⟩, ?_, ?_⟩
  · have h4 : trT std g x < 0 := h1.trace_mem x hx
    linarith
  · have h7 : exJ x = ((8 * Real.pi)⁻¹ * exN (x 0)) • (Pi.single 0 1 : Vec4) := by
      rw [exJ, ← Pi.single_smul, smul_eq_mul, mul_one]
    have h9 := (h6 x hx).2.1
    rw [h7, ip_smul_right] at h9
    have h10 : 0 < (8 * Real.pi)⁻¹ * exN (x 0) := by unfold exN; positivity
    exact neg_of_mul_neg_right h9 h10.le
  · rw [h1.einstein_in x hx a b]
    show 8 * Real.pi * ((-trT std g x + 0) * (u x a * u x b) + 0 * (g x)⁻¹ a b) = _
    ring
  · obtain ⟨N, _, n1, _, n2⟩ := cl_compact std exΩ_isOpen hst (isCompact_closedBall (0 : Pt 4) r) hcb
    have hK0 : 1 ≤ K N := hK.2 N
    refine ⟨K N * N, fun x hx => ?_⟩
    obtain ⟨c1, c2, -⟩ := n2 x (Metric.ball_subset_closedBall hx)
    obtain ⟨-, b1, b2⟩ := h2 x hx N n1 c1
    refine ⟨fun a => (b1 a).trans ?_, fun a => (b2 a).trans (mul_le_mul_of_nonneg_left c2.n_le (by linarith))⟩
    exact le_mul_of_one_le_right (by linarith) n1
  · have h7 : ContDiffAt ℝ 2 (fun y => exg y a b) x := B1_entry2 (exg_smooth.contDiffAt.of_le two_le_infty) a b
    exact ⟨h7.differentiableAt two_ne_zero, fun d => B1_pd_differentiableAt std h7 d⟩
  · rw [h1.einstein_out x (Set.mem_univ x) hx, einstein_exg]
  · have h4 : gluedCurrent std Law.dust (Metric.ball (0 : Pt 4) r) (dens exg exJ) g u
        = fun x a => if x ∈ Metric.ball (0 : Pt 4) r then √|(g x).det| * (-trT std g x * u x a)
          else if a = 0 then (8 * Real.pi)⁻¹ * (5 / 2) else 0 := by
      funext x a
      by_cases hx : x ∈ Metric.ball (0 : Pt 4) r
      · rw [gluedCurrent, ite_eq_left hx, ite_eq_left hx, hcur]
      · rw [gluedCurrent, ite_eq_right hx, ite_eq_right hx, ex_dens]
    have h5 := h1.conserved
    rw [h4] at h5
    convert h5
  · refine WeakDivT.congr_ae std h3 (Eventually.of_forall fun x _ => ?_)
    have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
    by_cases hx : x ∈ Metric.ball (0 : Pt 4) r
    · rw [ite_eq_left hx]
      ext a b
      rw [energy, Matrix.smul_apply, h1.einstein_in x hx a b, smul_eq_mul, inv_mul_cancel_left₀ h8]
      show (-trT std g x + 0) * (u x a * u x b) + 0 * (g x)⁻¹ a b = -trT std g x * (u x a * u x b)
      ring
    · rw [ite_eq_right hx, energy, h1.einstein_out x (Set.mem_univ x) hx, einstein_exg, smul_smul, inv_mul_cancel₀ h8, one_smul]

end Flexibility
