import Flex.Statement
import Flex.Limit

/-!
# Gluing at the boundary (the calculus part of Lemma 5.4 and Lemma 5.5)

`Ω` is an open set, `v` a function that is zero outside `Ω` and `O(dist(x, Ωᶜ)²)` inside, together with its first
derivatives. No regularity of the boundary of `Ω` is assumed; it may have positive measure.

1. `glue_hasFDerivAt`: `v` has the derivative `0` at every point outside `Ω`, boundary points included.
2. `C11On.glue`: if the second derivatives of `g - g₀` are locally bounded and `g₀` is `C^{1,1}`, then `g` is `C^{1,1}`.
   `contDiffOn_two_glue`: if they tend to zero at the boundary and `g₀` is `C²`, then `g` is `C²`.
3. `einstein_glue`: `G[g] = G[g₀]` at **every** point outside `Ω`.
4. `glue_potential`, `glue_conserved`: no layer on the boundary for the current.
-/

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

/-! ## 1. Calculus -/

section calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `|v(x)| ≤ C |x - y|²` for all `x ∈ Ω`, `y ∉ Ω`, and `v = 0` outside `Ω`. This is `|v| ≤ C dist(x, Ωᶜ)²`, also
if `Ω` is the whole space (then nothing is required). -/
structure Flat (Ω : Set E) (C : ℝ) (v : E → F) : Prop where
  off : ∀ x, x ∉ Ω → v x = 0
  le : ∀ x ∈ Ω, ∀ y, y ∉ Ω → ‖v x‖ ≤ C * ‖x - y‖ ^ 2

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Flat.isBigO {Ω : Set E} {C : ℝ} {v : E → F} (h : Flat Ω C v) {y : E} (hy : y ∉ Ω) :
    v =O[𝓝 y] fun x => ‖x - y‖ ^ 2 := by
  refine IsBigO.of_bound (max C 0) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hx : x ∈ Ω
  · exact (h.le x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [h.off x hx, norm_zero]; positivity

/-- The derivative is zero at every point outside `Ω`. -/
theorem Flat.hasFDerivAt {Ω : Set E} {C : ℝ} {v : E → F} (h : Flat Ω C v) {y : E} (hy : y ∉ Ω) :
    HasFDerivAt v (0 : E →L[ℝ] F) y := (h.isBigO hy).hasFDerivAt one_lt_two

lemma Flat.fderiv_off {Ω : Set E} {C : ℝ} {v : E → F} (h : Flat Ω C v) {y : E} (hy : y ∉ Ω) : fderiv ℝ v y = 0 :=
  (h.hasFDerivAt hy).fderiv

/-- A function that is differentiable on `Ω` is differentiable everywhere. -/
theorem Flat.differentiable {Ω : Set E} {C : ℝ} {v : E → F} (h : Flat Ω C v)
    (hd : ∀ x ∈ Ω, DifferentiableAt ℝ v x) : Differentiable ℝ v := fun x => by
  by_cases hx : x ∈ Ω
  · exact hd x hx
  · exact (h.hasFDerivAt hx).differentiableAt

/-- `v` and its derivative are flat: then `v` is differentiable everywhere, and so is its derivative. If the second
derivative is bounded by `K` on a convex set, the first derivative is Lipschitz there with the same constant. -/
theorem Flat.lipschitzOn {Ω : Set E} {C : ℝ} {v : E → F} (h : Flat Ω C v) (hd : ∀ x ∈ Ω, DifferentiableAt ℝ v x)
    {S : Set E} (hS : Convex ℝ S) {K : NNReal} (hK : ∀ x ∈ S, x ∈ Ω → ‖fderiv ℝ v x‖ ≤ K) : LipschitzOnWith K v S := by
  refine hS.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun x _ => h.differentiable hd x) fun x hx => ?_
  by_cases hxΩ : x ∈ Ω
  · exact hK x hx hxΩ
  · rw [h.fderiv_off hxΩ, nnnorm_zero]; exact zero_le

/-- **`C^{1,1}`**: differentiable on the open set `M` with locally Lipschitz derivative. -/
structure C11On (g : E → F) (M : Set E) : Prop where
  diff : DifferentiableOn ℝ g M
  lip : LocallyLipschitzOn M (fderiv ℝ g)

lemma contDiffOn_one_of_fderiv {g : E → F} {M : Set E} (hM : IsOpen M) (h : DifferentiableOn ℝ g M)
    (hc : ContinuousOn (fderiv ℝ g) M) : ContDiffOn ℝ 1 g M := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hM]
  exact ⟨h, by simp, contDiffOn_zero.2 hc⟩

lemma C11On.contDiffOn {g : E → F} {M : Set E} (hM : IsOpen M) (h : C11On g M) : ContDiffOn ℝ 1 g M :=
  contDiffOn_one_of_fderiv hM h.diff h.lip.continuousOn

/-- The second derivative of `v` is locally bounded near the points of `M`. -/
def LocBdd2 (Ω M : Set E) (v : E → F) : Prop :=
  ∀ x ∈ M, ∃ K : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ Ω → ‖fderiv ℝ (fderiv ℝ v) y‖ ≤ K

/-- **Gluing in `C^{1,1}`.** `g₀` is `C^{1,1}` on the open set `M`, `g = g₀` outside `Ω`, `g - g₀` is twice
differentiable on `Ω`, it and its derivative are `O(dist²)`, and its second derivative is locally bounded on `M`.
Then `g` is `C^{1,1}` on `M`. -/
theorem C11On.glue {M Ω : Set E} (hM : IsOpen M) {g₀ g : E → F} (hg₀ : C11On g₀ M) {C C' : ℝ}
    (h0 : Flat Ω C (fun x => g x - g₀ x)) (h1 : Flat Ω C' (fderiv ℝ fun x => g x - g₀ x))
    (d1 : ∀ x ∈ Ω, DifferentiableAt ℝ (fun x => g x - g₀ x) x)
    (d2 : ∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ fun x => g x - g₀ x) x)
    (hb : LocBdd2 Ω M fun x => g x - g₀ x) : C11On g M := by
  have hv := h0.differentiable d1
  have e : ∀ x, g x = g₀ x + (g x - g₀ x) := fun x => by abel
  have hgd : DifferentiableOn ℝ g M := fun x hx => by
    have h3 := ((hg₀.diff x hx).differentiableAt (hM.mem_nhds hx)).add (hv x)
    exact (h3.congr_of_eventuallyEq (Eventually.of_forall e)).differentiableWithinAt
  have hfd : ∀ x ∈ M, fderiv ℝ g x = fderiv ℝ g₀ x + fderiv ℝ (fun x => g x - g₀ x) x := fun x hx => by
    have h3 := fderiv_add ((hg₀.diff x hx).differentiableAt (hM.mem_nhds hx)) (hv x)
    rw [← h3]
    exact Filter.EventuallyEq.fderiv_eq (Eventually.of_forall e)
  refine ⟨hgd, fun x hx => ?_⟩
  obtain ⟨K₀, t, ht, hL⟩ := hg₀.lip hx
  obtain ⟨K, r, hr, hK⟩ := hb x hx
  have hL' := h1.lipschitzOn d2 (convex_ball x r) (K := K.toNNReal)
    fun y hy hyΩ => (hK y hy hyΩ).trans (Real.le_coe_toNNReal K)
  refine ⟨K₀ + K.toNNReal, (t ∩ Metric.ball x r) ∩ M, ?_, ?_⟩
  · exact Filter.inter_mem (Filter.inter_mem ht (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr)))
      self_mem_nhdsWithin
  · have h4 := (hL.mono (s := (t ∩ Metric.ball x r) ∩ M) fun y hy => hy.1.1).add
      (hL'.mono (s := (t ∩ Metric.ball x r) ∩ M) fun y hy => hy.1.2)
    intro y hy z hz
    rw [hfd y hy.2, hfd z hz.2]
    exact h4 hy hz

/-- **Gluing in `C²`.** If the second derivative of `g - g₀` is continuous on `Ω` and tends to zero at the points of
`M` outside `Ω`, and `g₀` is `C²` on `M`, then `g` is `C²` on `M`. -/
theorem contDiffOn_two_glue {M Ω : Set E} (hM : IsOpen M) (hΩ : IsOpen Ω) {g₀ g : E → F} (hg₀ : ContDiffOn ℝ 2 g₀ M)
    {C C' : ℝ} (h0 : Flat Ω C (fun x => g x - g₀ x)) (h1 : Flat Ω C' (fderiv ℝ fun x => g x - g₀ x))
    (hv : ContDiffOn ℝ 2 (fun x => g x - g₀ x) Ω)
    (hb : ∀ x ∈ M, x ∉ Ω → ∀ ε > 0, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ Ω →
      ‖fderiv ℝ (fderiv ℝ fun x => g x - g₀ x) y‖ ≤ ε) :
    ContDiffOn ℝ 2 g M := by
  set v := fun x => g x - g₀ x with hvdef
  have hv1 : ContDiffOn ℝ 1 (fderiv ℝ v) Ω := hv.fderiv_of_isOpen hΩ (by norm_num)
  have d1 : Differentiable ℝ v :=
    h0.differentiable fun x hx => ((hv.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num))
  have d2 : Differentiable ℝ (fderiv ℝ v) :=
    h1.differentiable fun x hx => ((hv1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num))
  have hc : ContinuousOn (fderiv ℝ (fderiv ℝ v)) M := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hxΩ : x ∈ Ω
    · exact (hv1.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).continuousAt (hΩ.mem_nhds hxΩ)
    · rw [ContinuousAt, h1.fderiv_off hxΩ]
      refine (Metric.tendsto_nhds_nhds (α := E) (β := E →L[ℝ] E →L[ℝ] F)).2 ?_
      intro ε hε
      obtain ⟨δ, hδ, h4⟩ := hb x hx hxΩ (ε / 2) (by positivity)
      refine ⟨δ, hδ, fun y hy => ?_⟩
      by_cases hyΩ : y ∈ Ω
      · have h6 : dist (fderiv ℝ (fderiv ℝ v) y) (0 : E →L[ℝ] E →L[ℝ] F) = ‖fderiv ℝ (fderiv ℝ v) y‖ :=
          dist_zero_right (fderiv ℝ (fderiv ℝ v) y)
        exact lt_of_eq_of_lt h6 ((h4 y hy hyΩ).trans_lt (by linarith))
      · rw [h1.fderiv_off hyΩ, dist_self]; exact hε
  have hv2 : ContDiffOn ℝ 2 v M := by
    have h5 : ContDiffOn ℝ 1 (fderiv ℝ v) M :=
      contDiffOn_one_of_fderiv hM d2.differentiableOn hc
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hM]
    exact ⟨d1.differentiableOn, by simp, h5⟩
  exact (hg₀.add hv2).congr fun x _ => by simp [hvdef]

/-- If `g - g₀` has the derivative zero at `y`, then `g` and `g₀` have the same derivative there. (In Lean the
derivative of a function that is not differentiable is `0`; the statement covers this case too.) -/
lemma fderiv_eq_of_sub {g₀ g : E → F} {y : E} (h : HasFDerivAt (fun x => g x - g₀ x) (0 : E →L[ℝ] F) y) :
    fderiv ℝ g y = fderiv ℝ g₀ y := by
  by_cases h0 : DifferentiableAt ℝ g₀ y
  · have h1 := h.add h0.hasFDerivAt
    rw [zero_add] at h1
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp)).fderiv
  · have h1 : ¬DifferentiableAt ℝ g y := fun hg => h0 <| by
      have h2 := hg.hasFDerivAt.sub h
      exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp)).differentiableAt
    rw [fderiv_zero_of_not_differentiableAt h0, fderiv_zero_of_not_differentiableAt h1]

end calculus

/-! ## 2. The metric -/

section metric
variable {m : ℕ} {P : Fin 4 → Pt m}

/-- The norm of the first derivative in terms of the derivatives `∂_a`. -/
lemma norm_fderiv_le_pd (hP : Dirs P) : ∃ C, 0 ≤ C ∧ ∀ (v : Pt m → ℝ) (x : Pt m) (K : ℝ),
    (∀ a, |pd P a v x| ≤ K) → ‖fderiv ℝ v x‖ ≤ C * K := by
  obtain ⟨A, hA⟩ := I3a_expand P hP
  refine ⟨∑ a, ‖A a‖, Finset.sum_nonneg fun a _ => norm_nonneg _, fun v x K h => ?_⟩
  rw [hA (fderiv ℝ v x), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (h a) (norm_nonneg _)

/-- The norm of the second derivative in terms of the derivatives `∂_c ∂_a`. -/
lemma norm_fderiv2_le_pd (hP : Dirs P) : ∃ C, 0 ≤ C ∧ ∀ (v : Pt m → ℝ) (x : Pt m) (K : ℝ),
    DifferentiableAt ℝ (fderiv ℝ v) x → (∀ c a, |pd P c (pd P a v) x| ≤ K) →
    ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ C * K := by
  obtain ⟨A, hA⟩ := I3a_expand P hP
  refine ⟨∑ a, ∑ c, ‖A c‖ * ‖A a‖, Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => by positivity,
    fun v x K hd h => ?_⟩
  have hK : 0 ≤ K := (abs_nonneg _).trans (h 0 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h1 : ∀ a, (fderiv ℝ (fderiv ℝ v) x w) (P a) = ∑ c, pd P c (pd P a v) x * A c w := fun a => by
    have h2 : fderiv ℝ (pd P a v) x w = (fderiv ℝ (fderiv ℝ v) x w) (P a) := by
      have h3 : HasFDerivAt (pd P a v) ((ContinuousLinearMap.apply ℝ ℝ (P a)).comp (fderiv ℝ (fderiv ℝ v) x)) x :=
        (ContinuousLinearMap.apply ℝ ℝ (P a)).hasFDerivAt.comp x hd.hasFDerivAt
      rw [h3.fderiv]; rfl
    rw [← h2, hA (fderiv ℝ (pd P a v) x)]
    simp [pd]
  rw [hA (fderiv ℝ (fderiv ℝ v) x w), Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, h1 a, Finset.sum_mul, Finset.sum_mul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (norm_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [abs_mul]
  have h4 : |A c w| ≤ ‖A c‖ * ‖w‖ := (A c).le_opNorm w
  calc |pd P c (pd P a v) x| * |A c w| * ‖A a‖ ≤ K * (‖A c‖ * ‖w‖) * ‖A a‖ := by gcongr; exact h c a
    _ = _ := by ring

/-- `η(x) ≤ |x - y|²` for `x ∈ Ω`, `y ∉ Ω`: the function `η` is at most the square of the distance to the
complement of `Ω`. No condition if `Ω` is the whole space. -/
def BdrySmall (Ω : Set (Pt m)) (η : Pt m → ℝ) : Prop := ∀ x ∈ Ω, ∀ y, y ∉ Ω → η x ≤ ‖x - y‖ ^ 2

/-- `g = g₀` outside `Ω`; inside, `g` and `g₀` are `C²` and `|g - g₀|, |∂g - ∂g₀| ≤ dist(x, Ωᶜ)²`. -/
structure Glued (P : Fin 4 → Pt m) (Ω : Set (Pt m)) (g₀ g : Pt m → Mat4) : Prop where
  isOpen : IsOpen Ω
  off : ∀ x, x ∉ Ω → g x = g₀ x
  smooth₀ : ContDiffOn ℝ 2 g₀ Ω
  smooth : ContDiffOn ℝ 2 g Ω
  close : ∀ x ∈ Ω, ∀ y, y ∉ Ω → C1Le P g₀ g x (‖x - y‖ ^ 2)

namespace Glued
variable {Ω : Set (Pt m)} {g₀ g : Pt m → Mat4} (h : Glued P Ω g₀ g)
include h

lemma at₀ {x : Pt m} (hx : x ∈ Ω) (a b : Fin 4) : ContDiffAt ℝ 2 (fun y => g₀ y a b) x :=
  B1_entry2 (h.smooth₀.contDiffAt (h.isOpen.mem_nhds hx)) a b

lemma at₁ {x : Pt m} (hx : x ∈ Ω) (a b : Fin 4) : ContDiffAt ℝ 2 (fun y => g y a b) x :=
  B1_entry2 (h.smooth.contDiffAt (h.isOpen.mem_nhds hx)) a b

lemma pd_sub {x : Pt m} (hx : x ∈ Ω) (c a b : Fin 4) : pd P c (fun y => g y a b - g₀ y a b) x
    = pd P c (fun y => g y a b) x - pd P c (fun y => g₀ y a b) x :=
  Flexibility.pd_sub P ((h.at₁ hx a b).differentiableAt (by norm_num)) ((h.at₀ hx a b).differentiableAt (by norm_num))

lemma pd2_sub {x : Pt m} (hx : x ∈ Ω) (d c a b : Fin 4) : pd P d (pd P c fun y => g y a b - g₀ y a b) x
    = pd P d (pd P c fun y => g y a b) x - pd P d (pd P c fun y => g₀ y a b) x := by
  rw [← Flexibility.pd_sub P (B1_pd_differentiableAt P (h.at₁ hx a b) c) (B1_pd_differentiableAt P (h.at₀ hx a b) c)]
  refine pd_congr P ?_
  filter_upwards [h.isOpen.mem_nhds hx] with y hy
  exact h.pd_sub hy c a b

lemma flat (a b : Fin 4) : Flat Ω 1 (fun x => g x a b - g₀ x a b) where
  off := fun x hx => by rw [h.off x hx, sub_self]
  le := fun x hx y hy => by rw [one_mul]; exact (h.close x hx y hy).1 a b

lemma flat' (hP : Dirs P) : ∃ C, ∀ a b, Flat Ω C (fderiv ℝ fun x => g x a b - g₀ x a b) := by
  obtain ⟨C, _, hC⟩ := norm_fderiv_le_pd hP
  refine ⟨C, fun a b => ⟨fun x hx => (h.flat a b).fderiv_off hx, fun x hx y hy => hC _ _ _ fun c => ?_⟩⟩
  rw [h.pd_sub hx]
  exact (h.close x hx y hy).2 c a b

/-- First derivatives agree outside `Ω`. -/
lemma pd_off {x : Pt m} (hx : x ∉ Ω) (c a b : Fin 4) :
    pd P c (fun y => g y a b) x = pd P c (fun y => g₀ y a b) x := by
  unfold pd; rw [fderiv_eq_of_sub ((h.flat a b).hasFDerivAt hx)]

/-- At every point `y` the 1-jets differ by at most `|y - x|²`, if `x ∉ Ω`. -/
lemma close_all {x : Pt m} (hx : x ∉ Ω) (y : Pt m) : C1Le P g₀ g y (‖y - x‖ ^ 2) := by
  by_cases hy : y ∈ Ω
  · exact h.close y hy x hx
  · refine ⟨fun a b => ?_, fun c a b => ?_⟩
    · rw [h.off y hy, sub_self, Matrix.zero_apply, abs_zero]; positivity
    · rw [h.pd_off hy, sub_self, abs_zero]; positivity

/-- **Lemma 5.4, `C^{1,1}`.** `g₀` is `C^{1,1}` on the open set `M` and the second derivatives of `g - g₀` are bounded
on `Ω` near every point of `M`. Then the glued metric `g` is `C^{1,1}` on `M`. -/
theorem c11 (hP : Dirs P) {M : Set (Pt m)} (hM : IsOpen M) (h₀ : ∀ a b, C11On (fun x => g₀ x a b) M)
    (hb : ∀ x ∈ M, ∃ K : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ Ω → D2Le P g₀ g y K) (a b : Fin 4) :
    C11On (fun x => g x a b) M := by
  obtain ⟨C, hC⟩ := h.flat' hP
  obtain ⟨C₂, hC₂0, hC₂⟩ := norm_fderiv2_le_pd hP
  have hd : ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y => g y a b - g₀ y a b) x := fun x hx => (h.at₁ hx a b).sub (h.at₀ hx a b)
  have hd2 : ∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ fun y => g y a b - g₀ y a b) x := fun x hx =>
    ((hd x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine C11On.glue hM (h₀ a b) (h.flat a b) (hC a b) (fun x hx => (hd x hx).differentiableAt (by norm_num)) hd2 ?_
  intro x hx
  obtain ⟨K, r, hr, hK⟩ := hb x hx
  refine ⟨C₂ * K, r, hr, fun y hy hyΩ => hC₂ _ _ _ (hd2 y hyΩ) fun c d => ?_⟩
  rw [h.pd2_sub hyΩ]
  exact hK y hy hyΩ c d a b

/-- **Lemma 5.4, `C²`.** If the second derivatives of `g - g₀` tend to zero at the points of `M` outside `Ω`, and `g₀`
is `C²` on `M`, then `g` is `C²` on `M`. -/
theorem c2 (hP : Dirs P) {M : Set (Pt m)} (hM : IsOpen M) (h₀ : ContDiffOn ℝ 2 g₀ M)
    (hb : ∀ x ∈ M, x ∉ Ω → ∀ ε > 0, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ Ω → D2Le P g₀ g y ε) :
    ContDiffOn ℝ 2 g M := by
  obtain ⟨C, hC⟩ := h.flat' hP
  obtain ⟨C₂, hC₂0, hC₂⟩ := norm_fderiv2_le_pd hP
  refine contDiffOn_mat.2 fun a b => ?_
  have hd : ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y => g y a b - g₀ y a b) x := fun x hx => (h.at₁ hx a b).sub (h.at₀ hx a b)
  have hd2 : ∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ fun y => g y a b - g₀ y a b) x := fun x hx =>
    ((hd x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine contDiffOn_two_glue hM h.isOpen (contDiffOn_entry h₀ a b) (h.flat a b) (hC a b)
    (fun x hx => (hd x hx).contDiffWithinAt) fun x hx hxΩ => ?_
  intro ε hε
  obtain ⟨r, hr, hr'⟩ := hb x hx hxΩ (ε / (C₂ + 1)) (by positivity)
  refine ⟨r, hr, fun y hy hyΩ => ?_⟩
  have h3 : ‖fderiv ℝ (fderiv ℝ fun y => g y a b - g₀ y a b) y‖ ≤ C₂ * (ε / (C₂ + 1)) :=
    hC₂ _ _ _ (hd2 y hyΩ) fun c d => by rw [h.pd2_sub hyΩ]; exact hr' y hy hyΩ c d a b
  refine h3.trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end Glued

/-! ## 3. The Einstein tensor at points outside `Ω` -/

/-- `Γ^a_{bc}` is a `C¹` function of the 1-jet where `det g ≠ 0`. -/
lemma jetChr_contDiffAt {z : Mat4 × Jet1} (hz : z.1.det ≠ 0) (a b c : Fin 4) :
    ContDiffAt ℝ 1 (fun z : Mat4 × Jet1 => jetChr z.1 z.2 a b c) z := by
  have hU : IsOpen {z : Mat4 × Jet1 | z.1.det ≠ 0} :=
    isOpen_ne_fun ((continuous_id.matrix_det).comp continuous_fst) continuous_const
  have hp : ∀ d a b, ContDiffOn ℝ 1 (fun z : Mat4 × Jet1 => z.2 d a b) {z | z.1.det ≠ 0} := fun d a b =>
    ContDiff.contDiffOn (by fun_prop)
  refine ContDiffOn.contDiffAt (s := {z : Mat4 × Jet1 | z.1.det ≠ 0}) ?_ (hU.mem_nhds hz)
  unfold jetChr
  exact contDiffOn_const.mul (ContDiffOn.sum fun d _ =>
    (contDiffOn_entry (contDiffOn_inv (g := fun z : Mat4 × Jet1 => z.1) contDiff_fst.contDiffOn fun z hz => hz) a d).mul
      (((hp b d c).add (hp c d b)).sub (hp d b c)))

lemma Glued.dist_jet {Ω : Set (Pt m)} {g₀ g : Pt m → Mat4} (h : Glued P Ω g₀ g) {x : Pt m} (hx : x ∉ Ω) (y : Pt m) :
    dist ((g y, j1 P g y) : Mat4 × Jet1) (g₀ y, j1 P g₀ y) ≤ ‖y - x‖ ^ 2 := by
  have h1 := h.close_all hx y
  have h0 : 0 ≤ ‖y - x‖ ^ 2 := by positivity
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · refine (dist_pi_le_iff h0).2 fun a => (dist_pi_le_iff h0).2 fun b => ?_
    rw [Real.dist_eq]; exact h1.1 a b
  · refine (dist_pi_le_iff h0).2 fun c => (dist_pi_le_iff h0).2 fun a => (dist_pi_le_iff h0).2 fun b => ?_
    rw [Real.dist_eq]; exact h1.2 c a b

/-- The first derivatives of the Christoffel symbols of `g` and `g₀` agree at every point outside `Ω`. -/
theorem Glued.christoffel_off {Ω : Set (Pt m)} {g₀ g : Pt m → Mat4} (h : Glued P Ω g₀ g) {x : Pt m} (hx : x ∉ Ω)
    (hg₀ : ContDiffAt ℝ 1 g₀ x) (hd : (g₀ x).det ≠ 0) (a b c : Fin 4) :
    christoffel P g x a b c = christoffel P g₀ x a b c ∧
    ∀ e, pd P e (fun y => christoffel P g y a b c) x = pd P e (fun y => christoffel P g₀ y a b c) x := by
  have hz0 : ((g x, j1 P g x) : Mat4 × Jet1) = (g₀ x, j1 P g₀ x) := by
    have h1 := h.dist_jet hx x
    rw [sub_self, norm_zero] at h1
    exact dist_le_zero.1 (by simpa using h1)
  have e1 : ∀ (g : Pt m → Mat4) (y : Pt m), christoffel P g y a b c
      = (fun z : Mat4 × Jet1 => jetChr z.1 z.2 a b c) (g y, j1 P g y) := fun _ _ => rfl
  refine ⟨by rw [e1, e1, hz0], fun e => ?_⟩
  obtain ⟨K, t, ht, hL⟩ := (jetChr_contDiffAt (z := (g₀ x, j1 P g₀ x)) hd a b c).exists_lipschitzOnWith
  have hc0 : Tendsto (fun y => ((g₀ y, j1 P g₀ y) : Mat4 × Jet1)) (𝓝 x) (𝓝 (g₀ x, j1 P g₀ x)) := by
    refine Tendsto.prodMk_nhds hg₀.continuousAt ?_
    refine tendsto_pi_nhds.2 fun c => tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have h2 : ContDiffAt ℝ 1 (fun y => g₀ y a b) x := contDiffAt_pi.1 (contDiffAt_pi.1 hg₀ a) b
    have h3 : ContinuousAt (fderiv ℝ fun y => g₀ y a b) x := (h2.fderiv_right (m := 0) (by norm_num)).continuousAt
    exact (h3.clm_apply continuousAt_const)
  have hc1 : Tendsto (fun y => ((g y, j1 P g y) : Mat4 × Jet1)) (𝓝 x) (𝓝 (g₀ x, j1 P g₀ x)) := by
    have h4 : Tendsto (fun y : Pt m => ‖y - x‖ ^ 2) (𝓝 x) (𝓝 0) := by
      have h5 : Continuous fun y : Pt m => ‖y - x‖ ^ 2 := by fun_prop
      simpa using h5.tendsto x
    have h5 : Tendsto (fun y => dist ((g y, j1 P g y) : Mat4 × Jet1) (g₀ y, j1 P g₀ y)) (𝓝 x) (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) (fun y => h.dist_jet hx y) h4
    exact (tendsto_iff_of_dist h5).2 hc0
  have hO : (fun y => christoffel P g y a b c - christoffel P g₀ y a b c) =O[𝓝 x] fun y => ‖y - x‖ ^ 2 := by
    refine IsBigO.of_bound K ?_
    filter_upwards [hc0 ht, hc1 ht] with y h6 h7
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖y - x‖ ^ 2), ← dist_eq_norm, e1, e1]
    exact (hL.dist_le_mul _ h7 _ h6).trans (mul_le_mul_of_nonneg_left (h.dist_jet hx y) K.coe_nonneg)
  unfold pd
  rw [fderiv_eq_of_sub (hO.hasFDerivAt one_lt_two)]

/-- **The Einstein tensor at every point outside `Ω`.** `g` and `g₀` have the same Einstein tensor there, boundary
points of `Ω` included, although only first derivatives of `g₀` are assumed to exist and to be continuous. -/
theorem Glued.einstein_off {Ω : Set (Pt m)} {g₀ g : Pt m → Mat4} (h : Glued P Ω g₀ g) {x : Pt m} (hx : x ∉ Ω)
    (hg₀ : ContDiffAt ℝ 1 g₀ x) (hd : (g₀ x).det ≠ 0) :
    einstein P g x = einstein P g₀ x ∧ energy P g x = energy P g₀ x ∧ trT P g x = trT P g₀ x := by
  have h1 := h.christoffel_off hx hg₀ hd
  have h2 := h.off x hx
  have h3 : ∀ b c, ricci P g x b c = ricci P g₀ x b c := fun b c => by
    simp only [ricci, (h1 _ _ _).1, (h1 _ _ _).2]
  have h4 : einstein P g x = einstein P g₀ x := by
    ext a b
    simp only [einstein, einsteinLow, scalarCurv, h3, h2]
  have h5 : energy P g x = energy P g₀ x := by rw [energy, energy, h4]
  exact ⟨h4, h5, by rw [trT, trT, h5, h2]⟩

end metric

end Flexibility
