import Flex.BoundaryCurrent

/-!
# Gluing relative to an open set `M`

The statements of `BoundaryGlue.lean` and `BoundaryCurrent.lean` that the gluing of radiation solutions needs, in a version relative
to an open set `M`: the change in the open set `O ⊆ M` is small of second order only at the points of `M ∖ O`. Nothing is assumed at
the points of the boundary of `O` that are not in `M`.

1. `GluedOn`: the glued metric; `GluedOn.c11` (it is `C^{1,1}` on `M`), `GluedOn.pd_off`, `GluedOn.einstein_off` (at the points of
   `M ∖ O` the first derivatives and the Einstein tensor are the old ones).
2. `extend_potentialOn`, `glue_currentOn`: no layer of the current on the boundary of `O` in `M`.

The proofs are those of the two files; only the points of `M ∖ O` near the point considered are used there.
-/

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

/-! ## 1. Calculus -/

section calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `|v(x)| ≤ C |x - y|²` for all `x ∈ O`, `y ∈ M ∖ O`, and `v = 0` in `M ∖ O`. -/
structure FlatOn (M O : Set E) (C : ℝ) (v : E → F) : Prop where
  off : ∀ x ∈ M, x ∉ O → v x = 0
  le : ∀ x ∈ O, ∀ y ∈ M, y ∉ O → ‖v x‖ ≤ C * ‖x - y‖ ^ 2

variable {M O : Set E} {C : ℝ} {v : E → F}

/-- The derivative is zero at every point of `M ∖ O`. -/
theorem FlatOn.hasFDerivAt (hM : IsOpen M) (h : FlatOn M O C v) {y : E} (hyM : y ∈ M) (hy : y ∉ O) :
    HasFDerivAt v (0 : E →L[ℝ] F) y := by
  have h1 : v =O[𝓝 y] fun x => ‖x - y‖ ^ 2 := by
    refine IsBigO.of_bound (max C 0) ?_
    filter_upwards [hM.mem_nhds hyM] with x hxM
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hx : x ∈ O
    · exact (h.le x hx y hyM hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · rw [h.off x hxM hx, norm_zero]; positivity
  exact h1.hasFDerivAt one_lt_two

lemma FlatOn.fderiv_off (hM : IsOpen M) (h : FlatOn M O C v) {y : E} (hyM : y ∈ M) (hy : y ∉ O) : fderiv ℝ v y = 0 :=
  (h.hasFDerivAt hM hyM hy).fderiv

lemma FlatOn.differentiableAt (hM : IsOpen M) (h : FlatOn M O C v) (hd : ∀ x ∈ O, DifferentiableAt ℝ v x) {x : E} (hx : x ∈ M) :
    DifferentiableAt ℝ v x := by
  by_cases hxO : x ∈ O
  · exact hd x hxO
  · exact (h.hasFDerivAt hM hx hxO).differentiableAt

/-- **Gluing in `C^{1,1}`**, relative to `M`. -/
theorem C11On.glueOn (hM : IsOpen M) {g₀ g : E → F} (hg₀ : C11On g₀ M) {C C' : ℝ}
    (h0 : FlatOn M O C (fun x => g x - g₀ x)) (h1 : FlatOn M O C' (fderiv ℝ fun x => g x - g₀ x))
    (d1 : ∀ x ∈ O, DifferentiableAt ℝ (fun x => g x - g₀ x) x)
    (d2 : ∀ x ∈ O, DifferentiableAt ℝ (fderiv ℝ fun x => g x - g₀ x) x)
    (hb : LocBdd2 O M fun x => g x - g₀ x) : C11On g M := by
  have e : ∀ x, g x = g₀ x + (g x - g₀ x) := fun x => by abel
  have hfd' : ∀ x ∈ M, HasFDerivAt g (fderiv ℝ g₀ x + fderiv ℝ (fun x => g x - g₀ x) x) x := fun x hx => by
    have h3 := ((hg₀.diff x hx).differentiableAt (hM.mem_nhds hx)).hasFDerivAt.add (h0.differentiableAt hM d1 hx).hasFDerivAt
    exact h3.congr_of_eventuallyEq (Eventually.of_forall e)
  refine ⟨fun x hx => (hfd' x hx).differentiableAt.differentiableWithinAt, fun x hx => ?_⟩
  obtain ⟨K₀, t, ht, hL⟩ := hg₀.lip hx
  obtain ⟨K, r, hr, hK⟩ := hb x hx
  obtain ⟨s, hs, hsM⟩ := Metric.isOpen_iff.1 hM x hx
  have hL' : LipschitzOnWith K.toNNReal (fderiv ℝ fun x => g x - g₀ x) (Metric.ball x (min r s)) := by
    refine (convex_ball x _).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun y hy => ?_) fun y hy => ?_
    · exact h1.differentiableAt hM d2 (hsM (Metric.ball_subset_ball (min_le_right _ _) hy))
    · have hyM := hsM (Metric.ball_subset_ball (min_le_right _ _) hy)
      by_cases hyO : y ∈ O
      · exact (hK y (Metric.ball_subset_ball (min_le_left _ _) hy) hyO).trans (Real.le_coe_toNNReal K)
      · rw [h1.fderiv_off hM hyM hyO, nnnorm_zero]; exact zero_le
  refine ⟨K₀ + K.toNNReal, (t ∩ Metric.ball x (min r s)) ∩ M, ?_, ?_⟩
  · exact inter_mem (inter_mem ht (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (lt_min hr hs)))) self_mem_nhdsWithin
  · have h4 := (hL.mono (s := (t ∩ Metric.ball x (min r s)) ∩ M) fun y hy => hy.1.1).add
      (hL'.mono (s := (t ∩ Metric.ball x (min r s)) ∩ M) fun y hy => hy.1.2)
    intro y hy z hz
    rw [(hfd' y hy.2).fderiv, (hfd' z hz.2).fderiv]
    exact h4 hy hz

end calculus

/-! ## 2. The metric -/

section metric
variable {m : ℕ} {P : Fin 4 → Pt m}

/-- `g = g₀` in `M ∖ O`; in the open set `O ⊆ M` both are `C²` and `|g - g₀|, |∂g - ∂g₀| ≤ |x - y|²` for all `y ∈ M ∖ O`. -/
structure GluedOn (P : Fin 4 → Pt m) (M O : Set (Pt m)) (g₀ g : Pt m → Mat4) : Prop where
  isOpen_M : IsOpen M
  isOpen : IsOpen O
  sub : O ⊆ M
  off : ∀ x ∈ M, x ∉ O → g x = g₀ x
  smooth₀ : ContDiffOn ℝ 2 g₀ O
  smooth : ContDiffOn ℝ 2 g O
  close : ∀ x ∈ O, ∀ y ∈ M, y ∉ O → C1Le P g₀ g x (‖x - y‖ ^ 2)

namespace GluedOn
variable {M O : Set (Pt m)} {g₀ g : Pt m → Mat4} (h : GluedOn P M O g₀ g)
include h

lemma at₀ {x : Pt m} (hx : x ∈ O) (a b : Fin 4) : ContDiffAt ℝ 2 (fun y => g₀ y a b) x :=
  B1_entry2 (h.smooth₀.contDiffAt (h.isOpen.mem_nhds hx)) a b

lemma at₁ {x : Pt m} (hx : x ∈ O) (a b : Fin 4) : ContDiffAt ℝ 2 (fun y => g y a b) x :=
  B1_entry2 (h.smooth.contDiffAt (h.isOpen.mem_nhds hx)) a b

lemma pd_sub {x : Pt m} (hx : x ∈ O) (c a b : Fin 4) : pd P c (fun y => g y a b - g₀ y a b) x
    = pd P c (fun y => g y a b) x - pd P c (fun y => g₀ y a b) x :=
  Flexibility.pd_sub P ((h.at₁ hx a b).differentiableAt (by norm_num)) ((h.at₀ hx a b).differentiableAt (by norm_num))

lemma pd2_sub {x : Pt m} (hx : x ∈ O) (d c a b : Fin 4) : pd P d (pd P c fun y => g y a b - g₀ y a b) x
    = pd P d (pd P c fun y => g y a b) x - pd P d (pd P c fun y => g₀ y a b) x := by
  rw [← Flexibility.pd_sub P (B1_pd_differentiableAt P (h.at₁ hx a b) c) (B1_pd_differentiableAt P (h.at₀ hx a b) c)]
  refine pd_congr P ?_
  filter_upwards [h.isOpen.mem_nhds hx] with y hy
  exact h.pd_sub hy c a b

lemma flat (a b : Fin 4) : FlatOn M O 1 (fun x => g x a b - g₀ x a b) where
  off := fun x hxM hx => by rw [h.off x hxM hx, sub_self]
  le := fun x hx y hyM hy => by rw [one_mul]; exact (h.close x hx y hyM hy).1 a b

lemma flat' (hP : Dirs P) : ∃ C, ∀ a b, FlatOn M O C (fderiv ℝ fun x => g x a b - g₀ x a b) := by
  obtain ⟨C, _, hC⟩ := norm_fderiv_le_pd hP
  refine ⟨C, fun a b => ⟨fun x hxM hx => (h.flat a b).fderiv_off h.isOpen_M hxM hx,
    fun x hx y hyM hy => hC _ _ _ fun c => ?_⟩⟩
  rw [h.pd_sub hx]
  exact (h.close x hx y hyM hy).2 c a b

/-- First derivatives agree in `M ∖ O`. -/
lemma pd_off {x : Pt m} (hxM : x ∈ M) (hx : x ∉ O) (c a b : Fin 4) :
    pd P c (fun y => g y a b) x = pd P c (fun y => g₀ y a b) x := by
  unfold pd; rw [fderiv_eq_of_sub ((h.flat a b).hasFDerivAt h.isOpen_M hxM hx)]

/-- At every point `y ∈ M` the 1-jets differ by at most `|y - x|²`, if `x ∈ M ∖ O`. -/
lemma close_all {x : Pt m} (hxM : x ∈ M) (hx : x ∉ O) {y : Pt m} (hyM : y ∈ M) : C1Le P g₀ g y (‖y - x‖ ^ 2) := by
  by_cases hy : y ∈ O
  · exact h.close y hy x hxM hx
  · refine ⟨fun a b => ?_, fun c a b => ?_⟩
    · rw [h.off y hyM hy, sub_self, Matrix.zero_apply, abs_zero]; positivity
    · rw [h.pd_off hyM hy, sub_self, abs_zero]; positivity

/-- **`C^{1,1}`.** `g₀` is `C^{1,1}` on `M` and the second derivatives of `g - g₀` are bounded in `O` near every point of `M`. Then the
glued metric `g` is `C^{1,1}` on `M`. -/
theorem c11 (hP : Dirs P) (h₀ : ∀ a b, C11On (fun x => g₀ x a b) M)
    (hb : ∀ x ∈ M, ∃ K : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ O → D2Le P g₀ g y K) (a b : Fin 4) :
    C11On (fun x => g x a b) M := by
  obtain ⟨C, hC⟩ := h.flat' hP
  obtain ⟨C₂, hC₂0, hC₂⟩ := norm_fderiv2_le_pd hP
  have hd : ∀ x ∈ O, ContDiffAt ℝ 2 (fun y => g y a b - g₀ y a b) x := fun x hx => (h.at₁ hx a b).sub (h.at₀ hx a b)
  have hd2 : ∀ x ∈ O, DifferentiableAt ℝ (fderiv ℝ fun y => g y a b - g₀ y a b) x := fun x hx =>
    ((hd x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine C11On.glueOn h.isOpen_M (h₀ a b) (h.flat a b) (hC a b) (fun x hx => (hd x hx).differentiableAt (by norm_num)) hd2 ?_
  intro x hx
  obtain ⟨K, r, hr, hK⟩ := hb x hx
  refine ⟨C₂ * K, r, hr, fun y hy hyO => hC₂ _ _ _ (hd2 y hyO) fun c d => ?_⟩
  rw [h.pd2_sub hyO]
  exact hK y hy hyO c d a b

lemma dist_jet {x : Pt m} (hxM : x ∈ M) (hx : x ∉ O) {y : Pt m} (hyM : y ∈ M) :
    dist ((g y, j1 P g y) : Mat4 × Jet1) (g₀ y, j1 P g₀ y) ≤ ‖y - x‖ ^ 2 := by
  have h1 := h.close_all hxM hx hyM
  have h0 : 0 ≤ ‖y - x‖ ^ 2 := by positivity
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · refine (dist_pi_le_iff h0).2 fun a => (dist_pi_le_iff h0).2 fun b => ?_
    rw [Real.dist_eq]; exact h1.1 a b
  · refine (dist_pi_le_iff h0).2 fun c => (dist_pi_le_iff h0).2 fun a => (dist_pi_le_iff h0).2 fun b => ?_
    rw [Real.dist_eq]; exact h1.2 c a b

/-- The Christoffel symbols of `g` and `g₀` and their first derivatives agree at every point of `M ∖ O`. -/
theorem christoffel_off {x : Pt m} (hxM : x ∈ M) (hx : x ∉ O) (hg₀ : ContDiffAt ℝ 1 g₀ x) (hd : (g₀ x).det ≠ 0)
    (a b c : Fin 4) : christoffel P g x a b c = christoffel P g₀ x a b c ∧
    ∀ e, pd P e (fun y => christoffel P g y a b c) x = pd P e (fun y => christoffel P g₀ y a b c) x := by
  have hz0 : ((g x, j1 P g x) : Mat4 × Jet1) = (g₀ x, j1 P g₀ x) := by
    have h1 := h.dist_jet hxM hx hxM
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
  have hMx := h.isOpen_M.mem_nhds hxM
  have hc1 : Tendsto (fun y => ((g y, j1 P g y) : Mat4 × Jet1)) (𝓝 x) (𝓝 (g₀ x, j1 P g₀ x)) := by
    have h4 : Tendsto (fun y : Pt m => ‖y - x‖ ^ 2) (𝓝 x) (𝓝 0) := by
      have h5 : Continuous fun y : Pt m => ‖y - x‖ ^ 2 := by fun_prop
      simpa using h5.tendsto x
    have h5 : Tendsto (fun y => dist ((g y, j1 P g y) : Mat4 × Jet1) (g₀ y, j1 P g₀ y)) (𝓝 x) (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
        (by filter_upwards [hMx] with y hy using h.dist_jet hxM hx hy) h4
    exact (tendsto_iff_of_dist h5).2 hc0
  have hO : (fun y => christoffel P g y a b c - christoffel P g₀ y a b c) =O[𝓝 x] fun y => ‖y - x‖ ^ 2 := by
    refine IsBigO.of_bound K ?_
    filter_upwards [hc0 ht, hc1 ht, hMx] with y h6 h7 hy
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖y - x‖ ^ 2), ← dist_eq_norm, e1, e1]
    exact (hL.dist_le_mul _ h7 _ h6).trans (mul_le_mul_of_nonneg_left (h.dist_jet hxM hx hy) K.coe_nonneg)
  unfold pd
  rw [fderiv_eq_of_sub (hO.hasFDerivAt one_lt_two)]

/-- **The Einstein tensor at every point of `M ∖ O`** is that of `g₀`, although only first derivatives of `g₀` are assumed to exist
and to be continuous. -/
theorem einstein_off {x : Pt m} (hxM : x ∈ M) (hx : x ∉ O) (hg₀ : ContDiffAt ℝ 1 g₀ x) (hd : (g₀ x).det ≠ 0) :
    einstein P g x = einstein P g₀ x := by
  have h1 := h.christoffel_off hxM hx hg₀ hd
  have h2 := h.off x hxM hx
  have h3 : ∀ b c, ricci P g x b c = ricci P g₀ x b c := fun b c => by
    simp only [ricci, (h1 _ _ _).1, (h1 _ _ _).2]
  ext a b
  simp only [einstein, einsteinLow, scalarCurv, h3, h2]

end GluedOn
end metric

/-! ## 3. The current -/

section current
variable {m : ℕ} (P : Fin 4 → Pt m)

/-- **No layer**, relative to `M`. `D = ∂_b B^b` in the sense of distributions on `O ⊆ M`, `B` continuous with `|B(x)| ≤ |x - y|²` for
`y ∈ M ∖ O`, `D` locally integrable on `M` (extended by zero), and so is `B`. Then `D = ∂_b B^b` in the sense of distributions on `M`,
with `D` and `B` extended by zero. -/
theorem extend_potentialOn {M O : Set (Pt m)} (hO : IsOpen O) {D : Pt m → ℝ} {B : Fin 4 → Pt m → ℝ}
    (hD : LocallyIntegrableOn (O.indicator D) M) (hBi : ∀ b, LocallyIntegrableOn (O.indicator (B b)) M)
    (hB : ∀ b, ∀ x ∈ O, ∀ y ∈ M, y ∉ O → |B b x| ≤ ‖x - y‖ ^ 2)
    (hEq : ∀ φ, IsTest O φ → ∫ x, D x * φ x = -∫ x, ∑ b, B b x * pd P b φ x) {φ : Pt m → ℝ} (hφ : IsTest M φ) :
    ∫ x, O.indicator D x * φ x = -∫ x, ∑ b, O.indicator (B b) x * pd P b φ x := by
  obtain ⟨hφ1, hφ2, hφ3⟩ := hφ
  -- the closed set that takes the place of the complement of `O`
  set C : Set (Pt m) := tsupport φ \ O with hCdef
  have hCc : IsClosed C := (isClosed_tsupport φ).sdiff hO
  have hoffφ : ∀ x, x ∉ tsupport φ → φ x = 0 ∧ ∀ b, pd P b φ x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, fun b => by
      have h1 : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)
      unfold pd; rw [h1]; rfl⟩
  rcases Set.eq_empty_or_nonempty C with he | hne
  · have hu : tsupport φ ⊆ O := Set.sdiff_eq_empty.1 he
    have h1 := hEq φ ⟨hφ1, hφ2, hu⟩
    have e1 : ∀ x, O.indicator D x * φ x = D x * φ x := fun x => by
      by_cases hx : x ∈ O
      · rw [Set.indicator_of_mem hx]
      · rw [(hoffφ x fun h => hx (hu h)).1, mul_zero, mul_zero]
    have e2 : ∀ x, ∑ b, O.indicator (B b) x * pd P b φ x = ∑ b, B b x * pd P b φ x := fun x =>
      Finset.sum_congr rfl fun b _ => by
        by_cases hx : x ∈ O
        · rw [Set.indicator_of_mem hx]
        · rw [(hoffφ x fun h => hx (hu h)).2, mul_zero, mul_zero]
    simp only [e1, e2]
    exact h1
  -- the derivatives of `φ`
  have hpd : ∀ b, Continuous (pd P b φ) ∧ HasCompactSupport (pd P b φ) ∧ tsupport (pd P b φ) ⊆ M := fun b =>
    I6a_test P (Ω := M) ⟨hφ1, hφ2, hφ3⟩ b
  choose χ h1 h2 h3 h4 h5 using fun n : ℕ => exists_bdry_cutoff C (k := (n:ℝ) + 1) (by positivity)
  have hdist : ∀ x ∈ O, 0 < Metric.infDist x C := fun x hx =>
    (hCc.notMem_iff_infDist_pos hne).1 fun h => h.2 hx
  have hBd : ∀ b, ∀ x ∈ O, |B b x| ≤ Metric.infDist x C ^ 2 := fun b x hx => by
    obtain ⟨y, hy, h6⟩ := hCc.exists_infDist_eq_dist hne x
    rw [h6, dist_eq_norm]; exact hB b x hx y (hφ3 hy.1) hy.2
  -- `φ χ_n` is a test function on `O`
  have htest : ∀ n, IsTest O fun x => φ x * χ n x := fun n => by
    refine ⟨hφ1.mul (h1 n), hφ2.mul_right, fun x hx => ?_⟩
    have h6 : IsClosed {x : Pt m | 1 / ((n:ℝ) + 1) ≤ Metric.infDist x C} :=
      isClosed_le continuous_const (Metric.continuous_infDist_pt _)
    have h7 : x ∈ tsupport φ :=
      (closure_mono fun y hy h => hy (by simp [h]) : tsupport (fun x => φ x * χ n x) ⊆ tsupport φ) hx
    have h8 : (1:ℝ) / ((n:ℝ) + 1) ≤ Metric.infDist x C := by
      refine closure_minimal (fun y hy => ?_) h6 hx
      by_contra h9
      exact hy (by simp only [h3 n y (not_le.1 h9).le, mul_zero])
    by_contra h9
    have h10 : Metric.infDist x C = 0 := Metric.infDist_zero_of_mem ⟨h7, h9⟩
    rw [h10] at h8
    have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    linarith
  have hpdm : ∀ n b x, pd P b (fun x => φ x * χ n x) x = pd P b φ x * χ n x + φ x * pd P b (χ n) x := fun n b x =>
    pd_mul P ((hφ1.differentiable (by simp)) x) (((h1 n).differentiable (by simp)) x)
  -- the total integrand
  set G : ℕ → Pt m → ℝ := fun n x => O.indicator D x * φ x * χ n x
    + ∑ b, (O.indicator (B b) x * pd P b φ x * χ n x + O.indicator (B b) x * φ x * pd P b (χ n) x) with hG
  set G' : Pt m → ℝ := fun x => O.indicator D x * φ x + ∑ b, O.indicator (B b) x * pd P b φ x with hG'
  have hDφ : Integrable fun x => O.indicator D x * φ x := locInt_mul hD hφ1.continuous hφ2 hφ3
  have hBφ : ∀ b, Integrable fun x => O.indicator (B b) x * pd P b φ x := fun b =>
    locInt_mul (hBi b) (hpd b).1 (hpd b).2.1 (hpd b).2.2
  have hBφ' : ∀ b, Integrable fun x => O.indicator (B b) x * φ x := fun b =>
    locInt_mul (hBi b) hφ1.continuous hφ2 hφ3
  have hχm : ∀ n, Continuous (χ n) := fun n => (h1 n).continuous
  have hdχ : ∀ n b, Continuous (pd P b (χ n)) := fun n b =>
    ((h1 n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdχb : ∀ n b x, |pd P b (χ n) x| ≤ ((n:ℝ) + 1) * ‖P b‖ := fun n b x =>
    ((fderiv ℝ (χ n) x).le_opNorm (P b)).trans (mul_le_mul_of_nonneg_right (h5 n x) (norm_nonneg _))
  have hi1 : ∀ n, Integrable fun x => O.indicator D x * φ x * χ n x := fun n =>
    hDφ.mul_bdd (c := 1) (hχm n).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h2 n x).1]; exact (h2 n x).2)
  have hi2 : ∀ n b, Integrable fun x => O.indicator (B b) x * pd P b φ x * χ n x := fun n b =>
    (hBφ b).mul_bdd (c := 1) (hχm n).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h2 n x).1]; exact (h2 n x).2)
  have hi3 : ∀ n b, Integrable fun x => O.indicator (B b) x * φ x * pd P b (χ n) x := fun n b =>
    (hBφ' b).mul_bdd (c := ((n:ℝ) + 1) * ‖P b‖) (hdχ n b).aestronglyMeasurable
      (Eventually.of_forall fun x => hdχb n b x)
  have hGi : ∀ n, Integrable (G n) := fun n =>
    (hi1 n).add (integrable_finsetSum _ fun b _ => (hi2 n b).add (hi3 n b))
  -- its integral vanishes
  have hzero : ∀ n, ∫ x, G n x = 0 := fun n => by
    have h6 := hEq _ (htest n)
    have hoff : ∀ x, x ∉ O → φ x * χ n x = 0 ∧ ∀ b, pd P b (fun x => φ x * χ n x) x = 0 := fun x hx => by
      have h10 : x ∉ tsupport fun x => φ x * χ n x := fun h => hx ((htest n).2.2 h)
      refine ⟨image_eq_zero_of_notMem_tsupport (f := fun x => φ x * χ n x) h10, fun b => ?_⟩
      have h11 : fderiv ℝ (fun x => φ x * χ n x) x = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fderiv ℝ fun x => φ x * χ n x) (fun h => h10 (tsupport_fderiv_subset ℝ h))
      unfold pd; rw [h11]; rfl
    have h7 : ∀ x, D x * (φ x * χ n x) = O.indicator D x * φ x * χ n x := fun x => by
      by_cases hx : x ∈ O
      · rw [Set.indicator_of_mem hx]; ring
      · rw [mul_assoc, (hoff x hx).1, mul_zero, mul_zero]
    have h8 : ∀ x, ∑ b, B b x * pd P b (fun x => φ x * χ n x) x = ∑ b, (O.indicator (B b) x * pd P b φ x * χ n x
        + O.indicator (B b) x * φ x * pd P b (χ n) x) := fun x => by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hx : x ∈ O
      · rw [hpdm, Set.indicator_of_mem hx]; ring
      · rw [(hoff x hx).2, Set.indicator_of_notMem hx]; ring
    simp only [h7, h8] at h6
    simp only [hG]
    have h9 : Integrable fun x => ∑ b, (O.indicator (B b) x * pd P b φ x * χ n x
        + O.indicator (B b) x * φ x * pd P b (χ n) x) := integrable_finsetSum _ fun b _ => (hi2 n b).add (hi3 n b)
    rw [integral_add (hi1 n) h9, h6]
    ring
  -- the layer: `|B φ ∂χ_n|` is at most `16 |P b| |φ| / (n+1)`
  have hlayer : ∀ n b x, |O.indicator (B b) x * φ x * pd P b (χ n) x| ≤ 16 * ‖P b‖ * |φ x| / ((n:ℝ) + 1) := by
    intro n b x
    have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
    by_cases hx : x ∈ O
    · by_cases h6 : 4 / ((n:ℝ) + 1) < Metric.infDist x C
      · have h7 : pd P b (χ n) x = 0 := by
          have h8 : χ n =ᶠ[𝓝 x] fun _ => 1 := by
            have h9 : IsOpen {x : Pt m | 4 / ((n:ℝ) + 1) < Metric.infDist x C} :=
              isOpen_lt continuous_const (Metric.continuous_infDist_pt _)
            filter_upwards [h9.mem_nhds h6] with y hy using h4 n y hy
          rw [pd_congr P h8, pd_const]
        rw [h7, mul_zero, abs_zero]; positivity
      · rw [Set.indicator_of_mem hx, abs_mul, abs_mul]
        have h7 : |B b x| ≤ (4 / ((n:ℝ) + 1)) ^ 2 := (hBd b x hx).trans
          (pow_le_pow_left₀ Metric.infDist_nonneg (not_lt.1 h6) 2)
        calc |B b x| * |φ x| * |pd P b (χ n) x| ≤ (4 / ((n:ℝ) + 1)) ^ 2 * |φ x| * (((n:ℝ) + 1) * ‖P b‖) := by
              gcongr; exact hdχb n b x
          _ = _ := by field_simp; ring
    · rw [Set.indicator_of_notMem hx, zero_mul, zero_mul, abs_zero]; positivity
  -- the limit
  have hlim : Tendsto (fun n => ∫ x, G n x) atTop (𝓝 (∫ x, G' x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => |O.indicator D x * φ x| + ∑ b, (|O.indicator (B b) x * pd P b φ x| + 16 * ‖P b‖ * |φ x|))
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
    · have h6 : ∀ f : ℝ, (x ∉ O → f = 0) → Tendsto (fun n => f * χ n x) atTop (𝓝 f) := fun f hf => by
        by_cases hx : x ∈ O
        · have h7 : ∀ᶠ n : ℕ in atTop, f * χ n x = f := by
            obtain ⟨N, hN⟩ := exists_nat_gt (4 / Metric.infDist x C)
            filter_upwards [eventually_ge_atTop N] with n hn
            have h8 : (N:ℝ) ≤ n := by exact_mod_cast hn
            rw [h4 n x, mul_one]
            rw [div_lt_iff₀ (by positivity)]
            rw [div_lt_iff₀ (hdist x hx)] at hN
            nlinarith [hdist x hx]
          exact tendsto_nhds_of_eventually_eq h7
        · rw [hf hx]; simp
      have h7 : ∀ b, Tendsto (fun n => O.indicator (B b) x * φ x * pd P b (χ n) x) atTop (𝓝 0) := fun b => by
        refine squeeze_zero_norm (fun n => hlayer n b x) ?_
        exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      refine (h6 _ fun hx => by rw [Set.indicator_of_notMem hx, zero_mul]).add (tendsto_finsetSum _ fun b _ => ?_)
      have h8 := (h6 (O.indicator (B b) x * pd P b φ x) fun hx => by
        rw [Set.indicator_of_notMem hx, zero_mul]).add (h7 b)
      rwa [add_zero] at h8
  have hfin : ∫ x, G' x = 0 := tendsto_nhds_unique hlim (by simp only [hzero]; exact tendsto_const_nhds)
  simp only [hG'] at hfin
  rw [integral_add hDφ (integrable_finsetSum _ fun b _ => hBφ b)] at hfin
  linarith

/-- **The current**, relative to `M`. `j = j₀` in `M ∖ O`, both locally integrable on `M`; on `O`, `j^a - j₀^a = ∂_b B^{ab}` in the
sense of distributions, `B` continuous, antisymmetric, `|B(x)| ≤ |x - y|²` for `y ∈ M ∖ O` and locally bounded near the points of `M`.
Then `j` and `j₀` have the same divergence on `M` in the sense of distributions. -/
theorem glue_currentOn {M O : Set (Pt m)} (hO : IsOpen O) {j₀ j : Pt m → Vec4} {B : Pt m → Mat4}
    (h₀ : ∀ a, LocallyIntegrableOn (fun x => j₀ x a) M) (hj : ∀ a, LocallyIntegrableOn (fun x => j x a) M)
    (hoff : ∀ x, x ∉ O → j x = j₀ x) (hBc : ContinuousOn B O) (hBa : ∀ x a b, B x a b = -B x b a)
    (hBb : ∀ x ∈ M, ∃ K : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ O → ∀ a b, |B y a b| ≤ K)
    (hB : ∀ a b, ∀ x ∈ O, ∀ y ∈ M, y ∉ O → |B x a b| ≤ ‖x - y‖ ^ 2)
    (hEq : ∀ φ, IsTest O φ → ∀ a, ∫ x, (j x a - j₀ x a) * φ x = -∫ x, ∑ b, B x a b * pd P b φ x) {φ : Pt m → ℝ}
    (hφ : IsTest M φ) : ∫ x, ∑ a, j x a * pd P a φ x = ∫ x, ∑ a, j₀ x a * pd P a φ x := by
  have hBc' : ∀ a b, ContinuousOn (fun x => B x a b) O := fun a b x hx => tendsto_entry (hBc x hx) a b
  have hBi : ∀ a b, LocallyIntegrableOn (O.indicator fun x => B x a b) M := fun a b =>
    locInt_indicator hO (hBc' a b) fun x hx => by
      obtain ⟨K, r, hr, h⟩ := hBb x hx
      exact ⟨K, r, hr, fun y hy hyO => h y hy hyO a b⟩
  have hind : ∀ a, O.indicator (fun x => j x a - j₀ x a) = fun x => j x a - j₀ x a := fun a => by
    ext x
    by_cases hx : x ∈ O
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hoff x hx, sub_self]
  have hloc : ∀ a, LocallyIntegrableOn (fun x => j x a - j₀ x a) M := fun a => (hj a).sub (h₀ a)
  have key : ∀ φ, IsTest M φ → ∀ a, ∫ x, (j x a - j₀ x a) * φ x
      = -∫ x, ∑ b, O.indicator (fun x => B x a b) x * pd P b φ x := fun φ hφ a => by
    have h1 := extend_potentialOn P (M := M) hO (D := fun x => j x a - j₀ x a) (B := fun b x => B x a b)
      (by rw [hind]; exact hloc a) (hBi a) (hB a) (fun φ hφ => hEq φ hφ a) hφ
    rw [hind] at h1
    exact h1
  have hi : ∀ (f : Pt m → ℝ), LocallyIntegrableOn f M → ∀ a, Integrable fun x => f x * pd P a φ x := fun f hf a =>
    have h := isTest_pd P hφ a
    locInt_mul hf h.1.continuous h.2.1 h.2.2
  have h2 : ∫ x, ∑ a, (j x a - j₀ x a) * pd P a φ x = 0 := by
    rw [integral_finsetSum _ fun a _ => hi _ (hloc a) a]
    simp only [fun a => key _ (isTest_pd P hφ a) a]
    rw [Finset.sum_neg_distrib, neg_eq_zero]
    have hBi' : ∀ a b, Integrable fun x => O.indicator (fun x => B x a b) x * pd P b (pd P a φ) x := fun a b => by
      have h := isTest_pd P (isTest_pd P hφ a) b
      exact locInt_mul (hBi a b) h.1.continuous h.2.1 h.2.2
    rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hBi' a b]
    have h3 : ∀ x, ∑ a, ∑ b, O.indicator (fun x => B x a b) x * pd P b (pd P a φ) x = 0 := fun x => by
      have h4 : ∑ a, ∑ b, O.indicator (fun x => B x a b) x * pd P b (pd P a φ) x
          = -∑ a, ∑ b, O.indicator (fun x => B x a b) x * pd P b (pd P a φ) x := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [pd_comm P (hφ.1.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (a := b) (b := a)]
        by_cases hx : x ∈ O
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hBa x a b]; ring
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; ring
      linarith
    simp only [h3, integral_zero]
  have h6 : ∀ x, ∑ a, j x a * pd P a φ x = ∑ a, (j x a - j₀ x a) * pd P a φ x + ∑ a, j₀ x a * pd P a φ x := fun x => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [h6]
  rw [integral_add (integrable_finsetSum _ fun a _ => hi _ (hloc a) a)
    (integrable_finsetSum _ fun a _ => hi _ (h₀ a) a), h2, zero_add]

end current

end Flexibility
