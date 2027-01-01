import Flex.RadWedge
import Flex.RadExample
import Flex.RadCov

/-!
# Change of coordinates: from null coordinates to all coordinates (Packages 5e and 5f)

* `Chart.restrict`: a chart over a smaller set. (`Chart.symm`, `Chart.dM_mul` are in `RadCovEinstein.lean`.)
* `pullClose : PullClose`: `C¹`-closeness in other coordinates on a compact set.
* `RadShockPoint.pull`: a shock point in other coordinates.
* `Loss.push`: loss of determinism does not depend on the coordinates.
* `exists_null_shock`: in the coordinates of `NullCoord` every shock point satisfies the hypotheses of `RadShockNull`.
* `transfer : Transfer`: null coordinates, the covariance of radiation solutions and `RadShockNull` give `RadShockLoss`.
* `null_example`: the hypotheses of `RadShockNull` can be satisfied (from `radExample`, if `NullCoord` and `RadCov` hold).
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
open Exact Shock Loc

/-! ## 1. Charts -/

section chart
variable {A B : Set (Pt 4)} {Ψ Φ : Pt 4 → Pt 4}

/-- The part of the chart over an open subset `B'` of the target. -/
lemma Chart.restrict (c : Chart A B Ψ Φ) {A' : Set (Pt 4)} (hA' : IsOpen A') (hs : A' ⊆ A) :
    Chart A' (B ∩ Φ ⁻¹' A') Ψ Φ where
  isOpen_A := hA'
  isOpen_B := c.smooth_inv.continuousOn.isOpen_inter_preimage c.isOpen_B hA'
  smooth := c.smooth.mono hs
  smooth_inv := c.smooth_inv.mono Set.inter_subset_left
  maps x hx := ⟨c.maps x (hs hx), by show Φ (Ψ x) ∈ A'; rw [c.left_inv x (hs hx)]; exact hx⟩
  maps_inv y hy := hy.2
  left_inv x hx := c.left_inv x (hs hx)
  right_inv y hy := c.right_inv y hy.1

lemma Chart.contAt (c : Chart A B Ψ Φ) {x : Pt 4} (hx : x ∈ A) : ContinuousAt Ψ x :=
  c.smooth.continuousOn.continuousAt (c.isOpen_A.mem_nhds hx)

lemma Chart.diffAt (c : Chart A B Ψ Φ) {x : Pt 4} (hx : x ∈ A) : DifferentiableAt ℝ Ψ x :=
  (c.smooth.contDiffAt (c.isOpen_A.mem_nhds hx)).differentiableAt (by simp)

/-- `dM Ψ x` is the matrix of the derivative. -/
lemma dM_mulVec {x : Pt 4} (h : DifferentiableAt ℝ Ψ x) (v : Vec4) : dM Ψ x *ᵥ v = fderiv ℝ Ψ x v := by
  ext c
  have h1 : fderiv ℝ Ψ x v c = fderiv ℝ (fun y => Ψ y c) x v := by
    rw [(hasFDerivAt_pi'.1 h.hasFDerivAt c).fderiv]; rfl
  rw [h1, Loc.fderiv_eq_sum]
  simp only [mulVec, dotProduct, dM, Matrix.of_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

lemma Chart.dM_mul' (c : Chart A B Ψ Φ) {x : Pt 4} (hx : x ∈ A) : dM Ψ x * dM Φ (Ψ x) = 1 :=
  mul_eq_one_comm.1 (c.dM_mul hx)

lemma Chart.inv_eq (c : Chart A B Ψ Φ) {x : Pt 4} (hx : x ∈ A) : (dM Ψ x)⁻¹ = dM Φ (Ψ x) :=
  Matrix.inv_eq_left_inv (c.dM_mul hx)

lemma Chart.smooth_dM (c : Chart A B Ψ Φ) : ContDiffOn ℝ ∞ (dM Ψ) A :=
  contDiffOn_mat.2 fun a b => contDiffOn_pd std c.isOpen_A (contDiffOn_pi.1 c.smooth a) b

end chart

/-! ## 2. Pulled back fields -/

lemma ip_congr_mat (Q G : Mat4) (v w : Vec4) : ip (Qᵀ * G * Q) v w = ip G (Q *ᵥ v) (Q *ᵥ w) := by
  rw [ip, ip, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

section pull
variable {A B : Set (Pt 4)} {Ψ Φ : Pt 4 → Pt 4} {g : Pt 4 → Mat4} {u v : Pt 4 → Vec4} {n : WithTop ℕ∞}

lemma Chart.dM_pullV (c : Chart A B Ψ Φ) {x : Pt 4} (hx : x ∈ A) : dM Ψ x *ᵥ pullV Ψ u x = u (Ψ x) := by
  rw [pullV, c.inv_eq hx, mulVec_mulVec, c.dM_mul' hx, one_mulVec]

lemma Chart.ip_pull (c : Chart A B Ψ Φ) {x : Pt 4} (hx : x ∈ A) :
    ip (pullG Ψ g x) (pullV Ψ u x) (pullV Ψ v x) = ip (g (Ψ x)) (u (Ψ x)) (v (Ψ x)) := by
  rw [pullG, ip_congr_mat, c.dM_pullV hx, c.dM_pullV hx]

/-- Pulling back and forth gives the old metric. -/
lemma Chart.pullG_pullG (c : Chart A B Ψ Φ) {y : Pt 4} (hy : y ∈ B) : pullG Φ (pullG Ψ g) y = g y := by
  have h1 := c.symm.dM_mul hy
  rw [pullG, pullG, c.right_inv y hy]
  calc (dM Φ y)ᵀ * ((dM Ψ (Φ y))ᵀ * g y * dM Ψ (Φ y)) * dM Φ y
      = (dM Ψ (Φ y) * dM Φ y)ᵀ * g y * (dM Ψ (Φ y) * dM Φ y) := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = g y := by rw [h1, transpose_one, Matrix.one_mul, Matrix.mul_one]

lemma Chart.pullV_pullV (c : Chart A B Ψ Φ) {y : Pt 4} (hy : y ∈ B) : pullV Φ (pullV Ψ u) y = u y := by
  have h1 := c.symm.dM_mul hy
  have h2 := c.inv_eq (c.maps_inv y hy)
  rw [c.right_inv y hy] at h2
  rw [pullV, pullV, c.right_inv y hy, c.symm.inv_eq hy, h2, mulVec_mulVec, h1, one_mulVec]

lemma Chart.contDiffOn_pullG (c : Chart A B Ψ Φ) (hn : n ≤ ∞) (hg : ContDiffOn ℝ n g B) : ContDiffOn ℝ n (pullG Ψ g) A := by
  have h1 := c.smooth_dM.of_le hn
  exact contDiffOn_matMul (contDiffOn_matMul (contDiffOn_mat.2 fun a b => contDiffOn_mat.1 h1 b a)
    (hg.comp (c.smooth.of_le hn) c.maps)) h1

lemma Chart.contDiffOn_pullV (c : Chart A B Ψ Φ) (hn : n ≤ ∞) (hu : ContDiffOn ℝ n u B) : ContDiffOn ℝ n (pullV Ψ u) A :=
  contDiffOn_mulVec ((contDiffOn_inv c.smooth_dM fun _ hx => c.det_ne hx).of_le hn) (hu.comp (c.smooth.of_le hn) c.maps)

lemma Chart.continuousOn_pullV (c : Chart A B Ψ Φ) (hu : ContinuousOn u B) : ContinuousOn (pullV Ψ u) A :=
  contDiffOn_zero.1 (c.contDiffOn_pullV (n := 0) (by simp) (contDiffOn_zero.2 hu))

/-- The derivative of a function in the new coordinates. -/
lemma Chart.fderiv_comp' (c : Chart A B Ψ Φ) {F : Pt 4 → ℝ} {x : Pt 4} (hx : x ∈ A) (hF : DifferentiableAt ℝ F (Ψ x)) (w : Pt 4) :
    fderiv ℝ (fun y => F (Ψ y)) x w = fderiv ℝ F (Ψ x) (dM Ψ x *ᵥ w) := by
  rw [show (fun y => F (Ψ y)) = F ∘ Ψ from rfl, fderiv_comp x hF (c.diffAt hx), dM_mulVec (c.diffAt hx)]; rfl

end pull

/-! ## 3. Closeness -/

lemma pullG_entry (Ψ : Pt 4 → Pt 4) (g : Pt 4 → Mat4) (y : Pt 4) (a b : Fin 4) :
    pullG Ψ g y a b = ∑ e, ∑ f, dM Ψ y e a * (g (Ψ y) e f * dM Ψ y f b) := by
  simp only [pullG, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring

/-- The first derivatives of the metric in the new coordinates. -/
lemma pd_pullG {A B : Set (Pt 4)} {Ψ Φ : Pt 4 → Pt 4} (c : Chart A B Ψ Φ) {g : Pt 4 → Mat4} {x : Pt 4} (hx : x ∈ A)
    (hg : DifferentiableAt ℝ g (Ψ x)) (d a b : Fin 4) : pd std d (fun y => pullG Ψ g y a b) x
      = ∑ e, ∑ f, (pd std d (fun y => dM Ψ y e a) x * (g (Ψ x) e f * dM Ψ x f b)
        + dM Ψ x e a * ((∑ k, pd std k (fun y => g y e f) (Ψ x) * dM Ψ x k d) * dM Ψ x f b
          + g (Ψ x) e f * pd std d (fun y => dM Ψ y f b) x)) := by
  have hQ : ∀ e a, DifferentiableAt ℝ (fun y => dM Ψ y e a) x := fun e a =>
    ((contDiffOn_entry c.smooth_dM e a).contDiffAt (c.isOpen_A.mem_nhds hx)).differentiableAt (by simp)
  have hge : ∀ e f, DifferentiableAt ℝ (fun y => g y e f) (Ψ x) := fun e f =>
    differentiableAt_pi.1 (differentiableAt_pi.1 hg e) f
  have hgc : ∀ e f, DifferentiableAt ℝ (fun y => g (Ψ y) e f) x := fun e f => (hge e f).comp x (c.diffAt hx)
  have hT : ∀ e f, DifferentiableAt ℝ (fun y => dM Ψ y e a * (g (Ψ y) e f * dM Ψ y f b)) x := fun e f =>
    (hQ e a).mul ((hgc e f).mul (hQ f b))
  have h0 : (fun y => pullG Ψ g y a b) = fun y => ∑ e, ∑ f, dM Ψ y e a * (g (Ψ y) e f * dM Ψ y f b) :=
    funext fun y => pullG_entry Ψ g y a b
  have h1 : pd std d (fun y => ∑ e, ∑ f, dM Ψ y e a * (g (Ψ y) e f * dM Ψ y f b)) x
      = ∑ e, pd std d (fun y => ∑ f, dM Ψ y e a * (g (Ψ y) e f * dM Ψ y f b)) x :=
    pd_sum std Finset.univ (F := fun e y => ∑ f, dM Ψ y e a * (g (Ψ y) e f * dM Ψ y f b)) fun e _ =>
      DifferentiableAt.fun_sum fun f _ => hT e f
  rw [h0, h1]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h2 : pd std d (fun y => ∑ f, dM Ψ y e a * (g (Ψ y) e f * dM Ψ y f b)) x
      = ∑ f, pd std d (fun y => dM Ψ y e a * (g (Ψ y) e f * dM Ψ y f b)) x :=
    pd_sum std Finset.univ (F := fun f y => dM Ψ y e a * (g (Ψ y) e f * dM Ψ y f b)) fun f _ => hT e f
  rw [h2]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h3 : pd std d (fun y => dM Ψ y e a * (g (Ψ y) e f * dM Ψ y f b)) x = _ :=
    pd_mul std (hQ e a) ((hgc e f).mul (hQ f b))
  have h4 : pd std d (fun y => g (Ψ y) e f * dM Ψ y f b) x = _ := pd_mul std (hgc e f) (hQ f b)
  have h5 := pd_comp_std (hge e f) (c.diffAt hx) d
  rw [h3]
  refine (congrArg (fun T => _ + dM Ψ x e a * T) (h4.trans (congrArg (fun T => T * dM Ψ x f b + _) h5)))

/-- A double sum of 16 terms. -/
lemma sum16 {T : Fin 4 → Fin 4 → ℝ} {C : ℝ} (h : ∀ e f, |T e f| ≤ C) : |∑ e, ∑ f, T e f| ≤ 16 * C :=
  (D1_sum4 fun e => D1_sum4 (h e)).trans (le_of_eq (by ring))

/-- **P5e.** -/
theorem pullClose : PullClose := by
  intro A B Ψ Φ c S hS hSA
  have h1 : ContinuousOn (dM Ψ) S := c.smooth_dM.continuousOn.mono hSA
  have h2 : ContinuousOn (j1 std (dM Ψ)) S := by
    refine continuousOn_pi.2 fun d => continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
    exact ((contDiffOn_pd std c.isOpen_A (contDiffOn_entry c.smooth_dM a b) d).continuousOn).mono hSA
  obtain ⟨B₁, hB₁⟩ := hS.exists_bound_of_continuousOn h1
  obtain ⟨B₂, hB₂⟩ := hS.exists_bound_of_continuousOn h2
  set R := max 1 (max B₁ B₂) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := by linarith
  have q0 : ∀ x ∈ S, ∀ e a, |dM Ψ x e a| ≤ R := fun x hx =>
    (mLe_iff hR0).2 ((hB₁ x hx).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have q1 : ∀ x ∈ S, ∀ d e a, |pd std d (fun y => dM Ψ y e a) x| ≤ R := fun x hx d e a => by
    have h3 := (hB₂ x hx).trans ((le_max_right _ _).trans (le_max_right _ _) : B₂ ≤ R)
    exact (norm_le_pi_norm (j1 std (dM Ψ) x d e) a).trans ((norm_le_pi_norm (j1 std (dM Ψ) x d) e).trans
      ((norm_le_pi_norm (j1 std (dM Ψ) x) d).trans h3))
  refine ⟨96 * R ^ 3, by positivity, fun g g' x e hx he hg hg' h => ⟨fun a b => ?_, fun d a b => ?_⟩⟩
  · rw [Matrix.sub_apply, pullG_entry, pullG_entry, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib]
    refine (sum16 (C := R * (e * R)) fun i j => ?_).trans ?_
    · rw [← mul_sub, ← sub_mul]
      exact D1_mul (q0 x hx i a) (D1_mul (h.1 i j) (q0 x hx j b))
    · have h3 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR1 (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right h3 he, mul_nonneg (pow_nonneg hR0 3) he]
  · rw [pd_pullG c (hSA hx) hg, pd_pullG c (hSA hx) hg', ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib]
    refine (sum16 (C := R * (e * R) + R * (4 * (e * R) * R + e * R)) fun i j => ?_).trans ?_
    · have e1 : (pd std d (fun y => dM Ψ y i a) x * (g' (Ψ x) i j * dM Ψ x j b)
            + dM Ψ x i a * ((∑ k, pd std k (fun y => g' y i j) (Ψ x) * dM Ψ x k d) * dM Ψ x j b
              + g' (Ψ x) i j * pd std d (fun y => dM Ψ y j b) x))
          - (pd std d (fun y => dM Ψ y i a) x * (g (Ψ x) i j * dM Ψ x j b)
            + dM Ψ x i a * ((∑ k, pd std k (fun y => g y i j) (Ψ x) * dM Ψ x k d) * dM Ψ x j b
              + g (Ψ x) i j * pd std d (fun y => dM Ψ y j b) x))
          = pd std d (fun y => dM Ψ y i a) x * ((g' (Ψ x) i j - g (Ψ x) i j) * dM Ψ x j b)
            + dM Ψ x i a * ((∑ k, (pd std k (fun y => g' y i j) (Ψ x) - pd std k (fun y => g y i j) (Ψ x)) * dM Ψ x k d)
              * dM Ψ x j b + (g' (Ψ x) i j - g (Ψ x) i j) * pd std d (fun y => dM Ψ y j b) x) := by
        simp only [sub_mul, Finset.sum_sub_distrib]; ring
      rw [e1]
      refine (abs_add_le _ _).trans (add_le_add (D1_mul (q1 x hx d i a) (D1_mul (h.1 i j) (q0 x hx j b)))
        (D1_mul (q0 x hx i a) ((abs_add_le _ _).trans (add_le_add (D1_mul (D1_sum4 fun k => ?_) (q0 x hx j b))
          (D1_mul (h.1 i j) (q1 x hx d j b))))))
      exact D1_mul (h.2 k i j) (q0 x hx k d)
    · have h3 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR1 (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right h3 he]

/-! ## 4. Transfer -/

/-- Only the values in the open set `M` matter. -/
theorem RadSolution.congr {Λ : ℝ} {M : Set (Pt 4)} (hM : IsOpen M) {g g' : Pt 4 → Mat4} {p p' : Pt 4 → ℝ} {u u' : Pt 4 → Vec4}
    (h : RadSolution Λ M g p u) (he : ∀ x ∈ M, g' x = g x ∧ p' x = p x ∧ u' x = u x) : RadSolution Λ M g' p' u' := by
  have hn : ∀ x ∈ M, g' =ᶠ[𝓝 x] g := fun x hx => by filter_upwards [hM.mem_nhds hx] with y hy using (he y hy).1
  have hne : ∀ a b, ∀ x ∈ M, (fun x => g' x a b) =ᶠ[𝓝 x] fun x => g x a b := fun a b x hx =>
    (hn x hx).mono fun y hy => by show g' y a b = g y a b; rw [hy]
  refine ⟨fun a b => ⟨(h.c11 a b).diff.congr fun x hx => by rw [(he x hx).1], fun x hx => ?_⟩, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, h.meas_p.congr ?_, h.meas_u.congr ?_, fun x hx => ?_, h.einstein_eq.mono fun x hx hxM a b => ?_,
    fun φ hφ hφ0 => ?_⟩
  · obtain ⟨K, t, ht, hL⟩ := (h.c11 a b).lip hx
    refine ⟨K, t ∩ M, inter_mem ht self_mem_nhdsWithin, fun y hy z hz => ?_⟩
    rw [(hne a b y hy.2).fderiv_eq, (hne a b z hz.2).fderiv_eq]
    exact hL hy.1 hz.1
  · rw [(he x hx).1]; exact h.lorentz x hx
  · rw [(he x hx).1, (he x hx).2.2]; exact h.unit x hx
  · rw [(he x hx).2.1]; exact h.nonneg x hx
  · exact (ae_restrict_iff' hM.measurableSet).2 (Eventually.of_forall fun x hx => (he x hx).2.1.symm)
  · exact (ae_restrict_iff' hM.measurableSet).2 (Eventually.of_forall fun x hx => (he x hx).2.2.symm)
  · obtain ⟨K, r, hr, hK⟩ := h.bdd x hx
    exact ⟨K, r, hr, fun y hy hyM => by rw [(he y hyM).2.1, (he y hyM).2.2]; exact hK y hy hyM⟩
  · have h1 := (energy_congr std (hn x hxM)).1
    have h2 : einstein std g' x a b = einstein std g x a b := by
      have h3 := congrFun (congrFun h1 a) b
      rw [energy, energy, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at h3
      exact mul_left_cancel₀ (inv_ne_zero (by positivity : (8 * Real.pi : ℝ) ≠ 0)) h3
    rw [h2, (he x hxM).1, (he x hxM).2.1, (he x hxM).2.2]; exact hx hxM a b
  · have h1 : ∀ x, ∑ a, dens g' (entropyVec p' u') x a * pd std a φ x = ∑ a, dens g (entropyVec p u) x a * pd std a φ x :=
      fun x => by
      by_cases hx : x ∈ tsupport φ
      · obtain ⟨e1, e2, e3⟩ := he x (hφ.2.2 hx)
        rw [dens_eq_smul, dens_eq_smul, e1, e2, e3]
      · simp only [pd_eq_zero_of_notMem std hx, mul_zero]
    simp only [h1]; exact h.entropy φ hφ hφ0

/-- Only the values near `x` matter for `C¹`-closeness at `x`. -/
lemma c1Le_congr {g₁ g₂ h₁ h₂ : Pt 4 → Mat4} {x : Pt 4} {e : ℝ} (h : C1Le std g₁ g₂ x e) (e1 : h₁ =ᶠ[𝓝 x] g₁) (e2 : h₂ =ᶠ[𝓝 x] g₂) :
    C1Le std h₁ h₂ x e := by
  have k : ∀ {g h : Pt 4 → Mat4}, h =ᶠ[𝓝 x] g → ∀ c a b, pd std c (fun y => h y a b) x = pd std c (fun y => g y a b) x :=
    fun {g h} hh c a b => pd_congr std (hh.mono fun y hy => by show h y a b = g y a b; rw [hy])
  exact ⟨by rw [e1.self_of_nhds, e2.self_of_nhds]; exact h.1, fun c a b => by rw [k e1, k e2]; exact h.2 c a b⟩

section shockpoint
variable {Λ : ℝ} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} {F : Pt 4 → ℝ} {U : Set (Pt 4)}
  {gb : Pt 4 → Mat4} {pb : Pt 4 → ℝ} {ub : Pt 4 → Vec4} {pa : Pt 4 → ℝ} {ua : Pt 4 → Vec4} {q : Pt 4}
  {A B : Set (Pt 4)} {Ψ Φ : Pt 4 → Pt 4}

/-- **A shock point in other coordinates.** -/
theorem RadShockPoint.pull (h : RadShockPoint g p u F U gb pb ub pa ua q) (c : Chart A B Ψ Φ) (hB : B ⊆ U) (hq : q ∈ B) :
    RadShockPoint (pullG Ψ g) (fun x => p (Ψ x)) (pullV Ψ u) (fun x => F (Ψ x)) A (pullG Ψ gb) (fun x => pb (Ψ x)) (pullV Ψ ub)
      (fun x => pa (Ψ x)) (pullV Ψ ua) (Φ q) := by
  have hqA := c.maps_inv q hq
  have hΨ := c.right_inv q hq
  have hF : DifferentiableAt ℝ F (Ψ (Φ q)) := by
    rw [hΨ]; exact (h.smooth_F.contDiffAt (h.isOpen_U.mem_nhds h.mem_U)).differentiableAt (by simp)
  have hd : ∀ w : Pt 4 → Vec4, fderiv ℝ (fun x => F (Ψ x)) (Φ q) (pullV Ψ w (Φ q)) = fderiv ℝ F q (w q) := fun w => by
    rw [c.fderiv_comp' hqA hF, c.dM_pullV hqA, hΨ]
  exact {
    isOpen_U := c.isOpen_A
    mem_U := hqA
    smooth_F := (h.smooth_F.mono hB).comp c.smooth c.maps
    F_q := by rw [hΨ]; exact h.F_q
    smooth_g := c.contDiffOn_pullG le_rfl (h.smooth_g.mono hB)
    symm_g := fun x hx => by
      have h1 := h.symm_g (Ψ x) (hB (c.maps x hx))
      show (pullG Ψ gb x)ᵀ = pullG Ψ gb x
      rw [pullG, transpose_mul, transpose_mul, transpose_transpose, h1.eq, Matrix.mul_assoc]
    smooth_p := (h.smooth_p.mono hB).comp c.smooth c.maps
    smooth_u := c.contDiffOn_pullV le_rfl (h.smooth_u.mono hB)
    cont_pa := (h.cont_pa.mono hB).comp c.smooth.continuousOn c.maps
    cont_ua := c.continuousOn_pullV (h.cont_ua.mono hB)
    eq_b := fun x hx hF => by
      obtain ⟨e1, e2, e3⟩ := h.eq_b (Ψ x) (hB (c.maps x hx)) hF
      exact ⟨by rw [pullG, pullG, e1], e2, by rw [pullV, pullV, e3]⟩
    eq_a := fun x hx hF => by
      obtain ⟨e2, e3⟩ := h.eq_a (Ψ x) (hB (c.maps x hx)) hF
      exact ⟨e2, by rw [pullV, pullV, e3]⟩
    pos := by rw [hΨ]; exact h.pos
    cross := by rw [hd]; exact h.cross
    jump := by rw [hd, hd, hΨ]; exact h.jump }

/-- The gradient of a function in the new coordinates has the same square. -/
lemma Chart.grad_sq (c : Chart A B Ψ Φ) {t : Pt 4 → ℝ} {y : Pt 4} (hy : y ∈ B) (ht : DifferentiableAt ℝ t (Φ y)) :
    ip (g y)⁻¹ (fun a => pd std a (fun z => t (Φ z)) y) (fun a => pd std a (fun z => t (Φ z)) y)
      = ip (pullG Ψ g (Φ y))⁻¹ (fun a => pd std a t (Φ y)) (fun a => pd std a t (Φ y)) := by
  have h1 : (fun a => pd std a (fun z => t (Φ z)) y) = (dM Φ y)ᵀ *ᵥ fun a => pd std a t (Φ y) := by
    ext a
    rw [pd_comp_std ht (c.symm.diffAt hy)]
    simp only [mulVec, dotProduct, transpose_apply, dM, Matrix.of_apply]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have h2 : (pullG Ψ g (Φ y))⁻¹ = ((dM Φ y)ᵀ)ᵀ * (g y)⁻¹ * (dM Φ y)ᵀ := by
    have h3 := c.inv_eq (c.maps_inv y hy)
    rw [c.right_inv y hy] at h3
    rw [pullG, c.right_inv y hy, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv, h3, transpose_transpose,
      Matrix.mul_assoc]
  rw [h2, ip_congr_mat, h1]

/-- **Loss of determinism does not depend on the coordinates.** -/
theorem Loss.push (hcov : RadCov) (hclose : PullClose) (hS : RadSolution Λ M g p u) (c : Chart A B Ψ Φ)
    (hBM : B ⊆ M) (hq : q ∈ B)
    (h : Loss Λ A (pullG Ψ g) (fun x => p (Ψ x)) (pullV Ψ u) (fun x => F (Ψ x)) (Φ q)) : Loss Λ M g p u F q := by
  intro N hN
  have hqA := c.maps_inv q hq
  have hΨq := c.right_inv q hq
  have hSA := hcov Λ A B Ψ Φ c g p u (hS.mono hBM)
  -- a compact neighbourhood in the new coordinates
  have hN' : A ∩ Ψ ⁻¹' N ∈ 𝓝 (Φ q) :=
    inter_mem (c.isOpen_A.mem_nhds hqA) ((c.contAt hqA).preimage_mem_nhds (by rw [hΨq]; exact hN))
  obtain ⟨S, hSn, hSs, hSc⟩ := local_compact_nhds hN'
  obtain ⟨M₁, O₁, t₁, y₀, a1, a2, a3, a4, a5, a6, a7, a8, a9, hy0, hy1, H⟩ := h S hSn
  obtain ⟨C, hC, hPC⟩ := hclose B A Φ Ψ c.symm (Ψ '' S) (hSc.image_of_continuousOn
    (c.smooth.continuousOn.mono fun x hx => (hSs hx).1)) (by rintro _ ⟨x, hx, rfl⟩; exact c.maps x (hSs hx).1)
  have hM₁A : M₁ ⊆ A := fun x hx => (a3 hx).1
  have hO₁A : O₁ ⊆ A := a5.trans hM₁A
  set M₂ := B ∩ Φ ⁻¹' M₁ with hM₂
  set O₂ := B ∩ Φ ⁻¹' O₁ with hO₂
  have hM₂o : IsOpen M₂ := c.smooth_inv.continuousOn.isOpen_inter_preimage c.isOpen_B a1
  have hO₂o : IsOpen O₂ := c.smooth_inv.continuousOn.isOpen_inter_preimage c.isOpen_B a4
  have hOM : O₂ ⊆ M₂ := fun x hx => ⟨hx.1, a5 hx.2⟩
  have cM : Chart M₂ M₁ Φ Ψ := by
    have h1 := (c.restrict a1 hM₁A).symm
    exact h1
  have cO : Chart O₂ O₁ Φ Ψ := (c.restrict a4 hO₁A).symm
  have ht1 : ∀ x ∈ M₁, DifferentiableAt ℝ t₁ x := fun x hx =>
    (a7.1.contDiffAt (a1.mem_nhds hx)).differentiableAt (by simp)
  have hpV : ∀ x ∈ B, pullV Ψ u (Φ x) = dM Φ x *ᵥ u x := fun x hx => by
    have h3 := c.inv_eq (c.maps_inv x hx)
    rw [c.right_inv x hx] at h3
    rw [pullV, c.right_inv x hx, h3]
  refine ⟨M₂, O₂, fun x => t₁ (Φ x), y₀, hM₂o, ⟨hq, a2⟩, fun x hx => ⟨hBM hx.1, ?_⟩, hO₂o, hOM, ?_, ⟨?_, fun x hx => ?_⟩, a8,
    fun x hx => ?_, hy0, hy1, fun y hy2 hy3 η hη => ?_⟩
  · have h1 := (hSs (a3 hx.2).2).2
    rwa [Set.mem_preimage, c.right_inv x hx.1] at h1
  · have h1 := mem_closure_image (c.contAt hqA) a6
    rw [hΨq] at h1
    refine closure_mono ?_ h1
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨c.maps x (hO₁A hx), by show Φ (Ψ x) ∈ O₁; rw [c.left_inv x (hO₁A hx)]; exact hx⟩
  · exact a7.1.comp cM.smooth cM.maps
  · rw [c.grad_sq hx.1 (ht1 _ hx.2)]; exact a7.2 _ hx.2
  · obtain ⟨b1, b2, b3, b4⟩ := a9 (Φ x) hx.2
    simp only [c.right_inv x hx.1] at b1 b3
    refine ⟨b1, b2, b3, ?_⟩
    rw [c.symm.fderiv_comp' hx.1 (ht1 _ (a5 hx.2)), ← hpV x hx.1]; exact b4
  -- the solutions
  obtain ⟨g₁, p₁, u₁, K⟩ := H y hy2 hy3 (η / C) (div_pos hη hC)
  have hon : ∀ x ∈ M₂, mix O₂ (pullG Φ g₁) g x = pullG Φ g₁ x ∧ mix O₂ (fun x => p₁ (Φ x)) p x = p₁ (Φ x) ∧
      mix O₂ (pullV Φ u₁) u x = pullV Φ u₁ x := fun x hx => by
    by_cases hxO : x ∈ O₂
    · exact ⟨mix_on hxO, mix_on hxO, mix_on hxO⟩
    · obtain ⟨e1, e2, e3⟩ := K.off (Φ x) fun h1 => hxO ⟨hx.1, h1⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [mix_off hxO, pullG, e1, ← pullG, c.pullG_pullG hx.1]
      · rw [mix_off hxO, e2, c.right_inv x hx.1]
      · rw [mix_off hxO, pullV, e3, ← pullV, c.pullV_pullV hx.1]
  refine ⟨mix O₂ (pullG Φ g₁) g, mix O₂ (fun x => p₁ (Φ x)) p, mix O₂ (pullV Φ u₁) u, ⟨?_, fun x hx =>
    ⟨mix_off hx, mix_off hx, mix_off hx⟩, fun x hx => ?_, ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩⟩
  · exact (hcov Λ M₂ M₁ Φ Ψ cM g₁ p₁ u₁ K.sol).congr hM₂o hon
  · have hx1 : Φ x ∈ A := hM₁A hx.2
    have d1 : DifferentiableAt ℝ (pullG Ψ g) (Φ x) :=
      ((hSA.contDiffOn c.isOpen_A).contDiffAt (c.isOpen_A.mem_nhds hx1)).differentiableAt one_ne_zero
    have d2 : DifferentiableAt ℝ g₁ (Φ x) :=
      ((K.sol.contDiffOn a1).contDiffAt (a1.mem_nhds hx.2)).differentiableAt one_ne_zero
    have h1 := hPC (pullG Ψ g) g₁ x (η / C) ⟨Φ x, (a3 hx.2).2, c.right_inv x hx.1⟩ (div_pos hη hC).le d1 d2 (K.close _ hx.2)
    rw [mul_div_cancel₀ _ hC.ne'] at h1
    refine c1Le_congr h1 ?_ ?_
    · filter_upwards [c.isOpen_B.mem_nhds hx.1] with z hz using (c.pullG_pullG hz).symm
    · filter_upwards [hM₂o.mem_nhds hx] with z hz using (hon z hz).1
  · exact (cO.contDiffOn_pullG (by simp) K.smooth.1).congr fun x hx => mix_on hx
  · exact (cO.continuousOn_pullV K.smooth.2).congr fun x hx => mix_on hx
  · rw [mix_on hx, (K.inside _ hx.2).1, c.right_inv x hx.1]
  · rw [mix_on hx, mix_on hx]
    have h1 := (K.inside _ hx.2).2
    have h2 := c.symm.ip_pull (g := g₁) (u := u₁) (v := pullV Ψ u) hx.1
    rw [c.pullV_pullV hx.1] at h2
    rw [h2]; exact h1

/-- **Every shock point in null coordinates.** In the coordinates of `NullCoord` the hypotheses of `RadShockNull` hold. -/
theorem exists_null_shock (hNC : NullCoord) (hcov : RadCov) (hM : IsOpen M) (hS : RadSolution Λ M g p u) (hq : q ∈ M)
    (h : RadShockPoint g p u F U gb pb ub pa ua q) : ∃ (A B : Set (Pt 4)) (Ψ Φ : Pt 4 → Pt 4), Chart A B Ψ Φ ∧ B ⊆ M ∧ q ∈ B ∧
      Φ q ∈ A ∧ RadSolution Λ A (pullG Ψ g) (fun x => p (Ψ x)) (pullV Ψ u) ∧
      RadShockPoint (pullG Ψ g) (fun x => p (Ψ x)) (pullV Ψ u) (fun x => F (Ψ x)) A (pullG Ψ gb) (fun x => pb (Ψ x)) (pullV Ψ ub)
        (fun x => pa (Ψ x)) (pullV Ψ ua) (Φ q) ∧
      (∀ x ∈ A, NullG (pullG Ψ gb x)) ∧ 0 < pd std 0 (fun x => F (Ψ x)) (Φ q) ∧
      pd std 0 (fun x => F (Ψ x)) (Φ q) < 2 * pullV Ψ ub (Φ q) 1 * fderiv ℝ (fun x => F (Ψ x)) (Φ q) (pullV Ψ ub (Φ q)) := by
  obtain ⟨-, hl, hu⟩ := h.at_q hM hS hq
  have hUM : IsOpen (U ∩ M) := h.isOpen_U.inter hM
  obtain ⟨A, B, Ψ, Φ, c, hB, hqB, hN, k1, k2⟩ := hNC (U ∩ M) gb q (ub q) (fderiv ℝ F q) hUM ⟨h.mem_U, hq⟩
    (h.smooth_g.mono Set.inter_subset_left) (fun x hx => h.symm_g x hx.1) hl hu h.cross
  have hqA := c.maps_inv q hqB
  have hΨq := c.right_inv q hqB
  have hFd : DifferentiableAt ℝ F (Ψ (Φ q)) := by
    rw [hΨq]; exact (h.smooth_F.contDiffAt (h.isOpen_U.mem_nhds h.mem_U)).differentiableAt (by simp)
  have hBM : B ⊆ M := fun x hx => (hB hx).2
  have e0 : pd std 0 (fun x => F (Ψ x)) (Φ q) = fderiv ℝ F q (dM Ψ (Φ q) *ᵥ Pi.single 0 1) := by
    rw [pd, c.fderiv_comp' hqA hFd, hΨq]; rfl
  have e1 : pullV Ψ ub (Φ q) 1 = -ip (gb q) (dM Ψ (Φ q) *ᵥ Pi.single 0 1) (ub q) := by
    have h1 := ip_e0 (hN _ hqA) (pullV Ψ ub (Φ q))
    rw [pullG, ip_congr_mat, c.dM_pullV hqA, hΨq] at h1
    have h2 : (std 0 : Vec4) = Pi.single 0 1 := rfl
    rw [h2] at h1
    linarith
  have e2 : fderiv ℝ (fun x => F (Ψ x)) (Φ q) (pullV Ψ ub (Φ q)) = fderiv ℝ F q (ub q) := by
    rw [c.fderiv_comp' hqA hFd, c.dM_pullV hqA, hΨq]
  exact ⟨A, B, Ψ, Φ, c, hBM, hqB, hqA, hcov Λ A B Ψ Φ c g p u (hS.mono hBM), h.pull c (fun x hx => (hB hx).1) hqB, hN,
    by rw [e0]; exact k1, by rw [e0, e1, e2]; exact k2⟩

end shockpoint

/-- **P5f.** `RadShockNull` gives `RadShockLoss`. -/
theorem transfer : Transfer := by
  intro hNC hcov hclose hnull Λ M g p u F U gb pb ub pa ua q hM hS hq h
  obtain ⟨A, B, Ψ, Φ, c, hBM, hqB, hqA, hS', h', hN, k1, k2⟩ := exists_null_shock hNC hcov hM hS hq h
  exact Loss.push hcov hclose hS c hBM hqB (hnull Λ A _ _ _ _ A _ _ _ _ _ (Φ q) c.isOpen_A hS' hqA h' hN k1 k2)

/-- **The hypotheses of `RadShockNull` can be satisfied**: if null coordinates exist and radiation solutions are covariant, there is a solution with a point
that satisfies all hypotheses of `RadShockNull`. -/
theorem null_example (hNC : NullCoord) (hcov : RadCov) : ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4)
    (F : Pt 4 → ℝ) (U : Set (Pt 4)) (gb : Pt 4 → Mat4) (pb : Pt 4 → ℝ) (ub : Pt 4 → Vec4) (pa : Pt 4 → ℝ) (ua : Pt 4 → Vec4)
    (q : Pt 4), IsOpen M ∧ RadSolution 0 M g p u ∧ q ∈ M ∧ RadShockPoint g p u F U gb pb ub pa ua q ∧ (∀ x ∈ U, NullG (gb x)) ∧
      0 < pd std 0 F q ∧ pd std 0 F q < 2 * ub q 1 * fderiv ℝ F q (ub q) := by
  obtain ⟨M, g, p, u, hM, hS, H⟩ := radExample
  obtain ⟨hq, U, gb, pb, ub, pa, ua, h⟩ := H 0 rfl
  obtain ⟨A, B, Ψ, Φ, c, -, -, hqA, hS', h', hN, k1, k2⟩ := exists_null_shock hNC hcov hM hS hq h
  exact ⟨A, _, _, _, _, A, _, _, _, _, _, Φ 0, c.isOpen_A, hS', hqA, h', hN, k1, k2⟩

end RadShock
end Flexibility
