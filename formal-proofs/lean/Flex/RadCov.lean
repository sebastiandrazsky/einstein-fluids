import Flex.RadCovEinstein
import Flex.BoundaryMollify

/-!
# A radiation solution is one in every coordinate system

`radCov : EinsteinCov → RadCov` (Package 5d of `RadShockStatement.lean`). Under a smooth change of coordinates `Ψ : A → B` with a smooth
inverse `Φ`:

1. products and compositions with smooth maps preserve `C^{1,1}` (`c11_mul`, `c11_comp`, `pullG_c11`);
2. `Ψ` pulls sets of measure zero back to sets of measure zero (`Chart.ae_comp`, `Chart.meas_comp`), and a `C^{1,1}` metric is twice
   differentiable almost everywhere (Rademacher, `c11_ae`), so Einstein's equations follow from `EinsteinCov`;
3. a test function `φ` on `A` is `ψ ∘ Ψ` with a test function `ψ` on `B` (`Chart.push_test`), and the entropy inequality is the change
   of variables with `|det ∂Ψ|` (`flux_pull`).
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
open Exact Shock Loc

/-! ## 1. Locally Lipschitz functions and `C^{1,1}` -/

section lip
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {M : Set (Pt 4)}

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
lemma lipOn_prod {f : Pt 4 → X} {g : Pt 4 → Y} (hf : LocallyLipschitzOn M f) (hg : LocallyLipschitzOn M g) :
    LocallyLipschitzOn M fun x => (f x, g x) := fun x hx => by
  obtain ⟨K, t, ht, h1⟩ := hf hx
  obtain ⟨K', t', ht', h2⟩ := hg hx
  exact ⟨_, t ∩ t', inter_mem ht ht', (h1.mono Set.inter_subset_left).prodMk (h2.mono Set.inter_subset_right)⟩

lemma lipOn_post {Θ : X → Z} (hΘ : ContDiff ℝ 1 Θ) {f : Pt 4 → X} (hf : LocallyLipschitzOn M f) :
    LocallyLipschitzOn M fun x => Θ (f x) := fun x hx => by
  obtain ⟨K, t, ht, h1⟩ := hf hx
  obtain ⟨K', t', ht', h2⟩ := hΘ.contDiffAt.exists_lipschitzOnWith (x := f x)
  have h3 : f ⁻¹' t' ∈ 𝓝[M] x := (hf.continuousOn x hx) ht'
  exact ⟨K' * K, t ∩ f ⁻¹' t', inter_mem ht h3, h2.comp (h1.mono Set.inter_subset_left) fun y hy => hy.2⟩

omit [NormedSpace ℝ X] in
lemma lipOn_pre {A B : Set (Pt 4)} (hA : IsOpen A) {Ψ : Pt 4 → Pt 4} (hΨ : ContDiffOn ℝ ∞ Ψ A) (hm : ∀ x ∈ A, Ψ x ∈ B)
    {F : Pt 4 → X} (hF : LocallyLipschitzOn B F) : LocallyLipschitzOn A fun x => F (Ψ x) := fun x hx => by
  obtain ⟨K, t, ht, h1⟩ := hF (hm x hx)
  obtain ⟨K', s, hs, h2⟩ := ((hΨ.contDiffAt (hA.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top) : ContDiffAt ℝ 1 Ψ x).exists_lipschitzOnWith
  have h3 : Tendsto Ψ (𝓝[A] x) (𝓝[B] (Ψ x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hΨ.continuousOn x hx) (eventually_nhdsWithin_of_forall hm)
  exact ⟨K * K', s ∩ Ψ ⁻¹' t, inter_mem (mem_nhdsWithin_of_mem_nhds hs) (h3 ht), h1.comp (h2.mono Set.inter_subset_left) fun y hy => hy.2⟩

lemma lipOn_smooth (hM : IsOpen M) {f : Pt 4 → X} (hf : ContDiffOn ℝ 1 f M) : LocallyLipschitzOn M f := fun x hx => by
  obtain ⟨K, t, ht, h⟩ := (hf.contDiffAt (hM.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, h⟩

/-- `f` is `C^{1,1}` if it has the derivative `F` and `F` is locally Lipschitz. -/
lemma c11_of {f : Pt 4 → ℝ} {F : Pt 4 → (Pt 4 →L[ℝ] ℝ)} (h : ∀ x ∈ M, HasFDerivAt f (F x) x)
    (hF : LocallyLipschitzOn M F) : C11On f M := by
  refine ⟨fun x hx => (h x hx).differentiableAt.differentiableWithinAt, fun x hx => ?_⟩
  obtain ⟨K, t, ht, h1⟩ := hF hx
  refine ⟨K, t ∩ M, inter_mem ht self_mem_nhdsWithin, fun y hy z hz => ?_⟩
  rw [(h y hy.2).fderiv, (h z hz.2).fderiv]
  exact h1 hy.1 hz.1

lemma C11On.has {f : Pt 4 → ℝ} (hM : IsOpen M) (hf : C11On f M) {x : Pt 4} (hx : x ∈ M) : HasFDerivAt f (fderiv ℝ f x) x :=
  ((hf.diff x hx).differentiableAt (hM.mem_nhds hx)).hasFDerivAt

lemma c11_smooth (hM : IsOpen M) {f : Pt 4 → ℝ} (hf : ContDiffOn ℝ ∞ f M) : C11On f M :=
  ⟨hf.differentiableOn (by simp), lipOn_smooth hM (hf.fderiv_of_isOpen hM (WithTop.coe_le_coe.2 le_top))⟩

lemma c11_add (hM : IsOpen M) {f g : Pt 4 → ℝ} (hf : C11On f M) (hg : C11On g M) : C11On (fun x => f x + g x) M := by
  have h1 : ∀ x ∈ M, HasFDerivAt (fun x => f x + g x) (fderiv ℝ f x + fderiv ℝ g x) x := fun x hx =>
    (C11On.has hM hf hx).add (C11On.has hM hg hx)
  have hΘ : ContDiff ℝ 1 fun z : (Pt 4 →L[ℝ] ℝ) × (Pt 4 →L[ℝ] ℝ) => z.1 + z.2 := contDiff_fst.add contDiff_snd
  have h2 := lipOn_post hΘ (lipOn_prod hf.lip hg.lip)
  exact c11_of h1 h2

lemma c11_sum (hM : IsOpen M) {f : Fin 4 → Pt 4 → ℝ} (hf : ∀ i, C11On (f i) M) : C11On (fun x => ∑ i, f i x) M := by
  simp only [Fin.sum_univ_four]
  exact c11_add hM (c11_add hM (c11_add hM (hf 0) (hf 1)) (hf 2)) (hf 3)

lemma c11_mul (hM : IsOpen M) {f g : Pt 4 → ℝ} (hf : C11On f M) (hg : C11On g M) : C11On (fun x => f x * g x) M := by
  have h1 : ∀ x ∈ M, HasFDerivAt (fun x => f x * g x) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x := fun x hx =>
    (C11On.has hM hf hx).mul (C11On.has hM hg hx)
  have hΘ : ContDiff ℝ 1 fun z : (ℝ × ℝ) × ((Pt 4 →L[ℝ] ℝ) × (Pt 4 →L[ℝ] ℝ)) => z.1.1 • z.2.2 + z.1.2 • z.2.1 :=
    ((contDiff_fst.comp contDiff_fst).smul (contDiff_snd.comp contDiff_snd)).add
      ((contDiff_snd.comp contDiff_fst).smul (contDiff_fst.comp contDiff_snd))
  have h2 := lipOn_post hΘ (lipOn_prod (lipOn_prod (hf.lip0 hM) (hg.lip0 hM)) (lipOn_prod hf.lip hg.lip))
  exact c11_of h1 h2

lemma c11_comp {A B : Set (Pt 4)} {Ψ Φ : Pt 4 → Pt 4} (h : Chart A B Ψ Φ) {f : Pt 4 → ℝ} (hf : C11On f B) :
    C11On (fun x => f (Ψ x)) A := by
  have h1 : LocallyLipschitzOn A (fderiv ℝ Ψ) :=
    lipOn_smooth h.isOpen_A (h.smooth.fderiv_of_isOpen h.isOpen_A (WithTop.coe_le_coe.2 le_top))
  have h2 : ∀ x ∈ A, HasFDerivAt (fun x => f (Ψ x)) ((fderiv ℝ f (Ψ x)).comp (fderiv ℝ Ψ x)) x := fun x hx =>
    (C11On.has h.isOpen_B hf (h.maps x hx)).comp x (h.diff hx).hasFDerivAt
  have hΘ : ContDiff ℝ 1 fun z : (Pt 4 →L[ℝ] ℝ) × (Pt 4 →L[ℝ] Pt 4) => z.1.comp z.2 := contDiff_fst.clm_comp contDiff_snd
  have h3 := lipOn_post hΘ (lipOn_prod (lipOn_pre h.isOpen_A h.smooth h.maps hf.lip) h1)
  exact c11_of h2 h3

/-- **Rademacher.** The first derivatives of a `C^{1,1}` function are differentiable almost everywhere. -/
lemma c11_ae (hM : IsOpen M) {f : Pt 4 → ℝ} (hf : C11On f M) : ∀ᵐ x, x ∈ M → DifferentiableAt ℝ (fderiv ℝ f) x := by
  choose! K t ht hL using fun x (hx : x ∈ M) => hf.lip hx
  obtain ⟨s, hsM, hsc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun x => interior (t x)) (s := M)
    fun x hx => mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 (by rw [← hM.nhdsWithin_eq hx]; exact ht x hx))
  have h1 : ∀ᵐ x, ∀ y ∈ s, x ∈ t y → DifferentiableWithinAt ℝ (fderiv ℝ f) (t y) x :=
    (ae_ball_iff hsc).2 fun y hy => (hL y (hsM hy)).ae_differentiableWithinAt_of_mem
  filter_upwards [h1] with x hx hxM
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov hxM)
  exact (hx y hy (interior_subset hxy)).differentiableAt (mem_interior_iff_mem_nhds.1 hxy)

end lip

/-! ## 2. Null sets, measurability -/

section chart
variable {A B : Set (Pt 4)} {Ψ Φ : Pt 4 → Pt 4}

/-- `Ψ` pulls null sets back to null sets. -/
lemma Chart.null (h : Chart A B Ψ Φ) {N : Set (Pt 4)} (hN : volume (N ∩ B) = 0) : volume (Ψ ⁻¹' N ∩ A) = 0 := by
  have h1 : volume (Φ '' (N ∩ B)) = 0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((h.smooth_inv.differentiableOn (by simp)).mono Set.inter_subset_right) hN
  have h2 : Ψ ⁻¹' N ∩ A ⊆ Φ '' (N ∩ B) := fun x hx => ⟨Ψ x, ⟨hx.1, h.maps x hx.2⟩, h.left_inv x hx.2⟩
  exact measure_mono_null h2 h1

lemma Chart.ae_comp (h : Chart A B Ψ Φ) {p : Pt 4 → Prop} (hp : ∀ᵐ y, y ∈ B → p y) : ∀ᵐ x, x ∈ A → p (Ψ x) := by
  have h1 : volume ({y | ¬p y} ∩ B) = 0 := by
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 hp)
    exact fun h' => hy.1 (h' hy.2)
  refine ae_iff.2 (measure_mono_null (fun x hx => ?_) (h.null h1))
  have hx' : ¬(x ∈ A → p (Ψ x)) := hx
  rw [Classical.not_imp] at hx'
  exact ⟨hx'.2, hx'.1⟩

lemma Chart.meas_comp (h : Chart A B Ψ Φ) {E : Type*} [TopologicalSpace E] {f : Pt 4 → E}
    (hf : AEStronglyMeasurable f (volume.restrict B)) : AEStronglyMeasurable (fun x => f (Ψ x)) (volume.restrict A) := by
  have hΨ : AEMeasurable Ψ (volume.restrict A) := h.smooth.continuousOn.aemeasurable h.isOpen_A.measurableSet
  refine AEStronglyMeasurable.comp_aemeasurable (AEStronglyMeasurable.mono_ac (Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_) hf) hΨ
  rw [Measure.restrict_apply hs] at h0
  rw [Measure.map_apply_of_aemeasurable hΨ hs, Measure.restrict_apply' h.isOpen_A.measurableSet]
  exact h.null h0

lemma Chart.inv_cont (h : Chart A B Ψ Φ) : ContinuousOn (fun x => (dM Ψ x)⁻¹) A :=
  (contDiffOn_inv (contDiffOn_mat.2 fun a b => h.dM_smooth a b) fun _ hx => h.det_ne hx).continuousOn

/-- `|det ∂Ψ|` is the determinant of the matrix `dM Ψ`. -/
lemma Chart.det_eq (h : Chart A B Ψ Φ) {x : Pt 4} (hx : x ∈ A) : (fderiv ℝ Ψ x).det = (dM Ψ x).det := by
  have h1 : dM Ψ x = LinearMap.toMatrix' (fderiv ℝ Ψ x : Pt 4 →ₗ[ℝ] Pt 4) := by
    ext c a; exact pd_std_eq (h.diff hx) a c
  rw [h1]; exact (LinearMap.det_toMatrix' _).symm

/-! ## 3. The metric and the vectors -/

lemma pullG_inv (g : Pt 4 → Mat4) (x : Pt 4) : (pullG Ψ g x)⁻¹ = (dM Ψ x)⁻¹ * (g (Ψ x))⁻¹ * ((dM Ψ x)⁻¹)ᵀ := by
  unfold pullG
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

lemma pull_ip (g : Pt 4 → Mat4) (x : Pt 4) (v w : Vec4) : ip (pullG Ψ g x) v w = ip (g (Ψ x)) (dM Ψ x *ᵥ v) (dM Ψ x *ᵥ w) := by
  unfold pullG
  rw [ip, ip, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma Chart.push (h : Chart A B Ψ Φ) {x : Pt 4} (hx : x ∈ A) (u : Pt 4 → Vec4) : dM Ψ x *ᵥ pullV Ψ u x = u (Ψ x) := by
  unfold pullV; rw [Matrix.mulVec_mulVec, h.mul_inv hx, Matrix.one_mulVec]

lemma pull_lorentz (h : Chart A B Ψ Φ) {g : Pt 4 → Mat4} {x : Pt 4} (hx : x ∈ A) (hg : IsLorentzian (g (Ψ x))) :
    IsLorentzian (pullG Ψ g x) := by
  obtain ⟨u, h1, h2⟩ := hg.exists_timelike
  have hu : dM Ψ x *ᵥ ((dM Ψ x)⁻¹ *ᵥ u) = u := by rw [Matrix.mulVec_mulVec, h.mul_inv hx, Matrix.one_mulVec]
  refine ⟨pullG_symm hg.symm, (dM Ψ x)⁻¹ *ᵥ u, by rw [pull_ip, hu]; exact h1, fun v hv hv0 => ?_⟩
  rw [pull_ip] at hv ⊢
  rw [hu] at hv
  refine h2 _ hv fun h3 => hv0 ?_
  have h4 := congrArg ((dM Ψ x)⁻¹ *ᵥ ·) h3
  simpa only [Matrix.mulVec_mulVec, h.inv_mul hx, Matrix.one_mulVec, Matrix.mulVec_zero] using h4

lemma pullG_c11 (h : Chart A B Ψ Φ) {g : Pt 4 → Mat4} (hg : ∀ a b, C11On (fun x => g x a b) B) (a b : Fin 4) :
    C11On (fun x => pullG Ψ g x a b) A := by
  have hQ : ∀ a b, C11On (fun y => dM Ψ y a b) A := fun a b => c11_smooth h.isOpen_A (h.dM_smooth a b)
  simp only [pullG, Matrix.mul_apply, Matrix.transpose_apply]
  exact c11_sum h.isOpen_A fun d => c11_mul h.isOpen_A
    (c11_sum h.isOpen_A fun c => c11_mul h.isOpen_A (hQ c a) (c11_comp h (hg c d))) (hQ d b)

lemma dyad_mulVec (W : Mat4) (v : Vec4) : dyad (W *ᵥ v) = W * dyad v * Wᵀ := by
  ext a b
  simp only [dyad_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

/-! ## 4. Test functions and the flux -/

/-- A test function on `A` is `ψ ∘ Ψ` with a test function `ψ` on `B`. -/
lemma Chart.push_test (h : Chart A B Ψ Φ) {φ : Pt 4 → ℝ} (hφ : IsTest A φ) :
    IsTest B (B.indicator fun y => φ (Φ y)) := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have hK : IsCompact (Ψ '' tsupport φ) := IsCompact.image_of_continuousOn h2 (h.smooth.continuousOn.mono h3)
  have hKB : Ψ '' tsupport φ ⊆ B := by rintro _ ⟨x, hx, rfl⟩; exact h.maps x (h3 hx)
  have hs : tsupport (B.indicator fun y => φ (Φ y)) ⊆ Ψ '' tsupport φ := by
    refine closure_minimal (fun y hy => ?_) hK.isClosed
    have hyB : y ∈ B := by by_contra h4; exact hy (Set.indicator_of_notMem h4 _)
    refine ⟨Φ y, subset_tsupport φ fun h4 => hy ?_, h.right_inv y hyB⟩
    rw [Set.indicator_of_mem hyB]; exact h4
  refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, hK.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hKB⟩
  by_cases hy : y ∈ B
  · have h4 : ContDiffAt ℝ ∞ (fun y => φ (Φ y)) y := h1.contDiffAt.comp y (h.smooth_inv.contDiffAt (h.isOpen_B.mem_nhds hy))
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [h.isOpen_B.mem_nhds hy] with z hz using Set.indicator_of_mem hz _
  · have h4 : y ∉ tsupport (B.indicator fun y => φ (Φ y)) := fun h5 => hy (hKB (hs h5))
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 h4)

/-- **The flux in the new coordinates.** -/
lemma flux_pull (h : Chart A B Ψ Φ) (g : Pt 4 → Mat4) (J : Pt 4 → Vec4) {φ : Pt 4 → ℝ} (hφ : IsTest A φ) :
    ∫ x, ∑ a, dens (pullG Ψ g) (pullV Ψ J) x a * pd std a φ x
      = ∫ y, ∑ a, dens g J y a * pd std a (B.indicator fun y => φ (Φ y)) y := by
  set ψ := B.indicator fun y => φ (Φ y) with hψdef
  have hψ : IsTest B ψ := h.push_test hφ
  have hoff : ∀ {C : Set (Pt 4)} {χ : Pt 4 → ℝ}, IsTest C χ → ∀ x, x ∉ C → ∀ a, pd std a χ x = 0 := fun {C χ} hχ x hx a => by
    have h1 : fderiv ℝ χ x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (hχ.2.2 (tsupport_fderiv_subset ℝ h'))
    unfold pd; rw [h1]; rfl
  have himg : Ψ '' A = B := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact h.maps x hx
    · exact fun hy => ⟨Φ y, h.maps_inv y hy, h.right_inv y hy⟩
  have hinj : Set.InjOn Ψ A := fun x hx y hy hxy => by rw [← h.left_inv x hx, ← h.left_inv y hy, hxy]
  have e1 : ∫ y, ∑ a, dens g J y a * pd std a ψ y = ∫ y in B, ∑ a, dens g J y a * pd std a ψ y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => Finset.sum_eq_zero fun a _ => by rw [hoff hψ y hy a, mul_zero]).symm
  have e2 : ∫ x, ∑ a, dens (pullG Ψ g) (pullV Ψ J) x a * pd std a φ x
      = ∫ x in A, ∑ a, dens (pullG Ψ g) (pullV Ψ J) x a * pd std a φ x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => Finset.sum_eq_zero fun a _ => by rw [hoff hφ y hy a, mul_zero]).symm
  have e3 := integral_image_eq_integral_abs_det_fderiv_smul volume h.isOpen_A.measurableSet (f := Ψ) (f' := fderiv ℝ Ψ)
    (fun x hx => (h.diff hx).hasFDerivAt.hasFDerivWithinAt) hinj (fun y => ∑ a, dens g J y a * pd std a ψ y)
  rw [himg] at e3
  rw [e1, e2, e3]
  refine setIntegral_congr_fun h.isOpen_A.measurableSet fun x hx => ?_
  have h1 : ∀ c, pd std c φ x = ∑ f, pd std f ψ (Ψ x) * dM Ψ x f c := fun c => by
    have h2 := pd_comp_std (F := ψ) ((hψ.1.differentiable (by simp)) (Ψ x)) (h.diff hx) c
    rw [show pd std c φ x = pd std c (fun y => ψ (Ψ y)) x from pd_congr std (by
      filter_upwards [h.isOpen_A.mem_nhds hx] with y hy
      rw [hψdef, Set.indicator_of_mem (h.maps y hy), h.left_inv y hy]), h2]
    rfl
  have h3 : √|(pullG Ψ g x).det| = |(dM Ψ x).det| * √|(g (Ψ x)).det| := by
    rw [pullG_det, abs_mul, Real.sqrt_mul (abs_nonneg _), abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have h4 : ∀ f, ∑ c, dM Ψ x f c * pullV Ψ J x c = J (Ψ x) f := fun f => congrFun (h.push hx J) f
  show ∑ a, dens (pullG Ψ g) (pullV Ψ J) x a * pd std a φ x = |(fderiv ℝ Ψ x).det| • ∑ a, dens g J (Ψ x) a * pd std a ψ (Ψ x)
  rw [h.det_eq hx, smul_eq_mul]
  simp only [dens, h1, h3, ← h4, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => by ring

/-! ## 5. The theorem -/

/-- **P5d. A radiation solution is one in every coordinate system.** -/
theorem radCov (hE : EinsteinCov) : RadCov := by
  intro Λ A B Ψ Φ h g p u hS
  refine ⟨pullG_c11 h hS.c11, fun x hx => pull_lorentz h hx (hS.lorentz _ (h.maps x hx)), fun x hx => ?_,
    fun x hx => hS.nonneg _ (h.maps x hx), h.meas_comp hS.meas_p, ?_, fun x hx => ?_, ?_, fun φ hφ hφ0 => ?_⟩
  · rw [pull_ip, h.push hx]; exact hS.unit _ (h.maps x hx)
  · have : TopologicalSpace.PseudoMetrizableSpace Mat4 :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 4 → Fin 4 → ℝ))
    have h1 : AEStronglyMeasurable (fun x => ((dM Ψ x)⁻¹, u (Ψ x))) (volume.restrict A) :=
      (h.inv_cont.aestronglyMeasurable h.isOpen_A.measurableSet).prodMk (h.meas_comp hS.meas_u)
    have h2 : Continuous fun z : Mat4 × Vec4 => z.1 *ᵥ z.2 := continuous_fst.matrix_mulVec continuous_snd
    exact h2.comp_aestronglyMeasurable h1
  · -- local bounds
    obtain ⟨K, r, hr, hK⟩ := hS.bdd (Ψ x) (h.maps x hx)
    have hN := h.isOpen_A.mem_nhds hx
    have h1 : ∀ᶠ y in 𝓝 x, Ψ y ∈ Metric.ball (Ψ x) r := (h.diff hx).continuousAt (Metric.ball_mem_nhds _ hr)
    have h2 : ∀ᶠ y in 𝓝 x, ‖(dM Ψ y)⁻¹‖ < ‖(dM Ψ x)⁻¹‖ + 1 :=
      (h.inv_cont.continuousAt hN).norm.eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨r', hr', h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
    refine ⟨max K (4 * ((‖(dM Ψ x)⁻¹‖ + 1) * K)), r', hr', fun y hy hyA => ?_⟩
    obtain ⟨h4, h5⟩ := h3 y hy
    obtain ⟨h6, h7⟩ := hK (Ψ y) h4 (h.maps y hyA)
    have hK0 : 0 ≤ K := (norm_nonneg _).trans h7
    refine ⟨h6.trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    rw [Real.norm_eq_abs]
    calc |pullV Ψ u y a| ≤ ∑ b, |(dM Ψ y)⁻¹ a b * u (Ψ y) b| :=
          Finset.abs_sum_le_sum_abs (fun b => (dM Ψ y)⁻¹ a b * u (Ψ y) b) Finset.univ
      _ ≤ ∑ _ : Fin 4, (‖(dM Ψ x)⁻¹‖ + 1) * K := Finset.sum_le_sum fun b _ => by
          rw [abs_mul]
          exact mul_le_mul ((Matrix.norm_entry_le_entrywise_sup_norm (dM Ψ y)⁻¹).trans h5.le) ((norm_le_pi_norm (u (Ψ y)) b).trans h7)
            (abs_nonneg _) (by positivity)
      _ = _ := by simp
  · -- Einstein's equations
    have h1 : ∀ᵐ y, y ∈ B → ∀ a b, DifferentiableAt ℝ (fderiv ℝ fun z => g z a b) y := by
      have h2 := ae_all_iff.2 fun a => ae_all_iff.2 fun b => c11_ae h.isOpen_B (hS.c11 a b)
      filter_upwards [h2] with y hy hyB a b using hy a b hyB
    filter_upwards [h.ae_comp h1, h.ae_comp hS.einstein_eq] with x h2 h3 hx a b
    have h4 := hE A B Ψ Φ h g x hx (fun y hy => ⟨(hS.lorentz y hy).symm, (hS.lorentz y hy).isUnit_det.ne_zero⟩)
      (fun a b => (hS.c11 a b).diff) (h2 hx)
    have h5 : einstein std g (Ψ x) = (8 * Real.pi) • ((4 * p (Ψ x)) • dyad (u (Ψ x)) + p (Ψ x) • (g (Ψ x))⁻¹) - Λ • (g (Ψ x))⁻¹ := by
      ext c d
      rw [h3 hx c d]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, dyad_apply, smul_eq_mul]
    have h6 : einstein std (pullG Ψ g) x
        = (8 * Real.pi) • ((4 * p (Ψ x)) • dyad (pullV Ψ u x) + p (Ψ x) • (pullG Ψ g x)⁻¹) - Λ • (pullG Ψ g x)⁻¹ := by
      rw [h4, h5, pullG_inv, pullV, dyad_mulVec]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [h6]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, dyad_apply, smul_eq_mul]
  · -- the entropy
    have h1 : entropyVec (fun x => p (Ψ x)) (pullV Ψ u) = pullV Ψ (entropyVec p u) := by
      funext x; simp only [entropyVec, pullV, Matrix.mulVec_smul]
    rw [h1, flux_pull h g (entropyVec p u) hφ]
    refine hS.entropy _ (h.push_test hφ) fun y => ?_
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]; exact hφ0 _
    · rw [Set.indicator_of_notMem hy]

end chart

end RadShock
end Flexibility
