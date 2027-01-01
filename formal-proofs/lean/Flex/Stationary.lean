import Flex.Main

/-!
# Theorem A, part 4: the stationary case

If the subsolution on `Ω = ℝ × Ω'` and `η` do not depend on `x⁰`, the solution can be chosen independent of `x⁰`.
A function on `ℝ⁴` that does not depend on `x⁰` is `F ∘ proj` with `F` on `ℝ³`. `flexibility` is applied on `ℝ³` with
the directions `P 0 = 0`, `P (i+1) = e_i`; `∂_a (F ∘ proj) = (∂_a F) ∘ proj` for all functions.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

/-- `(x⁰, x¹, x², x³) ↦ (x¹, x², x³)`. -/
def proj (x : Pt 4) : Pt 3 := fun i => x i.succ

/-- The directions of the stationary case: `∂_0 = 0`, `∂_{i+1} = ∂/∂yⁱ`. -/
def statP : Fin 4 → Pt 3 := Fin.cons 0 fun i => Pi.single i 1

/-- `proj` as a linear map and its section `y ↦ (0, y)`. -/
def projL : Pt 4 →L[ℝ] Pt 3 := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
def secL : Pt 3 →L[ℝ] Pt 4 := ContinuousLinearMap.pi (Fin.cons 0 fun i => ContinuousLinearMap.proj i)

lemma projL_apply (x : Pt 4) : projL x = proj x := rfl
lemma proj_secL (y : Pt 3) : proj (secL y) = y := by
  funext i; simp [proj, secL]
lemma projL_std (a : Fin 4) : projL (std a) = statP a := by
  refine Fin.cases ?_ (fun j => ?_) a
  · funext i; simp [projL, std, statP, Fin.succ_ne_zero]
  · funext i
    simp only [projL, std, statP, Fin.cons_succ, ContinuousLinearMap.coe_pi', ContinuousLinearMap.proj_apply,
      Pi.single_apply, Fin.succ_inj]

lemma dirs_statP : Dirs statP := by
  refine ⟨le_rfl, ?_⟩
  have h := (Pi.basisFun ℝ (Fin 3)).span_eq
  rw [eq_top_iff, ← h]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i.succ, by simp [statP]⟩

/-- **S1.** `∂_a (F ∘ proj) = (∂_a F) ∘ proj` for every function `F` (if `F` is not differentiable at the point, then
`F ∘ proj` is not either, since `F = (F ∘ proj) ∘ secL + ` a translation). -/
theorem pd_lift (a : Fin 4) (F : Pt 3 → ℝ) (x : Pt 4) : pd std a (fun y => F (proj y)) x = pd statP a F (proj x) := by
  unfold pd
  by_cases hF : DifferentiableAt ℝ F (proj x)
  · have h1 : HasFDerivAt (fun y => F (proj y)) ((fderiv ℝ F (proj x)).comp projL) x :=
      HasFDerivAt.comp (g := F) (f := fun y => proj y) x (by exact hF.hasFDerivAt) projL.hasFDerivAt
    rw [h1.fderiv, ContinuousLinearMap.comp_apply, projL_std]
  · have h2 : ¬DifferentiableAt ℝ (fun y => F (proj y)) x := by
      intro h
      apply hF
      have h3 : F = (fun y => F (proj y)) ∘ fun z => x + secL (z - proj x) := by
        funext z
        have : proj (x + secL (z - proj x)) = z := by
          have h4 := proj_secL (z - proj x)
          funext i
          have h5 := congrFun h4 i
          simp only [proj, Pi.add_apply, Pi.sub_apply] at h5 ⊢
          rw [h5]; ring
        simp only [Function.comp, this]
      rw [h3]
      refine DifferentiableAt.comp _ ?_ ?_
      · simpa using h
      · exact (differentiableAt_const _).add (secL.differentiableAt.comp _ (differentiableAt_id.sub_const _))
    rw [fderiv_zero_of_not_differentiableAt hF, fderiv_zero_of_not_differentiableAt h2]; rfl

/-- **S2.** All the geometric quantities commute with `∘ proj`. -/
lemma christoffel_lift (g : Pt 3 → Mat4) (x : Pt 4) (a b c : Fin 4) :
    christoffel std (fun y => g (proj y)) x a b c = christoffel statP g (proj x) a b c := by
  have h : ∀ c a b, pd std c (fun y => g (proj y) a b) x = pd statP c (fun y => g y a b) (proj x) :=
    fun c a b => pd_lift c (fun z => g z a b) x
  unfold christoffel
  simp only [h]

lemma ricci_lift (g : Pt 3 → Mat4) (x : Pt 4) (b c : Fin 4) :
    ricci std (fun y => g (proj y)) x b c = ricci statP g (proj x) b c := by
  have h : ∀ e a b c, pd std e (fun y => christoffel statP g (proj y) a b c) x
      = pd statP e (fun y => christoffel statP g y a b c) (proj x) :=
    fun e a b c => pd_lift e (fun z => christoffel statP g z a b c) x
  unfold ricci
  simp only [christoffel_lift, h]

lemma einstein_lift (g : Pt 3 → Mat4) (x : Pt 4) :
    einstein std (fun y => g (proj y)) x = einstein statP g (proj x) := by
  unfold einstein einsteinLow scalarCurv
  simp only [ricci_lift]

lemma energy_lift (g : Pt 3 → Mat4) (x : Pt 4) : energy std (fun y => g (proj y)) x = energy statP g (proj x) := by
  unfold energy; rw [einstein_lift]

lemma trT_lift (g : Pt 3 → Mat4) (x : Pt 4) : trT std (fun y => g (proj y)) x = trT statP g (proj x) := by
  unfold trT; rw [energy_lift]

lemma divDens_lift (g : Pt 3 → Mat4) (J : Pt 3 → Vec4) (x : Pt 4) :
    divDens std (fun y => g (proj y)) (fun y => J (proj y)) x = divDens statP g J (proj x) := by
  unfold divDens
  exact Finset.sum_congr rfl fun a _ => pd_lift a (fun z => dens g J z a) x

lemma contDiffOn_of_lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {Ω : Set (Pt 3)}
    {F : Pt 3 → E} (h : ContDiffOn ℝ n (fun x => F (proj x)) (proj ⁻¹' Ω)) : ContDiffOn ℝ n F Ω := by
  have h1 : ContDiffOn ℝ n ((fun x => F (proj x)) ∘ secL) Ω :=
    h.comp secL.contDiff.contDiffOn fun y hy => by simpa [proj_secL] using hy
  exact h1.congr fun y _ => by simp [Function.comp, proj_secL]

/-- **S3.** A stationary strict subsolution on `ℝ × Ω'` is a strict subsolution on `Ω'` for the directions `statP`. -/
lemma strictSub_of_lift {L : Law} {Ω : Set (Pt 3)} {g : Pt 3 → Mat4} {J : Pt 3 → Vec4}
    (h : StrictSub std L (proj ⁻¹' Ω) (fun x => g (proj x)) (fun x => J (proj x))) : StrictSub statP L Ω g J := by
  have hm : ∀ y ∈ Ω, secL y ∈ proj ⁻¹' Ω := fun y hy => by simpa [proj_secL] using hy
  refine ⟨contDiffOn_of_lift h.smooth_g, contDiffOn_of_lift h.smooth_J, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · simpa only [proj_secL] using h.lorentz _ (hm y hy)
  · have := h.conserved _ (hm y hy)
    rw [divDens_lift, proj_secL] at this; exact this
  · have := h.strict _ (hm y hy)
    rw [energy_lift, proj_secL] at this; exact this

/-! Helper lemmas for S4. -/

/-- `(s, y) ↦ (s, y¹, y², y³)` as a linear map. -/
def S4_c : ℝ × Pt 3 →L[ℝ] Pt 4 :=
  (ContinuousLinearMap.fst ℝ ℝ (Pt 3)).smulRight (std 0) + secL.comp (ContinuousLinearMap.snd ℝ ℝ (Pt 3))

lemma S4_c_apply (s : ℝ) (y : Pt 3) : S4_c (s, y) = s • std 0 + secL y := rfl

lemma S4_c_eq_cons (s : ℝ) (y : Pt 3) : S4_c (s, y) = (Fin.cons s y : Pt 4) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [S4_c_apply, std, secL]
  · simp [S4_c_apply, std, secL]

lemma S4_c_zero (s : ℝ) (y : Pt 3) : S4_c (s, y) 0 = s := by rw [S4_c_eq_cons]; rfl

lemma S4_proj_c (s : ℝ) (y : Pt 3) : proj (S4_c (s, y)) = y := by
  funext i; rw [S4_c_eq_cons]; rfl

lemma S4_continuous_proj : Continuous proj := projL.continuous

/-- The equivalence `ℝ⁴ ≃ ℝ × ℝ³` and its inverse `S4_c`. -/
lemma S4_symm (z : ℝ × Pt 3) : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm z = S4_c z := by
  obtain ⟨s, y⟩ := z
  rw [S4_c_eq_cons, MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact Fin.insertNth_zero' s y

lemma S4_mp : MeasurePreserving (fun z : ℝ × Pt 3 => S4_c z) (volume : Measure (ℝ × Pt 3)) (volume : Measure (Pt 4)) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  have h1 : (fun z : ℝ × Pt 3 => S4_c z) = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm :=
    funext fun z => (S4_symm z).symm
  rw [h1]; exact h

lemma S4_emb : MeasurableEmbedding (fun z : ℝ × Pt 3 => S4_c z) := by
  have h1 : (fun z : ℝ × Pt 3 => S4_c z) = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm :=
    funext fun z => (S4_symm z).symm
  rw [h1]; exact MeasurableEquiv.measurableEmbedding _

/-- Fubini on `ℝ⁴ = ℝ × ℝ³`. -/
lemma S4_fubini {F : Pt 4 → ℝ} (hF : Integrable F) : ∫ x, F x = ∫ y, ∫ s, F (S4_c (s, y)) := by
  rw [← S4_mp.integral_comp S4_emb F]
  have h1 : Integrable (fun z : ℝ × Pt 3 => F (S4_c z)) (volume.prod volume) := by
    have := (S4_mp.integrable_comp_emb S4_emb (g := F)).2 hF
    exact this
  exact integral_prod_symm (fun z : ℝ × Pt 3 => F (S4_c z)) h1

/-- A function continuous on the open set `Ω` times a continuous function with compact support in `Ω` is
continuous with compact support, hence integrable. -/
lemma S4_integrable {m : ℕ} {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {w h : Pt m → ℝ} (hw : ContinuousOn w Ω)
    (hh : Continuous h) (hc : HasCompactSupport h) (hs : tsupport h ⊆ Ω) : Integrable fun x => w x * h x := by
  have h1 : Continuous fun x => w x * h x := by
    refine continuous_of_tsupport fun x hx => ?_
    have hx' : x ∈ Ω := hs (closure_mono (Function.support_mul_subset_right w h) hx)
    exact (hw.continuousAt (hΩ.mem_nhds hx')).mul hh.continuousAt
  exact h1.integrable_of_hasCompactSupport hc.mul_left

/-- The interval over which the average is taken: the values of `x⁰` on the support. -/
lemma S4_zero_of_notMem {E : Type*} [Zero E] {h : Pt 4 → E} (s : ℝ) (y : Pt 3)
    (hs : s ∉ (fun x : Pt 4 => x 0) '' tsupport h) : h (S4_c (s, y)) = 0 := by
  by_contra hne
  exact hs ⟨S4_c (s, y), subset_tsupport h hne, S4_c_zero s y⟩

lemma S4_isCompact {E : Type*} [Zero E] {h : Pt 4 → E} (hc : HasCompactSupport h) :
    IsCompact ((fun x : Pt 4 => x 0) '' tsupport h) := IsCompact.image hc (continuous_apply 0)

/-- Every line `s ↦ (s, y)` meets the support in a compact set. -/
lemma S4_line {E : Type*} [NormedAddCommGroup E] {h : Pt 4 → E} (hh : Continuous h) (hc : HasCompactSupport h)
    (y : Pt 3) : Continuous (fun s => h (S4_c (s, y))) ∧ HasCompactSupport (fun s => h (S4_c (s, y))) :=
  ⟨hh.comp (S4_c.continuous.comp (by fun_prop)),
    HasCompactSupport.intro (S4_isCompact hc) fun s hs => S4_zero_of_notMem s y hs⟩

lemma S4_line_int {E : Type*} [NormedAddCommGroup E] {h : Pt 4 → E} (hh : Continuous h) (hc : HasCompactSupport h)
    (y : Pt 3) : Integrable fun s => h (S4_c (s, y)) :=
  (S4_line hh hc y).1.integrable_of_hasCompactSupport (S4_line hh hc y).2

/-- The integral over `ℝ⁴` of `w(y) h(s, y)`. -/
lemma S4_integral {Ω : Set (Pt 3)} (hΩ : IsOpen Ω) {w : Pt 3 → ℝ} {h : Pt 4 → ℝ} (hw : ContinuousOn w Ω)
    (hh : Continuous h) (hc : HasCompactSupport h) (hs : tsupport h ⊆ proj ⁻¹' Ω) :
    Integrable (fun x => w (proj x) * h x) ∧ ∫ x, w (proj x) * h x = ∫ y, w y * ∫ s, h (S4_c (s, y)) := by
  have hi : Integrable (fun x => w (proj x) * h x) :=
    S4_integrable (hΩ.preimage S4_continuous_proj) (hw.comp S4_continuous_proj.continuousOn fun x hx => hx) hh hc hs
  refine ⟨hi, ?_⟩
  rw [S4_fubini hi]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [S4_proj_c]
  exact integral_const_mul _ _

/-- The average is smooth. -/
lemma S4_smooth {φ : Pt 4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ fun y : Pt 3 => ∫ s, φ (S4_c (s, y)) := by
  have hk : IsCompact ((fun s : ℝ => -s) '' ((fun x : Pt 4 => x 0) '' tsupport φ)) :=
    (S4_isCompact hc).image continuous_neg
  have h1 := contDiffOn_convolution_right_with_param (μ := (volume : Measure ℝ)) (f := fun _ : ℝ => (1 : ℝ)) (n := ⊤)
    (ContinuousLinearMap.mul ℝ ℝ) (g := fun (y : Pt 3) (s : ℝ) => φ (S4_c (-s, y))) (s := Set.univ) isOpen_univ hk
    (fun y s _ hs => S4_zero_of_notMem _ _ fun h => hs ⟨-s, h, neg_neg s⟩)
    (locallyIntegrable_const _)
    (ContDiff.contDiffOn (hφ.comp (S4_c.contDiff.comp (contDiff_snd.neg.prodMk contDiff_fst))))
  rw [Set.univ_prod_univ, contDiffOn_univ] at h1
  have h2 := h1.comp (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ fun y : Pt 3 => (y, (0 : ℝ)))
  convert h2 using 1
  funext y
  simp [Function.comp, convolution_def]

/-- The derivative of the average is the average of the derivative. -/
lemma S4_fderiv {φ : Pt 4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (y v : Pt 3) :
    fderiv ℝ (fun y : Pt 3 => ∫ s, φ (S4_c (s, y))) y v = ∫ s, fderiv ℝ φ (S4_c (s, y)) (secL v) := by
  have hd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hdc : HasCompactSupport (fderiv ℝ φ) := hc.fderiv ℝ
  obtain ⟨C, hC⟩ := hdc.exists_bound_of_continuous hd
  set k := (fun x : Pt 4 => x 0) '' tsupport (fderiv ℝ φ) with hk
  have hkc : IsCompact k := S4_isCompact hdc
  have hsec : ∀ (s : ℝ) (y : Pt 3), HasFDerivAt (fun y => S4_c (s, y)) secL y := fun s y =>
    secL.hasFDerivAt.const_add (s • std 0)
  have hint : Integrable fun s => (fderiv ℝ φ (S4_c (s, y))).comp secL := by
    have := S4_line_int hd hdc y
    exact (((ContinuousLinearMap.compL ℝ (Pt 3) (Pt 4) ℝ).flip secL).integrable_comp this)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (volume : Measure ℝ)) (𝕜 := ℝ)
    (F := fun (y : Pt 3) (s : ℝ) => φ (S4_c (s, y))) (F' := fun y s => (fderiv ℝ φ (S4_c (s, y))).comp secL)
    (x₀ := y) (s := Set.univ) (bound := k.indicator fun _ => C * ‖secL‖) univ_mem
    (Eventually.of_forall fun z => (S4_line hφ.continuous hc z).1.aestronglyMeasurable)
    (S4_line_int hφ.continuous hc y) hint.aestronglyMeasurable
    (Eventually.of_forall fun s z _ => by
      by_cases hs : s ∈ k
      · rw [Set.indicator_of_mem hs]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
      · rw [Set.indicator_of_notMem hs, S4_zero_of_notMem s z hs]; simp)
    ((integrable_indicator_iff hkc.measurableSet).2 (integrableOn_const hkc.measure_lt_top.ne))
    (Eventually.of_forall fun s z _ =>
      ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp z (hsec s z))
  rw [h.fderiv, ContinuousLinearMap.integral_apply hint]
  rfl

/-- `∫ ∂_a φ ds = ∂_a ψ`, with `∂_0 ψ = 0`. -/
lemma S4_pd {φ : Pt 4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (a : Fin 4) (y : Pt 3) :
    ∫ s, pd std a φ (S4_c (s, y)) = pd statP a (fun y => ∫ s, φ (S4_c (s, y))) y := by
  have hd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hdc : HasCompactSupport (fderiv ℝ φ) := hc.fderiv ℝ
  refine Fin.cases ?_ (fun j => ?_) a
  · have h1 : pd statP 0 (fun y => ∫ s, φ (S4_c (s, y))) y = 0 := by simp [pd, statP]
    rw [h1]
    refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun s => φ (S4_c (s, y))) (fun s => ?_) ?_
      (S4_line_int hφ.continuous hc y)
    · have h2 : HasDerivAt (fun s : ℝ => S4_c (s, y)) (std 0) s := by
        have := ((hasDerivAt_id s).smul_const (std 0)).add_const (secL y)
        simpa [S4_c_apply] using this
      exact ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt s h2
    · exact (ContinuousLinearMap.apply ℝ ℝ (std 0)).integrable_comp (S4_line_int hd hdc y)
  · have h1 : secL (statP j.succ) = std j.succ := by
      funext i
      refine Fin.cases ?_ (fun l => ?_) i
      · simp [secL, std, statP]
      · simp [secL, std, statP, Pi.single_apply]
    unfold pd
    rw [S4_fderiv hφ hc, h1]

/-- **S4. The average over `x⁰`** of a test function, `ψ(y) = ∫ φ(s, y) ds`, is a test function on `Ω'`, and integrals
over `ℝ⁴` against functions that do not depend on `x⁰` are integrals over `ℝ³` (Fubini,
`MeasureTheory.volume_preserving_piFinSuccAbove`; `∂_i ψ = ∫ ∂_{i+1} φ ds`; `∫ ∂_0 φ ds = 0`). -/
theorem exists_average {Ω : Set (Pt 3)} (hΩ : IsOpen Ω) {φ : Pt 4 → ℝ} (hφ : IsTest (proj ⁻¹' Ω) φ) :
    ∃ ψ : Pt 3 → ℝ, IsTest Ω ψ ∧
      (∀ w : Pt 3 → ℝ, ContinuousOn w Ω → ∫ x, w (proj x) * φ x = ∫ y, w y * ψ y) ∧
      ∀ W : Fin 4 → Pt 3 → ℝ, (∀ a, ContinuousOn (W a) Ω) →
        ∫ x, ∑ a, W a (proj x) * pd std a φ x = ∫ y, ∑ a, W a y * pd statP a ψ y := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have hK : IsCompact (proj '' tsupport φ) := IsCompact.image h2 S4_continuous_proj
  have hzero : ∀ y, y ∉ proj '' tsupport φ → ∫ s, φ (S4_c (s, y)) = 0 := fun y hy => by
    have : ∀ s, φ (S4_c (s, y)) = 0 := fun s => by
      by_contra hne
      exact hy ⟨S4_c (s, y), subset_tsupport φ hne, S4_proj_c s y⟩
    simp [this]
  have hsm := S4_smooth h1 h2
  have hcs : HasCompactSupport fun y : Pt 3 => ∫ s, φ (S4_c (s, y)) := HasCompactSupport.intro hK hzero
  have hsub : tsupport (fun y : Pt 3 => ∫ s, φ (S4_c (s, y))) ⊆ Ω := by
    have h4 : tsupport (fun y : Pt 3 => ∫ s, φ (S4_c (s, y))) ⊆ proj '' tsupport φ :=
      closure_minimal (fun y hy => by by_contra hn; exact hy (hzero y hn)) hK.isClosed
    refine h4.trans ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h3 hx
  refine ⟨fun y => ∫ s, φ (S4_c (s, y)), ⟨hsm, hcs, hsub⟩,
    fun w hw => (S4_integral hΩ hw h1.continuous h2 h3).2, fun W hW => ?_⟩
  have hpd : ∀ a, Continuous (pd std a φ) ∧ HasCompactSupport (pd std a φ) ∧ tsupport (pd std a φ) ⊆ proj ⁻¹' Ω :=
    fun a => ⟨(h1.continuous_fderiv (by simp)).clm_apply continuous_const, h2.fderiv_apply ℝ (std a),
      (tsupport_fderiv_apply_subset ℝ (std a)).trans h3⟩
  have hpd' : ∀ a, Continuous (pd statP a fun y => ∫ s, φ (S4_c (s, y))) ∧
      HasCompactSupport (pd statP a fun y => ∫ s, φ (S4_c (s, y))) ∧
      tsupport (pd statP a fun y => ∫ s, φ (S4_c (s, y))) ⊆ Ω :=
    fun a => ⟨(hsm.continuous_fderiv (by simp)).clm_apply continuous_const, hcs.fderiv_apply ℝ (statP a),
      (tsupport_fderiv_apply_subset ℝ (statP a)).trans hsub⟩
  have hI := fun a => S4_integral hΩ (hW a) (hpd a).1 (hpd a).2.1 (hpd a).2.2
  rw [integral_finsetSum _ fun a _ => (hI a).1,
    integral_finsetSum _ fun a _ => S4_integrable hΩ (hW a) (hpd' a).1 (hpd' a).2.1 (hpd' a).2.2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(hI a).2]
  simp only [S4_pd h1 h2]

lemma continuousOn_dens {m : ℕ} {Ω : Set (Pt m)} {g : Pt m → Mat4} {J : Pt m → Vec4} (hg : ContinuousOn g Ω)
    (hJ : ContinuousOn J Ω) (a : Fin 4) : ContinuousOn (fun x => dens g J x a) Ω := by
  have h1 : Continuous fun A : Mat4 => √|A.det| := (continuous_id.matrix_det.abs).sqrt
  exact (h1.comp_continuousOn hg).mul ((continuous_apply a).comp_continuousOn hJ)

/-- **Theorem A, part 4.** `(g₀, J₀)` and `η` depend on `y = (x¹,x²,x³) ∈ Ω'` only; so do `g`, `u`, `B`. -/
def TheoremAStationary : Prop :=
  ∀ (L : Law) (Ω : Set (Pt 3)) (g₀ : Pt 3 → Mat4) (J₀ : Pt 3 → Vec4) (η : Pt 3 → ℝ), IsOpen Ω →
    StrictSub std L (proj ⁻¹' Ω) (fun x => g₀ (proj x)) (fun x => J₀ (proj x)) → ContinuousOn η Ω →
    (∀ y ∈ Ω, 0 < η y) → ∃ (g : Pt 3 → Mat4) (u : Pt 3 → Vec4) (B : Pt 3 → Mat4),
      Conclusion std L (proj ⁻¹' Ω) (fun x => g₀ (proj x)) (fun x => J₀ (proj x)) (fun x => η (proj x))
        (fun x => g (proj x)) (fun x => u (proj x)) (fun x => B (proj x))

theorem theoremA_stationary : TheoremAStationary := by
  intro L Ω g₀ J₀ η hΩ h hη hη0
  have hs := strictSub_of_lift h
  obtain ⟨g, u, B, H⟩ := flexibility statP dirs_statP L hΩ hs hη hη0
  have hm : Set.MapsTo projL (proj ⁻¹' Ω) Ω := fun x hx => hx
  have hpc : ContinuousOn projL (proj ⁻¹' Ω) := projL.continuous.continuousOn
  have hcur : ∀ x, current std L (fun x => g (proj x)) (fun x => u (proj x)) x = current statP L g u (proj x) :=
    fun x => by simp only [current, trT_lift]
  have hdens : ∀ x a, dens (fun x => g (proj x)) (current std L (fun x => g (proj x)) (fun x => u (proj x))) x a
      = dens g (current statP L g u) (proj x) a := fun x a => by simp only [dens, hcur]
  have hcc : ContinuousOn (current statP L g u) Ω := by
    have hd : ∀ y ∈ Ω, (g y).det ≠ 0 := fun y hy => (H.lorentz y hy).isUnit_det.ne_zero
    exact (L.smooth_n.continuousOn.comp (continuousOn_energy statP hΩ H.metric_C2 hd).2 H.trace_mem).smul
      H.velocity_cont
  have hdc := fun a => continuousOn_dens H.metric_C2.continuousOn hcc a
  have hdc₀ := fun a => continuousOn_dens hs.smooth_g.continuousOn hs.smooth_J.continuousOn a
  refine ⟨g, u, B, H.metric_C2.comp projL.contDiff.contDiffOn hm, H.velocity_cont.comp hpc hm,
    fun x hx => H.lorentz _ hx, fun x hx => H.unit _ hx, fun x hx => by rw [trT_lift]; exact H.trace_mem _ hx,
    fun x hx a b => by rw [trT_lift, einstein_lift]; exact H.einstein_eq _ hx a b, fun φ hφ => ?_,
    fun x hx => H.close_g _ hx, fun x hx c a b => ?_, fun x hx => by rw [trT_lift, trT_lift]; exact H.close_t _ hx,
    H.potential_cont.comp hpc hm, fun x => H.potential_antisymm _, fun x hx => H.potential_small _ hx,
    fun φ hφ a => ?_⟩
  · obtain ⟨ψ, h1, -, h3⟩ := exists_average hΩ hφ
    simp only [hdens]
    rw [h3 (fun a y => dens g (current statP L g u) y a) hdc]
    exact H.conserved ψ h1
  · rw [pd_lift c (fun z => g z a b), pd_lift c (fun z => g₀ z a b)]; exact H.close_dg _ hx c a b
  · obtain ⟨ψ, h1, h2, h3⟩ := exists_average hΩ hφ
    simp only [hdens]
    have h4 := h2 (fun y => dens g (current statP L g u) y a - dens g₀ J₀ y a) ((hdc a).sub (hdc₀ a))
    have h5 := h3 (fun b y => B y a b) fun b => (continuous_id.matrix_elem a b).comp_continuousOn H.potential_cont
    calc _ = _ := h4
      _ = _ := H.potential_eq ψ h1 a
      _ = _ := by rw [← h5]

end Flexibility
