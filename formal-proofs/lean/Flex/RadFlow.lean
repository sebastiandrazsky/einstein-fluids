import Flex.RadShockStatement

/-!
# The flow of a smooth vector field is smooth (Package 5a of `RadShockStatement.lean`)

`smoothFlow_gen`: for a vector field that is `C^∞` on an open subset of a finite-dimensional space, the solution with the initial
value `z` at the time `0` is `C^∞` in time and initial value, near every point. `smoothFlow : SmoothFlow` is the case `ℝᵏ`.

Proof. The solution on `[0,t]`, scaled to `[0,1]`, is the zero `β` of `β - z - t ∫₀ˢ f(β)` in the Banach space `C([0,1],E)`.
The map `β ↦ f ∘ β` is smooth (`contDiff_comp`, by induction), the derivative in `β` is invertible for small `t`, so `β` is smooth in
`(t,z)` by the implicit function theorem.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff unitInterval NNReal
noncomputable section
namespace Flexibility
namespace RadFlow

/-! ## 1. Composition with a smooth map is smooth on `C(K,E)` -/

section Nem
variable {K : Type} [TopologicalSpace K] [CompactSpace K]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `(A, h) ↦ (s ↦ A(s) h(s))` as a continuous bilinear map. -/
def evL : C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : C(K, E →L[ℝ] F)) (h : C(K, E)) => (⟨fun s => A s (h s), by fun_prop⟩ : C(K, F)))
      (fun A B h => by ext s; simp) (fun c A h => by ext s; simp) (fun A h k => by ext s; simp)
      (fun c A h => by ext s; simp)) 1 (fun A h => by
        rw [one_mul, ContinuousMap.norm_le _ (by positivity)]
        exact fun s => ((A s).le_opNorm (h s)).trans
          (mul_le_mul (A.norm_coe_le_norm s) (h.norm_coe_le_norm s) (norm_nonneg (h s)) (norm_nonneg A)))

@[simp] lemma evL_apply (A : C(K, E →L[ℝ] F)) (h : C(K, E)) (s : K) : evL A h s = A s (h s) := rfl

/-- The derivative of `β ↦ f ∘ β` is `h ↦ (f' ∘ β) h`. -/
theorem hasFDerivAt_comp (f : C(E, F)) (f' : C(E, E →L[ℝ] F)) (hf : ∀ x, HasStrictFDerivAt f (f' x) x) (β : C(K, E)) :
    HasFDerivAt (fun β : C(K, E) => f.comp β) (evL (f'.comp β)) β := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have key : ∀ᶠ v : E in 𝓝 0, ∀ s ∈ (univ : Set K), ‖f (β s + v) - f (β s) - f' (β s) v‖ ≤ c * ‖v‖ := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun s₀ _ => ?_
    have h1 := Asymptotics.isLittleO_iff.1 (hf (β s₀)).isLittleO (half_pos hc)
    have t1 : Tendsto (fun z : E × K => (β z.2 + z.1, β z.2)) (𝓝 (0, s₀)) (𝓝 (β s₀, β s₀)) := by
      have : Continuous fun z : E × K => (β z.2 + z.1, β z.2) := by fun_prop
      simpa using this.tendsto (0, s₀)
    have h2 := t1.eventually h1
    have t2 : Tendsto (fun z : E × K => f' (β z.2) - f' (β s₀)) (𝓝 (0, s₀)) (𝓝 0) := by
      have : Continuous fun z : E × K => f' (β z.2) - f' (β s₀) := by fun_prop
      simpa using this.tendsto (0, s₀)
    have h3 := t2.eventually (Metric.ball_mem_nhds 0 (half_pos hc))
    filter_upwards [h2, h3] with z h2 h3
    simp only [add_sub_cancel_left] at h2
    replace h3 : ‖f' (β z.2) - f' (β s₀)‖ < c / 2 := by simpa [dist_eq_norm] using h3
    have e1 : f (β z.2 + z.1) - f (β z.2) - f' (β z.2) z.1
        = (f (β z.2 + z.1) - f (β z.2) - f' (β s₀) z.1) - (f' (β z.2) - f' (β s₀)) z.1 := by
      simp only [_root_.sub_apply]; abel
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    have h4 := ((f' (β z.2) - f' (β s₀)).le_opNorm z.1).trans (mul_le_mul_of_nonneg_right h3.le (norm_nonneg _))
    calc _ ≤ c / 2 * ‖z.1‖ + c / 2 * ‖z.1‖ := add_le_add h2 h4
      _ = c * ‖z.1‖ := by ring
  obtain ⟨r, hr, hkey⟩ := Metric.eventually_nhds_iff.1 key
  refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro s
  have h1 := hkey (y := h s) (by rw [dist_zero_right]; exact (h.norm_coe_le_norm s).trans_lt hh) s (mem_univ s)
  exact h1.trans (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm s) hc.le)

theorem contDiff_comp_nat (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : C(E, F)), ContDiff ℝ n f →
    ContDiff ℝ n (fun β : C(K, E) => f.comp β) := by
  induction n with
  | zero =>
    intro F _ _ f _
    exact contDiff_zero.2 (ContinuousMap.continuous_postcomp f)
  | succ n ih =>
    intro F _ _ f hf
    have h1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    let f' : C(E, E →L[ℝ] F) := ⟨fderiv ℝ f, h1.continuous_fderiv one_ne_zero⟩
    have h2 : ∀ β : C(K, E), HasFDerivAt (fun β : C(K, E) => f.comp β) (evL (f'.comp β)) β :=
      hasFDerivAt_comp f f' fun x => h1.contDiffAt.hasStrictFDerivAt one_ne_zero
    have h3 : ContDiff ℝ n (fderiv ℝ f) := by
      have := (contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := n)).1 (by exact_mod_cast hf)
      exact this.2.2
    push_cast
    refine contDiff_succ_iff_fderiv.2 ⟨fun β => (h2 β).differentiableAt, fun h => by simp at h, ?_⟩
    have h4 : fderiv ℝ (fun β : C(K, E) => f.comp β) = fun β => evL (f'.comp β) := funext fun β => (h2 β).fderiv
    rw [h4]
    exact evL.contDiff.comp (ih f' h3)

/-- **Composition with a smooth map is a smooth map between spaces of continuous functions.** -/
theorem contDiff_comp (f : C(E, F)) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun β : C(K, E) => f.comp β) :=
  contDiff_infty.2 fun n => contDiff_comp_nat n f (contDiff_infty.1 hf n)

end Nem

/-! ## 2. The integral equation in `C([0,1],E)` -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
lemma continuous_ext (γ : C(I, E)) : Continuous fun r : ℝ => γ (projIcc 0 1 zero_le_one r) :=
  γ.continuous.comp continuous_projIcc

/-- `(Int γ)(s) = ∫₀ˢ γ`. -/
def Int0 : C(I, E) →L[ℝ] C(I, E) :=
  LinearMap.mkContinuous
    { toFun := fun γ => ⟨fun s => ∫ r in (0 : ℝ)..s, γ (projIcc 0 1 zero_le_one r),
        (intervalIntegral.continuous_primitive (fun a b => (continuous_ext γ).intervalIntegrable a b) 0).comp
          continuous_subtype_val⟩
      map_add' := fun γ δ => by
        ext s
        exact intervalIntegral.integral_add ((continuous_ext γ).intervalIntegrable _ _) ((continuous_ext δ).intervalIntegrable _ _)
      map_smul' := fun c γ => by
        ext s
        exact intervalIntegral.integral_smul c _ } 1 (fun γ => by
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
    intro s
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖γ‖) fun r _ => γ.norm_coe_le_norm _).trans ?_
    rw [sub_zero, abs_of_nonneg s.2.1]
    exact mul_le_of_le_one_right (norm_nonneg _) s.2.2)

lemma Int0_apply (γ : C(I, E)) (s : I) : Int0 γ s = ∫ r in (0 : ℝ)..s, γ (projIcc 0 1 zero_le_one r) := rfl

lemma Int0_norm (γ : C(I, E)) : ‖Int0 γ‖ ≤ ‖γ‖ := by
  have := (LinearMap.mkContinuous_norm_le _ zero_le_one _ : ‖(Int0 : C(I, E) →L[ℝ] C(I, E))‖ ≤ 1)
  exact ((Int0 : C(I, E) →L[ℝ] C(I, E)).le_opNorm γ).trans (mul_le_of_le_one_left (norm_nonneg _) this)

/-- `β ↦ t ∫₀ˢ f(β)`. -/
def Pic (f : C(E, E)) (t : ℝ) (β : C(I, E)) : C(I, E) := t • Int0 (f.comp β)

lemma Pic_lip {f : C(E, E)} {L : ℝ≥0} (hL : LipschitzWith L f) (t : ℝ) : LipschitzWith (‖t‖₊ * L) (Pic f t) := by
  refine LipschitzWith.of_dist_le_mul fun β γ => ?_
  rw [dist_eq_norm, Pic, Pic, ← smul_sub, ← map_sub, norm_smul, NNReal.coe_mul, coe_nnnorm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Int0_norm _).trans ?_) (norm_nonneg _)
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro s
  rw [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply, ← dist_eq_norm]
  exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist s) L.2)

/-- `β` solves the integral equation with the initial value `z`, on `[0,t]` scaled to `[0,1]`. -/
def Sol (f : C(E, E)) (t : ℝ) (z : E) (β : C(I, E)) : Prop := ContinuousMap.const I z + Pic f t β = β

lemma Sol.contr {f : C(E, E)} {L : ℝ≥0} (hL : LipschitzWith L f) {t : ℝ} (ht : |t| * L < 1) (z : E) :
    ContractingWith (‖t‖₊ * L) fun β => ContinuousMap.const I z + Pic f t β := by
  refine ⟨by rw [← NNReal.coe_lt_coe]; simpa using ht, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun β γ => ?_
  rw [dist_add_left]
  exact (Pic_lip hL t).dist_le_mul β γ

lemma Sol.unique {f : C(E, E)} {L : ℝ≥0} (hL : LipschitzWith L f) {t : ℝ} (ht : |t| * L < 1) {z : E} {β γ : C(I, E)}
    (h1 : Sol f t z β) (h2 : Sol f t z γ) : β = γ :=
  (Sol.contr hL ht z).fixedPoint_unique' h1 h2

lemma Sol.apply {f : C(E, E)} {t : ℝ} {z : E} {β : C(I, E)} (h : Sol f t z β) (s : I) :
    β s = z + t • ∫ r in (0 : ℝ)..s, f (β (projIcc 0 1 zero_le_one r)) := by
  conv_lhs => rw [← h]
  rfl

lemma Sol.exists [CompleteSpace E] {f : C(E, E)} {L : ℝ≥0} (hL : LipschitzWith L f) (t : ℝ) (z : E) (ht : |t| * L < 1) :
    ∃ β, Sol f t z β :=
  ⟨_, (Sol.contr hL ht z).fixedPoint_isFixedPt⟩

/-- **The solution of the integral equation is smooth in time and initial value.** -/
theorem Sol.smooth [CompleteSpace E] {f : C(E, E)} (hf : ContDiff ℝ ∞ f) {L : ℝ≥0} (hL : LipschitzWith L f) {b : ℝ × E → C(I, E)}
    (hb : ∀ (t : ℝ) (z : E), |t| * L < 1 → Sol f t z (b (t, z))) {t : ℝ} (z : E) (ht : |t| * L < 1) : ContDiffAt ℝ ∞ b (t, z) := by
  let c : E →L[ℝ] C(I, E) := ContinuousLinearMap.const ℝ I
  let G : (ℝ × E) × C(I, E) → C(I, E) := fun w => w.2 - c w.1.2 - w.1.1 • Int0 (f.comp w.2)
  have hN : ContDiff ℝ ∞ fun β : C(I, E) => Int0 (f.comp β) := Int0.contDiff.comp (contDiff_comp f hf)
  have hG : ContDiff ℝ ∞ G := by
    refine (contDiff_snd.sub (c.contDiff.comp (contDiff_snd.comp contDiff_fst))).sub ?_
    exact (contDiff_fst.comp contDiff_fst).smul (hN.comp contDiff_snd)
  have hGz : ∀ t z β, G ((t, z), β) = 0 ↔ Sol f t z β := fun t z β => by
    change β - ContinuousMap.const I z - t • Int0 (f.comp β) = 0 ↔ ContinuousMap.const I z + t • Int0 (f.comp β) = β
    rw [sub_sub, sub_eq_zero, eq_comm]
  set u : (ℝ × E) × C(I, E) := ((t, z), b (t, z)) with hu
  have hGu : G u = 0 := (hGz t z _).2 (hb t z ht)
  have hcd : ContDiffAt ℝ ∞ G u := hG.contDiffAt
  have hP : HasFDerivAt (Pic f t) (fderiv ℝ (Pic f t) (b (t, z))) (b (t, z)) :=
    ((hN.const_smul t).differentiable (by simp) _).hasFDerivAt
  have hPn : ‖fderiv ℝ (Pic f t) (b (t, z))‖ < 1 :=
    (hP.le_of_lipschitz (Pic_lip hL t)).trans_lt (by simpa using ht)
  have h1 : fderiv ℝ G u ∘L .inr ℝ (ℝ × E) C(I, E) = 1 - fderiv ℝ (Pic f t) (b (t, z)) := by
    have e1 : HasFDerivAt (fun β => G ((t, z), β)) (fderiv ℝ G u ∘L .inr ℝ (ℝ × E) C(I, E)) (b (t, z)) :=
      (hcd.differentiableAt (by simp)).hasFDerivAt.comp (b (t, z)) (hasFDerivAt_prodMk_right _ _)
    have e2 : HasFDerivAt (fun β => G ((t, z), β)) (1 - fderiv ℝ (Pic f t) (b (t, z))) (b (t, z)) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (b (t, z))).sub_const (c z)).fun_sub hP
    exact e1.unique e2
  have hinv : (fderiv ℝ G u ∘L .inr ℝ (ℝ × E) C(I, E)).IsInvertible := by
    rw [h1]
    obtain ⟨V, hV⟩ := isUnit_one_sub_of_norm_lt_one (R := C(I, E) →L[ℝ] C(I, E)) hPn
    exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ _ V, by rw [← hV]; rfl⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h2 := hcd.contDiffAt_implicitFunction hn hinv
  refine h2.congr_of_eventuallyEq ?_
  have hopen : ∀ᶠ v : ℝ × E in 𝓝 (t, z), |v.1| * L < 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by exact ht)
  filter_upwards [hcd.eventually_apply_implicitFunction hn hinv, hopen] with v hv hv1
  rw [hGu] at hv
  exact Sol.unique hL hv1 (hb v.1 v.2 hv1) ((hGz v.1 v.2 _).1 hv)

/-- Scaling: the solution for the time `t`, restricted to `[0,s]`, is the solution for the time `t s`. -/
lemma Sol.scale {f : C(E, E)} {t : ℝ} {z : E} {β : C(I, E)} (h : Sol f t z β) (s : I) :
    Sol f (t * s) z ⟨fun r => β (s * r), by fun_prop⟩ := by
  ext r
  change z + (t * s) • ∫ x in (0 : ℝ)..r, f (β (s * projIcc 0 1 zero_le_one x)) = β (s * r)
  rw [h.apply (s * r), mul_smul]
  congr 2
  have h1 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := r)
    (fun x => f (β (projIcc 0 1 zero_le_one x))) (s : ℝ)
  rw [mul_zero] at h1
  rw [Icc.coe_mul, ← h1]
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le r.2.1] at hx
  have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans r.2.2⟩
  have h2 : (s * projIcc 0 1 zero_le_one x : I) = projIcc 0 1 zero_le_one (s * x) := by
    ext
    rw [Icc.coe_mul, projIcc_of_mem _ hx1, projIcc_of_mem _ ⟨mul_nonneg s.2.1 hx1.1, (mul_le_of_le_one_left hx1.1 s.2.2).trans hx1.2⟩]
  simp only [h2]

/-! ## 3. The flow of a bounded Lipschitz field -/

/-- **The flow of a smooth, bounded and Lipschitz vector field** on the whole space, for small times. -/
theorem flow_global [CompleteSpace E] {f : E → E} (hf : ContDiff ℝ ∞ f) {L : ℝ≥0} (hL : LipschitzWith L f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) {ε : ℝ} (hε : ε * L ≤ 1) (hL0 : 0 < L) : ∃ φ : ℝ × E → E,
      ContDiffOn ℝ ∞ φ (Ioo (-ε) ε ×ˢ univ) ∧ ∀ z, φ (0, z) = z ∧ ∀ t ∈ Ioo (-ε) ε, ‖φ (t, z) - z‖ ≤ C * |t| ∧
        HasDerivAt (fun s => φ (s, z)) (f (φ (t, z))) t := by
  let f0 : C(E, E) := ⟨f, hf.continuous⟩
  have hsm : ∀ t ∈ Ioo (-ε) ε, |t| * L < 1 := fun t ht =>
    (mul_lt_mul_of_pos_right (abs_lt.2 ht) (by exact_mod_cast hL0)).trans_le hε
  choose! b0 hb0 using fun t : ℝ => fun z : E => Sol.exists (f := f0) hL t z
  let b : ℝ × E → C(I, E) := fun w => b0 w.1 w.2
  have hb : ∀ (t : ℝ) (z : E), |t| * L < 1 → Sol f0 t z (b (t, z)) := hb0
  let φ : ℝ × E → E := fun w => b w 1
  have hφs : ContDiffOn ℝ ∞ φ (Ioo (-ε) ε ×ˢ univ) := fun w hw => by
    have h1 := Sol.smooth (f := f0) hf hL hb w.2 (hsm w.1 hw.1)
    exact ((ContinuousMap.evalCLM ℝ (1 : I)).contDiff.contDiffAt.comp w h1).contDiffWithinAt
  have hscale : ∀ t ∈ Ioo (-ε) ε, ∀ z, ∀ s : I, b (t, z) s = φ (t * s, z) := fun t ht z s => by
    have h1 := (hb t z (hsm t ht)).scale s
    have h2 : |t * s| * L < 1 := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ L.2) (hsm t ht)
      rw [abs_mul, abs_of_nonneg s.2.1]
      exact mul_le_of_le_one_right (abs_nonneg _) s.2.2
    have h3 := Sol.unique (f := f0) hL h2 h1 (hb _ z h2)
    have h4 := DFunLike.congr_fun h3 1
    simpa using h4
  have hint : ∀ t ∈ Ioo (-ε) ε, ∀ z, φ (t, z) = z + ∫ τ in (0 : ℝ)..t, f (φ (τ, z)) := fun t ht z => by
    have h1 := (hb t z (hsm t ht)).apply 1
    have h2 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun x => f (φ (x, z))) t
    rw [mul_zero, mul_one] at h2
    change b (t, z) 1 = _
    rw [h1, ← h2]
    congr 2
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Icc.coe_one, uIcc_of_le zero_le_one] at hx
    change f (b (t, z) (projIcc 0 1 zero_le_one x)) = f (φ (t * x, z))
    rw [hscale t ht z, projIcc_of_mem _ hx]
  refine ⟨φ, hφs, fun z => ⟨?_, fun t ht => ⟨?_, ?_⟩⟩⟩
  · by_cases h0 : (0 : ℝ) ∈ Ioo (-ε) ε
    · simpa using hint 0 h0 z
    · have h1 := (hb 0 z (by simp)).apply 1
      simpa using h1
  · rw [hint t ht z, add_sub_cancel_left]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := C) fun r _ => hC (φ (r, z))
  · have hc : ContinuousOn (fun τ => f (φ (τ, z))) (Ioo (-ε) ε) :=
      hf.continuous.comp_continuousOn (hφs.continuousOn.comp (by fun_prop) fun τ hτ => ⟨hτ, mem_univ _⟩)
    have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := by
      have : -ε < ε := ht.1.trans ht.2
      constructor <;> linarith
    have h1 : HasDerivAt (fun s => ∫ τ in (0 : ℝ)..s, f (φ (τ, z))) (f (φ (t, z))) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((hc.mono (ordConnected_Ioo.uIcc_subset h0 ht)).intervalIntegrable)
        (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hc.continuousAt (isOpen_Ioo.mem_nhds ht))
    refine (h1.const_add z).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hint s hs z

/-! ## 4. Local vector fields -/

/-- **The flow of a smooth vector field is smooth in time and initial value**, near every point of its domain. -/
theorem smoothFlow_gen [FiniteDimensional ℝ E] {W : Set E} {f : E → E} {z₀ : E} (hW : IsOpen W) (hz₀ : z₀ ∈ W)
    (hf : ContDiffOn ℝ ∞ f W) : ∃ (ε : ℝ) (V : Set E) (φ : ℝ × E → E), 0 < ε ∧ IsOpen V ∧ z₀ ∈ V ∧
      ContDiffOn ℝ ∞ φ (Ioo (-ε) ε ×ˢ V) ∧ ∀ z ∈ V, φ (0, z) = z ∧
        ∀ t ∈ Ioo (-ε) ε, φ (t, z) ∈ W ∧ HasDerivAt (fun s => φ (s, z)) (f (φ (t, z))) t := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds hz₀)
  let χ : ContDiffBump z₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let F : E → E := fun x => χ x • f x
  have hts : tsupport χ ⊆ W := by rw [χ.tsupport_eq]; exact hrW
  have hF : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ W
    · exact χ.contDiff.contDiffAt.smul (hf.contDiffAt (hW.mem_nhds hx))
    · have h1 : x ∈ (tsupport χ)ᶜ := fun h => hx (hts h)
      refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h1] with y hy
      change χ y • f y = 0
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have hFc : HasCompactSupport F := χ.hasCompactSupport.smul_right
  obtain ⟨L0, hL0⟩ := hF.lipschitzWith_of_hasCompactSupport hFc (by simp)
  obtain ⟨C0, hC0⟩ := hFc.exists_bound_of_continuous hF.continuous
  set L : ℝ≥0 := L0 + 1
  have hL : LipschitzWith L F := hL0.weaken (by simp [L])
  have hLpos : 0 < L := by positivity
  set C : ℝ := max C0 1
  have hC : ∀ x, ‖F x‖ ≤ C := fun x => (hC0 x).trans (le_max_left _ _)
  have hCpos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLpos
  set ε : ℝ := min (1 / L) (r / 4 / C)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε * L ≤ 1 := by
    calc ε * L ≤ 1 / L * L := mul_le_mul_of_nonneg_right (min_le_left _ _) hLr.le
      _ = 1 := by field_simp
  have hε2 : C * ε ≤ r / 4 := by
    calc C * ε ≤ C * (r / 4 / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hCpos.le
      _ = r / 4 := by field_simp
  obtain ⟨φ, h1, h2⟩ := flow_global hF hL hC hε1 hLpos
  refine ⟨ε, Metric.ball z₀ (r / 4), φ, hε, Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
    h1.mono (prod_mono le_rfl (subset_univ _)), fun z hz => ⟨(h2 z).1, fun t ht => ?_⟩⟩
  obtain ⟨h3, h4⟩ := (h2 z).2 t ht
  have h5 : φ (t, z) ∈ Metric.closedBall z₀ (r / 2) := by
    rw [Metric.mem_closedBall]
    have h6 : dist (φ (t, z)) z ≤ r / 4 := by
      rw [dist_eq_norm]
      exact h3.trans ((mul_le_mul_of_nonneg_left (abs_lt.2 ht).le hCpos.le).trans hε2)
    have h7 := Metric.mem_ball.1 hz
    linarith [dist_triangle (φ (t, z)) z z₀]
  have h6 : F (φ (t, z)) = f (φ (t, z)) := by
    change χ _ • f _ = _
    rw [χ.one_of_mem_closedBall h5, one_smul]
  exact ⟨hrW (Metric.closedBall_subset_closedBall (by linarith) h5), h6 ▸ h4⟩

end RadFlow

namespace RadShock

/-- **P5a.** The flow of a smooth vector field is smooth in time and initial value. -/
theorem smoothFlow : SmoothFlow := fun _ _ _ _ hW hz hf => RadFlow.smoothFlow_gen hW hz hf

end RadShock
end Flexibility

#print axioms Flexibility.RadShock.smoothFlow
