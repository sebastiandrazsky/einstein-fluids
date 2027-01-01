import Flex.ShockFlux
import Flex.ShockGas
import Flex.Main

/-!
# Solutions with a gas and their gluing

`GasSolution G M g f`: on the open set `M ⊆ ℝ⁴` the metric `g` is `C¹` with locally Lipschitz derivatives, the fluid
variables `f = (ε, p, n, s, u)` are measurable and locally bounded, at every point they are a state of the gas `G` or
vacuum, Einstein's equations hold almost everywhere, the particle current is conserved in the sense of distributions and
the entropy production is nonnegative. This is the class of ordinary shock solutions.

`glue_solution`: in an open set `Ω` a solution of this class is replaced by an exact solution for the isentrope
`s = s_*`, which `Conclusion` describes. The result is a solution of the same class, if the second derivatives of the
metrics differ by a bounded amount and the entropy flux through the boundary of `Ω` has the right sign.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Shock

/-- Fluid variables: energy density `ε`, pressure `p`, particle density `n`, entropy per particle `s`, velocity `u`. -/
structure Fluid where
  ε : Pt 4 → ℝ
  p : Pt 4 → ℝ
  n : Pt 4 → ℝ
  s : Pt 4 → ℝ
  u : Pt 4 → Vec4

/-- The particle current `n u`. -/
def Fluid.J (f : Fluid) (x : Pt 4) : Vec4 := f.n x • f.u x

/-- `(ε, p, n, s)` is a state of the gas `G`, or vacuum. -/
def Gas.At (G : Gas) (ε p n s : ℝ) : Prop :=
  ((ε, n) ∈ G.D ∧ p = G.p (ε, n) ∧ s = G.s (ε, n)) ∨ (ε = 0 ∧ p = 0 ∧ n = 0)

/-- All fluid variables are bounded by `K` at the point `y`. -/
def Fluid.Le (f : Fluid) (y : Pt 4) (K : ℝ) : Prop :=
  |f.ε y| ≤ K ∧ |f.p y| ≤ K ∧ |f.n y| ≤ K ∧ |f.s y| ≤ K ∧ ‖f.u y‖ ≤ K

/-- **Solutions of Einstein's equations with a gas, shocks allowed**, on the open set `M ⊆ ℝ⁴`. -/
structure GasSolution (G : Gas) (M : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid) : Prop where
  c11 : ∀ a b, C11On (fun x => g x a b) M
  lorentz : ∀ x ∈ M, IsLorentzian (g x)
  unit : ∀ x ∈ M, ip (g x) (f.u x) (f.u x) = -1
  law : ∀ x ∈ M, G.At (f.ε x) (f.p x) (f.n x) (f.s x)
  meas_ε : AEStronglyMeasurable f.ε (volume.restrict M)
  meas_p : AEStronglyMeasurable f.p (volume.restrict M)
  meas_n : AEStronglyMeasurable f.n (volume.restrict M)
  meas_s : AEStronglyMeasurable f.s (volume.restrict M)
  meas_u : AEStronglyMeasurable f.u (volume.restrict M)
  bdd : ∀ x ∈ M, ∃ K : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ M → f.Le y K
  einstein_eq : ∀ᵐ x, x ∈ M → ∀ a b, einstein std g x a b
    = 8 * Real.pi * ((f.ε x + f.p x) * (f.u x a * f.u x b) + f.p x * (g x)⁻¹ a b)
  particles : WeakDivFree std M (dens g f.J)
  entropy : ∀ φ, IsTest M φ → (∀ x, 0 ≤ φ x) → ∫ x, f.s x * ∑ a, dens g f.J x a * pd std a φ x ≤ 0

/-! ## Small tools -/

lemma fderiv_eq_sum_pd (φ : Pt 4 → ℝ) (x v : Pt 4) : fderiv ℝ φ x v = ∑ a, v a * pd std a φ x := by
  have h : v = ∑ a, v a • std a := by
    ext i
    simp [std, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul]; rfl

/-- The energy tensor of a perfect fluid, from Einstein's equations. -/
lemma energy_of_einstein {g : Pt 4 → Mat4} {x : Pt 4} {ε p : ℝ} {u : Vec4}
    (h : ∀ a b, einstein std g x a b = 8 * Real.pi * ((ε + p) * (u a * u b) + p * (g x)⁻¹ a b)) :
    energy std g x = fluidT (g x) ε p u := by
  have hpi := Real.pi_ne_zero
  ext a b
  rw [energy, Matrix.smul_apply, h, fluidT]
  simp only [Matrix.add_apply, Matrix.smul_apply, dyad_apply, smul_eq_mul]
  field_simp

lemma einstein_of_energy {g : Pt 4 → Mat4} {x : Pt 4} {ε p : ℝ} {u : Vec4} (h : energy std g x = fluidT (g x) ε p u)
    (a b : Fin 4) : einstein std g x a b = 8 * Real.pi * ((ε + p) * (u a * u b) + p * (g x)⁻¹ a b) := by
  have hpi := Real.pi_ne_zero
  have h1 := congrFun (congrFun h a) b
  rw [energy, Matrix.smul_apply, fluidT] at h1
  simp only [Matrix.add_apply, Matrix.smul_apply, dyad_apply, smul_eq_mul] at h1
  field_simp at h1
  linarith

/-- A function that is measurable and locally bounded on the open set `M` is locally integrable on `M`. -/
lemma locInt_of_bdd {M : Set (Pt 4)} (hM : IsOpen M) {f : Pt 4 → ℝ} (hf : AEStronglyMeasurable f (volume.restrict M))
    (hb : ∀ x ∈ M, ∃ K : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ M → |f y| ≤ K) : LocallyIntegrableOn f M := by
  intro x hx
  obtain ⟨K, r, hr, hK⟩ := hb x hx
  refine ⟨Metric.ball x r ∩ M, inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr)) self_mem_nhdsWithin, ?_⟩
  have : IsFiniteMeasure (volume.restrict (Metric.ball x r ∩ M)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top⟩
  refine Integrable.of_bound (hf.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)) K ?_
  · refine (ae_restrict_iff' (measurableSet_ball.inter hM.measurableSet)).2 (Eventually.of_forall fun y hy => ?_)
    exact hK y hy.1 hy.2

/-- `√|det g| J^a` is measurable and locally bounded if `g` is continuous and `J` measurable and locally bounded. -/
lemma dens_locInt {M : Set (Pt 4)} (hM : IsOpen M) {g : Pt 4 → Mat4} (hg : ContinuousOn g M) {J : Pt 4 → Vec4}
    (hJ : AEStronglyMeasurable J (volume.restrict M))
    (hb : ∀ x ∈ M, ∃ K : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ M → ‖J y‖ ≤ K) (a : Fin 4) :
    LocallyIntegrableOn (fun x => dens g J x a) M := by
  have h1 : Continuous fun A : Mat4 => √|A.det| := (continuous_id.matrix_det.abs).sqrt
  have h2 : ContinuousOn (fun x => √|(g x).det|) M := h1.comp_continuousOn hg
  refine locInt_of_bdd hM ((h2.aestronglyMeasurable hM.measurableSet).mul
    ((continuous_apply a).comp_aestronglyMeasurable hJ)) fun x hx => ?_
  obtain ⟨K, r, hr, hK⟩ := hb x hx
  have h3 : ∀ᶠ y in 𝓝 x, √|(g y).det| < √|(g x).det| + 1 :=
    (h2.continuousAt (hM.mem_nhds hx)).eventually (gt_mem_nhds (by linarith))
  obtain ⟨r', hr', h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  refine ⟨(√|(g x).det| + 1) * K, min r r', lt_min hr hr', fun y hy hyM => ?_⟩
  have h5 := h4 y (Metric.ball_subset_ball (min_le_right _ _) hy)
  have h6 := hK y (Metric.ball_subset_ball (min_le_left _ _) hy) hyM
  have h7 : |J y a| ≤ K := (norm_le_pi_norm (J y) a).trans h6
  rw [dens, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul h5.le h7 (abs_nonneg _) (by positivity)

lemma GasSolution.continuousOn {G : Gas} {M : Set (Pt 4)} (hM : IsOpen M) {g : Pt 4 → Mat4} {f : Fluid}
    (h : GasSolution G M g f) : ContDiffOn ℝ 1 g M :=
  contDiffOn_mat.2 fun a b => (h.c11 a b).contDiffOn hM

/-- `(s - s_*) √|g| n u^a`. -/
def excess (g : Pt 4 → Mat4) (f : Fluid) (s₁ : ℝ) (x : Pt 4) : Pt 4 := (f.s x - s₁) • dens g f.J x

/-- The product of a locally bounded measurable function and a component of the current is locally integrable. -/
lemma GasSolution.excess_locInt {G : Gas} {M : Set (Pt 4)} (hM : IsOpen M) {g : Pt 4 → Mat4} {f : Fluid}
    (h : GasSolution G M g f) (s₁ : ℝ) (a : Fin 4) : LocallyIntegrableOn (fun x => excess g f s₁ x a) M := by
  have h1 := dens_locInt hM (h.continuousOn hM).continuousOn (J := fun x => (f.s x - s₁) • f.J x)
    ((h.meas_s.sub aestronglyMeasurable_const).smul (h.meas_n.smul h.meas_u)) (fun x hx => ?_) a
  · refine h1.congr (Eventually.of_forall fun x => ?_)
    simp only [excess, dens, Pi.smul_apply, smul_eq_mul]; ring
  · obtain ⟨K, r, hr, hK⟩ := h.bdd x hx
    refine ⟨(K + |s₁|) * (K * K), r, hr, fun y hy hyM => ?_⟩
    obtain ⟨-, -, h2, h3, h4⟩ := hK y hy hyM
    have hK0 : 0 ≤ K := (abs_nonneg _).trans h2
    rw [Fluid.J, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h5 : |f.s y - s₁| ≤ K + |s₁| := (abs_sub _ _).trans (by linarith)
    gcongr

/-- The entropy excess has nonnegative divergence. -/
theorem GasSolution.excess_div {G : Gas} {M : Set (Pt 4)} (hM : IsOpen M) {g : Pt 4 → Mat4} {f : Fluid}
    (h : GasSolution G M g f) (s₁ : ℝ) : WeakDivNonneg M (excess g f s₁) := by
  refine ⟨?_, fun φ hφ hφ0 => ?_⟩
  · intro x hx
    choose t ht hi using fun a => h.excess_locInt hM s₁ a x hx
    refine ⟨⋂ a, t a, (Filter.iInter_mem).2 ht, ?_⟩
    exact Integrable.of_eval fun a => (hi a).mono_set (Set.iInter_subset _ _)
  · have h1 := h.entropy φ hφ hφ0
    have h2 := h.particles.eq φ hφ
    have hi : ∀ (F : Pt 4 → ℝ), LocallyIntegrableOn F M → ∀ a, Integrable fun x => F x * pd std a φ x := fun F hF a =>
      have h := isTest_pd std hφ a
      locInt_mul hF h.1.continuous h.2.1 h.2.2
    have h3 : Integrable fun x => ∑ a, dens g f.J x a * pd std a φ x :=
      integrable_finsetSum _ fun a _ => hi _ (h.particles.locInt a) a
    have h4 : Integrable fun x => ∑ a, excess g f s₁ x a * pd std a φ x :=
      integrable_finsetSum _ fun a _ => hi _ (h.excess_locInt hM s₁ a) a
    have h5 : ∀ x, f.s x * ∑ a, dens g f.J x a * pd std a φ x
        = ∑ a, excess g f s₁ x a * pd std a φ x + s₁ * ∑ a, dens g f.J x a * pd std a φ x := fun x => by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [excess, Pi.smul_apply, smul_eq_mul]; ring
    simp only [h5] at h1
    rw [integral_add h4 (h3.const_mul s₁), integral_const_mul, h2, mul_zero, add_zero] at h1
    simp only [fderiv_eq_sum_pd]
    exact h1

/-! ## Gluing -/

open Classical in
/-- The metric `g'` in `Ω`, `g` elsewhere. -/
def mix {α : Type*} (Ω : Set (Pt 4)) (f' f : Pt 4 → α) : Pt 4 → α := Ω.piecewise f' f

section mix
variable {α : Type*} {Ω : Set (Pt 4)} {f' f : Pt 4 → α} {x : Pt 4}
lemma mix_on (hx : x ∈ Ω) : mix Ω f' f x = f' x := by classical exact Set.piecewise_eq_of_mem _ _ _ hx
lemma mix_off (hx : x ∉ Ω) : mix Ω f' f x = f x := by classical exact Set.piecewise_eq_of_notMem _ _ _ hx
lemma mix_nhds (hΩ : IsOpen Ω) (hx : x ∈ Ω) : mix Ω f' f =ᶠ[𝓝 x] f' := by
  filter_upwards [hΩ.mem_nhds hx] with y hy using mix_on hy
lemma mix_meas [TopologicalSpace α] {M : Set (Pt 4)} (hΩ : IsOpen Ω)
    (h1 : AEStronglyMeasurable f' (volume.restrict Ω)) (h2 : AEStronglyMeasurable f (volume.restrict M)) :
    AEStronglyMeasurable (mix Ω f' f) (volume.restrict M) := by
  classical
  refine AEStronglyMeasurable.piecewise hΩ.measurableSet.nullMeasurableSet (h1.mono_measure ?_) h2.restrict
  rw [Measure.restrict_restrict hΩ.measurableSet]
  exact Measure.restrict_mono Set.inter_subset_left le_rfl
end mix

/-- The fluid of an exact solution for the law `L`, with the constant entropy `s₁` per particle. -/
def lawFluid (L : Law) (g : Pt 4 → Mat4) (u : Pt 4 → Vec4) (s₁ : ℝ) : Fluid where
  ε := fun x => L.ε (trT std g x)
  p := fun x => L.p (trT std g x)
  n := fun x => L.n (trT std g x)
  s := fun _ => s₁
  u := u

/-- The fluid `f'` in `Ω`, `f` elsewhere. -/
def Fluid.mix (Ω : Set (Pt 4)) (f' f : Fluid) : Fluid where
  ε := Shock.mix Ω f'.ε f.ε
  p := Shock.mix Ω f'.p f.p
  n := Shock.mix Ω f'.n f.n
  s := Shock.mix Ω f'.s f.s
  u := Shock.mix Ω f'.u f.u

lemma Fluid.mix_on {Ω : Set (Pt 4)} {f' f : Fluid} {x : Pt 4} (hx : x ∈ Ω) : (f'.mix Ω f).ε x = f'.ε x ∧
    (f'.mix Ω f).p x = f'.p x ∧ (f'.mix Ω f).n x = f'.n x ∧ (f'.mix Ω f).s x = f'.s x ∧ (f'.mix Ω f).u x = f'.u x :=
  ⟨Shock.mix_on hx, Shock.mix_on hx, Shock.mix_on hx, Shock.mix_on hx, Shock.mix_on hx⟩

/-- **Gluing.** `(g, f)` is a solution on `M` with a gas. In the open set `Ω`, where `g` is `C²`, `(g', u')` is an
exact solution for the isentrope `L` of the gas with the entropy `s₁`, near `(g, n u)` with `η(x) ≤ |x - y|²` for
`y ∉ Ω`; the second derivatives of `g' - g` are bounded, and so are the new fluid variables near every point of `M`.
The entropy flux has the right sign: `(s - s₁) √|g| n u`, replaced by `0` in `Ω`, has nonnegative divergence. Then
`(g', L, s₁, u')` in `Ω` and `(g, f)` elsewhere is a solution on `M` with the same gas. -/
theorem glue_solution {G : Gas} {M : Set (Pt 4)} (hM : IsOpen M) {g : Pt 4 → Mat4} {f : Fluid}
    (h : GasSolution G M g f) {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) (hgs : ContDiffOn ℝ 2 g Ω) {s₁ : ℝ}
    {L : Law} (hL : G.IsIsentrope s₁ L) {η : Pt 4 → ℝ} {g' : Pt 4 → Mat4} {u' : Pt 4 → Vec4} {B : Pt 4 → Mat4}
    (C : Conclusion std L Ω g f.J η g' u' B) (hη : BdrySmall Ω η) {K : ℝ} (hd2 : ∀ x ∈ Ω, D2Le std g g' x K)
    (hbd : ∀ x ∈ M, ∃ K : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ Ω → (lawFluid L g' u' s₁).Le y K)
    (hent : WeakDivNonneg M (Ωᶜ.indicator (excess g f s₁))) :
    GasSolution G M (mix Ω g' g) ((lawFluid L g' u' s₁).mix Ω f) ∧ Glued std Ω g (mix Ω g' g) := by
  set gh := mix Ω g' g with hgh
  set fh := (lawFluid L g' u' s₁).mix Ω f with hfh
  have on := fun x (hx : x ∈ Ω) => Fluid.mix_on (f' := lawFluid L g' u' s₁) (f := f) hx
  have hnh : ∀ x ∈ Ω, gh =ᶠ[𝓝 x] g' := fun x hx => mix_nhds hΩ hx
  have hpd : ∀ x ∈ Ω, ∀ c a b, pd std c (fun y => gh y a b) x = pd std c (fun y => g' y a b) x := fun x hx c a b =>
    pd_congr std ((hnh x hx).mono fun y hy => by simp only [hy])
  have hpd2 : ∀ x ∈ Ω, ∀ c d a b, pd std c (pd std d fun y => gh y a b) x = pd std c (pd std d fun y => g' y a b) x :=
    fun x hx c d a b => pd_congr std (by filter_upwards [hΩ.mem_nhds hx] with y hy using hpd y hy d a b)
  have hη0 : ∀ x ∈ Ω, 0 ≤ η x := fun x hx => (abs_nonneg _).trans (C.close_t x hx)
  -- the glued metric
  have hglue : Glued std Ω g gh := by
    refine ⟨hΩ, fun x hx => mix_off hx, hgs, C.metric_C2.congr fun x hx => mix_on hx, fun x hx y hy => ⟨fun a b => ?_,
      fun c a b => ?_⟩⟩
    · rw [hgh, mix_on hx, Matrix.sub_apply]; exact (C.close_g x hx a b).trans (hη x hx y hy)
    · rw [hpd x hx]; exact (C.close_dg x hx c a b).trans (hη x hx y hy)
  have hc11 := hglue.c11 dirs_std hM h.c11 fun x _ => ⟨K, 1, one_pos, fun y _ hy c d a b => by
    rw [hpd2 y hy]; exact hd2 y hy c d a b⟩
  have hgh1 : ContDiffOn ℝ 1 gh M := contDiffOn_mat.2 fun a b => (hc11 a b).contDiffOn hM
  -- measurability on `Ω`
  have hdet : ∀ x ∈ Ω, (g' x).det ≠ 0 := fun x hx => (C.lorentz x hx).isUnit_det.ne_zero
  have htc := (continuousOn_energy std hΩ C.metric_C2 hdet).2
  have hcomp : ∀ F : ℝ → ℝ, ContDiffOn ℝ ∞ F L.I → AEStronglyMeasurable (fun x => F (trT std g' x)) (volume.restrict Ω) :=
    fun F hF => (hF.continuousOn.comp htc C.trace_mem).aestronglyMeasurable hΩ.measurableSet
  have m_n : AEStronglyMeasurable fh.n (volume.restrict M) := mix_meas hΩ (hcomp _ L.smooth_n) h.meas_n
  have m_u : AEStronglyMeasurable fh.u (volume.restrict M) :=
    mix_meas hΩ (C.velocity_cont.aestronglyMeasurable hΩ.measurableSet) h.meas_u
  have hbdd : ∀ x ∈ M, ∃ K : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ M → fh.Le y K := fun x hx => by
    obtain ⟨K₁, r₁, hr₁, h1⟩ := h.bdd x hx
    obtain ⟨K₂, r₂, hr₂, h2⟩ := hbd x hx
    refine ⟨max K₁ K₂, min r₁ r₂, lt_min hr₁ hr₂, fun y hy hyM => ?_⟩
    by_cases hyΩ : y ∈ Ω
    · obtain ⟨a1, a2, a3, a4, a5⟩ := on y hyΩ
      obtain ⟨b1, b2, b3, b4, b5⟩ := h2 y (Metric.ball_subset_ball (min_le_right _ _) hy) hyΩ
      have k := le_max_right K₁ K₂
      unfold Fluid.Le
      rw [hfh, a1, a2, a3, a4, a5]
      exact ⟨b1.trans k, b2.trans k, b3.trans k, b4.trans k, b5.trans k⟩
    · obtain ⟨b1, b2, b3, b4, b5⟩ := h1 y (Metric.ball_subset_ball (min_le_left _ _) hy) hyM
      have k := le_max_left K₁ K₂
      unfold Fluid.Le
      simp only [hfh, Fluid.mix, mix_off hyΩ]
      exact ⟨b1.trans k, b2.trans k, b3.trans k, b4.trans k, b5.trans k⟩
  -- the current
  have hJon : ∀ x ∈ Ω, dens gh fh.J x = dens g' (current std L g' u') x := fun x hx => by
    obtain ⟨-, -, a3, -, a5⟩ := on x hx
    ext a
    simp only [dens, Fluid.J, hfh, a3, a5, hgh, mix_on hx]; rfl
  have hJoff : ∀ x, x ∉ Ω → dens gh fh.J x = dens g f.J x := fun x hx => by
    ext a
    simp only [dens, Fluid.J, hfh, Fluid.mix, hgh, mix_off hx]
  have hJloc : ∀ a, LocallyIntegrableOn (fun x => dens gh fh.J x a) M := fun a => by
    refine dens_locInt hM hgh1.continuousOn (m_n.smul m_u) (fun x hx => ?_) a
    obtain ⟨K, r, hr, hK⟩ := hbdd x hx
    refine ⟨K * K, r, hr, fun y hy hyM => ?_⟩
    obtain ⟨-, -, h2, -, h4⟩ := hK y hy hyM
    have hK0 : 0 ≤ K := (abs_nonneg _).trans h2
    show ‖fh.n y • fh.u y‖ ≤ K * K
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
  have hpart := (glue_conserved std hΩ h.particles hJoff hJloc C.potential_cont C.potential_antisymm
    (fun a b x hx y hy => (C.potential_small x hx a b).trans (hη x hx y hy)) (fun φ hφ a => by
      rw [← C.potential_eq φ hφ a]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport φ
      · simp only [hJon x (hφ.2.2 hx)]
      · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero])).2
  refine ⟨⟨hc11, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_, ?_, m_n, ?_, m_u, hbdd, ?_, hpart,
    fun φ hφ hφ0 => ?_⟩, hglue⟩
  · by_cases hxΩ : x ∈ Ω
    · rw [hgh, mix_on hxΩ]; exact C.lorentz x hxΩ
    · rw [hgh, mix_off hxΩ]; exact h.lorentz x hx
  · by_cases hxΩ : x ∈ Ω
    · rw [hgh, mix_on hxΩ, hfh, (on x hxΩ).2.2.2.2]; exact C.unit x hxΩ
    · simp only [hgh, hfh, Fluid.mix, mix_off hxΩ]; exact h.unit x hx
  · by_cases hxΩ : x ∈ Ω
    · obtain ⟨a1, a2, a3, a4, -⟩ := on x hxΩ
      rw [hfh, a1, a2, a3, a4]
      obtain ⟨b1, b2, b3⟩ := hL _ (C.trace_mem x hxΩ)
      exact Or.inl ⟨b1, b2.symm, b3.symm⟩
    · simp only [hfh, Fluid.mix, mix_off hxΩ]; exact h.law x hx
  · exact mix_meas hΩ (hcomp _ L.smooth_ε) h.meas_ε
  · exact mix_meas hΩ (hcomp _ L.smooth_p) h.meas_p
  · exact mix_meas hΩ aestronglyMeasurable_const h.meas_s
  · filter_upwards [h.einstein_eq] with x hx hxM
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨a1, a2, -, -, a5⟩ := on x hxΩ
      refine einstein_of_energy ?_
      rw [(energy_congr std (hnh x hxΩ)).1, hgh, mix_on hxΩ, hfh, a1, a2, a5]
      exact energy_of_einstein (C.einstein_eq x hxΩ)
    · have h1 := hglue.einstein_off hxΩ ((h.continuousOn hM).contDiffAt (hM.mem_nhds hxM))
        (h.lorentz x hxM).isUnit_det.ne_zero
      rw [h1.1]
      simp only [hgh, hfh, Fluid.mix, mix_off hxΩ]
      exact hx hxM
  · have hi : ∀ (F : Pt 4 → ℝ), LocallyIntegrableOn F M → ∀ a, Integrable fun x => F x * pd std a φ x := fun F hF a =>
      have h := isTest_pd std hφ a
      locInt_mul hF h.1.continuous h.2.1 h.2.2
    have h3 : Integrable fun x => ∑ a, dens gh fh.J x a * pd std a φ x :=
      integrable_finsetSum _ fun a _ => hi _ (hJloc a) a
    have hel : ∀ a, LocallyIntegrableOn (fun x => Ωᶜ.indicator (excess g f s₁) x a) M := fun a x hx => by
      obtain ⟨t, ht, h1⟩ := h.excess_locInt hM s₁ a x hx
      refine ⟨t, ht, (h1.indicator hΩ.measurableSet.compl).congr (Eventually.of_forall fun x => ?_)⟩
      show _ = Ωᶜ.indicator (excess g f s₁) x a
      by_cases hx : x ∈ Ωᶜ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; rfl
    have h4 : Integrable fun x => ∑ a, Ωᶜ.indicator (excess g f s₁) x a * pd std a φ x :=
      integrable_finsetSum _ fun a _ => hi _ (hel a) a
    have h5 : ∀ x, fh.s x * ∑ a, dens gh fh.J x a * pd std a φ x
        = ∑ a, Ωᶜ.indicator (excess g f s₁) x a * pd std a φ x + s₁ * ∑ a, dens gh fh.J x a * pd std a φ x := fun x => by
      by_cases hx : x ∈ Ω
      · rw [hfh, (on x hx).2.2.2.1, Set.indicator_of_notMem (by simpa using hx)]
        simp [lawFluid]
      · rw [Set.indicator_of_mem (by simpa using hx), hJoff x hx, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [hfh, Fluid.mix, mix_off hx, excess, Pi.smul_apply, smul_eq_mul]; ring
    simp only [h5]
    rw [integral_add h4 (h3.const_mul s₁), integral_const_mul, hpart.eq φ hφ, mul_zero, add_zero]
    have h6 := hent.le φ hφ hφ0
    simp only [fderiv_eq_sum_pd] at h6
    exact h6

end Shock
end Flexibility
