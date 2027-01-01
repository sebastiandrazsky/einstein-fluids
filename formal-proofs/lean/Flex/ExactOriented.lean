import Flex.ExactMain
import Flex.Oriented
import Flex.Audit2
import Flex.BoundaryEnergy

/-!
# Theorem B in null coordinates: direction of time, energy and momentum, integrability

Consequences of the statement `ExactConclusion`, as in `Oriented.lean`, `Audit2.lean`, `BoundaryEnergy.lean` for
Theorem A.

* `exact_orientation`: for every strict subsolution `(g₀, J₀)` on `Ω` and every `η` there is a positive continuous
  `η' ≤ η` such that every exact solution on `Ω ∩ {x⁰ < T'}` that is `η'`-close to `(g₀, J₀)` has `u` in the time cone
  of `J₀`.
* `exactSolutions_oriented`: the main theorem with this addition.
* `ExactConclusion.energy_conserved`: `∇_a T^{ab} = 0` in the sense of distributions for the fluid tensor.
* `ExactConclusion.integrable`: every integrand in the statement is integrable, so no integral has the default value `0`.
* `ExactConclusion.trace`, `ExactConclusion.density`: `g_ab T^{ab} = 4p - w` and `T(u,u) = w - p` exactly.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Exact

variable {Ω : Set (Pt 4)} {p w n : Pt 4 → ℝ} {g₀ : Pt 4 → Mat4} {J₀ : Pt 4 → Vec4} {η : Pt 4 → ℝ}
  {g : Pt 4 → Mat4} {u : Pt 4 → Vec4} {B : Pt 4 → Mat4}

/-! ## 1. Direct consequences -/

theorem ExactConclusion.mono {η' : Pt 4 → ℝ} (H : ExactConclusion Ω p w n g₀ J₀ η' g u B)
    (h : ∀ x ∈ Ω, η' x ≤ η x) : ExactConclusion Ω p w n g₀ J₀ η g u B :=
  { H with
    close_g := fun x hx a b => (H.close_g x hx a b).trans (h x hx)
    close_dg := fun x hx c a b => (H.close_dg x hx c a b).trans (h x hx)
    potential_small := fun x hx a b => (H.potential_small x hx a b).trans (h x hx) }

/-- The fluid tensor `w u u + p g⁻¹`. -/
def fluid (p w : Pt 4 → ℝ) (g : Pt 4 → Mat4) (u : Pt 4 → Vec4) (x : Pt 4) : Mat4 :=
  w x • dyad (u x) + p x • (g x)⁻¹

/-- The energy tensor of the metric is the fluid tensor. -/
theorem ExactConclusion.energy_eq (H : ExactConclusion Ω p w n g₀ J₀ η g u B) {x : Pt 4} (hx : x ∈ Ω) :
    energy std g x = fluid p w g u x := by
  have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
  ext a b
  rw [energy, Matrix.smul_apply, H.einstein_eq x hx a b, smul_eq_mul, inv_mul_cancel_left₀ h8]; rfl

/-- The trace is `4p - w = 3p - ε` exactly; for radiation (`w = 4p`) the scalar curvature vanishes. -/
theorem ExactConclusion.trace (H : ExactConclusion Ω p w n g₀ J₀ η g u B) {x : Pt 4} (hx : x ∈ Ω) :
    trT std g x = 4 * p x - w x := by
  rw [trT, H.energy_eq hx, fluid, gtr_add, gtr_smul, gtr_smul, gtr_dyad, H.unit x hx, gtr_inv (H.lorentz x hx)]
  simp only [Fintype.card_fin]; push_cast; ring

/-- The energy density that the observer `u` measures is `w - p = ε` exactly. -/
theorem ExactConclusion.density (H : ExactConclusion Ω p w n g₀ J₀ η g u B) {x : Pt 4} (hx : x ∈ Ω) :
    ip (energy std g x) (g x *ᵥ u x) (g x *ᵥ u x) = w x - p x := by
  have hu := H.unit x hx
  have h1 : ip (dyad (u x)) (g x *ᵥ u x) (g x *ᵥ u x) = (ip (g x) (u x) (u x)) ^ 2 := by
    rw [ip, dyad_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm (g x *ᵥ u x) (u x)]
    simp only [ip]; ring
  have h2 : ip (g x)⁻¹ (g x *ᵥ u x) (g x *ᵥ u x) = ip (g x) (u x) (u x) := by
    rw [ip, inv_mulVec_mulVec (H.lorentz x hx).isUnit_det, dotProduct_comm]; rfl
  have h3 : ∀ (c d : ℝ) (A A' : Mat4) (v : Vec4), ip (c • A + d • A') v v = c * ip A v v + d * ip A' v v :=
    fun c d A A' v => by simp [ip, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
  rw [H.energy_eq hx, fluid, h3, h1, h2, hu]; ring

/-- **Energy and momentum are conserved**: `∇_a T^{ab} = 0` in the sense of distributions for the fluid tensor. -/
theorem ExactConclusion.energy_conserved (H : ExactConclusion Ω p w n g₀ J₀ η g u B) (hΩ : IsOpen Ω) :
    WeakDivT std Ω g (fluid p w g u) := by
  have hC2 : ∀ a b, C11On (fun x => g x a b) Ω := fun a b => by
    have h1 : ContDiffOn ℝ 2 (fun x => g x a b) Ω := contDiffOn_entry H.metric_C2 a b
    refine ⟨h1.differentiableOn two_ne_zero, fun x hx => ?_⟩
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ fun x => g x a b) x :=
      (h1.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (by norm_num)
    obtain ⟨K, t, ht, h3⟩ := h2.exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, h3⟩
  intro φ hφ e
  have h1 := weakDivT_c11 std hΩ hC2 (fun x hx => (H.lorentz x hx).symm)
    (fun x hx => (H.lorentz x hx).isUnit_det.ne_zero) φ hφ e
  have h3 : divTInt std g (energy std g) φ e = divTInt std g (fluid p w g u) φ e := funext fun x => by
    by_cases hx : x ∈ Ω
    · simp only [divTInt, H.energy_eq hx]
    · have hxs : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
      simp only [divTInt, image_eq_zero_of_notMem_tsupport hxs, pd_eq_zero_of_notMem std hxs, mul_zero,
        Finset.sum_const_zero, add_zero]
  rwa [h3] at h1

/-- The density `√|g| n uᵃ` is continuous. -/
lemma ExactConclusion.dens_cont (H : ExactConclusion Ω p w n g₀ J₀ η g u B) (hn : ContinuousOn n Ω) (a : Fin 4) :
    ContinuousOn (fun x => dens g (fun y => n y • u y) x a) Ω :=
  Audit2.continuousOn_dens' H.metric_C2.continuousOn (hn.smul H.velocity_cont) a

/-- **All integrands in the statement are integrable.** -/
theorem ExactConclusion.integrable (hΩ : IsOpen Ω) (h : ExactSub Ω p w n g₀ J₀)
    (H : ExactConclusion Ω p w n g₀ J₀ η g u B) {φ : Pt 4 → ℝ} (hφ : IsTest Ω φ) :
    Integrable (fun x => ∑ a, dens g (fun y => n y • u y) x a * pd std a φ x) ∧
    (∀ a, Integrable fun x => (dens g (fun y => n y • u y) x a - dens g₀ J₀ x a) * φ x) ∧
    ∀ a, Integrable fun x => ∑ b, B x a b * pd std b φ x := by
  have h1 := H.dens_cont h.smooth_n.continuousOn
  have h2 := Audit2.continuousOn_dens' h.smooth_g.continuousOn h.smooth_J.continuousOn
  refine ⟨integrable_finsetSum _ fun a _ => ?_, fun a => ?_, fun a => integrable_finsetSum _ fun b _ => ?_⟩
  · obtain ⟨t1, t2, t3⟩ := Audit2.test_pd std hφ a
    exact Audit2.integrable_mul_test hΩ (h1 a) t1 t2 t3
  · exact Audit2.integrable_mul_test hΩ ((h1 a).sub (h2 a)) hφ.1.continuous hφ.2.1 hφ.2.2
  · obtain ⟨t1, t2, t3⟩ := Audit2.test_pd std hφ b
    exact Audit2.integrable_mul_test hΩ (continuousOn_pi.1 (continuousOn_pi.1 H.potential_cont a) b) t1 t2 t3

/-! ## 2. The wrong sign is impossible on a whole open set -/

/-- For a nonempty open `U ⊆ Ω` there is `δ > 0` such that every solution that is `δ`-close on `U` has
`g(u, J₀) ≤ 0` at some point of `U`. (Proof of `exists_right_sign`.) -/
theorem exact_right_sign (hΩ : IsOpen Ω) (h : ExactSub Ω p w n g₀ J₀) {U : Set (Pt 4)} (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hne : U.Nonempty) :
    ∃ δ > 0, ∀ (η : Pt 4 → ℝ) (g : Pt 4 → Mat4) (u : Pt 4 → Vec4) (B : Pt 4 → Mat4),
      ExactConclusion Ω p w n g₀ J₀ η g u B → (∀ x ∈ U, η x ≤ δ) → ∃ x ∈ U, ip (g x) (u x) (J₀ x) ≤ 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀Ω := hUΩ hx₀
  obtain ⟨δ₁, hδ₁, hev⟩ := near_metric (Z := Vec4 × Vec4) (ζ := fun y => (g₀ x₀ *ᵥ J₀ x₀, J₀ y))
    (cone_eventually (h.strict x₀ hx₀Ω).lor (h.strict x₀ hx₀Ω).timelike) (h.smooth_g.continuousOn x₀ hx₀Ω)
    (continuousWithinAt_const.prodMk (h.smooth_J.continuousOn x₀ hx₀Ω))
  rw [hΩ.nhdsWithin_eq hx₀Ω] at hev
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 ((hU.eventually_mem hx₀).and hev)
  generalize g₀ x₀ *ᵥ J₀ x₀ = ξ at hV
  obtain ⟨φ, φ1, φ2, φ3, φ4, W, -, hW, φ5⟩ := exists_cutoff isCompact_singleton hVo (Set.singleton_subset_iff.2 hxV)
  have hφ : IsTest Ω φ := ⟨φ1, φ3, φ4.trans fun y hy => hUΩ (hV y hy).1⟩
  have hdet₀ : ∀ x ∈ Ω, (g₀ x).det ≠ 0 := fun x hx => (h.strict x hx).lor.isUnit_det.ne_zero
  have hξ₀ : ∀ x ∈ V, ξ ⬝ᵥ J₀ x < 0 := fun x hx =>
    ((hV x hx).2 (g₀ x) (fun a b => by simpa using hδ₁.le)).2.2
  -- the fixed positive number `D`
  have hF1 : ContinuousOn (fun x => -(√|(g₀ x).det| * (ξ ⬝ᵥ J₀ x))) Ω :=
    ((contDiffOn_sqrtDet h.smooth_g hdet₀).continuousOn.mul
      (contDiffOn_dotProduct contDiffOn_const h.smooth_J).continuousOn).neg
  have hF2 : Continuous fun x => -(√|(g₀ x).det| * (ξ ⬝ᵥ J₀ x)) * φ x := O_cont hΩ hF1 φ1.continuous hφ.2.2
  have hF3 : HasCompactSupport fun x => -(√|(g₀ x).det| * (ξ ⬝ᵥ J₀ x)) * φ x := HasCompactSupport.mul_left hφ.2.1
  have hF4 : ∀ x, 0 ≤ -(√|(g₀ x).det| * (ξ ⬝ᵥ J₀ x)) * φ x := fun x => by
    by_cases hx : x ∈ tsupport φ
    · refine mul_nonneg ?_ (φ2 x).1
      have := mul_nonneg (Real.sqrt_nonneg |(g₀ x).det|) (neg_nonneg.2 (hξ₀ x (φ4 hx)).le)
      linarith
    · rw [image_eq_zero_of_notMem_tsupport hx]; simp
  have hD := hF2.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (x := x₀) hF3 hF4 (by
    rw [φ5 x₀ (hW rfl), mul_one]
    have := mul_pos (Real.sqrt_pos.2 (abs_pos.2 (hdet₀ x₀ hx₀Ω))) (neg_pos.2 (hξ₀ x₀ hxV))
    intro h0; linarith)
  set D := ∫ x, -(√|(g₀ x).det| * (ξ ⬝ᵥ J₀ x)) * φ x with hDdef
  -- the constant `C`
  have hS : Integrable fun x => ∑ b, |pd std b φ x| := integrable_finsetSum _ fun b _ =>
    ((O_test std φ1 φ3 b).1.integrable_of_hasCompactSupport (O_test std φ1 φ3 b).2).abs
  have hS0 : 0 ≤ ∫ x, ∑ b, |pd std b φ x| := integral_nonneg fun x => Finset.sum_nonneg fun b _ => abs_nonneg _
  set S := ∫ x, ∑ b, |pd std b φ x| with hSdef
  have hξ0 : 0 ≤ ∑ a, |ξ a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hC0 : 0 ≤ (∑ a, |ξ a|) * S := mul_nonneg hξ0 hS0
  have hC1 : 0 < (∑ a, |ξ a|) * S + 1 := by linarith
  have hδ : 0 < min δ₁ (D / ((∑ a, |ξ a|) * S + 1)) := lt_min hδ₁ (div_pos hD hC1)
  refine ⟨_, hδ, fun η g u B H hη => ?_⟩
  set δ := min δ₁ (D / ((∑ a, |ξ a|) * S + 1)) with hδdef
  by_contra hcon
  push Not at hcon
  -- with the wrong sign `ξ(u) > 0` on `V`
  have hpos : ∀ x ∈ V, 0 < ξ ⬝ᵥ u x := fun x hx => by
    obtain ⟨hxU, hx2⟩ := hV x hx
    have hxΩ := hUΩ hxU
    obtain ⟨c1, c2, c3⟩ := hx2 (g x) fun a b => (H.close_g x hxΩ a b).trans ((hη x hxU).trans (min_le_left _ _))
    have h1 := cone_covector (H.lorentz x hxΩ) (u := -u x) c1
      (by rw [ip_neg_left, ip_neg_right, H.unit x hxΩ]; norm_num) c2 c3
      (by rw [ip_neg_left]; exact neg_neg_of_pos (hcon x hxU))
    rw [dotProduct_neg] at h1
    linarith
  have hI := (H.integrable hΩ h hφ).2.1
  -- lower bound
  have LB : D ≤ ∑ a, ξ a * ∫ x, (dens g (fun y => n y • u y) x a - dens g₀ J₀ x a) * φ x := by
    have e1 : ∑ a, ξ a * ∫ x, (dens g (fun y => n y • u y) x a - dens g₀ J₀ x a) * φ x
        = ∫ x, ∑ a, ξ a * ((dens g (fun y => n y • u y) x a - dens g₀ J₀ x a) * φ x) := by
      rw [integral_finsetSum _ fun a _ => (hI a).const_mul _]
      exact Finset.sum_congr rfl fun a _ => (integral_const_mul _ _).symm
    rw [e1]
    refine integral_mono (hF2.integrable_of_hasCompactSupport hF3)
      (integrable_finsetSum _ fun a _ => (hI a).const_mul _) fun x => ?_
    have e2 : ∑ a, ξ a * ((dens g (fun y => n y • u y) x a - dens g₀ J₀ x a) * φ x)
        = -(√|(g₀ x).det| * (ξ ⬝ᵥ J₀ x)) * φ x + √|(g x).det| * (n x * (ξ ⬝ᵥ u x)) * φ x := by
      simp only [dens, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]; ring
    show -(√|(g₀ x).det| * (ξ ⬝ᵥ J₀ x)) * φ x ≤ ∑ a, ξ a * ((dens g (fun y => n y • u y) x a - dens g₀ J₀ x a) * φ x)
    rw [e2]
    refine le_add_of_nonneg_right ?_
    by_cases hx : x ∈ tsupport φ
    · have hxV := φ4 hx
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (h.strict x (hUΩ (hV x hxV).1)).n_pos.le (hpos x hxV).le)) (φ2 x).1
    · rw [image_eq_zero_of_notMem_tsupport hx]; simp
  -- upper bound
  have UB1 : ∀ a, |∫ x, (dens g (fun y => n y • u y) x a - dens g₀ J₀ x a) * φ x| ≤ δ * S := fun a => by
    rw [H.potential_eq φ hφ a, abs_neg, ← Real.norm_eq_abs, hSdef, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hS.const_mul δ) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    by_cases hx : x ∈ tsupport φ
    · have hxU := (hV x (φ4 hx)).1
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((H.potential_small x (hUΩ hxU) a b).trans (hη x hxU)) (abs_nonneg _)
    · rw [pd_eq_zero_of_notMem std hx]; simp
  have UB : ∑ a, ξ a * ∫ x, (dens g (fun y => n y • u y) x a - dens g₀ J₀ x a) * φ x ≤ (∑ a, |ξ a|) * (δ * S) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (UB1 a) (abs_nonneg _)
  have hlast : δ * ((∑ a, |ξ a|) * S) < D := by
    have h1 : δ * ((∑ a, |ξ a|) * S) ≤ D / ((∑ a, |ξ a|) * S + 1) * ((∑ a, |ξ a|) * S) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hC0
    have h2 : D / ((∑ a, |ξ a|) * S + 1) * ((∑ a, |ξ a|) * S + 1) = D := div_mul_cancel₀ _ hC1.ne'
    have h3 := div_pos hD hC1
    linarith
  linarith

/-! ## 3. The orientation -/

/-- `u` lies in the time cone of `J₀`, for `g` and in the sense of `g₀`. -/
def SameCone (Ω : Set (Pt 4)) (g₀ : Pt 4 → Mat4) (J₀ : Pt 4 → Vec4) (g : Pt 4 → Mat4) (u : Pt 4 → Vec4) : Prop :=
  ∀ x ∈ Ω, ip (g x) (J₀ x) (J₀ x) < 0 ∧ ip (g x) (u x) (J₀ x) < 0 ∧ ip (g₀ x) (u x) (J₀ x) < 0

/-- **Close solutions have the right direction of time.** `η'` is continuous and positive on all of `Ω`, the solutions
live on `Ω ∩ {x⁰ < T'}`. Near a point with `x⁰ = T'` this set is convex, so it meets only one component there. -/
theorem exact_orientation (hΩ : IsOpen Ω) (T' : ℝ) (h : ExactSub Ω p w n g₀ J₀) (hη : ContinuousOn η Ω)
    (hη0 : ∀ x ∈ Ω, 0 < η x) :
    ∃ η' : Pt 4 → ℝ, ContinuousOn η' Ω ∧ (∀ x ∈ Ω, 0 < η' x ∧ η' x ≤ η x) ∧
      ∀ (g : Pt 4 → Mat4) (u : Pt 4 → Vec4) (B : Pt 4 → Mat4),
        ExactConclusion (Ω ∩ {x | x 0 < T'}) p w n g₀ J₀ η' g u B → SameCone (Ω ∩ {x | x 0 < T'}) g₀ J₀ g u := by
  set Ω' := Ω ∩ {x : Pt 4 | x 0 < T'} with hΩ'def
  have hΩ' : IsOpen Ω' := hΩ.inter (isOpen_level _)
  have hsub : Ω' ⊆ Ω := Set.inter_subset_left
  have h' := h.mono hsub
  -- the radius for the conditions at one point
  obtain ⟨r, hrc, hr⟩ := exists_continuous_radius (Ω := Ω)
    (p := fun x r => ∀ g' : Mat4, MLe (g' - g₀ x) r →
      ip g' (J₀ x) (J₀ x) < 0 ∧ ip g'⁻¹ (g₀ x *ᵥ J₀ x) (g₀ x *ᵥ J₀ x) < 0)
    (fun x _ r s hrs h1 g' hg' => h1 g' fun a b => (hg' a b).trans hrs)
    (fun x₀ hx₀ => by
      have hg := h.smooth_g.continuousOn x₀ hx₀
      have hJ := h.smooth_J.continuousOn x₀ hx₀
      obtain ⟨δ, hδ, h1⟩ := near_metric (Z := Vec4 × Vec4) (ζ := fun y => (g₀ y *ᵥ J₀ y, J₀ y))
        (cone_eventually (h.strict x₀ hx₀).lor (h.strict x₀ hx₀).timelike) hg
        (((contDiffOn_mulVec h.smooth_g h.smooth_J).continuousOn x₀ hx₀).prodMk hJ)
      exact ⟨δ, hδ, h1.mono fun y hy g' hg' => ⟨(hy g' hg').1, (hy g' hg').2.1⟩⟩)
  -- the constants for the components of `Ω'`
  have hU : ∀ U : Set (Pt 4), ∃ δ > 0, IsOpen U → U ⊆ Ω' → U.Nonempty →
      ∀ (η : Pt 4 → ℝ) (g : Pt 4 → Mat4) (u : Pt 4 → Vec4) (B : Pt 4 → Mat4),
        ExactConclusion Ω' p w n g₀ J₀ η g u B → (∀ x ∈ U, η x ≤ δ) → ∃ x ∈ U, ip (g x) (u x) (J₀ x) ≤ 0 := fun U => by
    by_cases hc : IsOpen U ∧ U ⊆ Ω' ∧ U.Nonempty
    · obtain ⟨δ, h1, h2⟩ := exact_right_sign hΩ' h' hc.1 hc.2.1 hc.2.2
      exact ⟨δ, h1, fun _ _ _ => h2⟩
    · exact ⟨1, one_pos, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩
  choose d hd0 hd using hU
  obtain ⟨r', hrc', hr'⟩ := exists_continuous_radius (Ω := Ω)
    (p := fun x r => x ∈ Ω' → r ≤ d (connectedComponentIn Ω' x))
    (fun x _ r s hrs h1 hx => hrs.trans (h1 hx))
    (fun x₀ hx₀ => by
      obtain ⟨ρ, hρ, hB⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
      have hBn : ∀ᶠ y in 𝓝[Ω] x₀, y ∈ Metric.ball x₀ ρ :=
        eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds x₀ hρ)
      by_cases hc : (Metric.ball x₀ ρ ∩ {x : Pt 4 | x 0 < T'}).Nonempty
      · obtain ⟨z, hz⟩ := hc
        refine ⟨d (connectedComponentIn Ω' z), hd0 _, hBn.mono fun y hy hyΩ => le_of_eq ?_⟩
        have hconv : Convex ℝ (Metric.ball x₀ ρ ∩ {x : Pt 4 | x 0 < T'}) :=
          (convex_ball x₀ ρ).inter (convex_halfSpace_lt (f := fun x : Pt 4 => x 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ T')
        have h0 : Metric.ball x₀ ρ ∩ {x : Pt 4 | x 0 < T'} ⊆ Ω' := fun v hv => ⟨hB hv.1, hv.2⟩
        have h1 : y ∈ connectedComponentIn Ω' z :=
          hconv.isPreconnected.subset_connectedComponentIn hz h0 (Set.mem_inter hy hyΩ.2)
        rw [connectedComponentIn_eq h1]
      · exact ⟨1, one_pos, hBn.mono fun y hy hyΩ => absurd ⟨y, hy, hyΩ.2⟩ hc⟩)
  refine ⟨fun x => min (η x) (min (r x) (r' x)), hη.inf (hrc.inf hrc'),
    fun x hx => ⟨lt_min (hη0 x hx) (lt_min (hr x hx).1 (hr' x hx).1), min_le_left _ _⟩, fun g u B H x hx => ?_⟩
  have hp : ∀ y ∈ Ω', ip (g y) (J₀ y) (J₀ y) < 0 ∧ ip (g y)⁻¹ (g₀ y *ᵥ J₀ y) (g₀ y *ᵥ J₀ y) < 0 := fun y hy =>
    (hr y (hsub hy)).2 (g y) fun a b => (H.close_g y hy a b).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu : ∀ y ∈ Ω', ip (g y) (u y) (u y) < 0 := fun y hy => by rw [H.unit y hy]; norm_num
  have hs : ip (g x) (u x) (J₀ x) < 0 := by
    have hCΩ := connectedComponentIn_subset Ω' x
    obtain ⟨y, hy, hy0⟩ := hd (connectedComponentIn Ω' x) hΩ'.connectedComponentIn hCΩ ⟨x, mem_connectedComponentIn hx⟩
      _ g u B H fun y hy => by
        rw [connectedComponentIn_eq hy]
        exact ((min_le_right _ _).trans (min_le_right _ _)).trans ((hr' y (hsub (hCΩ hy))).2 (hCΩ hy))
    by_contra hcon
    have hsc : ContinuousOn (fun z => ip (g z) (u z) (J₀ z)) (connectedComponentIn Ω' x) :=
      (O_ip_cont H.metric_C2.continuousOn H.velocity_cont h'.smooth_J.continuousOn).mono hCΩ
    obtain ⟨z, hz, hz0⟩ := isPreconnected_connectedComponentIn.intermediate_value hy (mem_connectedComponentIn hx) hsc
      (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hy0, not_lt.1 hcon⟩)
    exact cone_ne (H.lorentz z (hCΩ hz)) (hu z (hCΩ hz)) (hp z (hCΩ hz)).1 hz0
  refine ⟨(hp x hx).1, hs, ?_⟩
  have h1 : (g₀ x *ᵥ J₀ x) ⬝ᵥ J₀ x < 0 := by rw [dotProduct_comm]; exact (h'.strict x hx).timelike
  have h2 := cone_covector (H.lorentz x hx) (hp x hx).1 (hu x hx) (hp x hx).2 h1 hs
  rw [dotProduct_comm] at h2
  exact h2

/-- **Theorem B in null coordinates, with the direction of time.** Everything in `TheoremExact`, and `u` is in the time
cone of `J₀` at every point: matter moves into the future defined by `J₀`. -/
theorem exactSolutions_oriented (hΩ : IsOpen Ω) {T T' : ℝ}
    (hfl : ∀ x ∈ Ω, ∀ s : ℝ, 0 ≤ s → x 0 + s < T → x + s • std 0 ∈ Ω) (hT : T' < T) (h : ExactSub Ω p w n g₀ J₀)
    (hη : ContinuousOn η Ω) (hη0 : ∀ x ∈ Ω, 0 < η x) :
    ∃ (g : Pt 4 → Mat4) (u : Pt 4 → Vec4) (B : Pt 4 → Mat4),
      ExactConclusion (Ω ∩ {x | x 0 < T'}) p w n g₀ J₀ η g u B ∧ SameCone (Ω ∩ {x | x 0 < T'}) g₀ J₀ g u := by
  obtain ⟨η', h1, h2, h3⟩ := exact_orientation hΩ T' h hη hη0
  obtain ⟨g, u, B, H⟩ := exactSolutions Ω T T' p w n g₀ J₀ η' hΩ hfl hT h h1 fun x hx => (h2 x hx).1
  exact ⟨g, u, B, H.mono fun x hx => (h2 x hx.1).2, h3 g u B H⟩

end Exact
end Flexibility
