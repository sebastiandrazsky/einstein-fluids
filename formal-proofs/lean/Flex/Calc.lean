import Flex.Tools

/-!
# Group A: calculus lemmas (no geometry)

Parameter integrals, periodic primitives, the oscillation lemma, extension by zero.
-/

open Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

/-! ## Rules for `pd` -/

section pd
variable {m : ℕ} (P : Fin 4 → Pt m)

/-- **A7.** Rules for `∂_a`, for functions that are differentiable at the point. -/
theorem pd_const (a : Fin 4) (c : ℝ) (x : Pt m) : pd P a (fun _ => c) x = 0 := by
  simp [pd]

theorem pd_add {a : Fin 4} {F G : Pt m → ℝ} {x : Pt m} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) : pd P a (fun y => F y + G y) x = pd P a F x + pd P a G x := by
  unfold pd; rw [fderiv_fun_add hF hG]; rfl

theorem pd_sub {a : Fin 4} {F G : Pt m → ℝ} {x : Pt m} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) : pd P a (fun y => F y - G y) x = pd P a F x - pd P a G x := by
  unfold pd; rw [fderiv_fun_sub hF hG]; rfl

theorem pd_mul {a : Fin 4} {F G : Pt m → ℝ} {x : Pt m} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    pd P a (fun y => F y * G y) x = pd P a F x * G x + F x * pd P a G x := by
  unfold pd; rw [fderiv_fun_mul hF hG]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring

theorem pd_const_mul {a : Fin 4} (c : ℝ) {F : Pt m → ℝ} {x : Pt m} (hF : DifferentiableAt ℝ F x) :
    pd P a (fun y => c * F y) x = c * pd P a F x := by
  unfold pd; rw [fderiv_const_mul hF]; rfl

theorem pd_sum {ι : Type} (s : Finset ι) {a : Fin 4} {F : ι → Pt m → ℝ} {x : Pt m}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    pd P a (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, pd P a (F i) x := by
  unfold pd; rw [fderiv_fun_sum hF, _root_.sum_apply]

/-- `∂_a` only depends on the function near the point. -/
theorem pd_congr {a : Fin 4} {F G : Pt m → ℝ} {x : Pt m} (h : F =ᶠ[nhds x] G) : pd P a F x = pd P a G x := by
  unfold pd; rw [h.fderiv_eq]

/-- `∂_a F` is smooth where `F` is. -/
theorem contDiffOn_pd {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F : Pt m → ℝ} (hF : ContDiffOn ℝ ∞ F Ω) (a : Fin 4) :
    ContDiffOn ℝ ∞ (pd P a F) Ω := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ F) Ω := hF.fderiv_of_isOpen hΩ (by exact le_rfl)
  exact h1.clm_apply contDiffOn_const

/-- `∂_a F` is `C^n` where `F` is `C^{n+1}`. -/
theorem contDiffOn_pd_nat {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F : Pt m → ℝ} (n : ℕ)
    (hF : ContDiffOn ℝ (n + 1) F Ω) (a : Fin 4) : ContDiffOn ℝ n (pd P a F) Ω := by
  have h1 : ContDiffOn ℝ n (fderiv ℝ F) Ω := hF.fderiv_of_isOpen hΩ le_rfl
  exact h1.clm_apply contDiffOn_const

/-- **A8.** `∂_a ∂_b F = ∂_b ∂_a F` for `F ∈ C²`. -/
theorem pd_comm {a b : Fin 4} {F : Pt m → ℝ} {x : Pt m} (hF : ContDiffAt ℝ 2 F x) :
    pd P a (pd P b F) x = pd P b (pd P a F) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : ∀ a b, pd P a (pd P b F) x = fderiv ℝ (fderiv ℝ F) x (P a) (P b) := fun a b => by
    have h3 : HasFDerivAt (fun y => fderiv ℝ F y (P b)) ((fderiv ℝ (fderiv ℝ F) x).flip (P b)) x := by
      simpa using h1.hasFDerivAt.clm_apply (hasFDerivAt_const (P b) x)
    show fderiv ℝ (fun y => fderiv ℝ F y (P b)) x (P a) = _
    rw [h3.fderiv]; rfl
  rw [h2, h2]
  exact (hF.isSymmSndFDerivAt (by simp)) (P a) (P b)

end pd

/-! ## Integrals, profiles, oscillation -/

/-! Helper lemmas for A1. -/

/-- The partial derivative of `F` in the first variable. -/
def A1_dx {X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : X × ℝ → G) (z : X × ℝ) : X →L[ℝ] G :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ X ℝ)

theorem A1_dx_smooth {X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set X} (hU : IsOpen U)
    {F : X × ℝ → G} (hF : ContDiffOn ℝ ∞ F (U ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (A1_dx F) (U ×ˢ Set.univ) := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ F) (U ×ˢ Set.univ) :=
    hF.fderiv_of_isOpen (hU.prod isOpen_univ) (by exact le_rfl)
  exact h1.clm_comp contDiffOn_const

theorem A1_slice_continuous {X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set X}
    {F : X × ℝ → G} (hF : ContinuousOn F (U ×ˢ Set.univ)) {x : X} (hx : x ∈ U) :
    Continuous (fun s : ℝ => F (x, s)) := by
  rw [← continuousOn_univ]
  exact hF.comp (by fun_prop) (fun s _ => ⟨hx, Set.mem_univ s⟩)

/-- Differentiation under the integral sign. -/
theorem A1_hasFDerivAt {X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set X} (hU : IsOpen U)
    {F : X × ℝ → G} (hF : ContDiffOn ℝ ∞ F (U ×ˢ Set.univ)) {x₀ : X} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun x => ∫ s in (0:ℝ)..1, F (x, s)) (∫ s in (0:ℝ)..1, A1_dx F (x₀, s)) x₀ := by
  have hO : IsOpen (U ×ˢ (Set.univ : Set ℝ)) := hU.prod isOpen_univ
  have hD : ContinuousOn (A1_dx F) (U ×ˢ Set.univ) := (A1_dx_smooth hU hF).continuousOn
  have hDs : Continuous (fun s : ℝ => A1_dx F (x₀, s)) := A1_slice_continuous hD hx₀
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hDs.continuousOn
  have hN : IsOpen ((U ×ˢ (Set.univ : Set ℝ)) ∩ (fun z => ‖A1_dx F z‖) ⁻¹' Set.Iio (C + 1)) :=
    hD.norm.isOpen_inter_preimage hO isOpen_Iio
  obtain ⟨V, T, hV, _, hxV, hT, hVT⟩ := generalized_tube_lemma (isCompact_singleton (x := x₀))
    (isCompact_Icc (a := (0:ℝ)) (b := 1)) hN (by
      rintro ⟨x, s⟩ ⟨hx, hs⟩
      obtain rfl : x = x₀ := hx
      exact ⟨⟨hx₀, Set.mem_univ s⟩, lt_of_le_of_lt (hC s hs) (by linarith)⟩)
  have hIoc : ∀ t ∈ Set.uIoc (0:ℝ) 1, t ∈ T := fun t ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact hT ⟨ht.1.le, ht.2⟩
  have hxV' : x₀ ∈ V := hxV rfl
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := V)
    (F := fun x s => F (x, s)) (F' := fun x s => A1_dx F (x, s)) (bound := fun _ => C + 1)
    (hV.mem_nhds hxV') ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hU.mem_nhds hx₀] with x hx
    exact (A1_slice_continuous hF.continuousOn hx).aestronglyMeasurable
  · exact (A1_slice_continuous hF.continuousOn hx₀).intervalIntegrable _ _
  · exact hDs.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t ht x hx => ?_
    exact (le_of_lt (hVT (Set.mk_mem_prod hx (hIoc t ht))).2)
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun t ht x hx => ?_
    have hz : ((x, t) : X × ℝ) ∈ U ×ˢ (Set.univ : Set ℝ) := (hVT (Set.mk_mem_prod hx (hIoc t ht))).1
    have h1 : HasFDerivAt F (fderiv ℝ F (x, t)) (x, t) :=
      ((hF.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    exact h1.comp x (hasFDerivAt_prodMk_left x t)

theorem A1_nat {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} (hU : IsOpen U) (n : ℕ) :
    ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
      (F : X × ℝ → G), ContDiffOn ℝ ∞ F (U ×ˢ Set.univ) →
      ContDiffOn ℝ n (fun x => ∫ s in (0:ℝ)..1, F (x, s)) U := by
  induction n with
  | zero =>
    intro G _ _ F hF
    have h : ContinuousOn (fun x => ∫ s in (0:ℝ)..1, F (x, s)) U := fun x hx =>
      (A1_hasFDerivAt hU hF hx).continuousAt.continuousWithinAt
    simpa using (contDiffOn_zero (𝕜 := ℝ)).2 h
  | succ n ih =>
    intro G _ _ F hF
    have h : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) (fun x => ∫ s in (0:ℝ)..1, F (x, s)) U := by
      rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun x hx => (A1_hasFDerivAt hU hF hx).differentiableAt.differentiableWithinAt,
        fun h => absurd h (by simp), ?_⟩
      exact (ih (X →L[ℝ] G) (A1_dx F) (A1_dx_smooth hU hF)).congr
        fun x hx => (A1_hasFDerivAt hU hF hx).fderiv
    exact_mod_cast h

/-- **A1.** Smooth dependence of an integral over `[0,1]` on parameters.
Proof: induction on the order `n`, with `hasFDerivAt_integral_of_dominated_of_fderiv_le` (the derivative is
locally bounded by compactness of `[0,1]`), for all complete target spaces `G` at the same time. -/
theorem contDiffOn_integral_param {X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {U : Set X} (hU : IsOpen U)
    {F : X × ℝ → G} (hF : ContDiffOn ℝ ∞ F (U ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun x => ∫ s in (0:ℝ)..1, F (x, s)) U :=
  contDiffOn_infty.2 fun n => A1_nat hU n G F hF

/-! Helper lemmas for A2. -/

theorem A2_rescale (f : ℝ → ℝ) (t : ℝ) : ∫ s in (0:ℝ)..t, f s = t * ∫ s in (0:ℝ)..1, f (t * s) := by
  rw [intervalIntegral.mul_integral_comp_mul_left]; simp

/-- **A2.** The primitive `∫₀^θ F(x,s) ds` is smooth in `(x, θ)`.
Proof: it is `θ ∫₀¹ F(x, θ s) ds`, use A1. -/
theorem contDiffOn_primitive_param {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    (hU : IsOpen U) {F : X × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (U ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun z : X × ℝ => ∫ s in (0:ℝ)..z.2, F (z.1, s)) (U ×ˢ Set.univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : (X × ℝ) × ℝ => F (p.1.1, p.1.2 * p.2))
      ((U ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ)) := by
    refine hF.comp (ContDiff.contDiffOn (by fun_prop)) ?_
    rintro ⟨⟨x, t⟩, s⟩ ⟨⟨hx, _⟩, _⟩
    exact ⟨hx, Set.mem_univ _⟩
  have h2 := contDiffOn_integral_param (hU.prod isOpen_univ) h1
  exact (contDiffOn_snd.mul h2).congr fun z _ => A2_rescale (fun s => F (z.1, s)) z.2

/-- A smooth function on `Pt m × ℝ` that is `1`-periodic in `θ` and vanishes for `x ∉ S`. -/
structure Profile {m : ℕ} (S : Set (Pt m)) (W : Pt m × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ W
  periodic : ∀ x θ, W (x, θ + 1) = W (x, θ)
  off : ∀ x, x ∉ S → ∀ θ, W (x, θ) = 0

/-! Helper lemmas for A3. -/

/-- The primitive of a periodic function of mean zero is periodic. -/
theorem A3_periodic {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ θ, f (θ + 1) = f θ)
    (h0 : ∫ θ in (0:ℝ)..1, f θ = 0) (θ : ℝ) : ∫ s in (0:ℝ)..(θ + 1), f s = ∫ s in (0:ℝ)..θ, f s := by
  have hP : Function.Periodic f 1 := hp
  have h1 := hP.intervalIntegral_add_eq θ 0
  rw [zero_add, h0] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 θ)
    (hf.intervalIntegrable θ (θ + 1)), h1, add_zero]

/-- **A3.** A profile of mean zero has a primitive in `θ` that is again a profile of mean zero.
Proof: `∫₀^θ w - ∫₀¹ ∫₀^{θ'} w`; A1, A2; periodic since the mean of `w` is zero. -/
theorem Profile.exists_primitive {m : ℕ} {S : Set (Pt m)} {w : Pt m × ℝ → ℝ} (hw : Profile S w)
    (h0 : ∀ x, ∫ θ in (0:ℝ)..1, w (x, θ) = 0) :
    ∃ W : Pt m × ℝ → ℝ, Profile S W ∧ (∀ x, ∫ θ in (0:ℝ)..1, W (x, θ) = 0) ∧
      ∀ x θ, HasDerivAt (fun s => W (x, s)) (w (x, θ)) θ := by
  have hc : ∀ x, Continuous fun s : ℝ => w (x, s) := fun x => hw.smooth.continuous.comp (by fun_prop)
  have hP : ContDiffOn ℝ ∞ (fun z : Pt m × ℝ => ∫ s in (0:ℝ)..z.2, w (z.1, s))
      ((Set.univ : Set (Pt m)) ×ˢ (Set.univ : Set ℝ)) :=
    contDiffOn_primitive_param isOpen_univ hw.smooth.contDiffOn
  have hM : ContDiffOn ℝ ∞ (fun x : Pt m => ∫ θ in (0:ℝ)..1, ∫ s in (0:ℝ)..θ, w (x, s)) Set.univ :=
    contDiffOn_integral_param isOpen_univ hP
  have hP' : ContDiff ℝ ∞ (fun z : Pt m × ℝ => ∫ s in (0:ℝ)..z.2, w (z.1, s)) := by
    rw [Set.univ_prod_univ] at hP; exact contDiffOn_univ.1 hP
  have hM' := contDiffOn_univ.1 hM
  have hPc : ∀ x, Continuous fun t : ℝ => ∫ s in (0:ℝ)..t, w (x, s) := fun x =>
    hP'.continuous.comp (f := fun t : ℝ => ((x, t) : Pt m × ℝ)) (by fun_prop)
  refine ⟨fun z => (∫ s in (0:ℝ)..z.2, w (z.1, s)) - ∫ θ in (0:ℝ)..1, ∫ s in (0:ℝ)..θ, w (z.1, s),
    ⟨hP'.sub (hM'.comp contDiff_fst), fun x θ => ?_, fun x hx θ => ?_⟩, fun x => ?_, fun x θ => ?_⟩
  · simp only
    rw [A3_periodic (hc x) (hw.periodic x) (h0 x) θ]
  · simp [hw.off x hx]
  · simp only
    rw [intervalIntegral.integral_sub ((hPc x).intervalIntegrable _ _) intervalIntegrable_const]
    simp
  · have h1 : HasDerivAt (fun t => ∫ s in (0:ℝ)..t, w (x, s)) (w (x, θ)) θ :=
      intervalIntegral.integral_hasDerivAt_right ((hc x).intervalIntegrable _ _)
        ((hc x).stronglyMeasurableAtFilter _ _) (hc x).continuousAt
    exact h1.sub_const (∫ θ in (0:ℝ)..1, ∫ s in (0:ℝ)..θ, w (x, s))

/-- **A4.** A profile over a compact set is bounded. -/
theorem Profile.bounded {m : ℕ} {S : Set (Pt m)} (hS : IsCompact S) {W : Pt m × ℝ → ℝ} (hW : Profile S W) :
    ∃ B, 0 ≤ B ∧ ∀ z, |W z| ≤ B := by
  obtain ⟨C, hC⟩ := (hS.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
    hW.smooth.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  rintro ⟨x, θ⟩
  by_cases hx : x ∈ S
  · have hP : Function.Periodic (fun s : ℝ => W (x, s)) 1 := hW.periodic x
    obtain ⟨y, hy, he⟩ := hP.exists_mem_Ico₀ one_pos θ
    have he' : W (x, θ) = W (x, y) := he
    rw [he']
    exact (hC (x, y) ⟨hx, hy.1, hy.2.le⟩).trans (le_max_left _ _)
  · rw [hW.off x hx, abs_zero]; exact le_max_right _ _

/-! Helper lemmas for A5. -/

/-- The derivative of a profile in a constant direction is a profile. -/
theorem A5_profile_fderiv {m : ℕ} {S : Set (Pt m)} (hS : IsClosed S) {W : Pt m × ℝ → ℝ} (hW : Profile S W)
    (v : Pt m × ℝ) : Profile S (fun z => fderiv ℝ W z v) := by
  refine ⟨?_, fun x θ => ?_, fun x hx θ => ?_⟩
  · have h1 : ContDiff ℝ ∞ (fderiv ℝ W) := hW.smooth.fderiv_right (by exact le_rfl)
    exact h1.clm_apply contDiff_const
  · have h1 : (fun z : Pt m × ℝ => W (z + (0, 1))) = W := by
      funext z
      have h2 := hW.periodic z.1 z.2
      have h3 : z + (0, 1) = (z.1, z.2 + 1) := by ext <;> simp
      rw [h3, h2]
    have h4 := fderiv_comp_add_right (𝕜 := ℝ) (f := W) (x := (x, θ)) ((0 : Pt m), (1 : ℝ))
    rw [h1] at h4
    have h5 : ((x, θ) : Pt m × ℝ) + (0, 1) = (x, θ + 1) := by ext <;> simp
    rw [h5] at h4
    show fderiv ℝ W (x, θ + 1) v = fderiv ℝ W (x, θ) v
    rw [h4]
  · have h1 : W =ᶠ[nhds (x, θ)] fun _ => 0 := by
      have h2 : ∀ᶠ z : Pt m × ℝ in nhds (x, θ), z.1 ∈ Sᶜ :=
        continuousAt_fst.eventually (hS.isOpen_compl.mem_nhds hx)
      filter_upwards [h2] with z hz
      exact hW.off z.1 hz z.2
    show fderiv ℝ W (x, θ) v = 0
    rw [h1.fderiv_eq]; simp

/-- The derivative in the direction `(0,1)` is the derivative in `θ`. -/
theorem A5_fderiv_snd {m : ℕ} {W W₁ : Pt m × ℝ → ℝ} (hW : ContDiff ℝ ∞ W)
    (hW₁ : ∀ x θ, HasDerivAt (fun s => W (x, s)) (W₁ (x, θ)) θ) (z : Pt m × ℝ) :
    fderiv ℝ W z (0, 1) = W₁ z := by
  obtain ⟨x, θ⟩ := z
  have h1 : HasFDerivAt W (fderiv ℝ W (x, θ)) (x, θ) :=
    (hW.differentiable (by simp) (x, θ)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => ((x, s) : Pt m × ℝ)) (0, 1) θ :=
    (hasDerivAt_const θ x).prodMk (hasDerivAt_id θ)
  exact (h1.comp_hasDerivAt θ h2).unique (hW₁ x θ)

/-- Chain rule for `W(x, λ ℓ(x))`. -/
theorem A5_chain_rule {m : ℕ} (P : Fin 4 → Pt m) {W : Pt m × ℝ → ℝ} (hW : ContDiff ℝ ∞ W)
    (ℓ : Pt m →L[ℝ] ℝ) (lam : ℝ) (a : Fin 4) (x : Pt m) :
    pd P a (fun y => W (y, lam * ℓ y)) x
      = fderiv ℝ W (x, lam * ℓ x) (P a, 0) + lam * kvec P ℓ a * fderiv ℝ W (x, lam * ℓ x) (0, 1) := by
  have h1 : HasFDerivAt W (fderiv ℝ W (x, lam * ℓ x)) (x, lam * ℓ x) :=
    (hW.differentiable (by simp) _).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Pt m => ((y, lam * ℓ y) : Pt m × ℝ))
      ((ContinuousLinearMap.id ℝ (Pt m)).prod (lam • ℓ)) x :=
    (hasFDerivAt_id x).prodMk (ℓ.hasFDerivAt.const_mul lam)
  have h3 := (h1.comp x h2).fderiv
  have h4 : pd P a (fun y => W (y, lam * ℓ y)) x = fderiv ℝ W (x, lam * ℓ x) (P a, lam * ℓ (P a)) := by
    unfold pd
    have h5 : (fun y => W (y, lam * ℓ y)) = W ∘ fun y : Pt m => ((y, lam * ℓ y) : Pt m × ℝ) := rfl
    rw [h5, h3]; rfl
  have h6 : ((P a, lam * ℓ (P a)) : Pt m × ℝ) = (P a, 0) + (lam * ℓ (P a)) • ((0 : Pt m), (1 : ℝ)) := by
    ext <;> simp
  rw [h4, h6, map_add, map_smul, smul_eq_mul]; rfl

theorem A5_smooth {m : ℕ} {W : Pt m × ℝ → ℝ} (hW : ContDiff ℝ ∞ W) (ℓ : Pt m →L[ℝ] ℝ) (lam : ℝ) :
    ContDiff ℝ ∞ (fun y => W (y, lam * ℓ y)) :=
  hW.comp (contDiff_id.prodMk (contDiff_const.mul ℓ.contDiff))

/-- A finite family of profiles over a compact set has a common bound. -/
theorem A5_common_bound {m : ℕ} {S : Set (Pt m)} (hS : IsCompact S) {ι : Type} [Fintype ι]
    {V : ι → Pt m × ℝ → ℝ} (hV : ∀ i, Profile S (V i)) : ∃ B, 0 ≤ B ∧ ∀ i z, |V i z| ≤ B := by
  choose B hB0 hB using fun i => Profile.bounded hS (hV i)
  refine ⟨∑ i, B i, Finset.sum_nonneg fun i _ => hB0 i, fun i z => (hB i z).trans ?_⟩
  exact Finset.single_le_sum (f := B) (fun i _ => hB0 i) (Finset.mem_univ i)

/-- **A5. Oscillation lemma.** Let `W` be a profile over a compact set with first and second derivatives
`W₁, W₂` in `θ`, and `u_λ(x) = W(x, λ ℓ(x))`. Then `u_λ = O(1)`, `∂_a u_λ = λ k_a W₁(x, λℓ(x)) + O(1)`,
`∂_a ∂_b u_λ = λ² k_a k_b W₂(x, λℓ(x)) + O(λ)`, uniformly in `x`, with `k_a = ℓ(P a)`.
Proof: chain rule; the other terms are derivatives of `W` in `x`, bounded by A4 applied to
`(x,θ) ↦ fderiv W (x,θ) v`, `v` constant, and to second derivatives. -/
theorem osc_bounds {m : ℕ} (P : Fin 4 → Pt m) {S : Set (Pt m)} (hS : IsCompact S) {W W₁ W₂ : Pt m × ℝ → ℝ}
    (hW : Profile S W) (hW₁ : ∀ x θ, HasDerivAt (fun s => W (x, s)) (W₁ (x, θ)) θ)
    (hW₂ : ∀ x θ, HasDerivAt (fun s => W₁ (x, s)) (W₂ (x, θ)) θ) (ℓ : Pt m →L[ℝ] ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ lam : ℝ, 1 ≤ lam →
      ContDiff ℝ ∞ (fun y => W (y, lam * ℓ y)) ∧ ∀ x,
      |W (x, lam * ℓ x)| ≤ B ∧
      (∀ a, |pd P a (fun y => W (y, lam * ℓ y)) x - lam * kvec P ℓ a * W₁ (x, lam * ℓ x)| ≤ B) ∧
      ∀ a b, |pd P a (pd P b fun y => W (y, lam * ℓ y)) x
        - lam ^ 2 * (kvec P ℓ a * kvec P ℓ b) * W₂ (x, lam * ℓ x)| ≤ B * lam := by
  have hSc := hS.isClosed
  -- the profiles that occur
  have e1 : (fun z => fderiv ℝ W z (0, 1)) = W₁ := funext (A5_fderiv_snd hW.smooth hW₁)
  have pW₁ : Profile S W₁ := e1 ▸ A5_profile_fderiv hSc hW (0, 1)
  have e2 := A5_fderiv_snd pW₁.smooth hW₂
  have pV : ∀ b, Profile S (fun z => fderiv ℝ W z (P b, 0)) := fun b => A5_profile_fderiv hSc hW _
  obtain ⟨B0, hB0, b0⟩ := Profile.bounded hS hW
  obtain ⟨B1, hB1, b1⟩ := A5_common_bound hS pV
  obtain ⟨B2, hB2, b2⟩ := A5_common_bound hS (ι := Fin 4 × Fin 4)
    (V := fun i z => fderiv ℝ (fun z => fderiv ℝ W z (P i.2, 0)) z (P i.1, 0))
    fun i => A5_profile_fderiv hSc (pV i.2) _
  obtain ⟨B3, hB3, b3⟩ := A5_common_bound hS (ι := Fin 4)
    (V := fun b z => fderiv ℝ (fun z => fderiv ℝ W z (P b, 0)) z (0, 1))
    fun b => A5_profile_fderiv hSc (pV b) _
  obtain ⟨B4, hB4, b4⟩ := A5_common_bound hS (ι := Fin 4) (V := fun a z => fderiv ℝ W₁ z (P a, 0))
    fun a => A5_profile_fderiv hSc pW₁ _
  obtain ⟨k, hk0, hk⟩ : ∃ k, 0 ≤ k ∧ ∀ a, |kvec P ℓ a| ≤ k :=
    ⟨∑ a, |kvec P ℓ a|, Finset.sum_nonneg fun a _ => abs_nonneg _, fun a =>
      Finset.single_le_sum (f := fun a => |kvec P ℓ a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)⟩
  have hk3 : 0 ≤ k * B3 := mul_nonneg hk0 hB3
  have hk4 : 0 ≤ k * B4 := mul_nonneg hk0 hB4
  refine ⟨B0 + B1 + B2 + k * B3 + k * B4, by linarith, fun lam hlam => ⟨A5_smooth hW.smooth ℓ lam, fun x =>
    ⟨(b0 _).trans (by linarith), fun a => ?_, fun a b => ?_⟩⟩⟩
  · rw [A5_chain_rule P hW.smooth, A5_fderiv_snd hW.smooth hW₁, add_sub_cancel_right]
    exact (b1 a _).trans (by linarith)
  · have h1 : (pd P b fun y => W (y, lam * ℓ y)) = fun y =>
        (fun z => fderiv ℝ W z (P b, 0)) (y, lam * ℓ y) + (lam * kvec P ℓ b) * W₁ (y, lam * ℓ y) := by
      funext y
      rw [A5_chain_rule P hW.smooth, A5_fderiv_snd hW.smooth hW₁]
    have d1 : DifferentiableAt ℝ (fun y => (fun z => fderiv ℝ W z (P b, 0)) (y, lam * ℓ y)) x :=
      (A5_smooth (pV b).smooth ℓ lam).differentiable (by simp) x
    have d2 : DifferentiableAt ℝ (fun y => W₁ (y, lam * ℓ y)) x :=
      (A5_smooth pW₁.smooth ℓ lam).differentiable (by simp) x
    rw [h1, pd_add P d1 (d2.const_mul _), pd_const_mul P _ d2, A5_chain_rule P (pV b).smooth,
      A5_chain_rule P pW₁.smooth, e2]
    have c2 := b2 (a, b) (x, lam * ℓ x)
    have c3 := b3 b (x, lam * ℓ x)
    have c4 := b4 a (x, lam * ℓ x)
    simp only at c2 c3 c4
    generalize fderiv ℝ (fun z => fderiv ℝ W z (P b, 0)) (x, lam * ℓ x) (P a, 0) = X at *
    generalize fderiv ℝ (fun z => fderiv ℝ W z (P b, 0)) (x, lam * ℓ x) (0, 1) = Y at *
    generalize fderiv ℝ W₁ (x, lam * ℓ x) (P a, 0) = Z at *
    generalize W₂ (x, lam * ℓ x) = w at *
    have h0 : (0:ℝ) ≤ lam := by linarith
    have e : X + lam * kvec P ℓ a * Y + lam * kvec P ℓ b * (Z + lam * kvec P ℓ a * w)
        - lam ^ 2 * (kvec P ℓ a * kvec P ℓ b) * w = X + lam * (kvec P ℓ a * Y) + lam * (kvec P ℓ b * Z) := by
      ring
    rw [e]
    have f1 : |kvec P ℓ a * Y| ≤ k * B3 := by
      rw [abs_mul]; exact mul_le_mul (hk a) c3 (abs_nonneg _) hk0
    have f2 : |kvec P ℓ b * Z| ≤ k * B4 := by
      rw [abs_mul]; exact mul_le_mul (hk b) c4 (abs_nonneg _) hk0
    calc |X + lam * (kvec P ℓ a * Y) + lam * (kvec P ℓ b * Z)|
        ≤ |X| + |lam * (kvec P ℓ a * Y)| + |lam * (kvec P ℓ b * Z)| := abs_add_three _ _ _
      _ = |X| + lam * |kvec P ℓ a * Y| + lam * |kvec P ℓ b * Z| := by
        rw [abs_mul lam, abs_mul lam, abs_of_nonneg h0]
      _ ≤ B2 * lam + lam * (k * B3) + lam * (k * B4) := by
        have g1 : |X| ≤ B2 * lam := c2.trans (le_mul_of_one_le_right hB2 hlam)
        have g2 := mul_le_mul_of_nonneg_left f1 h0
        have g3 := mul_le_mul_of_nonneg_left f2 h0
        linarith
      _ ≤ (B0 + B1 + B2 + k * B3 + k * B4) * lam := by
        have g1 := mul_nonneg hB0 h0
        have g2 := mul_nonneg hB1 h0
        nlinarith

/-- **A6. Extension by zero.** A function that is smooth on `Ω × ℝ` and vanishes for `x` outside a closed set
`S ⊆ Ω` is smooth everywhere. -/
theorem contDiff_of_off {m : ℕ} {Ω S : Set (Pt m)} (hΩ : IsOpen Ω) (hS : IsClosed S) (hSΩ : S ⊆ Ω)
    {W : Pt m × ℝ → ℝ} (hW : ContDiffOn ℝ ∞ W (Ω ×ˢ Set.univ)) (h0 : ∀ x, x ∉ S → ∀ θ, W (x, θ) = 0) :
    ContDiff ℝ ∞ W := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨x, θ⟩
  by_cases hx : x ∈ S
  · exact hW.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hSΩ hx, Set.mem_univ θ⟩)
  · have h : W =ᶠ[nhds (x, θ)] fun _ => 0 := by
      filter_upwards [(hS.isOpen_compl.prod isOpen_univ).mem_nhds
        (show ((x, θ) : Pt m × ℝ) ∈ Sᶜ ×ˢ (Set.univ : Set ℝ) from ⟨hx, Set.mem_univ θ⟩)] with z hz
      exact h0 z.1 hz.1 z.2
    exact contDiffAt_const.congr_of_eventuallyEq h

/-- **A9. Cutoff functions.** `θ = 1` near the compact set `K`, compact support in the open set `U`. -/
theorem exists_cutoff {m : ℕ} {K U : Set (Pt m)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ θ : Pt m → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧ IsCompact (tsupport θ) ∧ tsupport θ ⊆ U ∧
      ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, θ x = 1 := by
  obtain ⟨V₂, hV₂, hKV₂, hV₂U, hc₂⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨V₁, hV₁, hKV₁, hV₁V₂, -⟩ := exists_open_between_and_isCompact_closure hK hV₂ hKV₂
  obtain ⟨θ, hθ, hr, hs, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV₂ isClosed_closure hV₁V₂
  have ht : tsupport θ = closure V₂ := by rw [tsupport, hs]
  refine ⟨θ, hθ, fun x => ?_, ?_, ?_, V₁, hV₁, hKV₁, fun x hx => ?_⟩
  · exact ⟨(hr (Set.mem_range_self x)).1, (hr (Set.mem_range_self x)).2⟩
  · rw [ht]; exact hc₂
  · rw [ht]; exact hV₂U
  · exact (h1 x).1 (subset_closure hx)

/-- A function that is smooth on `U`, times a cutoff function with support in `U`, is smooth everywhere. -/
theorem contDiff_cutoff_smul {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (Pt m)}
    (hU : IsOpen U) {θ : Pt m → ℝ} (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ U) {F : Pt m → E}
    (hF : ContDiffOn ℝ ∞ F U) : ContDiff ℝ ∞ (fun x => θ x • F x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport θ
  · exact hθ.contDiffAt.smul (hF.contDiffAt (hU.mem_nhds (hs hx)))
  · have h : (fun y => θ y • F y) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      rw [hy]; simp
    exact contDiffAt_const.congr_of_eventuallyEq h


end Flexibility
