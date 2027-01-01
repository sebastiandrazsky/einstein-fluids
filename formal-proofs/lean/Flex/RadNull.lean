import Flex.RadFlow

/-!
# Null coordinates near a point (Package 5b of `RadShockStatement.lean`)

`nullCoord : NullCoord`: near every point `q` a smooth metric that is Lorentzian at `q` has smooth coordinates with `g_{0a} = -δ_{a1}`,
and the direction of `∂_0` at `q` can be adapted to a unit timelike vector `v` and a linear form `ℓ` with `ℓ(v) > 0`.

Proof. `ℓ₀ = v + e` with `e ⟂ v` of length 1 and `ℓ(e) = 0` is null (`null_frame`). Put `H(x,p) = ½ g^{ab}(x) p_a p_b`. Start at the points
`Y` of the plane `q + span(e₁,e₂,e₃)` with the covector `p = μ + c(Y) ν` that has `p(e_i) = -δ_{i1}` and `H = 0` (`exists_root`), and follow the
solutions of Hamilton's equations for the time `x⁰` (`exists_section_flow`, from the smooth flow of `RadFlow.lean`). Then `H = 0` and `p_a ∂_bX^a` is
constant along the solutions (`hamilton`), so `g(∂_0X, ∂_bX) = p_a ∂_bX^a = -δ_{b1}`. The inverse function theorem gives the chart
(`exists_chart`).
-/

open Matrix Set Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
open Exact Loc

/-! ## 1. A frame with a null vector -/

/-- An orthonormal basis of `ℝ³` whose first vector is orthogonal to `w`. -/
lemma exists_rotation (w : Fin 3 → ℝ) : ∃ R : Fin 3 → Fin 3 → ℝ, (∀ j k, ∑ i, R j i * R k i = if j = k then 1 else 0) ∧
    ∑ i, R 0 i * w i = 0 := by
  let W : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 w
  have h : ∃ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), inner ℝ (b 0) W = 0 := by
    have hc : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Fintype.card (Fin 3) := by simp
    by_cases hw : W = 0
    · exact ⟨EuclideanSpace.basisFun _ ℝ, by simp [hw]⟩
    · have h1 : Orthonormal ℝ (({2} : Set (Fin 3)).domRestrict fun _ => (‖W‖⁻¹ • W)) := by
        refine ⟨fun i => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
        change ‖‖W‖⁻¹ • W‖ = 1
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
      obtain ⟨b, hb⟩ := h1.exists_orthonormalBasis_extension_of_card_eq hc
      have h3 : inner ℝ (b 0) (b 2) = 0 := b.orthonormal.2 (by decide)
      rw [hb 2 rfl, inner_smul_right] at h3
      exact ⟨b, (mul_eq_zero.1 h3).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hw))⟩
  obtain ⟨b, hb⟩ := h
  refine ⟨fun j i => b j i, fun j k => ?_, ?_⟩
  · have h1 := orthonormal_iff_ite.1 b.orthonormal j k
    rw [PiLp.inner_apply] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  · rw [PiLp.inner_apply] at hb
    rw [← hb]
    exact Finset.sum_congr rfl fun i _ => by simp [W, mul_comm]

lemma pull_entry (Q G : Mat4) (a b : Fin 4) : (Qᵀ * G * Q) a b = ip G (fun c => Q c a) (fun c => Q c b) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  rfl

/-- **The frame.** The columns of `E` are `ℓ₀ = v + e` (null), `v`, and two vectors orthogonal to `v` and `e`. -/
theorem null_frame {G : Mat4} (hG : IsLorentzian G) {v : Vec4} (hv : ip G v v = -1) (ℓ : Pt 4 →L[ℝ] ℝ) :
    ∃ E : Mat4, E.det ≠ 0 ∧ NullG (Eᵀ * G * E) ∧ ℓ (fun c => E c 0) = ℓ v ∧ ip G (fun c => E c 0) v = -1 := by
  obtain ⟨e₀, he₀⟩ := exists_frame
  obtain ⟨-, h1, h2⟩ := he₀ G v hG (by rw [hv]; norm_num)
  set e : Fin 3 → Vec4 := fun i => e₀ i (G, v)
  replace h1 : ∀ i, ip G v (e i) = 0 := h1
  replace h2 : ∀ i j, ip G (e i) (e j) = if i = j then 1 else 0 := h2
  have h1' : ∀ i, ip G (e i) v = 0 := fun i => by rw [ip_comm hG.symm, h1]
  obtain ⟨R, hR, hR0⟩ := exists_rotation fun i => ℓ (e i)
  let f : Fin 3 → Vec4 := fun k => ∑ i, R k i • e i
  have f1 : ∀ k, ip G v (f k) = 0 := fun k => by
    simp [f, Fin.sum_univ_three, ip_add_right, ip_smul_right, h1]
  have f1' : ∀ k, ip G (f k) v = 0 := fun k => by rw [ip_comm hG.symm, f1]
  have f2 : ∀ j k, ip G (f j) (f k) = if j = k then 1 else 0 := fun j k => by
    rw [← hR j k]
    simp [f, Fin.sum_univ_three, ip_add_right, ip_smul_right, ip_add_left, ip_smul_left, h2]
    ring
  have f3 : ℓ (f 0) = 0 := by
    rw [← hR0]
    simp [f, map_sum]
  let E : Mat4 := Matrix.of fun c b => (![v + f 0, v, f 1, f 2] : Fin 4 → Vec4) b c
  have hE0 : (fun c => E c 0) = v + f 0 := rfl
  have hE1 : (fun c => E c 1) = v := rfl
  have hE2 : (fun c => E c 2) = f 1 := rfl
  have hE3 : (fun c => E c 3) = f 2 := rfl
  let M : Mat4 := !![0, -1, 0, 0; -1, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  have hM : Eᵀ * G * E = M := by
    ext a b
    rw [pull_entry]
    fin_cases a <;> fin_cases b <;>
      simp [M, hE0, hE1, hE2, hE3, ip_add_left, ip_add_right, hv, f1, f1', f2]
  have hMd : M.det = -1 := by
    simp [M, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    rfl
  refine ⟨E, fun h => ?_, ?_, ?_, ?_⟩
  · have h3 : M.det = 0 := by rw [← hM, Matrix.det_mul, h, mul_zero]
    rw [hMd] at h3
    norm_num at h3
  · rw [hM]
    intro a
    fin_cases a <;> simp [M]
  · rw [hE0, map_add, f3, add_zero]
  · rw [hE0, ip_add_left, hv, f1', add_zero]

/-! ## 2. The inverse function theorem as a chart -/

lemma dM_eq {Ψ : Pt 4 → Pt 4} {x : Pt 4} (h : DifferentiableAt ℝ Ψ x) (c a : Fin 4) :
    dM Ψ x c a = fderiv ℝ Ψ x (std a) c := by
  change fderiv ℝ (fun y => Ψ y c) x (std a) = _
  rw [(hasFDerivAt_pi'.1 h.hasFDerivAt c).fderiv]
  rfl

lemma dM_det {Ψ : Pt 4 → Pt 4} {x : Pt 4} (h : DifferentiableAt ℝ Ψ x) : (fderiv ℝ Ψ x).det = (dM Ψ x).det := by
  have h1 : dM Ψ x = LinearMap.toMatrix' (fderiv ℝ Ψ x : Pt 4 →ₗ[ℝ] Pt 4) := by
    ext c a
    rw [dM_eq h, LinearMap.toMatrix'_apply]
    rfl
  rw [h1, LinearMap.det_toMatrix']

/-- **A smooth map with invertible derivative at `x₀` is a chart near `x₀`.** -/
theorem exists_chart {A₀ N : Set (Pt 4)} (hA₀ : IsOpen A₀) (hN : IsOpen N) {Ψ : Pt 4 → Pt 4} (hΨ : ContDiffOn ℝ ∞ Ψ A₀) {x₀ : Pt 4}
    (hx₀ : x₀ ∈ A₀) (hd : (dM Ψ x₀).det ≠ 0) (hxN : Ψ x₀ ∈ N) :
    ∃ (A B : Set (Pt 4)) (Φ : Pt 4 → Pt 4), Chart A B Ψ Φ ∧ A ⊆ A₀ ∧ B ⊆ N ∧ x₀ ∈ A := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hda : ∀ x ∈ A₀, DifferentiableAt ℝ Ψ x := fun x hx => (hΨ.contDiffAt (hA₀.mem_nhds hx)).differentiableAt hn
  have key : ∀ x ∈ A₀, (dM Ψ x).det ≠ 0 → ∃ L : Pt 4 ≃L[ℝ] Pt 4, HasFDerivAt Ψ (L : Pt 4 →L[ℝ] Pt 4) x := fun x hx h => by
    have h1 : (fderiv ℝ Ψ x).det ≠ 0 := by rwa [dM_det (hda x hx)]
    exact ⟨(fderiv ℝ Ψ x).toContinuousLinearEquivOfDetNeZero h1, by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]; exact (hda x hx).hasFDerivAt⟩
  obtain ⟨L₀, hL₀⟩ := key x₀ hx₀ hd
  have hc₀ : ContDiffAt ℝ ∞ Ψ x₀ := hΨ.contDiffAt (hA₀.mem_nhds hx₀)
  let e := hc₀.toOpenPartialHomeomorph Ψ hL₀ hn
  have he : (e : Pt 4 → Pt 4) = Ψ := rfl
  have hdet : ContinuousOn (fun x => (dM Ψ x).det) A₀ := by
    refine (contDiffOn_det (n := ∞) (contDiffOn_mat.2 fun c a => ?_)).continuousOn
    exact contDiffOn_pd std hA₀ (contDiffOn_pi.1 hΨ c) a
  let A : Set (Pt 4) := e.source ∩ ((A₀ ∩ (fun x => (dM Ψ x).det) ⁻¹' {0}ᶜ) ∩ (A₀ ∩ Ψ ⁻¹' N))
  have hA : IsOpen A := e.open_source.inter ((hdet.isOpen_inter_preimage hA₀ isOpen_compl_singleton).inter
    (hΨ.continuousOn.isOpen_inter_preimage hA₀ hN))
  have hinv : ∀ x ∈ A, e.symm (Ψ x) = x := fun x hx => e.left_inv hx.1
  refine ⟨A, Ψ '' A, e.symm, ⟨hA, e.isOpen_image_of_subset_source hA inter_subset_left, hΨ.mono fun x hx => hx.2.1.1, ?_,
    fun x hx => mem_image_of_mem _ hx, ?_, hinv, ?_⟩, fun x hx => hx.2.1.1, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨L, hL⟩ := key x hx.2.1.1 hx.2.1.2
    refine ContDiffAt.contDiffWithinAt (e.contDiffAt_symm (f₀' := L) (e.map_source hx.1) ?_ ?_)
    · rw [hinv x hx, he]; exact hL
    · rw [hinv x hx, he]; exact hΨ.contDiffAt (hA₀.mem_nhds hx.2.1.1)
  · rintro _ ⟨x, hx, rfl⟩
    rw [hinv x hx]; exact hx
  · rintro _ ⟨x, hx, rfl⟩
    rw [hinv x hx]
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2.2.2
  · exact ⟨hc₀.mem_toOpenPartialHomeomorph_source hL₀ hn, ⟨hx₀, hd⟩, hx₀, hxN⟩

/-! ## 3. Lines in the direction of `x⁰`, and a flow that starts on the plane `x⁰ = 0` -/

lemma update_mem {r : ℝ} {x : Pt 4} (hx : x ∈ Metric.ball (0 : Pt 4) r) (i : Fin 4) {s : ℝ} (hs : |s| < r) :
    Function.update x i s ∈ Metric.ball (0 : Pt 4) r := by
  have hr : 0 < r := (abs_nonneg s).trans_lt hs
  rw [mem_ball_zero_iff, pi_norm_lt_iff hr] at hx ⊢
  intro j
  by_cases h : j = i
  · subst h; simpa using hs
  · simpa [Function.update_of_ne h] using hx j

lemma line_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Pt 4 → F} {x : Pt 4} (h : DifferentiableAt ℝ G x) (i : Fin 4) :
    HasDerivAt (fun s => G (Function.update x i s)) (fderiv ℝ G x (std i)) (x i) := by
  have h1 : HasFDerivAt G (fderiv ℝ G x) (Function.update x i (x i)) := by rw [Function.update_eq_self]; exact h.hasFDerivAt
  exact h1.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))

/-- A function with `∂_0F = 0` in a ball does not depend on `x⁰`. -/
lemma const_along {r : ℝ} {F : Pt 4 → ℝ} (hF : ∀ x ∈ Metric.ball (0 : Pt 4) r, DifferentiableAt ℝ F x)
    (h0 : ∀ x ∈ Metric.ball (0 : Pt 4) r, pd std 0 F x = 0) {x : Pt 4} (hx : x ∈ Metric.ball (0 : Pt 4) r) :
    F x = F (Function.update x 0 0) := by
  have hr : 0 < r := Metric.pos_of_mem_ball hx
  have hx0 : |x 0| < r := ((norm_le_pi_norm x 0).trans_lt (mem_ball_zero_iff.1 hx) : ‖x 0‖ < r)
  have h1 : ∀ s ∈ Ioo (-r) r, HasDerivAt (fun s => F (Function.update x 0 s)) 0 s := fun s hs => by
    have h2 := update_mem hx 0 (abs_lt.2 hs)
    have h3 := line_deriv (hF _ h2) 0
    have h4 : fderiv ℝ F (Function.update x 0 s) (std 0) = 0 := h0 _ h2
    simpa [h4] using h3
  have h2 := isOpen_Ioo.is_const_of_deriv_eq_zero (𝕜 := ℝ) (f := fun s => F (Function.update x 0 s)) isPreconnected_Ioo
    (fun s hs => (h1 s hs).differentiableAt.differentiableWithinAt) (fun s hs => (h1 s hs).deriv) (abs_lt.1 hx0)
    (show (0 : ℝ) ∈ Ioo (-r) r from ⟨by linarith, hr⟩)
  simpa using h2

/-- **Flow from a plane.** `ζ` is given on the plane `x⁰ = 0` (it does not depend on `x⁰`). `Z(x)` is the solution with the initial
value `ζ(x)` at the time `x⁰`. -/
theorem exists_section_flow {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {W : Set F} {f : F → F}
    (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) {S : Set (Pt 4)} (hS : IsOpen S) (hS0 : (0 : Pt 4) ∈ S) {ζ : Pt 4 → F}
    (hζ : ContDiffOn ℝ ∞ ζ S) (hζ0 : ζ 0 ∈ W) (hζi : ∀ x s, ζ (Function.update x 0 s) = ζ x) :
    ∃ (r : ℝ) (Z : Pt 4 → F), 0 < r ∧ Metric.ball 0 r ⊆ S ∧ ContDiffOn ℝ ∞ Z (Metric.ball 0 r) ∧
      ∀ x ∈ Metric.ball (0 : Pt 4) r, Z x ∈ W ∧ fderiv ℝ Z x (std 0) = f (Z x) ∧
        (x 0 = 0 → Z x = ζ x ∧ ∀ b, b ≠ 0 → fderiv ℝ Z x (std b) = fderiv ℝ ζ x (std b)) := by
  obtain ⟨ε, V, φ, hε, hV, h0V, hφ, h1⟩ := RadFlow.smoothFlow_gen hW hζ0 hf
  have hO : IsOpen ((S ∩ ζ ⁻¹' V) ∩ (fun x : Pt 4 => x 0) ⁻¹' Ioo (-ε) ε) :=
    (hζ.continuousOn.isOpen_inter_preimage hS hV).inter (isOpen_Ioo.preimage (continuous_apply 0))
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 hO 0 ⟨⟨hS0, h0V⟩, by simp [hε]⟩
  let Z : Pt 4 → F := fun x => φ (x 0, ζ x)
  have hZ : ContDiffOn ℝ ∞ Z (Metric.ball 0 r) := by
    refine hφ.comp (ContDiffOn.prodMk (by fun_prop : ContDiffOn ℝ ∞ (fun x : Pt 4 => x 0) _) (hζ.mono fun x hx => (hrS hx).1.1)) ?_
    exact fun x hx => ⟨(hrS hx).2, (hrS hx).1.2⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hZd : ∀ x ∈ Metric.ball (0 : Pt 4) r, DifferentiableAt ℝ Z x := fun x hx =>
    (hZ.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt hn
  have hZ0 : ∀ x ∈ Metric.ball (0 : Pt 4) r, x 0 = 0 → Z x = ζ x := fun x hx h => by
    change φ (x 0, ζ x) = ζ x
    rw [h]; exact (h1 _ (hrS hx).1.2).1
  refine ⟨r, Z, hr, fun x hx => (hrS hx).1.1, hZ, fun x hx => ⟨((h1 _ (hrS hx).1.2).2 _ (hrS hx).2).1, ?_, fun h => ⟨hZ0 x hx h, ?_⟩⟩⟩
  · have h2 := line_deriv (hZd x hx) 0
    have h3 := ((h1 _ (hrS hx).1.2).2 _ (hrS hx).2).2
    refine h2.unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    change φ (Function.update x 0 s 0, ζ (Function.update x 0 s)) = φ (s, ζ x)
    rw [hζi, Function.update_self]
  · intro b hb
    have h2 := line_deriv (hZd x hx) b
    have h3 := line_deriv ((hζ.contDiffAt (hS.mem_nhds (hrS hx).1.1)).differentiableAt hn) b
    refine h2.unique (h3.congr_of_eventuallyEq ?_)
    have hc : Tendsto (fun s => Function.update x b s) (𝓝 (x b)) (𝓝 x) := by
      have := (hasDerivAt_update x b (x b)).continuousAt.tendsto
      rwa [Function.update_eq_self] at this
    filter_upwards [hc.eventually (Metric.isOpen_ball.mem_nhds hx)] with s hs
    exact hZ0 _ hs (by rw [Function.update_of_ne hb.symm, h])

/-! ## 4. Hamilton's equations -/

lemma clm_expand (L : Pt 4 × Pt 4 →L[ℝ] ℝ) (u w : Pt 4) :
    L (u, w) = ∑ a, u a * L (std a, 0) + ∑ a, w a * L (0, std a) := by
  have h1 : L (u, w) = L (u, 0) + L (0, w) := by rw [← map_add]; simp
  have h2 : ∀ (K : Pt 4 →L[ℝ] ℝ) (u : Pt 4), K u = ∑ a, u a * K (std a) := fun K u => by
    conv_lhs => rw [pi_eq_sum_univ' u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 2
  rw [h1]
  exact congrArg₂ _ (h2 (L.comp (.inl ℝ _ _)) u) (h2 (L.comp (.inr ℝ _ _)) w)

/-- **The conservation law.** Solutions of Hamilton's equations, parametrised by `x`, with `x⁰` as the time: if `p_a ∂H/∂p_a = 2H` along
them and `H = 0` for `x⁰ = 0`, then `p_a ∂_bX^a` does not depend on `x⁰`. (In the proof: `H = 0` for all times.) -/
theorem hamilton {r : ℝ} {X P : Pt 4 → Pt 4} {H : Pt 4 × Pt 4 → ℝ} (hX : ContDiffOn ℝ ∞ X (Metric.ball 0 r))
    (hP : ContDiffOn ℝ ∞ P (Metric.ball 0 r)) (hH : ∀ x ∈ Metric.ball (0 : Pt 4) r, DifferentiableAt ℝ H (X x, P x))
    (h1 : ∀ x ∈ Metric.ball (0 : Pt 4) r, ∀ a, pd std 0 (fun y => X y a) x = fderiv ℝ H (X x, P x) (0, std a))
    (h2 : ∀ x ∈ Metric.ball (0 : Pt 4) r, ∀ a, pd std 0 (fun y => P y a) x = -fderiv ℝ H (X x, P x) (std a, 0))
    (h3 : ∀ x ∈ Metric.ball (0 : Pt 4) r, ∑ a, P x a * fderiv ℝ H (X x, P x) (0, std a) = 2 * H (X x, P x))
    (h0 : ∀ x ∈ Metric.ball (0 : Pt 4) r, x 0 = 0 → H (X x, P x) = 0) {x : Pt 4} (hx : x ∈ Metric.ball (0 : Pt 4) r) (b : Fin 4) :
    ∑ a, P x a * pd std b (fun y => X y a) x
      = ∑ a, P (Function.update x 0 0) a * pd std b (fun y => X y a) (Function.update x 0 0) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hO : IsOpen (Metric.ball (0 : Pt 4) r) := Metric.isOpen_ball
  have dX : ∀ x ∈ Metric.ball (0 : Pt 4) r, DifferentiableAt ℝ X x := fun x hx => (hX.contDiffAt (hO.mem_nhds hx)).differentiableAt hn
  have dP : ∀ x ∈ Metric.ball (0 : Pt 4) r, DifferentiableAt ℝ P x := fun x hx => (hP.contDiffAt (hO.mem_nhds hx)).differentiableAt hn
  have cX : ∀ a, ContDiffOn ℝ ∞ (fun y => X y a) (Metric.ball 0 r) := fun a => contDiffOn_pi.1 hX a
  have cP : ∀ a, ContDiffOn ℝ ∞ (fun y => P y a) (Metric.ball 0 r) := fun a => contDiffOn_pi.1 hP a
  have dXa : ∀ x ∈ Metric.ball (0 : Pt 4) r, ∀ a, DifferentiableAt ℝ (fun y => X y a) x := fun x hx a =>
    ((cX a).contDiffAt (hO.mem_nhds hx)).differentiableAt hn
  have dPa : ∀ x ∈ Metric.ball (0 : Pt 4) r, ∀ a, DifferentiableAt ℝ (fun y => P y a) x := fun x hx a =>
    ((cP a).contDiffAt (hO.mem_nhds hx)).differentiableAt hn
  have dXb : ∀ x ∈ Metric.ball (0 : Pt 4) r, ∀ a b, DifferentiableAt ℝ (pd std b fun y => X y a) x := fun x hx a b =>
    ((contDiffOn_pd std hO (cX a) b).contDiffAt (hO.mem_nhds hx)).differentiableAt hn
  have hd : ∀ x ∈ Metric.ball (0 : Pt 4) r, HasFDerivAt (fun y => H (X y, P y))
      ((fderiv ℝ H (X x, P x)).comp ((fderiv ℝ X x).prod (fderiv ℝ P x))) x := fun x hx =>
    (hH x hx).hasFDerivAt.comp x ((dX x hx).hasFDerivAt.prodMk (dP x hx).hasFDerivAt)
  -- the chain rule for `H(X,P)`
  have chain : ∀ x ∈ Metric.ball (0 : Pt 4) r, ∀ b, pd std b (fun y => H (X y, P y)) x
      = ∑ a, pd std b (fun y => X y a) x * fderiv ℝ H (X x, P x) (std a, 0)
        + ∑ a, pd std b (fun y => P y a) x * fderiv ℝ H (X x, P x) (0, std a) := fun x hx b => by
    have e1 : ∀ a, pd std b (fun y => X y a) x = fderiv ℝ X x (std b) a := fun a => dM_eq (dX x hx) a b
    have e2 : ∀ a, pd std b (fun y => P y a) x = fderiv ℝ P x (std b) a := fun a => dM_eq (dP x hx) a b
    simp only [e1, e2]
    rw [← clm_expand, pd, (hd x hx).fderiv]
    rfl
  -- `H = 0`
  have hH0 : ∀ x ∈ Metric.ball (0 : Pt 4) r, H (X x, P x) = 0 := fun x hx => by
    have hr : 0 < r := Metric.pos_of_mem_ball hx
    rw [const_along (F := fun y => H (X y, P y)) (fun y hy => (hd y hy).differentiableAt) (fun y hy => ?_) hx]
    · exact h0 _ (update_mem hx 0 (by simpa using hr)) (Function.update_self _ _ _)
    · rw [chain y hy 0, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [h1 y hy, h2 y hy]; ring
  -- `p_a ∂_0 X^a = 0`
  have hE : ∀ x ∈ Metric.ball (0 : Pt 4) r, ∑ a, P x a * pd std 0 (fun y => X y a) x = 0 := fun x hx => by
    rw [Finset.sum_congr rfl fun a _ => by rw [h1 x hx a], h3 x hx, hH0 x hx, mul_zero]
  refine const_along (F := fun x => ∑ a, P x a * pd std b (fun y => X y a) x) (fun x hx => ?_) (fun x hx => ?_) hx
  · exact DifferentiableAt.fun_sum fun a _ => (dPa x hx a).mul (dXb x hx a b)
  · have e1 : pd std b (fun x => ∑ a, P x a * pd std 0 (fun y => X y a) x) x = 0 := by
      rw [pd_congr std (G := fun _ => (0 : ℝ)) (by filter_upwards [hO.mem_nhds hx] with y hy using hE y hy), pd_const]
    have e2 : pd std b (fun y => H (X y, P y)) x = 0 := by
      rw [pd_congr std (G := fun _ => (0 : ℝ)) (by filter_upwards [hO.mem_nhds hx] with y hy using hH0 y hy), pd_const]
    rw [pd_sum std _ (F := fun a y => P y a * pd std 0 (fun y => X y a) y) fun a _ => (dPa x hx a).mul (dXb x hx a 0)] at e1
    rw [pd_sum std _ (F := fun a y => P y a * pd std b (fun y => X y a) y) fun a _ => (dPa x hx a).mul (dXb x hx a b)]
    rw [chain x hx b] at e2
    have e3 : ∀ a c, pd std c (fun y => P y a * pd std b (fun y => X y a) y) x
        = pd std c (fun y => P y a) x * pd std b (fun y => X y a) x + P x a * pd std c (pd std b fun y => X y a) x := fun a c =>
      pd_mul std (dPa x hx a) (dXb x hx a b)
    have e4 : ∀ a, pd std b (fun y => P y a * pd std 0 (fun y => X y a) y) x
        = pd std b (fun y => P y a) x * pd std 0 (fun y => X y a) x + P x a * pd std b (pd std 0 fun y => X y a) x := fun a =>
      pd_mul std (dPa x hx a) (dXb x hx a 0)
    have e5 : ∀ a, pd std 0 (pd std b fun y => X y a) x = pd std b (pd std 0 fun y => X y a) x := fun a =>
      pd_comm std (((cX a).contDiffAt (hO.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top))
    simp only [e4, h1 x hx, Finset.sum_add_distrib] at e1
    simp only [e3, h2 x hx, e5, Finset.sum_add_distrib]
    have e6 : ∑ a, -fderiv ℝ H (X x, P x) (std a, 0) * pd std b (fun y => X y a) x
        = -∑ a, pd std b (fun y => X y a) x * fderiv ℝ H (X x, P x) (std a, 0) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e6]
    linarith

/-! ## 5. The covector on the plane -/

/-- **The root.** Near `q` there is a smooth `c` with `c(q) = 0` such that the covector `μ + c ν` is null. -/
theorem exists_root {U : Set (Pt 4)} {g : Pt 4 → Mat4} {q : Pt 4} {μ ν : Vec4} (hU : IsOpen U) (hq : q ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (hd : ∀ x ∈ U, (g x).det ≠ 0) (hs : ∀ x ∈ U, (g x).IsSymm) (h1 : ip (g q)⁻¹ μ μ = 0) (h2 : ip (g q)⁻¹ ν μ = 1) :
    ∃ (V : Set (Pt 4)) (c : Pt 4 → ℝ), IsOpen V ∧ q ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ c V ∧ c q = 0 ∧
      ∀ x ∈ V, ip (g x)⁻¹ (μ + c x • ν) (μ + c x • ν) = 0 := by
  have hgi := contDiffOn_inv hg hd
  have hc : ∀ v w : Vec4, ContDiffOn ℝ ∞ (fun x => ip (g x)⁻¹ v w) U := fun v w =>
    contDiffOn_ip hgi contDiffOn_const contDiffOn_const
  let a : Pt 4 → ℝ := fun x => ip (g x)⁻¹ μ μ
  let b : Pt 4 → ℝ := fun x => ip (g x)⁻¹ ν μ
  let d : Pt 4 → ℝ := fun x => ip (g x)⁻¹ ν ν
  let D : Pt 4 → ℝ := fun x => b x ^ 2 - a x * d x
  have hDs : ContDiffOn ℝ ∞ D U := ((hc ν μ).pow 2).sub ((hc μ μ).mul (hc ν ν))
  have hbs : ContDiffOn ℝ ∞ b U := hc ν μ
  let V : Set (Pt 4) := (U ∩ b ⁻¹' Ioi 0) ∩ (U ∩ D ⁻¹' Ioi 0)
  have hVU : V ⊆ U := fun x hx => hx.1.1
  have hbq : b q = 1 := h2
  have haq : a q = 0 := h1
  have hpos : ∀ x ∈ V, 0 < b x + √(D x) := fun x hx => add_pos hx.1.2 (Real.sqrt_pos.2 hx.2.2)
  refine ⟨V, fun x => -a x / (b x + √(D x)),
    (hbs.continuousOn.isOpen_inter_preimage hU isOpen_Ioi).inter (hDs.continuousOn.isOpen_inter_preimage hU isOpen_Ioi),
    ⟨⟨hq, by simp [hbq]⟩, hq, by simp [D, hbq, haq]⟩, hVU, ?_, by simp [haq], fun x hx => ?_⟩
  · exact ((hc μ μ).mono hVU).neg.div ((hbs.mono hVU).add ((hDs.mono hVU).sqrt fun x hx => (ne_of_gt hx.2.2)))
      fun x hx => (hpos x hx).ne'
  · have hsy := ip_comm (inv_isSymm (hs x (hVU hx))) μ ν
    have hp := (hpos x hx).ne'
    have hsq : √(D x) ^ 2 = b x ^ 2 - a x * d x := Real.sq_sqrt (le_of_lt hx.2.2)
    rw [ip_add_left, ip_add_right, ip_add_right, ip_smul_left, ip_smul_left, ip_smul_right, ip_smul_right, hsy]
    change a x + -a x / (b x + √(D x)) * b x + (-a x / (b x + √(D x)) * b x
      + -a x / (b x + √(D x)) * (-a x / (b x + √(D x)) * d x)) = 0
    field_simp
    linear_combination a x * hsq

/-! ## 6. The Hamiltonian of the metric -/

/-- `H(x,p) = ½ g^{ab}(x) p_a p_b`. -/
def Ham (g : Pt 4 → Mat4) (z : Pt 4 × Pt 4) : ℝ := 1 / 2 * ip (g z.1)⁻¹ z.2 z.2

lemma Ham_smooth {U : Set (Pt 4)} {g : Pt 4 → Mat4} (hg : ContDiffOn ℝ ∞ g U) (hd : ∀ x ∈ U, (g x).det ≠ 0) :
    ContDiffOn ℝ ∞ (Ham g) (Prod.fst ⁻¹' U) :=
  contDiffOn_const.mul (contDiffOn_ip ((contDiffOn_inv hg hd).comp contDiffOn_fst fun _ h => h) contDiffOn_snd contDiffOn_snd)

/-- `∂H/∂p_a = g^{ab} p_b`. -/
lemma Ham_dp {g : Pt 4 → Mat4} {z : Pt 4 × Pt 4} (h : DifferentiableAt ℝ (Ham g) z) (hs : (g z.1).IsSymm) (a : Fin 4) :
    fderiv ℝ (Ham g) z (0, std a) = ((g z.1)⁻¹ *ᵥ z.2) a := by
  have h1 : HasDerivAt (fun s : ℝ => z + s • ((0, std a) : Pt 4 × Pt 4)) (0, std a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, std a) : Pt 4 × Pt 4)).const_add z
  have h2 : HasDerivAt (fun s : ℝ => Ham g (z + s • ((0, std a) : Pt 4 × Pt 4))) (fderiv ℝ (Ham g) z (0, std a)) 0 := by
    have h3 : HasFDerivAt (Ham g) (fderiv ℝ (Ham g) z) (z + (0 : ℝ) • ((0, std a) : Pt 4 × Pt 4)) := by
      rw [zero_smul, add_zero]; exact h.hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℝ) h1
  have hsy := ip_comm (inv_isSymm hs)
  have h4 : (fun s : ℝ => Ham g (z + s • ((0, std a) : Pt 4 × Pt 4))) = fun s : ℝ => 1 / 2 * ip (g z.1)⁻¹ z.2 z.2
      + s * ip (g z.1)⁻¹ (std a) z.2 + s ^ 2 * (1 / 2 * ip (g z.1)⁻¹ (std a) (std a)) := by
    funext s
    simp only [Ham, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, ip_add_left, ip_add_right,
      ip_smul_left, ip_smul_right, hsy z.2 (std a)]
    ring
  have h5 : HasDerivAt (fun s : ℝ => 1 / 2 * ip (g z.1)⁻¹ z.2 z.2
      + s * ip (g z.1)⁻¹ (std a) z.2 + s ^ 2 * (1 / 2 * ip (g z.1)⁻¹ (std a) (std a))) (ip (g z.1)⁻¹ (std a) z.2) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (ip (g z.1)⁻¹ (std a) z.2)).const_add (1 / 2 * ip (g z.1)⁻¹ z.2 z.2)).fun_add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (1 / 2 * ip (g z.1)⁻¹ (std a) (std a)))
    simpa using this
  rw [h4] at h2
  rw [h2.unique h5, ip, std, single_one_dotProduct]

/-! ## 7. The coordinates -/

/-- **Null geodesics from a plane.** `E` is a frame at `q` with `(E^T g E)_{0a} = -δ_{a1}`. There are smooth maps `X` and `P` near `0`
such that `∂_0X = g⁻¹P`, `P_a ∂_bX^a = -δ_{b1}`, `X(0) = q`, and the derivative of `X` at `0` is `E`. -/
theorem exists_null_map {U : Set (Pt 4)} {g : Pt 4 → Mat4} {q : Pt 4} {E : Mat4} (hU : IsOpen U) (hq : q ∈ U)
    (hg : ContDiffOn ℝ ∞ g U) (hd : ∀ x ∈ U, (g x).det ≠ 0) (hs : ∀ x ∈ U, (g x).IsSymm) (hE : E.det ≠ 0)
    (hEn : NullG (Eᵀ * g q * E)) :
    ∃ (r : ℝ) (X P : Pt 4 → Pt 4), 0 < r ∧ ContDiffOn ℝ ∞ X (Metric.ball 0 r) ∧ X 0 = q ∧ dM X 0 = E ∧
      ∀ x ∈ Metric.ball (0 : Pt 4) r, X x ∈ U ∧ (∀ a, pd std 0 (fun y => X y a) x = ((g (X x))⁻¹ *ᵥ P x) a) ∧
        ∀ b, ∑ a, P x a * pd std b (fun y => X y a) x = if b = 1 then -1 else 0 := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hu : IsUnit (g q).det := isUnit_iff_ne_zero.2 (hd q hq)
  -- the covectors `μ`, `ν`
  let μ : Vec4 := g q *ᵥ fun c => E c 0
  let ν : Vec4 := fun c => E⁻¹ 0 c
  have hμE : ∀ b, ∑ c, μ c * E c b = if b = 1 then -1 else 0 := fun b => by
    rw [← hEn b, pull_entry, ip_comm (hs q hq), ip, dotProduct_comm]
    rfl
  have hνE : ∀ b, ∑ c, ν c * E c b = if b = 0 then 1 else 0 := fun b => by
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul E (isUnit_iff_ne_zero.2 hE)) 0) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [h1]
    simp only [eq_comm]
  have hiμ : (g q)⁻¹ *ᵥ μ = fun c => E c 0 := inv_mulVec_mulVec hu _
  have hμμ : ip (g q)⁻¹ μ μ = 0 := by rw [ip, hiμ]; exact (hμE 0).trans (by simp)
  have hνμ : ip (g q)⁻¹ ν μ = 1 := by rw [ip, hiμ]; exact (hνE 0).trans (by simp)
  obtain ⟨V, c, hV, hqV, hVU, hc, hcq, hnull⟩ := exists_root hU hq hg hd hs hμμ hνμ
  -- the plane
  let A : Pt 4 →L[ℝ] Pt 4 := ∑ i : Fin 3, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ).smulRight
    (fun c => E c i.succ : Pt 4)
  have hA : ∀ x, A x = ∑ i : Fin 3, x i.succ • (fun c => E c i.succ : Pt 4) := fun x => by
    simp [A, _root_.sum_apply]
  have hAu : ∀ x s, A (Function.update x 0 s) = A x := fun x s => by
    rw [hA, hA]
    exact Finset.sum_congr rfl fun i _ => by rw [Function.update_of_ne (Fin.succ_ne_zero i)]
  have hAs : ∀ b, b ≠ 0 → A (std b) = fun c => E c b := fun b hb => by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hb
    rw [hA, Finset.sum_eq_single j]
    · simp [std]
    · intro i _ hij
      have : (std j.succ) i.succ = 0 := by
        simp [std, hij]
      rw [this, zero_smul]
    · intro h; exact absurd (Finset.mem_univ j) h
  let Y : Pt 4 → Pt 4 := fun x => q + A x
  have hY : ContDiff ℝ ∞ Y := contDiff_const.add A.contDiff
  have hY0 : Y 0 = q := by simp [Y]
  let ζ : Pt 4 → Pt 4 × Pt 4 := fun x => (Y x, μ + c (Y x) • ν)
  have hS : IsOpen (Y ⁻¹' V) := hV.preimage hY.continuous
  have hS0 : (0 : Pt 4) ∈ Y ⁻¹' V := by rw [mem_preimage, hY0]; exact hqV
  have hcY : ContDiffOn ℝ ∞ (fun x => c (Y x)) (Y ⁻¹' V) := hc.comp hY.contDiffOn fun _ h => h
  have hζ : ContDiffOn ℝ ∞ ζ (Y ⁻¹' V) := hY.contDiffOn.prodMk (contDiffOn_const.add (hcY.smul contDiffOn_const))
  -- the flow of Hamilton's equations
  have hW : IsOpen (Prod.fst ⁻¹' U : Set (Pt 4 × Pt 4)) := hU.preimage continuous_fst
  have hHs := Ham_smooth hg hd
  have hHf : ∀ v, ContDiffOn ℝ ∞ (fun z => fderiv ℝ (Ham g) z v) (Prod.fst ⁻¹' U) := fun v =>
    (hHs.fderiv_of_isOpen hW (m := ∞) (by exact le_rfl)).clm_apply contDiffOn_const
  let f : Pt 4 × Pt 4 → Pt 4 × Pt 4 := fun z =>
    (fun a => fderiv ℝ (Ham g) z (0, std a), fun a => -fderiv ℝ (Ham g) z (std a, 0))
  have hf : ContDiffOn ℝ ∞ f (Prod.fst ⁻¹' U) :=
    (contDiffOn_pi.2 fun a => hHf _).prodMk (contDiffOn_pi.2 fun a => (hHf _).neg)
  obtain ⟨r, Z, hr, hrS, hZ, hZ1⟩ := exists_section_flow hW hf hS hS0 hζ
    (show (ζ 0).1 ∈ U by change Y 0 ∈ U; rw [hY0]; exact hq) (fun x s => by simp only [ζ, Y, hAu])
  have hO : IsOpen (Metric.ball (0 : Pt 4) r) := Metric.isOpen_ball
  let X : Pt 4 → Pt 4 := fun x => (Z x).1
  let P : Pt 4 → Pt 4 := fun x => (Z x).2
  have hX : ContDiffOn ℝ ∞ X (Metric.ball 0 r) := contDiff_fst.comp_contDiffOn hZ
  have hP : ContDiffOn ℝ ∞ P (Metric.ball 0 r) := contDiff_snd.comp_contDiffOn hZ
  have hZd : ∀ x ∈ Metric.ball (0 : Pt 4) r, DifferentiableAt ℝ Z x := fun x hx => (hZ.contDiffAt (hO.mem_nhds hx)).differentiableAt hn
  have pX : ∀ x ∈ Metric.ball (0 : Pt 4) r, ∀ b a, pd std b (fun y => X y a) x = (fderiv ℝ Z x (std b)).1 a := fun x hx b a => by
    change fderiv ℝ (fun y => X y a) x (std b) = _
    rw [(hasFDerivAt_pi'.1 (hZd x hx).hasFDerivAt.fst a).fderiv]
    rfl
  have pP : ∀ x ∈ Metric.ball (0 : Pt 4) r, ∀ b a, pd std b (fun y => P y a) x = (fderiv ℝ Z x (std b)).2 a := fun x hx b a => by
    change fderiv ℝ (fun y => P y a) x (std b) = _
    rw [(hasFDerivAt_pi'.1 (hZd x hx).hasFDerivAt.snd a).fderiv]
    rfl
  have hXU : ∀ x ∈ Metric.ball (0 : Pt 4) r, X x ∈ U := fun x hx => (hZ1 x hx).1
  have hHd : ∀ x ∈ Metric.ball (0 : Pt 4) r, DifferentiableAt ℝ (Ham g) (X x, P x) := fun x hx =>
    (hHs.contDiffAt (hW.mem_nhds (hXU x hx))).differentiableAt hn
  have hHp : ∀ x ∈ Metric.ball (0 : Pt 4) r, ∀ a, fderiv ℝ (Ham g) (X x, P x) (0, std a) = ((g (X x))⁻¹ *ᵥ P x) a := fun x hx a =>
    Ham_dp (hHd x hx) (hs _ (hXU x hx)) a
  have h1 : ∀ x ∈ Metric.ball (0 : Pt 4) r, ∀ a, pd std 0 (fun y => X y a) x = fderiv ℝ (Ham g) (X x, P x) (0, std a) :=
    fun x hx a => by rw [pX x hx, (hZ1 x hx).2.1]
  have h2 : ∀ x ∈ Metric.ball (0 : Pt 4) r, ∀ a, pd std 0 (fun y => P y a) x = -fderiv ℝ (Ham g) (X x, P x) (std a, 0) :=
    fun x hx a => by rw [pP x hx, (hZ1 x hx).2.1]
  -- the values on the plane
  have hplane : ∀ x ∈ Metric.ball (0 : Pt 4) r, x 0 = 0 → X x = Y x ∧ P x = μ + c (Y x) • ν ∧
      ∀ b, b ≠ 0 → ∀ a, pd std b (fun y => X y a) x = E a b := fun x hx h => by
    obtain ⟨e1, e2⟩ := (hZ1 x hx).2.2 h
    refine ⟨congrArg Prod.fst e1, congrArg Prod.snd e1, fun b hb a => ?_⟩
    rw [pX x hx, e2 b hb]
    have h3 : HasFDerivAt ζ (fderiv ℝ ζ x) x := ((hζ.contDiffAt (hS.mem_nhds (hrS hx))).differentiableAt hn).hasFDerivAt
    have h4 : HasFDerivAt Y A x := A.hasFDerivAt.const_add q
    have h5 := h3.fst.unique h4
    have h6 := DFunLike.congr_fun h5 (std b)
    rw [hAs b hb] at h6
    exact congrFun h6 a
  have hham := fun x hx b => hamilton hX hP hHd h1 h2
    (fun x hx => by
      rw [Finset.sum_congr rfl fun a _ => by rw [hHp x hx a]]
      change _ = 2 * (1 / 2 * ip (g (X x))⁻¹ (P x) (P x))
      rw [ip, dotProduct]; ring)
    (fun x hx h => by
      obtain ⟨e1, e2, -⟩ := hplane x hx h
      rw [e1, e2, Ham, hnull (Y x) (hrS hx), mul_zero]) (x := x) hx b
  have h00 : (0 : Pt 4) ∈ Metric.ball (0 : Pt 4) r := Metric.mem_ball_self hr
  obtain ⟨z1, z2, z3⟩ := hplane 0 h00 rfl
  rw [hY0, hcq, zero_smul, add_zero] at z2
  refine ⟨r, X, P, hr, hX, z1.trans hY0, ?_, fun x hx => ⟨hXU x hx, fun a => by rw [h1 x hx, hHp x hx], fun b => ?_⟩⟩
  · ext a b
    change pd std b (fun y => X y a) 0 = E a b
    by_cases hb : b = 0
    · rw [hb, h1 0 h00, hHp 0 h00, z1.trans hY0, z2, hiμ]
    · exact z3 b hb a
  · have hx' := update_mem hx 0 (s := 0) (by simpa using hr)
    obtain ⟨e1, e2, e3⟩ := hplane _ hx' (Function.update_self _ _ _)
    by_cases hb : b = 0
    · -- `p_a ∂_0X^a = 2H = 0`; use the value on the plane
      rw [hham x hx b, hb]
      rw [Finset.sum_congr rfl fun a _ => by rw [h1 _ hx' a, hHp _ hx' a]]
      have h7 := hnull _ (hrS hx')
      rw [e1, e2]
      simpa [ip, dotProduct] using h7
    · rw [hham x hx b, e2]
      rw [Finset.sum_congr rfl fun a _ => by rw [e3 b hb a]]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hμE, hνE, ite_eq_right hb, mul_zero, add_zero]

/-- **P5b. Null coordinates near a point**, with the direction of `∂_0` adapted to `v` and `ℓ`. -/
theorem nullCoord : NullCoord := by
  intro U g q v ℓ hU hq hg hs hL hv hℓ
  obtain ⟨E, hE, hEn, hEℓ, hEv⟩ := null_frame hL hv ℓ
  let U₁ : Set (Pt 4) := U ∩ (fun x => (g x).det) ⁻¹' {0}ᶜ
  have hU₁ : IsOpen U₁ := (contDiffOn_det hg).continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  have hq₁ : q ∈ U₁ := ⟨hq, hL.isUnit_det.ne_zero⟩
  obtain ⟨r, X, P, hr, hX, hX0, hdX, h⟩ := exists_null_map hU₁ hq₁ (hg.mono inter_subset_left) (fun x hx => hx.2)
    (fun x hx => hs x hx.1) hE hEn
  have h00 : (0 : Pt 4) ∈ Metric.ball (0 : Pt 4) r := Metric.mem_ball_self hr
  obtain ⟨A, B, Φ, hC, hA, hB, h0A⟩ := exists_chart Metric.isOpen_ball hU₁ hX h00 (by rw [hdX]; exact hE) (by rw [hX0]; exact hq₁)
  have hΦ : Φ q = 0 := by rw [← hX0]; exact hC.left_inv 0 h0A
  have hcol : dM X (Φ q) *ᵥ Pi.single 0 1 = fun c => E c 0 := by
    rw [hΦ, hdX, Matrix.mulVec_single_one]; rfl
  refine ⟨A, B, X, Φ, hC, hB.trans inter_subset_left, by rw [← hX0]; exact hC.maps 0 h0A, fun x hx b => ?_, ?_, ?_⟩
  · obtain ⟨k1, k2, k3⟩ := h x (hA hx)
    have hu : IsUnit (g (X x)).det := isUnit_iff_ne_zero.2 k1.2
    have e1 : (fun a => dM X x a 0) = (g (X x))⁻¹ *ᵥ P x := funext fun a => k2 a
    rw [pullG, pull_entry, e1, ip_comm (hs _ k1.1), ip, mulVec_inv_mulVec hu, dotProduct_comm, ← k3 b]
    rfl
  · rw [hcol, hEℓ]; exact hℓ
  · rw [hcol, hEℓ, hEv]; linarith

/-- The package in the form of `RadShockStatement.lean`. -/
theorem nullCoord_of_smoothFlow : SmoothFlow → NullCoord := fun _ => nullCoord

end RadShock
end Flexibility

#print axioms Flexibility.RadShock.nullCoord
