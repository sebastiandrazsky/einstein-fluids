import Flex.Patch

/-!
# Locality of one step: one term in one patch, for a finite family of states

Files `Local*.lean`: Theorem E of the paper (locality, loss of determinism).

The step of `patch_step` (E4) is given by formulas in terms of the state and of the discrete data: the coefficients
`α, γ` of the loop, the phase `ℓ` and the frequency `lam`. Here these formulas are part of the statement
(`PatchForm`), and all large frequencies are allowed. So one frequency serves for finitely many states, and the new
states coincide on every open set `V` on which the old ones do (`patch_family`).

The proofs of `current_osc_form` and `patch_step_form` are those of `current_osc` and `patch_step` in `Patch.lean`;
only the statements say more.
-/

open Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Loc

variable {m : ℕ} (P : Fin 4 → Pt m)

theorem E2b_deriv {S : Set (Pt m)} {W W₁ : Pt m × ℝ → ℝ} (hW : Profile S W)
    (h₁ : ∀ x θ, HasDerivAt (fun s => W (x, s)) (W₁ (x, θ)) θ) : Profile S W₁ := by
  have h2 : W₁ = fun z => fderiv ℝ W z ((0 : Pt m), (1 : ℝ)) := by
    funext z
    obtain ⟨x, θ⟩ := z
    have h3 : HasFDerivAt W (fderiv ℝ W (x, θ)) (x, θ) :=
      ((hW.smooth.differentiable (by simp)).differentiableAt).hasFDerivAt
    have h4 : HasDerivAt (fun s : ℝ => ((x, s) : Pt m × ℝ)) ((0 : Pt m), (1 : ℝ)) θ :=
      (hasDerivAt_const θ x).prodMk (hasDerivAt_id θ)
    exact (h₁ x θ).unique (h3.comp_hasDerivAt θ h4)
  refine ⟨?_, fun x θ => ?_, fun x hx θ => ?_⟩
  · rw [h2]
    exact (hW.smooth.fderiv_right (m := ∞) (by exact le_rfl)).clm_apply contDiff_const
  · have h3 : HasDerivAt (fun s => W (x, s + 1)) (W₁ (x, θ + 1)) θ := (h₁ x (θ + 1)).comp_add_const θ 1
    have h4 : (fun s => W (x, s + 1)) = fun s => W (x, s) := funext fun s => hW.periodic x s
    rw [h4] at h3
    exact h3.unique (h₁ x θ)
  · have h3 : (fun s => W (x, s)) = fun _ => 0 := funext fun s => hW.off x hx s
    have h4 := h₁ x θ
    rw [h3] at h4
    exact h4.unique (hasDerivAt_const θ 0)

/-- `|det g|^{-1/2}` is uniformly continuous near the values of `g` on a compact set. -/
theorem E2b_near {S : Set (Pt m)} (hS : IsCompact S) {g : Pt m → Mat4} (hg : ContinuousOn g S)
    (hd : ∀ x ∈ S, (g x).det ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ S, ∀ A : Mat4, MLe (A - g x) δ → |(√|A.det|)⁻¹ - (√|(g x).det|)⁻¹| ≤ ε := by
  have h1 : IsCompact (g '' S) := hS.image_of_continuousOn hg
  have h2 : ∀ A ∈ g '' S, ContinuousAt (fun A : Mat4 => (√|A.det|)⁻¹) A := by
    rintro _ ⟨x, hx, rfl⟩
    have h3 : ContinuousAt (fun A : Mat4 => A.det) (g x) := (continuous_id.matrix_det).continuousAt
    exact (Real.continuous_sqrt.continuousAt.comp h3.abs).inv₀
      (Real.sqrt_pos.2 (abs_pos.2 (hd x hx))).ne'
  have h3 := h1.uniformContinuousAt_of_continuousAt _ h2 (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, h4, h5⟩ := Metric.mem_uniformity_dist.1 h3
  refine ⟨δ / 2, by positivity, fun x hx A hA => ?_⟩
  have h6 : dist (g x) A < δ := by
    rw [dist_comm, dist_eq_norm]
    exact ((mLe_iff (by positivity)).1 hA).trans_lt (by linarith)
  have h7 := h5 h6 (Set.mem_image_of_mem g hx)
  rw [← Real.dist_eq, dist_comm]; exact le_of_lt h7

/-- The algebra of the estimate at one point. -/
theorem E2b_alg {r r' j D D₀ Q R ε d : ℝ} (hr : r ≠ 0) (hQ : |r * j + D₀| ≤ Q) (hR : |r⁻¹| ≤ R)
    (hε : |r'⁻¹ - r⁻¹| ≤ ε) (hε1 : ε ≤ 1) (hd : |D - D₀| ≤ d) :
    |r'⁻¹ * (r * j + D) - (j + r⁻¹ * D₀)| ≤ ε * Q + (R + 1) * d := by
  have h1 : r'⁻¹ * (r * j + D) - (j + r⁻¹ * D₀)
      = (r'⁻¹ - r⁻¹) * (r * j + D₀) + r'⁻¹ * (D - D₀) := by
    have : r⁻¹ * (r * j) = j := by field_simp
    linear_combination this
  have h2 : |r'⁻¹| ≤ R + 1 := by
    have h3 : r'⁻¹ = (r'⁻¹ - r⁻¹) + r⁻¹ := by ring
    rw [h3]
    exact (abs_add_le _ _).trans (by linarith)
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hε hQ (abs_nonneg _) ((abs_nonneg _).trans hε))
    (mul_le_mul h2 hd (abs_nonneg _) ((abs_nonneg _).trans h2))

/-- The divergence of `β = λ⁻¹ (y l - l y)` up to `8 L B / λ`. -/
theorem E2b_div {k l : Vec4} (hl : k ⬝ᵥ l = 1) {dy : Fin 4 → Fin 4 → ℝ} {Y₁ : Fin 4 → ℝ} {B L lam : ℝ}
    (hL : VLe l L) (hlam : 0 < lam) (h : ∀ a b, |dy a b - lam * k b * Y₁ a| ≤ B) (a : Fin 4) :
    |∑ b, lam⁻¹ * (l b * dy a b - l a * dy b b) - (Y₁ a - l a * ∑ c, k c * Y₁ c)| ≤ 8 * L * B * lam⁻¹ := by
  have h1 : ∑ b, lam⁻¹ * (l b * dy a b - l a * dy b b) - (Y₁ a - l a * ∑ c, k c * Y₁ c)
      = lam⁻¹ * ∑ b, (l b * (dy a b - lam * k b * Y₁ a) - l a * (dy b b - lam * k b * Y₁ b)) := by
    have h2 : Y₁ a = lam⁻¹ * ∑ b, l b * (lam * k b * Y₁ a) := by
      have h3 : ∑ b, l b * (lam * k b * Y₁ a) = lam * Y₁ a * (k ⬝ᵥ l) := by
        simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [h3, hl]; field_simp
    have h4 : l a * ∑ c, k c * Y₁ c = lam⁻¹ * ∑ b, l a * (lam * k b * Y₁ b) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by field_simp
    rw [h4]
    nth_rewrite 1 [h2]
    rw [← Finset.mul_sum, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have h5 : ∀ b, |l b * (dy a b - lam * k b * Y₁ a) - l a * (dy b b - lam * k b * Y₁ b)| ≤ 2 * L * B := fun b => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h6 := mul_le_mul (hL b) (h a b) (abs_nonneg _) hL0
    have h7 := mul_le_mul (hL a) (h b b) (abs_nonneg _) hL0
    linarith
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hlam), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 hlam).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ => h5 b).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; linarith

/-- `current_osc` (E2b) with the formula of the potential `β`. -/
theorem current_osc_form {Ω S : Set (Pt m)} (_hΩ : IsOpen Ω) (hS : IsCompact S) (hSΩ : S ⊆ Ω) {g : Pt m → Mat4}
    {J : Pt m → Vec4} (hg : ContDiffOn ℝ ∞ g Ω) (hJ : ContDiffOn ℝ ∞ J Ω) (hlor : ∀ x ∈ Ω, IsLorentzian (g x))
    (ℓ : Pt m →L[ℝ] ℝ) {l : Vec4} (hl : kvec P ℓ ⬝ᵥ l = 1) {Y Y₁ : Fin 4 → Pt m × ℝ → ℝ}
    (hY : ∀ a, Profile S (Y a)) (h₁ : ∀ a x θ, HasDerivAt (fun s => Y a (x, s)) (Y₁ a (x, θ)) θ)
    {η : ℝ} (hη : 0 < η) :
    ∃ Λ δ : ℝ, 1 ≤ Λ ∧ 0 < δ ∧ ∀ lam, Λ ≤ lam → ∀ g' : Pt m → Mat4, ContDiffOn ℝ ∞ g' Ω →
      (∀ x ∈ Ω, IsLorentzian (g' x)) → (∀ x, x ∉ S → g' x = g x) → (∀ x ∈ Ω, MLe (g' x - g x) δ) →
      ∃ (J' : Pt m → Vec4) (β : Pt m → Mat4), ContDiffOn ℝ ∞ J' Ω ∧ (∀ x, x ∉ S → J' x = J x) ∧ ContDiff ℝ ∞ β ∧
        (∀ x a b, β x a b = -β x b a) ∧ (∀ x, x ∉ S → β x = 0) ∧ (∀ x, MLe (β x) η) ∧
        (∀ x ∈ Ω, ∀ a, dens g' J' x a = dens g J x a + ∑ b, pd P b (fun y => β y a b) x) ∧
        (∀ x ∈ Ω, ∀ a, |J' x a - (J x a + (√|(g x).det|)⁻¹ * (Y₁ a (x, lam * ℓ x)
          - l a * ∑ c, kvec P ℓ c * Y₁ c (x, lam * ℓ x)))| ≤ η) ∧
        β = fun x => Matrix.of fun a b => lam⁻¹ * (l b * Y a (x, lam * ℓ x) - l a * Y b (x, lam * ℓ x)) := by
  classical
  set k := kvec P ℓ with hk
  have hdet : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (hlor x hx).isUnit_det.ne_zero
  have hY₁ : ∀ a, Profile S (Y₁ a) := fun a => E2b_deriv (hY a) (h₁ a)
  -- the oscillation lemma for `Y`
  have hosc : ∀ a, ∃ B, 0 ≤ B ∧ ∀ lam : ℝ, 1 ≤ lam → ContDiff ℝ ∞ (fun y => Y a (y, lam * ℓ y)) ∧ ∀ x,
      |Y a (x, lam * ℓ x)| ≤ B ∧
      ∀ b, |pd P b (fun y => Y a (y, lam * ℓ y)) x - lam * k b * Y₁ a (x, lam * ℓ x)| ≤ B := fun a => by
    have h2 : ∀ x θ, HasDerivAt (fun s => Y₁ a (x, s)) (deriv (fun s => Y₁ a (x, s)) θ) θ := fun x θ => by
      have h3 : ContDiff ℝ ∞ (fun s : ℝ => Y₁ a (x, s)) := (hY₁ a).smooth.comp (contDiff_const.prodMk contDiff_id)
      exact ((h3.differentiable (by simp)).differentiableAt).hasDerivAt
    obtain ⟨B, hB0, hB⟩ := osc_bounds P hS (hY a) (h₁ a) (W₂ := fun z => deriv (fun s => Y₁ a (z.1, s)) z.2) h2 ℓ
    exact ⟨B, hB0, fun lam hlam => ⟨(hB lam hlam).1, fun x => ⟨((hB lam hlam).2 x).1, ((hB lam hlam).2 x).2.1⟩⟩⟩
  choose B₀ hB₀ hosc using hosc
  obtain ⟨B, hB1, hBle⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ a, B₀ a ≤ B :=
    ⟨1 + ∑ a, B₀ a, by have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => hB₀ a; linarith,
      fun a => by have := Finset.single_le_sum (fun a _ => hB₀ a) (Finset.mem_univ a); linarith⟩
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℝ, 1 ≤ L ∧ VLe l L :=
    ⟨1 + ‖l‖, by have := norm_nonneg l; linarith, fun a => by have := norm_le_pi_norm l a; rw [Real.norm_eq_abs] at this; linarith⟩
  -- the ideal divergence is bounded
  have hD₀ : ∃ G, 0 ≤ G ∧ ∀ a z, |Y₁ a z - l a * ∑ c, k c * Y₁ c z| ≤ G := by
    choose G hG0 hG using fun a => (hY₁ a).bounded hS
    refine ⟨∑ a, (G a + |l a| * ∑ c, |k c| * G c), Finset.sum_nonneg fun a _ => by
      have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => mul_nonneg (abs_nonneg (k c)) (hG0 c)
      have := hG0 a; positivity, fun a z => ?_⟩
    have h2 : |Y₁ a z - l a * ∑ c, k c * Y₁ c z| ≤ G a + |l a| * ∑ c, |k c| * G c := by
      refine (abs_sub _ _).trans (add_le_add (hG a z) ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)) (abs_nonneg _)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hG c z) (abs_nonneg _)
    refine h2.trans (Finset.single_le_sum (f := fun a => G a + |l a| * ∑ c, |k c| * G c) (fun a _ => ?_) (Finset.mem_univ a))
    have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => mul_nonneg (abs_nonneg (k c)) (hG0 c)
    have := hG0 a; positivity
  obtain ⟨G, hG0, hG⟩ := hD₀
  -- bounds on `S`
  have hr0 : ∀ x ∈ Ω, √|(g x).det| ≠ 0 := fun x hx => (Real.sqrt_pos.2 (abs_pos.2 (hdet x hx))).ne'
  obtain ⟨R, hR1, hR⟩ := exists_bound hS (((contDiffOn_sqrtDet hg hdet).continuousOn.mono hSΩ).inv₀
    fun x hx => hr0 x (hSΩ hx))
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q, ∀ x ∈ S, ∀ a, |√|(g x).det| * J x a| ≤ Q := by
    choose q _ hq using fun a => exists_bound hS ((contDiffOn_dens hg hJ hdet a).continuousOn.mono hSΩ)
    exact ⟨∑ a, |q a|, fun x hx a => ((hq a x hx).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun a => |q a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a))⟩
  obtain ⟨Q, hQ1, hQ⟩ : ∃ Q : ℝ, 1 ≤ Q ∧ Q₀ + G ≤ Q := ⟨max 1 (Q₀ + G), le_max_left _ _, le_max_right _ _⟩
  set ε := min 1 (η / (2 * Q)) with hεd
  have hε0 : 0 < ε := by positivity
  have hεQ : ε * Q ≤ η / 2 := by
    have h2 : ε ≤ η / (2 * Q) := min_le_right _ _
    calc ε * Q ≤ η / (2 * Q) * Q := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = η / 2 := by have : Q ≠ 0 := by positivity
                      field_simp
  obtain ⟨δ, hδ, hnear⟩ := E2b_near hS (hg.continuousOn.mono hSΩ) (fun x hx => hdet x (hSΩ hx)) hε0
  refine ⟨1 + 16 * (R + 1) * L * B / η, δ, by have : 0 ≤ 16 * (R + 1) * L * B / η := by positivity
                                              linarith, hδ, ?_⟩
  intro lam hlam g' hg' hlor' hoff hclose
  have hlam1 : 1 ≤ lam := le_trans (by have : 0 ≤ 16 * (R + 1) * L * B / η := by positivity
                                       linarith) hlam
  have hlam0 : 0 < lam := by linarith
  have hsmall : 16 * (R + 1) * L * B * lam⁻¹ ≤ η := by
    have h2 : 16 * (R + 1) * L * B / η ≤ lam := by linarith
    rw [div_le_iff₀ hη] at h2
    rw [← div_eq_mul_inv, div_le_iff₀ hlam0]; linarith
  have hdet' : ∀ x ∈ Ω, (g' x).det ≠ 0 := fun x hx => (hlor' x hx).isUnit_det.ne_zero
  have hr0' : ∀ x ∈ Ω, √|(g' x).det| ≠ 0 := fun x hx => (Real.sqrt_pos.2 (abs_pos.2 (hdet' x hx))).ne'
  -- the potential
  let y : Fin 4 → Pt m → ℝ := fun a x => Y a (x, lam * ℓ x)
  have hy : ∀ a, ContDiff ℝ ∞ (y a) := fun a => (hosc a lam hlam1).1
  have hyd : ∀ a x, DifferentiableAt ℝ (y a) x := fun a x => ((hy a).differentiable (by simp)).differentiableAt
  let β : Pt m → Mat4 := fun x => Matrix.of fun a b => lam⁻¹ * (l b * y a x - l a * y b x)
  have hβe : ∀ x a b, β x a b = lam⁻¹ * (l b * y a x - l a * y b x) := fun x a b => rfl
  have hβs : ContDiff ℝ ∞ β := contDiffOn_univ.1 (contDiffOn_mat.2 fun a b => contDiffOn_univ.2
    (contDiff_const.mul ((contDiff_const.mul (hy a)).sub (contDiff_const.mul (hy b)))))
  have hβ0 : ∀ x, x ∉ S → β x = 0 := fun x hx => by
    ext a b
    rw [hβe]
    show lam⁻¹ * (l b * Y a (x, lam * ℓ x) - l a * Y b (x, lam * ℓ x)) = 0
    rw [(hY a).off x hx, (hY b).off x hx]; ring
  have hβd : ∀ x a b, pd P b (fun z => β z a b) x = lam⁻¹ * (l b * pd P b (y a) x - l a * pd P b (y b) x) :=
    fun x a b => by
      have h2 : (fun z => β z a b) = fun z => lam⁻¹ * (l b * y a z - l a * y b z) := rfl
      have h3 : DifferentiableAt ℝ (fun z => l b * y a z - l a * y b z) x :=
        ((hyd a x).const_mul _).fun_sub ((hyd b x).const_mul _)
      rw [h2, pd_const_mul P _ h3, pd_sub P ((hyd a x).const_mul _) ((hyd b x).const_mul _), pd_const_mul P _ (hyd a x),
        pd_const_mul P _ (hyd b x)]
  let D : Pt m → Fin 4 → ℝ := fun x a => ∑ b, pd P b (fun z => β z a b) x
  have hDs : ∀ a, ContDiff ℝ ∞ (fun x => D x a) := fun a => ContDiff.sum fun b _ =>
    contDiffOn_univ.1 (contDiffOn_pd P isOpen_univ (contDiffOn_entry (contDiffOn_univ.2 hβs) a b) b)
  have hD0 : ∀ x, x ∉ S → ∀ a, D x a = 0 := fun x hx a => by
    refine Finset.sum_eq_zero fun b _ => ?_
    have h2 : (fun z => β z a b) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with z hz
      rw [hβ0 z hz]; rfl
    rw [pd_congr P h2, pd_const]
  -- the current
  let J' : Pt m → Vec4 := fun x a => if x ∈ Ω then (√|(g' x).det|)⁻¹ * (√|(g x).det| * J x a + D x a) else J x a
  have hJ' : ∀ x ∈ Ω, ∀ a, J' x a = (√|(g' x).det|)⁻¹ * (√|(g x).det| * J x a + D x a) := fun x hx a => ite_eq_left hx
  have hJ'0 : ∀ x, x ∉ S → J' x = J x := fun x hx => by
    funext a
    by_cases h2 : x ∈ Ω
    · rw [hJ' x h2, hD0 x hx, hoff x hx, add_zero, ← mul_assoc, inv_mul_cancel₀ (hr0 x h2), one_mul]
    · exact ite_eq_right h2
  refine ⟨J', β, contDiffOn_vec.2 fun a => ?_, hJ'0, hβs, fun x a b => ?_, hβ0, fun x a b => ?_,
    fun x hx a => ?_, fun x hx a => ?_, rfl⟩
  · exact (((contDiffOn_sqrtDet hg' hdet').inv hr0').mul
      ((contDiffOn_dens hg hJ hdet a).add (hDs a).contDiffOn)).congr fun x hx => hJ' x hx a
  · rw [hβe, hβe]; ring
  · rw [hβe, abs_mul, abs_of_pos (inv_pos.2 hlam0)]
    have h2 : ∀ a, |y a x| ≤ B := fun a => ((hosc a lam hlam1).2 x).1.trans (hBle a)
    have h3 : |l b * y a x - l a * y b x| ≤ 2 * L * B := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h6 := mul_le_mul (hL b) (h2 a) (abs_nonneg _) (by linarith)
      have h7 := mul_le_mul (hL a) (h2 b) (abs_nonneg _) (by linarith)
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left h3 (inv_pos.2 hlam0).le) (le_trans ?_ hsmall)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 hlam0).le
    have h8 : 0 ≤ L * B := by positivity
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ R) h8]
  · show √|(g' x).det| * J' x a = √|(g x).det| * J x a + D x a
    rw [hJ' x hx, ← mul_assoc, mul_inv_cancel₀ (hr0' x hx), one_mul]
  · by_cases hxS : x ∈ S
    · rw [hJ' x hx]
      have h2 : |D x a - (Y₁ a (x, lam * ℓ x) - l a * ∑ c, k c * Y₁ c (x, lam * ℓ x))| ≤ 8 * L * B * lam⁻¹ := by
        have h3 := E2b_div (dy := fun a b => pd P b (y a) x) (Y₁ := fun a => Y₁ a (x, lam * ℓ x)) hl hL hlam0
          (fun a b => (((hosc a lam hlam1).2 x).2 b).trans (hBle a)) a
        have h4 : D x a = ∑ b, lam⁻¹ * (l b * pd P b (y a) x - l a * pd P b (y b) x) :=
          Finset.sum_congr rfl fun b _ => hβd x a b
        rw [h4]; exact h3
      have h5 := E2b_alg (j := J x a) (hr0 x hx)
        (((abs_add_le _ _).trans (add_le_add (hQ₀ x hxS a) (hG a (x, lam * ℓ x)))).trans hQ)
        (hR x hxS) (hnear x hxS (g' x) (hclose x hx)) (min_le_left _ _) h2
      refine h5.trans ?_
      have h6 : (R + 1) * (8 * L * B * lam⁻¹) = 16 * (R + 1) * L * B * lam⁻¹ / 2 := by ring
      rw [h6]; linarith
    · rw [hJ'0 x hxS]
      have h2 : ∀ c, Y₁ c (x, lam * ℓ x) = 0 := fun c => (hY₁ c).off x hxS _
      simp only [h2, mul_zero, Finset.sum_const_zero, add_zero, sub_self, abs_zero]
      exact hη.le

/-! ## Profiles of mean zero are unique -/

lemma eq_of_deriv_mean {u v w : ℝ → ℝ} (hu : ∀ θ, HasDerivAt u (w θ) θ) (hv : ∀ θ, HasDerivAt v (w θ) θ)
    (h0 : ∫ θ in (0:ℝ)..1, u θ = 0) (h1 : ∫ θ in (0:ℝ)..1, v θ = 0) (θ : ℝ) : u θ = v θ := by
  have hd : ∀ θ, HasDerivAt (fun s => u s - v s) 0 θ := fun θ => by simpa using (hu θ).fun_sub (hv θ)
  have hc : ∀ s, u s - v s = u 0 - v 0 := fun s =>
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s 0
  have cu : Continuous u := continuous_iff_continuousAt.2 fun s => (hu s).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.2 fun s => (hv s).continuousAt
  have h2 : ∫ θ in (0:ℝ)..1, (u θ - v θ) = 0 := by
    rw [intervalIntegral.integral_sub (cu.intervalIntegrable _ _) (cv.intervalIntegrable _ _), h0, h1, sub_zero]
  rw [intervalIntegral.integral_congr (g := fun _ => u 0 - v 0) fun s _ => hc s] at h2
  have h3 : u 0 - v 0 = 0 := by simpa using h2
  have := hc θ
  linarith

/-- The mean of a profile can be subtracted. -/
lemma profile_normalize {S : Set (Pt m)} {W : Pt m × ℝ → ℝ} (hW : Profile S W) :
    Profile S (fun z => W z - ∫ s in (0:ℝ)..1, W (z.1, s)) ∧
      ∀ x, ∫ θ in (0:ℝ)..1, (W (x, θ) - ∫ s in (0:ℝ)..1, W (x, s)) = 0 := by
  have hM : ContDiffOn ℝ ∞ (fun x : Pt m => ∫ θ in (0:ℝ)..1, W (x, θ)) Set.univ :=
    contDiffOn_integral_param isOpen_univ hW.smooth.contDiffOn
  have hc : ∀ x, Continuous fun s : ℝ => W (x, s) := fun x => hW.smooth.continuous.comp (by fun_prop)
  refine ⟨⟨hW.smooth.sub ((contDiffOn_univ.1 hM).comp contDiff_fst), fun x θ => ?_, fun x hx θ => ?_⟩, fun x => ?_⟩
  · simp only [hW.periodic x θ]
  · simp [hW.off x hx]
  · rw [intervalIntegral.integral_sub ((hc x).intervalIntegrable _ _) intervalIntegrable_const]
    simp

/-- `exists_profiles` (E1) with profiles of mean zero. -/
theorem exists_profiles_mean {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J f : Pt m → Vec4} {b C : Pt m → ℝ}
    (hg : ContDiffOn ℝ ∞ g Ω) (hJ : ContDiffOn ℝ ∞ J Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (hS : IsCompact (tsupport C)) (hSΩ : tsupport C ⊆ Ω)
    (hlor : ∀ x ∈ Ω, IsLorentzian (g x)) {Kf : ℝ → ℝ} {M η c₁ : ℝ} (hM : 1 ≤ M) {α γ : LPar × ℝ → ℝ}
    (hL : LoopCoeffs Kf M η α γ c₁) (hdom : ∀ x ∈ tsupport C, LoopDom M (lpar g J f C x))
    {k : Vec4} (hk : ∀ x ∈ tsupport C, 0 < ip (g x)⁻¹ k k) :
    ∃ (Y : Fin 4 → Pt m × ℝ → ℝ) (H H₁ : Fin 4 → Fin 4 → Pt m × ℝ → ℝ),
      (∀ a, Profile (tsupport C) (Y a)) ∧ (∀ a a', Profile (tsupport C) (H a a')) ∧
      (∀ a x, ∫ θ in (0:ℝ)..1, Y a (x, θ) = 0) ∧ (∀ a a' x, ∫ θ in (0:ℝ)..1, H a a' (x, θ) = 0) ∧
      (∀ a a', H a a' = H a' a) ∧
      (∀ a x θ, HasDerivAt (fun s => Y a (x, s)) (√|(g x).det| * (loopVec α γ g J f C x θ a - J x a)) θ) ∧
      (∀ a a' x θ, HasDerivAt (fun s => H a a' (x, s)) (H₁ a a' (x, θ)) θ) ∧
      ∀ a a' x θ, HasDerivAt (fun s => H₁ a a' (x, s)) (ampH (g x) k (loopX α γ g J f b C x θ) a a') θ := by
  obtain ⟨Y, H, H₁, hY, hH, hs, h1, h2, h3⟩ :=
    exists_profiles hΩ hg hJ hf hb hC hS hSΩ hlor hM hL hdom hk
  refine ⟨fun a z => Y a z - ∫ s in (0:ℝ)..1, Y a (z.1, s), fun a a' z => H a a' z - ∫ s in (0:ℝ)..1, H a a' (z.1, s),
    H₁, fun a => (profile_normalize (hY a)).1, fun a a' => (profile_normalize (hH a a')).1,
    fun a => (profile_normalize (hY a)).2, fun a a' => (profile_normalize (hH a a')).2, fun a a' => ?_,
    fun a x θ => (h1 a x θ).sub_const (∫ s in (0:ℝ)..1, Y a (x, s)),
    fun a a' x θ => (h2 a a' x θ).sub_const (∫ s in (0:ℝ)..1, H a a' (x, s)), h3⟩
  funext z
  simp only [hs a a']

/-- A fixed choice of the dual vector of `exists_dual`. -/
def dualVec (k : Vec4) : Vec4 := by
  classical
  exact if h : ‖k‖ = 1 then (exists_dual h).choose else 0

lemma dualVec_spec {k : Vec4} (hk : ‖k‖ = 1) : VLe (dualVec k) 1 ∧ k ⬝ᵥ dualVec k = 1 := by
  unfold dualVec
  rw [dite_eq_left hk]
  exact (exists_dual hk).choose_spec

/-- **The formulas of one step** with the discrete data `α, γ` (loop), `ℓ` (phase) and `lam` (frequency):
`g' = g + lam⁻² H(x, lam ℓ)`, `√|g'| J' = √|g| J + ∂_b β^{ab}`, `β^{ab} = lam⁻¹ (Y^a l^b - l^a Y^b)(x, lam ℓ)`, where
`Y`, `H` are the periodic primitives of mean zero of `√|g| (Γ - J)` and (twice) of `ampH g k X`. -/
def PatchForm (Ω : Set (Pt m)) (α γ : LPar × ℝ → ℝ) (ℓ : Pt m →L[ℝ] ℝ) (lam : ℝ) (g : Pt m → Mat4)
    (J f : Pt m → Vec4) (b C : Pt m → ℝ) (g' : Pt m → Mat4) (J' : Pt m → Vec4) : Prop :=
  ∃ (Y : Fin 4 → Pt m × ℝ → ℝ) (H H₁ : Fin 4 → Fin 4 → Pt m × ℝ → ℝ),
    (∀ a, Profile (tsupport C) (Y a)) ∧ (∀ a a', Profile (tsupport C) (H a a')) ∧
    (∀ a x, ∫ θ in (0:ℝ)..1, Y a (x, θ) = 0) ∧ (∀ a a' x, ∫ θ in (0:ℝ)..1, H a a' (x, θ) = 0) ∧
    (∀ a x θ, HasDerivAt (fun s => Y a (x, s)) (√|(g x).det| * (loopVec α γ g J f C x θ a - J x a)) θ) ∧
    (∀ a a' x θ, HasDerivAt (fun s => H a a' (x, s)) (H₁ a a' (x, θ)) θ) ∧
    (∀ a a' x θ, HasDerivAt (fun s => H₁ a a' (x, s))
      (ampH (g x) (kvec P ℓ) (loopX α γ g J f b C x θ) a a') θ) ∧
    (g' = fun x => g x + Matrix.of fun a b' => (lam ^ 2)⁻¹ * H a b' (x, lam * ℓ x)) ∧
    ∀ x ∈ Ω, ∀ a, dens g' J' x a = dens g J x a + ∑ c, pd P c (fun y => lam⁻¹ *
      (dualVec (kvec P ℓ) c * Y a (y, lam * ℓ y) - dualVec (kvec P ℓ) a * Y c (y, lam * ℓ y))) x

/-- The estimates of `patch_step` (E4) at the points of the patch. -/
def PatchEst (K : ℝ → ℝ) (η : ℝ) (g : Pt m → Mat4) (J f : Pt m → Vec4) (b C : Pt m → ℝ) (ℓ : Pt m →L[ℝ] ℝ)
    (g' : Pt m → Mat4) (J' : Pt m → Vec4) : Prop :=
  ∀ x ∈ tsupport C, ∀ M₁, 1 ≤ M₁ → Adm M₁ (g x) (J x) (f x) (b x) (C x) →
    StepErr P g J g' J' (b x) (C x • dyad (f x)) x (K M₁ * (|kvec P ℓ ⬝ᵥ J x| + |kvec P ℓ ⬝ᵥ f x|) + η) ∧
    StepSize P g J g' J' x (K M₁ * (|ip (g x) (J x) (f x)| + √(C x)) + η) ∧
    ∀ v, VLe v 1 → |v ⬝ᵥ J' x| ≤
      K M₁ * (|v ⬝ᵥ J x| + |v ⬝ᵥ f x| + |kvec P ℓ ⬝ᵥ J x| + |kvec P ℓ ⬝ᵥ f x|) + η

/-- **E4 with formulas.** `patch_step` for all large frequencies `lam`. The loop `α, γ` depends only on the bound `M`
and on the accuracy `η`. -/
theorem patch_step_form : ∃ K : ℝ → ℝ, IsConst K ∧ ∀ (M η : ℝ), 1 ≤ M → 0 < η → ∃ α γ : LPar × ℝ → ℝ,
    ∀ (Ω : Set (Pt m)) (g : Pt m → Mat4) (J f : Pt m → Vec4)
    (b C : Pt m → ℝ) (ℓ : Pt m →L[ℝ] ℝ), IsOpen Ω → ContDiffOn ℝ ∞ g Ω → ContDiffOn ℝ ∞ J Ω →
    ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ b Ω → ContDiffOn ℝ ∞ C Ω → (∀ x ∈ Ω, IsLorentzian (g x)) →
    IsCompact (tsupport C) → tsupport C ⊆ Ω → (∀ x ∈ tsupport C, Adm M (g x) (J x) (f x) (b x) (C x)) →
    ‖kvec P ℓ‖ = 1 → (∀ x ∈ tsupport C, K M * (|kvec P ℓ ⬝ᵥ J x| + |kvec P ℓ ⬝ᵥ f x|) ≤ 1) →
    ∃ Λ : ℝ, ∀ lam, Λ ≤ lam → ∃ (g' : Pt m → Mat4) (J' : Pt m → Vec4), Move P Ω (tsupport C) η g J g' J' ∧
      PatchForm P Ω α γ ℓ lam g J f b C g' J' ∧
      PatchEst P K η g J f b C ℓ g' J' := by
  obtain ⟨Kf, hKf1, hKf2, hLoop⟩ := exists_loopCoeffs
  obtain ⟨Kc, hKc, hcov⟩ := cov_lower
  -- the size function in terms of the bound of the values
  let A : ℝ → ℝ := fun M => Kf (16 * (max M 1) ^ 3)
  have hA1 : ∀ M, 1 ≤ A M := fun M => hKf2 _
  have hAm : Monotone A := fun M M' h => hKf1 (by have := max_le_max_right 1 h; gcongr)
  let K₁ : ℝ → ℝ := fun M => A M * (A M * (20 * (max M 1) ^ 3) + 2)
  have hK₁A : ∀ M, A M ≤ K₁ M := fun M => by
    have h1 := hA1 M
    have h2 : 0 ≤ A M * (20 * (max M 1) ^ 3) := by positivity
    calc A M = A M * 1 := (mul_one _).symm
      _ ≤ K₁ M := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hK₁ : IsConst K₁ := by
    refine ⟨fun M M' h => ?_, fun M => (hA1 M).trans (hK₁A M)⟩
    have h1 := hAm h
    have h2 := max_le_max_right (1:ℝ) h
    have h3 := hA1 M
    have h4 := hA1 M'
    have h5 : (0:ℝ) ≤ max M 1 := by positivity
    show A M * (A M * (20 * (max M 1) ^ 3) + 2) ≤ A M' * (A M' * (20 * (max M' 1) ^ 3) + 2)
    gcongr
  obtain ⟨Kp, hKp, hpt⟩ := patch_pointwise hK₁
  refine ⟨fun M => Kp M + Kc M, ⟨hKp.1.add hKc.1, fun M => by have := hKp.2 M; have := hKc.2 M; linarith⟩, ?_⟩
  intro M η hM hη
  have hKp0 : ∀ M, 0 < Kp M := fun M => by have := hKp.2 M; linarith
  have hKc0 : ∀ M, 0 < Kc M := fun M => by have := hKc.2 M; linarith
  -- the accuracy `e`
  obtain ⟨e, he0, he1, he2, he3⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ η / 2 ∧ Kp M * e ≤ η / 2 := by
    refine ⟨min 1 (min (η / 2) (η / 2 / Kp M)), ?_, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    · have := hKp0 M; positivity
    · calc Kp M * min 1 (min (η / 2) (η / 2 / Kp M)) ≤ Kp M * (η / 2 / Kp M) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (hKp0 M).le
        _ = η / 2 := by have := (hKp0 M).ne'; field_simp
  have hM3 : (1:ℝ) ≤ 16 * M ^ 3 := by nlinarith [one_le_pow₀ hM (n := 3)]
  obtain ⟨α, γ, c₁, hL⟩ := hLoop (16 * M ^ 3) e hM3 he0
  refine ⟨α, γ, ?_⟩
  intro Ω g J f b C ℓ hΩ hg hJ hf hb hC hlor hS hSΩ hadm hk1 hkap
  set k := kvec P ℓ with hkdef
  set S := tsupport C with hSdef
  obtain ⟨hl1, hl⟩ := dualVec_spec hk1
  set l := dualVec k with hldef
  have hκ0 : ∀ x, 0 ≤ |k ⬝ᵥ J x| + |k ⬝ᵥ f x| := fun x => by positivity
  -- the energy tensor is bounded on `S`
  have hdet : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (hlor x hx).isUnit_det.ne_zero
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn ((contDiffOn_energy P hΩ hg hdet).1.continuousOn.mono hSΩ)
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hT : ∀ x ∈ S, MLe (energy P g x) (max B 0) := fun x hx =>
    (mLe_iff hB0).2 ((hB x hx).trans (le_max_left _ _))
  have hdom : ∀ x ∈ S, LoopDom (16 * M ^ 3) (lpar g J f C x) := fun x hx => (hadm x hx).loopDom hM
  have hk2 : ∀ x ∈ S, 0 < ip (g x)⁻¹ k k := fun x hx => by
    have h := hadm x hx
    have h1 : M⁻¹ ≤ -ip (g x) (J x) (J x) := by
      have h2 := h.room
      have h3 : 0 ≤ C x * ip (g x) (f x) (f x) :=
        mul_nonneg h.c_nonneg ((inv_pos.2 (by linarith : (0:ℝ) < M)).le.trans h.f_sp)
      linarith
    have h4 : Kc M * |k ⬝ᵥ J x| ≤ 1 := by
      refine le_trans ?_ (hkap x hx)
      have h5 := abs_nonneg (k ⬝ᵥ J x)
      have h6 := abs_nonneg (k ⬝ᵥ f x)
      have h7 := (hKp0 M).le
      have h8 := (hKc0 M).le
      nlinarith [mul_nonneg h7 h5, mul_nonneg h7 h6, mul_nonneg h8 h6]
    exact (inv_pos.2 (hKc0 M)).trans_le (hcov M (g x) (J x) k hM h.lor h.g_le h.J_le h1 hk1 h4)
  obtain ⟨Y, H, H₁, hY, hH, hY0, hH0, hHs, hY1, hH1, hH2⟩ := exists_profiles_mean hΩ hg hJ hf hb hC hS hSΩ hlor hM3 hL hdom hk2
  obtain ⟨Λ₂, δ, hΛ₂, hδ, hcur⟩ := current_osc_form P hΩ hS hSΩ hg hJ hlor ℓ hl hY
    (Y₁ := fun a z => √|(g z.1).det| * (loopVec α γ g J f C z.1 z.2 a - J z.1 a)) hY1 he0
  obtain ⟨Λ₁, hΛ₁, hmet⟩ := metric_osc P hΩ hS hSΩ hg hlor ℓ hH hHs hH1
    (H₂ := fun a b' z => ampH (g z.1) k (loopX α γ g J f b C z.1 z.2) a b') hH2
    (η := min e (min δ (e / (16 * (max B 0 + 1))))) (by positivity)
  set e' := min e (min δ (e / (16 * (max B 0 + 1)))) with he'
  have e'1 : e' ≤ e := min_le_left _ _
  have e'2 : e' ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have e'3 : e' ≤ e / (16 * (max B 0 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have e'0 : 0 < e' := by positivity
  refine ⟨max Λ₁ Λ₂, fun lam hlam => ?_⟩
  obtain ⟨m1, m2, m3, m4⟩ := hmet lam ((le_max_left _ _).trans hlam) _ rfl
  set g' : Pt m → Mat4 := fun x => g x + Matrix.of fun a b' => (lam ^ 2)⁻¹ * H a b' (x, lam * ℓ x) with hg'
  obtain ⟨J', β, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hcur lam ((le_max_right _ _).trans hlam) g' m1 m2 m3
    (fun x hx => (m4 x hx).1.1.mono e'2)
  have hηe : e ≤ η := by linarith
  refine ⟨g', J', ⟨m1, c1, m2, fun x hx => ⟨m3 x hx, c2 x hx⟩,
    fun x hx => ⟨(m4 x hx).1.1.mono (e'1.trans hηe), fun c a b' => ((m4 x hx).1.2 c a b').trans (e'1.trans hηe)⟩,
    β, c3, c4, c5, fun x => (c6 x).mono hηe, c7⟩,
    ⟨Y, H, H₁, hY, hH, hY0, hH0, hY1, hH1, hH2, rfl, fun x hx a => by rw [c7 x hx a, c9]; rfl⟩, ?_⟩
  intro x hx M₁ hM₁ hadm₁
  have hxΩ := hSΩ hx
  set θ := lam * ℓ x
  -- the statement for a bound `N ≤ M`
  have main : ∀ N, 1 ≤ N → N ≤ M → Adm N (g x) (J x) (f x) (b x) (C x) →
      StepErr P g J g' J' (b x) (C x • dyad (f x)) x (Kp N * (|k ⬝ᵥ J x| + |k ⬝ᵥ f x|) + η) ∧
      StepSize P g J g' J' x (Kp N * (|ip (g x) (J x) (f x)| + √(C x)) + η) ∧
      ∀ v, VLe v 1 → |v ⬝ᵥ J' x| ≤
        Kp N * (|v ⬝ᵥ J x| + |v ⬝ᵥ f x| + |k ⬝ᵥ J x| + |k ⬝ᵥ f x|) + η := by
    intro N hN hNM hN'
    have hN3 : (1:ℝ) ≤ 16 * N ^ 3 := by nlinarith [one_le_pow₀ hN (n := 3)]
    have hcon : ∀ F : LPar × ℝ → ℝ, ContDiffOn ℝ ∞ F (LoopOpen ×ˢ Set.univ) →
        Continuous fun s => F (lpar g J f C x, s) := fun F hF =>
      hF.continuousOn.comp_continuous (by fun_prop) fun s => ⟨(hdom x hx).mem_open hM3, Set.mem_univ _⟩
    have hα := hcon α hL.smooth.1
    have hγ := hcon γ hL.smooth.2
    have hmax : max N 1 = N := max_eq_left hN
    set ψ := |ip (g x) (J x) (f x)| + √(C x) with hψ
    have hψ0 : 0 ≤ ψ := by positivity
    have hsize : ∀ s, |α (lpar g J f C x, s) - 1| ≤ A N * ψ ∧ |γ (lpar g J f C x, s)| ≤ A N * ψ := fun s => by
      have := hL.size (16 * N ^ 3) (lpar g J f C x) hN3 (hN'.loopDom hN) (hdom x hx) s
      simpa only [A, hmax, lpar] using this
    have hψN : ψ ≤ 20 * N ^ 3 := by
      have hs : AdmN N (g x) (J x) (b x) (fun _ : Unit => True) (fun _ => f x) (fun _ => C x) :=
        ⟨hN'.lor, hN'.g_le, hN'.inv_le, hN'.J_le, fun _ _ => hN'.f_le, fun _ _ => hN'.f_sp, hN'.b_ge, hN'.b_le,
          fun _ => hN'.c_nonneg, fun _ h => absurd trivial h, by simpa using hN'.room⟩
      exact hs.psi_le hN (l := ()) trivial
    have hA0 : 0 ≤ A N := by have := hA1 N; linarith
    have hK₁N : A N * ψ * (A N * ψ + 2) ≤ K₁ N * ψ := by
      have h1 : A N * ψ ≤ A N * (20 * N ^ 3) := mul_le_mul_of_nonneg_left hψN hA0
      calc A N * ψ * (A N * ψ + 2) ≤ A N * ψ * (A N * (20 * N ^ 3) + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA0 hψ0)
        _ = K₁ N * ψ := by simp only [K₁, hmax]; ring
    have hAK : A N * ψ ≤ K₁ N * ψ := mul_le_mul_of_nonneg_right (hK₁A N) hψ0
    obtain ⟨q1, q2, q3⟩ := moments_le hα hγ (fun s => (hsize s).1) (fun s => (hsize s).2)
    obtain ⟨r1, r2, r3⟩ := hL.moments _ (hdom x hx)
    have hKpN : Kp N * e ≤ η / 2 := (mul_le_mul_of_nonneg_right (hKp.1 hNM) he0.le).trans he3
    have hκN : Kp N * (|k ⬝ᵥ J x| + |k ⬝ᵥ f x|) ≤ 1 := by
      refine le_trans ?_ (hkap x hx)
      exact mul_le_mul_of_nonneg_right (by have := hKp.1 hNM; have := hKc0 M; linarith) (hκ0 x)
    have hsec := loopSec_eq (g := g) (J := J) (f := f) (C := C) (x := x) hα hγ
    have hnorm : ip (g x) (α (lpar g J f C x, θ) • J x + γ (lpar g J f C x, θ) • f x)
        (α (lpar g J f C x, θ) • J x + γ (lpar g J f C x, θ) • f x) = gtr (g x) (loopSec α γ g J f C x) := by
      have h1 := hL.norm _ (hdom x hx) θ
      have h2 := ip_comm (hlor x hxΩ).symm (f x) (J x)
      have h3 : gtr (g x) (Matrix.of fun a b' => J x a * f x b' + f x a * J x b') = 2 * ip (g x) (J x) (f x) := by
        have h4 : (Matrix.of fun a b' => J x a * f x b' + f x a * J x b')
            = dyad (J x + f x) - dyad (J x) - dyad (f x) := by ext a b'; simp; ring
        rw [h4, gtr_sub, gtr_sub, gtr_dyad, gtr_dyad, gtr_dyad]
        simp only [ip_add_left, ip_add_right, h2]; ring
      rw [hsec, gtr_add, gtr_add, gtr_smul, gtr_smul, gtr_smul, gtr_dyad, gtr_dyad, h3]
      simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, h2]
      simp only [lpar] at h1 ⊢
      linear_combination h1
    have hgT : |gtr (g' x - g x) (energy P g x)| ≤ e := by
      refine ((m4 x hxΩ).1.1.gtr (hT x hx)).trans ?_
      have h1 : e' * (16 * (max B 0 + 1)) ≤ e := (le_div_iff₀ (by positivity)).1 e'3
      nlinarith [mul_nonneg e'0.le hB0]
    have hJ'x : VLe (J' x - (loopVec α γ g J f C x θ - (k ⬝ᵥ (loopVec α γ g J f C x θ - J x)) • l)) e := fun a => by
      have h1 := c8 x hxΩ a
      have h2 : √|(g x).det| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 (hdet x hxΩ))).ne'
      have h3 : ∑ c, k c * (√|(g x).det| * (loopVec α γ g J f C x θ c - J x c))
          = √|(g x).det| * (k ⬝ᵥ (loopVec α γ g J f C x θ - J x)) := by
        simp only [dotProduct, Finset.mul_sum, Pi.sub_apply]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [h3] at h1
      convert h1 using 2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    have := hpt N (g x) (J x) (f x) (b x) (C x) k l (energy P g x) (g' x) (energy P g' x) (J' x)
      (α (lpar g J f C x, θ)) (γ (lpar g J f C x, θ)) _ _ _ e hN hN' hk1 hl1 hκN he0.le he1
      ((hsize θ).1.trans hAK) ((hsize θ).2.trans hAK) (q1.trans hK₁N) (q2.trans hK₁N) (q3.trans hK₁N) r1 r2 r3
      (by rw [← hsec]; exact hnorm) ((m4 x hxΩ).1.1.mono e'1) hgT hJ'x
      (by rw [← hsec]; exact (m4 x hxΩ).2.2.mono e'1)
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := this
    have hfin : ∀ y, 0 ≤ y → Kp N * (y + e) ≤ Kp N * y + η := fun y _ => by rw [mul_add]; linarith
    refine ⟨⟨p1.mono (hfin _ (hκ0 x)), p2.trans (hfin _ (hκ0 x)), p3.trans (hfin _ (hκ0 x))⟩,
      ⟨p4.mono (hfin _ hψ0), fun c d a b' => ?_⟩, fun v hv => (p6 v hv).trans ?_⟩
    · have h1 := (m4 x hxΩ).2.1 c d a b'
      have h2 : ampH (g x) k (loopX α γ g J f b C x θ) a b' = _ := rfl
      have hk : ∀ a, |k a| ≤ 1 := fun a => by have := norm_le_pi_norm k a; rwa [hk1, Real.norm_eq_abs] at this
      rw [← hsec] at p5
      have h3 : |k c * k d * ampH (g x) k (loopX α γ g J f b C x θ) a b'| ≤ Kp N * ψ := by
        rw [abs_mul, abs_mul]
        calc |k c| * |k d| * |ampH (g x) k (loopX α γ g J f b C x θ) a b'|
            ≤ 1 * 1 * (Kp N * ψ) := by
              gcongr
              · exact hk c
              · exact hk d
              · exact p5 a b'
          _ = Kp N * ψ := by ring
      simp only [j2] at h1
      calc |pd P c (pd P d fun y => g' y a b') x - pd P c (pd P d fun y => g y a b') x|
          = |(pd P c (pd P d fun y => g' y a b') x - (pd P c (pd P d fun y => g y a b') x
              + k c * k d * ampH (g x) k (loopX α γ g J f b C x θ) a b'))
              + k c * k d * ampH (g x) k (loopX α γ g J f b C x θ) a b'| := by ring_nf
        _ ≤ e' + Kp N * ψ := (abs_add_le _ _).trans (add_le_add h1 h3)
        _ ≤ Kp N * ψ + η := by linarith
    · have : |v ⬝ᵥ J x| + |v ⬝ᵥ f x| + (|k ⬝ᵥ J x| + |k ⬝ᵥ f x|) + e
          = (|v ⬝ᵥ J x| + |v ⬝ᵥ f x| + |k ⬝ᵥ J x| + |k ⬝ᵥ f x|) + e := by ring
      rw [this]; exact hfin _ (by positivity)
  -- the bound `N = min M₁ M`
  have hKK : ∀ N, N ≤ M₁ → Kp N ≤ Kp M₁ + Kc M₁ := fun N h => by
    have := hKp.1 h; have := hKc0 M₁; linarith
  obtain ⟨N, hN1, hN2, hN3, hN4⟩ : ∃ N, 1 ≤ N ∧ N ≤ M ∧ N ≤ M₁ ∧ Adm N (g x) (J x) (f x) (b x) (C x) := by
    rcases le_total M₁ M with h | h
    · exact ⟨M₁, hM₁, h, le_rfl, hadm₁⟩
    · exact ⟨M, hM, le_rfl, h, hadm x hx⟩
  obtain ⟨s1, s2, s3⟩ := main N hN1 hN2 hN4
  have hup : ∀ y, 0 ≤ y → Kp N * y + η ≤ (Kp M₁ + Kc M₁) * y + η := fun y hy => by
    have := mul_le_mul_of_nonneg_right (hKK N hN3) hy; linarith
  refine ⟨⟨s1.tensor.mono (hup _ (hκ0 x)), s1.norm.trans (hup _ (hκ0 x)), s1.trace.trans (hup _ (hκ0 x))⟩,
    ⟨s2.cur.mono (hup _ (by positivity)), fun c d a b' => (s2.d2 c d a b').trans (hup _ (by positivity))⟩,
    fun v hv => (s3 v hv).trans (hup _ (by positivity))⟩

/-! ## Locality -/

/-- Two states coincide on `V`. -/
def Same (V : Set (Pt m)) (g g₂ : Pt m → Mat4) (J J₂ : Pt m → Vec4) : Prop := ∀ x ∈ V, g x = g₂ x ∧ J x = J₂ x

/-- Two terms `C f f` coincide on `V`: the amplitudes do, and the vectors do where the term is active. -/
def SameTerm (V : Set (Pt m)) (f f₂ : Pt m → Vec4) (C C₂ : Pt m → ℝ) : Prop :=
  ∀ x ∈ V, C x = C₂ x ∧ (x ∈ tsupport C → f x = f₂ x)

lemma mem_tsupport_congr {V : Set (Pt m)} (hV : IsOpen V) {C C₂ : Pt m → ℝ} (h : ∀ x ∈ V, C x = C₂ x) {x : Pt m}
    (hx : x ∈ V) : x ∈ tsupport C ↔ x ∈ tsupport C₂ := by
  have h1 : C =ᶠ[nhds x] C₂ := by filter_upwards [hV.mem_nhds hx] with y hy using h y hy
  rw [← not_iff_not, notMem_tsupport_iff_eventuallyEq, notMem_tsupport_iff_eventuallyEq]
  exact ⟨fun h2 => h1.symm.trans h2, fun h2 => h1.trans h2⟩

/-- **The step is local:** with the same loop, phase and frequency the new states coincide on every open set `V ⊆ Ω`
on which the old states and the terms do. -/
theorem PatchForm.same {Ω V : Set (Pt m)} (hV : IsOpen V) (hVΩ : V ⊆ Ω) {α γ : LPar × ℝ → ℝ} {ℓ : Pt m →L[ℝ] ℝ}
    {lam : ℝ} {g g₂ g' g₂' : Pt m → Mat4} {J J₂ J' J₂' f f₂ : Pt m → Vec4} {b b₂ C C₂ : Pt m → ℝ}
    (h : PatchForm P Ω α γ ℓ lam g J f b C g' J') (h₂ : PatchForm P Ω α γ ℓ lam g₂ J₂ f₂ b₂ C₂ g₂' J₂')
    (hs : Same V g g₂ J J₂) (hb : ∀ x ∈ V, b x = b₂ x) (hC : SameTerm V f f₂ C C₂)
    (hlor : ∀ x ∈ Ω, IsLorentzian (g' x)) : Same V g' g₂' J' J₂' := by
  obtain ⟨Y, H, H₁, hY, hH, y0, h0, y1, h1, h2, e1, e2⟩ := h
  obtain ⟨Y', H', H₁', hY', hH', y0', h0', y1', h1', h2', e1', e2'⟩ := h₂
  have hsupp := fun x (hx : x ∈ V) => mem_tsupport_congr hV (fun x hx => (hC x hx).1) hx
  have hloop : ∀ x ∈ V, x ∈ tsupport C → ∀ θ, loopVec α γ g J f C x θ = loopVec α γ g₂ J₂ f₂ C₂ x θ :=
    fun x hx hxC θ => by
      simp only [loopVec, lpar, (hs x hx).1, (hs x hx).2, (hC x hx).1, (hC x hx).2 hxC]
  have kY : ∀ x ∈ V, ∀ a θ, Y a (x, θ) = Y' a (x, θ) := fun x hx a θ => by
    by_cases hxC : x ∈ tsupport C
    · refine eq_of_deriv_mean (y1 a x) (fun θ => ?_) (y0 a x) (y0' a x) θ
      have := y1' a x θ
      rw [← (hs x hx).1, ← (hs x hx).2, ← hloop x hx hxC] at this
      exact this
    · rw [(hY a).off x hxC, (hY' a).off x fun h => hxC ((hsupp x hx).2 h)]
  have kH : ∀ x ∈ V, ∀ a a' θ, H a a' (x, θ) = H' a a' (x, θ) := fun x hx a a' θ => by
    by_cases hxC : x ∈ tsupport C
    · have hX : ∀ θ, loopX α γ g₂ J₂ f₂ b₂ C₂ x θ = loopX α γ g J f b C x θ := fun θ => by
        have h3 : loopSec α γ g₂ J₂ f₂ C₂ x = loopSec α γ g J f C x := by
          simp only [loopSec, hloop x hx hxC]
        simp only [loopX, h3, hloop x hx hxC, hb x hx]
      have m1 : ∀ {G G₁ : Fin 4 → Fin 4 → Pt m × ℝ → ℝ} {S : Set (Pt m)}, Profile S (G a a') →
          (∀ θ, HasDerivAt (fun s => G a a' (x, s)) (G₁ a a' (x, θ)) θ) → ∀ w : ℝ → ℝ,
          (∀ θ, HasDerivAt (fun s => G₁ a a' (x, s)) (w θ) θ) → ∫ θ in (0:ℝ)..1, G₁ a a' (x, θ) = 0 :=
        fun {G G₁ S} hp hd w hw => by
          have c1 : Continuous fun s => G₁ a a' (x, s) := continuous_iff_continuousAt.2 fun s => (hw s).continuousAt
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) (c1.intervalIntegrable _ _)]
          have := hp.periodic x 0
          rw [zero_add] at this
          rw [this, sub_self]
      have h4 : ∀ θ, H₁ a a' (x, θ) = H₁' a a' (x, θ) := fun θ => by
        refine eq_of_deriv_mean (h2 a a' x) (fun θ => ?_) (m1 (hH a a') (h1 a a' x) _ (h2 a a' x))
          (m1 (hH' a a') (h1' a a' x) _ (h2' a a' x)) θ
        have := h2' a a' x θ
        rw [← (hs x hx).1, hX] at this
        exact this
      refine eq_of_deriv_mean (h1 a a' x) (fun θ => ?_) (h0 a a' x) (h0' a a' x) θ
      have := h1' a a' x θ
      rw [← h4] at this
      exact this
    · rw [(hH a a').off x hxC, (hH' a a').off x fun h => hxC ((hsupp x hx).2 h)]
  intro x hx
  have hg' : g' x = g₂' x := by
    rw [e1, e1']
    simp only [(hs x hx).1, kH x hx]
  refine ⟨hg', ?_⟩
  funext a
  have h3 := e2 x (hVΩ hx) a
  have h4 := e2' x (hVΩ hx) a
  have h5 : ∑ c, pd P c (fun y => lam⁻¹ *
      (dualVec (kvec P ℓ) c * Y a (y, lam * ℓ y) - dualVec (kvec P ℓ) a * Y c (y, lam * ℓ y))) x
      = ∑ c, pd P c (fun y => lam⁻¹ *
      (dualVec (kvec P ℓ) c * Y' a (y, lam * ℓ y) - dualVec (kvec P ℓ) a * Y' c (y, lam * ℓ y))) x := by
    refine Finset.sum_congr rfl fun c _ => pd_congr P ?_
    filter_upwards [hV.mem_nhds hx] with y hy
    rw [kY y hy, kY y hy]
  rw [h5] at h3
  have h6 : dens g J x a = dens g₂ J₂ x a := by simp only [dens, (hs x hx).1, (hs x hx).2]
  rw [h6, ← h4] at h3
  simp only [dens, ← hg'] at h3
  exact mul_left_cancel₀ (Real.sqrt_pos.2 (abs_pos.2 (hlor x (hVΩ hx)).isUnit_det.ne_zero)).ne' h3

/-- **E4 for a finite family of states.** The states `(g i, J i)` with the terms `C i f i f i` coincide on the open set
`V ⊆ Ω`, and two phases are equal unless the terms do not meet `V`. Then the steps can be chosen such that the new
states coincide on `V`. For one state this is `patch_step`. -/
theorem patch_family : ∃ K : ℝ → ℝ, IsConst K ∧ ∀ {o : Type} [Fintype o] (M : ℝ) (Ω V : Set (Pt m))
    (g : o → Pt m → Mat4) (J f : o → Pt m → Vec4) (b C : o → Pt m → ℝ) (ℓ : o → Pt m →L[ℝ] ℝ), 1 ≤ M → IsOpen Ω →
    IsOpen V → V ⊆ Ω → (∀ i, ContDiffOn ℝ ∞ (g i) Ω) → (∀ i, ContDiffOn ℝ ∞ (J i) Ω) →
    (∀ i, ContDiffOn ℝ ∞ (f i) Ω) → (∀ i, ContDiffOn ℝ ∞ (b i) Ω) → (∀ i, ContDiffOn ℝ ∞ (C i) Ω) →
    (∀ i, ∀ x ∈ Ω, IsLorentzian (g i x)) →
    (∀ i, IsCompact (tsupport (C i))) → (∀ i, tsupport (C i) ⊆ Ω) →
    (∀ i, ∀ x ∈ tsupport (C i), Adm M (g i x) (J i x) (f i x) (b i x) (C i x)) →
    (∀ i, ‖kvec P (ℓ i)‖ = 1) →
    (∀ i, ∀ x ∈ tsupport (C i), K M * (|kvec P (ℓ i) ⬝ᵥ J i x| + |kvec P (ℓ i) ⬝ᵥ f i x|) ≤ 1) →
    (∀ i j, Same V (g i) (g j) (J i) (J j)) → (∀ i j, ∀ x ∈ V, b i x = b j x) →
    (∀ i j, SameTerm V (f i) (f j) (C i) (C j)) →
    (∀ i j, ℓ i = ℓ j ∨ ∀ x ∈ V, x ∉ tsupport (C i) ∧ x ∉ tsupport (C j)) →
    ∀ η : ℝ, 0 < η → ∃ (g' : o → Pt m → Mat4) (J' : o → Pt m → Vec4),
      (∀ i, Move P Ω (tsupport (C i)) η (g i) (J i) (g' i) (J' i) ∧
        PatchEst P K η (g i) (J i) (f i) (b i) (C i) (ℓ i) (g' i) (J' i)) ∧
      ∀ i j, Same V (g' i) (g' j) (J' i) (J' j) := by
  obtain ⟨K, hK, H⟩ := patch_step_form P
  refine ⟨K, hK, ?_⟩
  intro o _ M Ω V g J f b C ℓ hM hΩ hV hVΩ hg hJ hf hb hC hlor hS hSΩ hadm hk1 hkap hs hbs hts hℓ η hη
  obtain ⟨α, γ, H⟩ := H M η hM hη
  choose Λ H using fun i => H Ω (g i) (J i) (f i) (b i) (C i) (ℓ i) hΩ (hg i) (hJ i) (hf i) (hb i) (hC i) (hlor i)
    (hS i) (hSΩ i) (hadm i) (hk1 i) (hkap i)
  have hle : ∀ i, Λ i ≤ ∑ j, |Λ j| := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |Λ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  choose g' J' h1 h2 h3 using fun i => H i _ (hle i)
  refine ⟨g', J', fun i => ⟨h1 i, h3 i⟩, fun i j => ?_⟩
  rcases hℓ i j with h | h
  · have h4 := h2 j
    rw [← h] at h4
    exact (h2 i).same P hV hVΩ h4 (hs i j) (hbs i j) (hts i j) (h1 i).lorentz
  · intro x hx
    obtain ⟨a1, a2⟩ := (h1 i).off x (h x hx).1
    obtain ⟨b1, b2⟩ := (h1 j).off x (h x hx).2
    rw [a1, a2, b1, b2]
    exact hs i j x hx

end Loc
end Flexibility
