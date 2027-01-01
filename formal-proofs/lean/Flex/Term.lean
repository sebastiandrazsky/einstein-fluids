import Flex.Patch

/-!
# Group F: one term on a compact set, and finitely many terms (Proposition 4.2 and the induction in Section 5)
-/

open Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

variable {m : ℕ} (P : Fin 4 → Pt m)

/-! ### F1: a fine partition of unity with bounded overlap -/

/-- The one-dimensional bump `ψ(s) = S(s+1) - S(s)`. -/
def F1_psi (s : ℝ) : ℝ := Real.smoothTransition (s + 1) - Real.smoothTransition s

lemma F1_psi_nonneg (s : ℝ) : 0 ≤ F1_psi s :=
  sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))

lemma F1_psi_contDiff : ContDiff ℝ ∞ F1_psi :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub Real.smoothTransition.contDiff

lemma F1_psi_abs {s : ℝ} (h : F1_psi s ≠ 0) : |s| ≤ 1 := by
  by_contra hs
  rw [not_le, lt_abs] at hs
  apply h
  rcases hs with hs | hs
  · simp [F1_psi, Real.smoothTransition.one_of_one_le hs.le,
      Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤ s + 1 by linarith)]
  · simp [F1_psi, Real.smoothTransition.zero_of_nonpos (show s ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show s + 1 ≤ 0 by linarith)]

/-- The sum over the translates telescopes. -/
lemma F1_tele (K : ℕ) (s : ℝ) : ∑ j : Fin K, F1_psi (s - (j : ℕ)) =
    Real.smoothTransition (s + 1) - Real.smoothTransition (s + 1 - K) := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => F1_psi (s - (j : ℝ)))]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, F1_psi]
    have h1 : s - (K : ℝ) + 1 = s + 1 - K := by ring
    have h2 : s + 1 - ((K + 1 : ℕ) : ℝ) = s - K := by push_cast; ring
    rw [h1, h2]; ring

lemma F1_card (K : ℕ) (r : ℝ) :
    (Finset.univ.filter fun j : Fin K => |r - ((j : ℕ) : ℝ)| ≤ 1).card ≤ 3 := by
  have hinj : Function.Injective fun j : Fin K => ((j : ℕ) : ℤ) := fun i j h => by
    apply Fin.ext
    have h' : ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ) := h
    exact_mod_cast h'
  rw [← Finset.card_image_of_injective _ hinj]
  have hsub : (Finset.univ.filter fun j : Fin K => |r - ((j : ℕ) : ℝ)| ≤ 1).image (fun j : Fin K => ((j : ℕ) : ℤ))
      ⊆ Finset.Icc ⌈r - 1⌉ ⌊r + 1⌋ := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
    have h := abs_le.1 (Finset.mem_filter.1 hj).2
    rw [Finset.mem_Icc]
    refine ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
    · push_cast; linarith [h.2]
    · push_cast; linarith [h.1]
  refine (Finset.card_le_card hsub).trans ?_
  rw [Int.card_Icc]
  have h1 : (⌊r + 1⌋ : ℝ) ≤ r + 1 := Int.floor_le _
  have h2 : r - 1 ≤ (⌈r - 1⌉ : ℝ) := Int.le_ceil _
  have h3 : ⌊r + 1⌋ - ⌈r - 1⌉ ≤ 2 := by
    have : ((⌊r + 1⌋ - ⌈r - 1⌉ : ℤ) : ℝ) ≤ (2 : ℤ) := by push_cast; linarith
    exact_mod_cast this
  omega

/-- The bump at the lattice point `i`. -/
def F1_chi {m : ℕ} (σ : ℝ) (L : ℕ) (i : Fin m → Fin (2 * L + 1)) (x : Pt m) : ℝ :=
  ∏ a, F1_psi (x a / σ + L - ((i a : ℕ) : ℝ))

lemma F1_chi_contDiff {m : ℕ} (σ : ℝ) (L : ℕ) (i : Fin m → Fin (2 * L + 1)) : ContDiff ℝ ∞ (F1_chi σ L i) := by
  unfold F1_chi
  refine contDiff_prod fun a _ => F1_psi_contDiff.comp ?_
  have ha : ContDiff ℝ ∞ fun x : Pt m => x a := contDiff_pi.1 contDiff_id a
  exact ((ha.div_const σ).add contDiff_const).sub contDiff_const

lemma F1_chi_nonneg {m : ℕ} (σ : ℝ) (L : ℕ) (i : Fin m → Fin (2 * L + 1)) (x : Pt m) : 0 ≤ F1_chi σ L i x :=
  Finset.prod_nonneg fun _ _ => F1_psi_nonneg _

lemma F1_chi_supp {m : ℕ} (σ : ℝ) (L : ℕ) (i : Fin m → Fin (2 * L + 1)) {x : Pt m}
    (hx : x ∈ tsupport (F1_chi σ L i)) (a : Fin m) : |x a / σ + L - ((i a : ℕ) : ℝ)| ≤ 1 := by
  have hcl : IsClosed {x : Pt m | |x a / σ + L - ((i a : ℕ) : ℝ)| ≤ 1} := by
    refine isClosed_le ?_ continuous_const
    have ha : Continuous fun x : Pt m => x a := continuous_apply a
    exact (((ha.div_const σ).add continuous_const).sub continuous_const).abs
  refine closure_minimal (fun y hy => ?_) hcl hx
  refine F1_psi_abs fun h => hy ?_
  exact Finset.prod_eq_zero (Finset.mem_univ a) h

lemma F1_chi_sum {m : ℕ} (σ : ℝ) (L : ℕ) (x : Pt m) : ∑ i, F1_chi σ L i x =
    ∏ a, (Real.smoothTransition (x a / σ + L + 1) - Real.smoothTransition (x a / σ + L + 1 - (2 * L + 1 : ℕ))) := by
  simp only [F1_chi, ← F1_tele]
  rw [Fintype.prod_sum]

/-- **F1. Fine partition of unity with bounded overlap.** Proof: `χ_i(x) = ∏_a ψ(x_a/ρ' - i_a)`, `i ∈ ℤ^m` in a finite
box, `ψ(s) = S(s+1) - S(s)`, `S` the smooth transition; the sum over `i_a` telescopes. The support of
`ψ(· - n)` is in `[n-1, n+1]`, so at most `3^m` of the closed supports contain a given point. -/
theorem exists_grid (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {S : Set (Pt m)} (hS : IsCompact S) :
    ∃ (N : ℕ) (χ : Fin N → Pt m → ℝ), (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i x, 0 ≤ χ i x) ∧
      (∀ i, ∀ x ∈ tsupport (χ i), ∀ y ∈ tsupport (χ i), ‖x - y‖ ≤ ρ) ∧ (∀ x, ∑ i, χ i x ≤ 1) ∧
      (∀ x ∈ S, ∑ i, χ i x = 1) ∧
      ∀ (x : Pt m) (s : Finset (Fin N)), (∀ i ∈ s, x ∈ tsupport (χ i)) → s.card ≤ 3 ^ m := by
  classical
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  set σ := ρ / 2 with hσ
  have hσ0 : 0 < σ := by positivity
  obtain ⟨L, hL⟩ := exists_nat_ge (R / σ)
  let e := (Fintype.equivFin (Fin m → Fin (2 * L + 1))).symm
  have hsum : ∀ x, ∑ i, F1_chi σ L (e i) x = ∑ i, F1_chi σ L i x := fun x =>
    Equiv.sum_comp e fun i => F1_chi σ L i x
  refine ⟨_, fun i => F1_chi σ L (e i), fun i => F1_chi_contDiff _ _ _, fun i x => F1_chi_nonneg _ _ _ _,
    fun i x hx y hy => ?_, fun x => ?_, fun x hx => ?_, fun x s hs => ?_⟩
  · rw [pi_norm_le_iff_of_nonneg hρ.le]
    intro a
    have h1 := abs_le.1 (F1_chi_supp σ L (e i) hx a)
    have h2 := abs_le.1 (F1_chi_supp σ L (e i) hy a)
    have h3 : x a = x a / σ * σ := by field_simp
    have h4 : y a = y a / σ * σ := by field_simp
    have h5 : ρ = 2 * σ := by rw [hσ]; ring
    rw [Real.norm_eq_abs, Pi.sub_apply, h3, h4, h5, ← sub_mul, abs_mul, abs_of_pos hσ0]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hσ0.le <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [hsum, F1_chi_sum]
    refine Finset.prod_le_one₀ (fun a _ => sub_nonneg.2 (Real.smoothTransition.monotone ?_)) fun a _ => ?_
    · push_cast; linarith [(Nat.cast_nonneg L : (0:ℝ) ≤ L)]
    · linarith [Real.smoothTransition.le_one (x a / σ + L + 1),
        Real.smoothTransition.nonneg (x a / σ + L + 1 - (2 * L + 1 : ℕ))]
  · rw [hsum, F1_chi_sum]
    refine Finset.prod_eq_one fun a _ => ?_
    have h1 : |x a| ≤ R := (norm_le_pi_norm x a).trans (hR x hx)
    have h2 : |x a / σ| ≤ L := by
      rw [abs_div, abs_of_pos hσ0]
      exact (div_le_div_of_nonneg_right h1 hσ0.le).trans hL
    have h3 := abs_le.1 h2
    rw [Real.smoothTransition.one_of_one_le (by linarith [h3.1]),
      Real.smoothTransition.zero_of_nonpos (by push_cast; linarith [h3.2]), sub_zero]
  · have hsub : s.image e ⊆ Fintype.piFinset fun a =>
        Finset.univ.filter fun j : Fin (2 * L + 1) => |x a / σ + L - ((j : ℕ) : ℝ)| ≤ 1 := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
      rw [Fintype.mem_piFinset]
      intro a
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, F1_chi_supp σ L (e j) (hs j hj) a⟩
    rw [← Finset.card_image_of_injective s e.injective]
    refine (Finset.card_le_card hsub).trans ?_
    rw [Fintype.card_piFinset]
    calc _ ≤ ∏ _a : Fin m, 3 := Finset.prod_le_prod fun a _ => F1_card _ _
      _ = 3 ^ m := by simp

/-! ### F2: the phase -/

/-- The value of the covector on `J` is `ℓ(∑ J_a P_a)`. -/
lemma F2_kvec_dot (ℓ : Pt m →L[ℝ] ℝ) (J : Vec4) : kvec P ℓ ⬝ᵥ J = ℓ (∑ a, J a • P a) := by
  rw [map_sum]
  simp only [kvec, dotProduct, map_smul, smul_eq_mul, mul_comm]

lemma F2_kvec_ne {P : Fin 4 → Pt m} (hP : Dirs P) {ℓ : Pt m →L[ℝ] ℝ} (h : ℓ ≠ 0) : kvec P ℓ ≠ 0 := by
  intro h0
  apply h
  have h1 : Submodule.span ℝ (Set.range P) ≤ LinearMap.ker (ℓ : Pt m →ₗ[ℝ] ℝ) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact congrFun h0 a
  rw [hP.span] at h1
  ext1 x
  exact h1 (Submodule.mem_top (x := x))

/-- **F2. The phase.** Two vectors have a common annihilator among the covectors `(ℓ(P a))_a`, of norm 1: two
linear conditions on the dual of `Pt m`, `m ≥ 3`. -/
theorem Dirs.exists_phase (hP : Dirs P) (J f : Vec4) :
    ∃ ℓ : Pt m →L[ℝ] ℝ, ‖kvec P ℓ‖ = 1 ∧ kvec P ℓ ⬝ᵥ J = 0 ∧ kvec P ℓ ⬝ᵥ f = 0 := by
  let u : Pt m := ∑ a, J a • P a
  let v : Pt m := ∑ a, f a • P a
  let N : Matrix (Fin 2) (Fin m) ℝ := ![u, v]
  have hlt : Module.finrank ℝ (Fin 2 → ℝ) < Module.finrank ℝ (Fin m → ℝ) := by
    have := hP.three_le
    simp only [Module.finrank_fin_fun]; omega
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := N.mulVecLin) hlt)
  have hN : N *ᵥ w = 0 := hw
  have hu : u ⬝ᵥ w = 0 := congrFun hN 0
  have hv : v ⬝ᵥ w = 0 := congrFun hN 1
  let ℓ₀ : Pt m →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ w)
  have hℓ : ∀ x, ℓ₀ x = w ⬝ᵥ x := fun x => rfl
  have hne : ℓ₀ ≠ 0 := fun h => hw0 (by
    have h1 : w ⬝ᵥ w = 0 := by rw [← hℓ, h]; rfl
    exact dotProduct_self_eq_zero.1 h1)
  have hk := norm_pos_iff.2 (F2_kvec_ne hP hne)
  have hs : kvec P (‖kvec P ℓ₀‖⁻¹ • ℓ₀) = ‖kvec P ℓ₀‖⁻¹ • kvec P ℓ₀ := rfl
  refine ⟨‖kvec P ℓ₀‖⁻¹ • ℓ₀, ?_, ?_, ?_⟩
  · rw [hs, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hk.ne']
  · rw [hs, smul_dotProduct, F2_kvec_dot, hℓ, dotProduct_comm]
    change _ • (u ⬝ᵥ w) = 0
    rw [hu, smul_zero]
  · rw [hs, smul_dotProduct, F2_kvec_dot, hℓ, dotProduct_comm]
    change _ • (v ⬝ᵥ w) = 0
    rw [hv, smul_zero]

/-! ## F3. One term -/

/-- Errors of two steps add up; `e₂` accounts for the change of the metric in the trace of the second tensor. -/
theorem StepErr.trans {g g₁ g₂ : Pt m → Mat4} {J J₁ J₂ : Pt m → Vec4} {b : ℝ} {R R₁ : Mat4} {x : Pt m} {e e₁ e₂ : ℝ}
    (h : StepErr P g J g₁ J₁ b R x e) (h₁ : StepErr P g₁ J₁ g₂ J₂ b R₁ x e₁)
    (h₂ : |gtr (g₁ x) R₁ - gtr (g x) R₁| ≤ e₂) (he₂ : 0 ≤ e₂) :
    StepErr P g J g₂ J₂ b (R + R₁) x (e + e₁ + e₂) := by
  refine ⟨fun a c => ?_, ?_, ?_⟩
  · have h3 := h.tensor a c
    have h4 := h₁.tensor a c
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at h3 h4 ⊢
    rw [abs_le] at *
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  · have h3 := h.norm
    have h4 := h₁.norm
    rw [gtr_add]
    rw [abs_le] at *
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h₂.1, h₂.2]
  · have h3 := h.trace
    have h4 := h₁.trace
    rw [abs_le] at *
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

theorem StepSize.trans {g g₁ g₂ : Pt m → Mat4} {J J₁ J₂ : Pt m → Vec4} {x : Pt m} {e e₁ : ℝ}
    (h : StepSize P g J g₁ J₁ x e) (h₁ : StepSize P g₁ J₁ g₂ J₂ x e₁) : StepSize P g J g₂ J₂ x (e + e₁) := by
  refine ⟨fun a => ?_, fun c d a a' => ?_⟩
  · have h3 := h.cur a
    have h4 := h₁.cur a
    simp only [Pi.sub_apply] at h3 h4 ⊢
    rw [abs_le] at *
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  · have h3 := h.d2 c d a a'
    have h4 := h₁.d2 c d a a'
    rw [abs_le] at *
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-! ### F3a: the patches -/

/-- Uniform continuity on a compact set. -/
lemma F3a_unif {S : Set (Pt m)} (hS : IsCompact S) {J : Pt m → Vec4} (hJ : ContinuousOn J S) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ < δ → ‖J x - J y‖ ≤ ζ := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 (hS.uniformContinuousOn_of_continuous hJ) ζ hζ
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  rw [← dist_eq_norm] at hxy ⊢
  exact (h x hx y hy hxy).le

lemma F3a_dot {k J J₀ : Vec4} {ζ : ℝ} (hζ : 0 < ζ) (hk : ‖k‖ = 1) (h0 : k ⬝ᵥ J₀ = 0) (h : ‖J - J₀‖ ≤ ζ / 8) :
    |k ⬝ᵥ J| ≤ ζ / 2 := by
  have h1 : k ⬝ᵥ J = k ⬝ᵥ (J - J₀) := by rw [dotProduct_sub, h0, sub_zero]
  rw [h1]
  have h2 := VLe.dot ((vLe_iff zero_le_one).2 hk.le) ((vLe_iff (by positivity)).2 h)
  linarith

/-- **F3a. The patches.** F1 with a small `ρ`; in every patch that meets `S` the phase of F2 for the values of `J, f`
at one point of the patch; uniform continuity of `J, f` on `S`. -/
theorem exists_patches (hP : Dirs P) {S : Set (Pt m)} (hS : IsCompact S) {J f : Pt m → Vec4}
    (hJ : ContinuousOn J S) (hf : ContinuousOn f S) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ (N : ℕ) (χ : Fin N → Pt m → ℝ) (ℓ : Fin N → Pt m →L[ℝ] ℝ), (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i x, 0 ≤ χ i x) ∧
      (∀ x, ∑ i, χ i x ≤ 1) ∧ (∀ x ∈ S, ∑ i, χ i x = 1) ∧
      (∀ (x : Pt m) (s : Finset (Fin N)), (∀ i ∈ s, x ∈ tsupport (χ i)) → s.card ≤ 3 ^ m) ∧
      (∀ i, ‖kvec P (ℓ i)‖ = 1) ∧
      ∀ i, ∀ x ∈ tsupport (χ i), x ∈ S → |kvec P (ℓ i) ⬝ᵥ J x| + |kvec P (ℓ i) ⬝ᵥ f x| ≤ ζ := by
  obtain ⟨δ₁, hδ₁, h1⟩ := F3a_unif hS hJ (show 0 < ζ / 8 by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := F3a_unif hS hf (show 0 < ζ / 8 by positivity)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  obtain ⟨N, χ, c1, c2, c3, c4, c5, c6⟩ := exists_grid m (half_pos hδ) hS
  have hsmall : ∀ i, ∀ x ∈ tsupport (χ i), ∀ y ∈ tsupport (χ i), ‖x - y‖ < min δ₁ δ₂ := fun i x hx y hy =>
    (c3 i x hx y hy).trans_lt (half_lt_self hδ)
  have hphase : ∀ i, ∃ ℓ : Pt m →L[ℝ] ℝ, ‖kvec P ℓ‖ = 1 ∧
      ∀ x ∈ tsupport (χ i), x ∈ S → |kvec P ℓ ⬝ᵥ J x| + |kvec P ℓ ⬝ᵥ f x| ≤ ζ := fun i => by
    by_cases hne : ∃ y ∈ tsupport (χ i), y ∈ S
    · obtain ⟨y, hy, hyS⟩ := hne
      obtain ⟨ℓ, l1, l2, l3⟩ := Dirs.exists_phase P hP (J y) (f y)
      refine ⟨ℓ, l1, fun x hx hxS => ?_⟩
      have h3 := hsmall i x hx y hy
      have h4 := F3a_dot hζ l1 l2 (h1 x hxS y hyS (h3.trans_le (min_le_left _ _)))
      have h5 := F3a_dot hζ l1 l3 (h2 x hxS y hyS (h3.trans_le (min_le_right _ _)))
      linarith
    · obtain ⟨ℓ, l1, -, -⟩ := Dirs.exists_phase P hP 0 0
      exact ⟨ℓ, l1, fun x hx hxS => absurd ⟨x, hx, hxS⟩ hne⟩
  choose ℓ l1 l2 using hphase
  exact ⟨N, χ, ℓ, c1, c2, c4, c5, c6, l1, l2⟩

/-- `C ≤ 16 M⁴` for admissible values. -/
theorem F3b_amp_le {M : ℝ} {g : Mat4} {J f : Vec4} {b c : ℝ} (h : Adm M g J f b c) (hM : 1 ≤ M) :
    c ≤ 16 * M ^ 4 := by
  have hM0 : 0 < M := by linarith
  have h1 : c * M⁻¹ ≤ c * ip g f f := mul_le_mul_of_nonneg_left h.f_sp h.c_nonneg
  have h2 : |ip g J J| ≤ 16 * (M * (M * M)) := h.g_le.ip h.J_le h.J_le
  have h3 := (neg_le_abs (ip g J J)).trans h2
  have h4 := h.room
  have h5 : 0 < M⁻¹ := inv_pos.2 hM0
  have h6 : c * M⁻¹ ≤ 16 * (M * (M * M)) := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ hM0] at h6
  calc c ≤ 16 * (M * (M * M)) * M := h6
    _ = 16 * M ^ 4 := by ring

/-- `|g(J,f)| + √C ≤ 20 M³` for admissible values. -/
theorem F3b_psi_le {M : ℝ} {g : Mat4} {J f : Vec4} {b c : ℝ} (h : Adm M g J f b c) (hM : 1 ≤ M) :
    |ip g J f| + √c ≤ 20 * M ^ 3 := by
  have h1 : |ip g J f| ≤ 16 * (M * (M * M)) := h.g_le.ip h.J_le h.f_le
  have h3 : √c ≤ 4 * M ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc c ≤ 16 * M ^ 4 := F3b_amp_le h hM
      _ = (4 * M ^ 2) ^ 2 := by ring
  have h4 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  calc |ip g J f| + √c ≤ 16 * (M * (M * M)) + 4 * M ^ 2 := add_le_add h1 h3
    _ = 16 * M ^ 3 + 4 * M ^ 2 := by ring
    _ ≤ 20 * M ^ 3 := by linarith

/-- The trace of `c f f` changes by at most `256 M⁶ e` if the metric changes by `e`. -/
theorem F3b_trace {M : ℝ} {g g₁ : Mat4} {f : Vec4} {c e : ℝ} (hf : VLe f M) (h0 : 0 ≤ c)
    (hc : c ≤ 16 * M ^ 4) (h : MLe (g₁ - g) e) :
    |gtr g₁ (c • dyad f) - gtr g (c • dyad f)| ≤ 256 * M ^ 6 * e := by
  have h1 : gtr g₁ (c • dyad f) - gtr g (c • dyad f) = c * ip (g₁ - g) f f := by
    rw [gtr_smul, gtr_smul, gtr_dyad, gtr_dyad]
    simp only [ip, sub_mulVec, dotProduct_sub]; ring
  rw [h1, abs_mul, abs_of_nonneg h0]
  calc c * |ip (g₁ - g) f f| ≤ 16 * M ^ 4 * (16 * (e * (M * M))) :=
        mul_le_mul hc (h.ip hf hf) (abs_nonneg _) (by positivity)
    _ = 256 * M ^ 6 * e := by ring

/-- `|g₁(J₁,f)| ≤ |g(J,f)| + 32 M² (e + s)`. -/
theorem F3b_cross {M : ℝ} {g g₁ : Mat4} {J J₁ f : Vec4} {e s : ℝ} (hM : 1 ≤ M) (hg : MLe g₁ M) (hJ : VLe J₁ M)
    (hf : VLe f M) (he : 0 ≤ e) (he1 : e ≤ 1) (h : MLe (g₁ - g) e) (h' : VLe (J₁ - J) s) :
    |ip g₁ J₁ f| ≤ |ip g J f| + 32 * M ^ 2 * (e + s) := by
  have h1 : ip g₁ J₁ f = ip g J f + (ip (g₁ - g) J₁ f + ip g (J₁ - J) f) := by
    rw [ip_sub_left]
    simp only [ip, sub_mulVec, dotProduct_sub]; ring
  have h2 : MLe g (2 * M) := fun a b => by
    have h3 : g a b = g₁ a b - (g₁ - g) a b := by simp
    rw [h3]
    have h4 := (abs_sub (g₁ a b) ((g₁ - g) a b)).trans (add_le_add (hg a b) (h a b))
    linarith
  have h5 := h.ip hJ hf
  have h6 := h2.ip h' hf
  have h7 : 0 ≤ M ^ 2 * e := by positivity
  rw [h1]
  calc |ip g J f + (ip (g₁ - g) J₁ f + ip g (J₁ - J) f)|
      ≤ |ip g J f| + (|ip (g₁ - g) J₁ f| + |ip g (J₁ - J) f|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ |ip g J f| + (16 * (e * (M * M)) + 16 * (2 * M * (s * M))) := by linarith
    _ = |ip g J f| + (32 * M ^ 2 * (e + s) - 16 * (M ^ 2 * e)) := by ring
    _ ≤ |ip g J f| + 32 * M ^ 2 * (e + s) := by linarith

/-- The bound of the values for `Adm.after`: it is also a bound of `J₂ - J₁`. -/
def F3b_N (K₀ : ℝ → ℝ) (M : ℝ) : ℝ := max M 1 + K₀ M * (20 * max M 1 ^ 3) + 1

/-- The constant. `Ka` is the constant of D5. -/
def F3b_G (K₀ Ka : ℝ → ℝ) (M : ℝ) : ℝ :=
  max M 1 + (K₀ M + 1) * Ka (F3b_N K₀ M) + (K₀ M + 2 + 256 * max M 1 ^ 6) + (1 + K₀ M * (32 * max M 1 ^ 2 + 1))

theorem F3b_N_mono {K₀ : ℝ → ℝ} (hK₀ : IsConst K₀) : Monotone (F3b_N K₀) := by
  intro M M' h
  have h1 := max_le_max_right (1:ℝ) h
  have h2 := hK₀.1 h
  have h3 := hK₀.2 M
  have h4 : (0:ℝ) ≤ max M 1 := by positivity
  have h5 : (0:ℝ) ≤ K₀ M := by linarith
  have h6 : (0:ℝ) ≤ K₀ M' := by linarith
  simp only [F3b_N]
  gcongr

theorem F3b_G_mono {K₀ Ka : ℝ → ℝ} (hK₀ : IsConst K₀) (hKa : IsConst Ka) : Monotone (F3b_G K₀ Ka) := by
  intro M M' h
  have h1 := max_le_max_right (1:ℝ) h
  have h2 := hK₀.1 h
  have h3 := hK₀.2 M
  have h4 : (0:ℝ) ≤ max M 1 := by positivity
  have h5 : (0:ℝ) ≤ K₀ M := by linarith
  have h6 : (0:ℝ) ≤ K₀ M' := by linarith
  have h7 := hKa.1 (F3b_N_mono hK₀ h)
  have h8 : (0:ℝ) ≤ Ka (F3b_N K₀ M) := by have := hKa.2 (F3b_N K₀ M); linarith
  simp only [F3b_G]
  gcongr

/-- What is needed of the constant. -/
theorem F3b_G_props {K₀ Ka : ℝ → ℝ} (hK₀ : IsConst K₀) (hKa : IsConst Ka) (M : ℝ) :
    max M 1 ≤ F3b_G K₀ Ka M ∧ (K₀ M + 1) * Ka (F3b_N K₀ M) ≤ F3b_G K₀ Ka M ∧
      Ka (F3b_N K₀ M) ≤ F3b_G K₀ Ka M ∧ K₀ M + 2 + 256 * max M 1 ^ 6 ≤ F3b_G K₀ Ka M ∧
      1 + K₀ M * (32 * max M 1 ^ 2 + 1) ≤ F3b_G K₀ Ka M := by
  have h3 := hK₀.2 M
  have h4 : (1:ℝ) ≤ max M 1 := le_max_right _ _
  have h8 := hKa.2 (F3b_N K₀ M)
  have h9 : Ka (F3b_N K₀ M) ≤ (K₀ M + 1) * Ka (F3b_N K₀ M) := by nlinarith
  have h10 : (0:ℝ) ≤ max M 1 ^ 6 := by positivity
  have h11 : 0 ≤ K₀ M * (32 * max M 1 ^ 2 + 1) := by
    have : (0:ℝ) ≤ K₀ M := by linarith
    positivity
  simp only [F3b_G]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **F3b. One more patch, at one point.** `(g,J)` original values, `(g₁,J₁)` values after some patches (amplitude
`c₀` done, `c` left), `(g₂,J₂)` after one more patch of amplitude `c₁ ≤ c` with the estimates of E4. All constants
are controlled by the bound `M₁` of the present values. `ψ` bounds `|g(J,f)| + √(c₀ + c)`.
Proof: `Adm.after` with the bound `M₁ + K₀(M₁) 20 M₁³ + 1`, `StepErr.trans`, `StepSize.trans`, D1,
`c ≤ 16 M₁⁴`, `|g₁(J₁,f)| ≤ |g(J,f)| + K(e + s)`. -/
theorem term_chain {K₀ : ℝ → ℝ} (hK₀ : IsConst K₀) : ∃ G : ℝ → ℝ, IsConst G ∧ (∀ M, M ≤ G M) ∧ (∀ M, K₀ M ≤ G M) ∧
    ∀ {m : ℕ} (P : Fin 4 → Pt m) (x : Pt m) (g g₁ g₂ : Pt m → Mat4) (J J₁ J₂ : Pt m → Vec4) (f k : Vec4)
    (M₁ b c₀ c c₁ e η s ψ : ℝ), 1 ≤ M₁ → Adm M₁ (g₁ x) (J₁ x) f b c → 0 ≤ c₁ → c₁ ≤ c → 0 ≤ c₀ →
    IsLorentzian (g₂ x) → 0 < e → G M₁ * e ≤ 1 → 0 ≤ η → η ≤ e → 0 ≤ s → 0 ≤ ψ →
    |ip (g x) (J x) f| + √(c₀ + c) ≤ ψ →
    MLe (g₁ x - g x) e → StepErr P g J g₁ J₁ b (c₀ • dyad f) x e → StepSize P g J g₁ J₁ x s →
    |k ⬝ᵥ J₁ x| + |k ⬝ᵥ f| ≤ e → MLe (g₂ x - g₁ x) η →
    StepErr P g₁ J₁ g₂ J₂ b (c₁ • dyad f) x (K₀ M₁ * (|k ⬝ᵥ J₁ x| + |k ⬝ᵥ f|) + η) →
    StepSize P g₁ J₁ g₂ J₂ x (K₀ M₁ * (|ip (g₁ x) (J₁ x) f| + √c₁) + η) →
    (∀ v, VLe v 1 → |v ⬝ᵥ J₂ x| ≤ K₀ M₁ * (|v ⬝ᵥ J₁ x| + |v ⬝ᵥ f| + |k ⬝ᵥ J₁ x| + |k ⬝ᵥ f|) + η) →
      Adm (G M₁) (g₂ x) (J₂ x) f b (c - c₁) ∧ MLe (g₂ x - g x) (G M₁ * e) ∧
      StepErr P g J g₂ J₂ b ((c₀ + c₁) • dyad f) x (G M₁ * e) ∧ StepSize P g J g₂ J₂ x (G M₁ * (ψ + s + e)) ∧
      ∀ v, VLe v 1 → |v ⬝ᵥ J₂ x| + |v ⬝ᵥ f| ≤ G M₁ * (|v ⬝ᵥ J₁ x| + |v ⬝ᵥ f| + e) := by
  obtain ⟨Ka, hKa, hKa', hafter⟩ := Adm.after
  refine ⟨F3b_G K₀ Ka, ⟨F3b_G_mono hK₀ hKa, fun M => ?_⟩, fun M => ?_, fun M => ?_, ?_⟩
  · exact (le_max_right M 1).trans (F3b_G_props hK₀ hKa M).1
  · exact (le_max_left M 1).trans (F3b_G_props hK₀ hKa M).1
  · have h1 := (F3b_G_props hK₀ hKa M).2.2.2.1
    have h2 : (0:ℝ) ≤ max M 1 ^ 6 := by positivity
    linarith
  intro m P x g g₁ g₂ J J₁ J₂ f k M₁ b c₀ c c₁ e η s ψ hM hA hc₁ hcc hc₀ hlor he hGe hη hηe hs hψ hψ' hgg herr hsz
    hk hgg' herr' hsz' hv
  obtain ⟨p1, p2, p3, p4, p5⟩ := F3b_G_props hK₀ hKa M₁
  have hN : F3b_N K₀ M₁ = M₁ + K₀ M₁ * (20 * M₁ ^ 3) + 1 := by simp only [F3b_N, max_eq_left hM]
  rw [max_eq_left hM] at p1 p4 p5
  set G := F3b_G K₀ Ka M₁ with hG
  set N := F3b_N K₀ M₁ with hNdef
  have hK1 := hK₀.2 M₁
  have hK0 : 0 ≤ K₀ M₁ := by linarith
  have hKa1 := hKa.2 N
  have hKa0 : 0 < Ka N := by linarith
  have hM0 : 0 < M₁ := by linarith
  have he1 : e ≤ 1 := by nlinarith
  have hMN : M₁ ≤ N := by
    have : 0 ≤ K₀ M₁ * (20 * M₁ ^ 3) := by positivity
    linarith
  have hκ : K₀ M₁ * (|k ⬝ᵥ J₁ x| + |k ⬝ᵥ f|) ≤ K₀ M₁ * e := mul_le_mul_of_nonneg_left hk hK0
  have hsq : √c₁ ≤ √c := Real.sqrt_le_sqrt hcc
  have hsq' : √c₁ ≤ √(c₀ + c) := Real.sqrt_le_sqrt (by linarith)
  have hsmall : ∀ y, y ≤ (K₀ M₁ + 1) * e → y ≤ (Ka N)⁻¹ := fun y hy => by
    rw [← one_div, le_div_iff₀ hKa0]
    calc y * Ka N ≤ (K₀ M₁ + 1) * e * Ka N := mul_le_mul_of_nonneg_right hy hKa0.le
      _ = (K₀ M₁ + 1) * Ka N * e := by ring
      _ ≤ G * e := mul_le_mul_of_nonneg_right p2 he.le
      _ ≤ 1 := hGe
  have hKe : 0 ≤ K₀ M₁ * e := by positivity
  refine ⟨?_, fun a a' => ?_, ?_, ?_, fun v hv1 => ?_⟩
  · -- admissible values
    refine (hafter N (g₁ x) (g₂ x) (J₁ x) (J₂ x) f b c c₁ (hM.trans hMN) (hA.mono hM hMN) hc₁ hcc hlor
      (hgg'.mono (hsmall η (by linarith))) (hsz'.cur.mono ?_) ?_).mono hKa1 p3
    · have h1 := F3b_psi_le hA hM
      have h2 : K₀ M₁ * (|ip (g₁ x) (J₁ x) f| + √c₁) ≤ K₀ M₁ * (20 * M₁ ^ 3) :=
        mul_le_mul_of_nonneg_left (by linarith) hK0
      linarith
    · have h1 := herr'.norm
      rw [gtr_smul, gtr_dyad] at h1
      exact h1.trans (hsmall _ (by linarith))
  · -- the metric
    have h1 : (g₂ x - g x) a a' = (g₂ x - g₁ x) a a' + (g₁ x - g x) a a' := by simp
    rw [h1]
    have h2 := (abs_add_le ((g₂ x - g₁ x) a a') ((g₁ x - g x) a a')).trans (add_le_add (hgg' a a') (hgg a a'))
    have h3 : 2 * e ≤ G * e := mul_le_mul_of_nonneg_right
      (by have : (0:ℝ) ≤ M₁ ^ 6 := by positivity
          linarith) he.le
    linarith
  · -- the errors
    have h1 := F3b_trace hA.f_le hc₁ (hcc.trans (F3b_amp_le hA hM)) hgg
    have h2 := herr.trans P herr' h1 (by positivity)
    rw [← add_smul] at h2
    have h3 : e + (K₀ M₁ * (|k ⬝ᵥ J₁ x| + |k ⬝ᵥ f|) + η) + 256 * M₁ ^ 6 * e ≤ G * e := by
      have h4 : (K₀ M₁ + 2 + 256 * M₁ ^ 6) * e ≤ G * e := mul_le_mul_of_nonneg_right p4 he.le
      linarith
    exact ⟨h2.tensor.mono h3, h2.norm.trans h3, h2.trace.trans h3⟩
  · -- the size
    have h1 := F3b_cross hM hA.g_le hA.J_le hA.f_le he.le he1 hgg hsz.cur
    have h2 := hsz.trans P hsz'
    have h3 : s + (K₀ M₁ * (|ip (g₁ x) (J₁ x) f| + √c₁) + η) ≤ G * (ψ + s + e) := by
      have h4 : K₀ M₁ * (|ip (g₁ x) (J₁ x) f| + √c₁) ≤ K₀ M₁ * (ψ + 32 * M₁ ^ 2 * (e + s)) :=
        mul_le_mul_of_nonneg_left (by linarith) hK0
      have h5 : (1 + K₀ M₁ * (32 * M₁ ^ 2 + 1)) * (ψ + s + e) ≤ G * (ψ + s + e) :=
        mul_le_mul_of_nonneg_right p5 (by linarith)
      have h6 : 0 ≤ K₀ M₁ * (32 * M₁ ^ 2) * ψ := by positivity
      have h7 : 0 ≤ K₀ M₁ * (s + e) := by positivity
      linarith
    exact ⟨h2.cur.mono h3, fun c' d a a' => (h2.d2 c' d a a').trans h3⟩
  · -- the phases
    have h1 := hv v hv1
    set y := |v ⬝ᵥ J₁ x| + |v ⬝ᵥ f| with hy
    have hy0 : 0 ≤ y := by positivity
    have h2 : |v ⬝ᵥ f| ≤ y := by have := abs_nonneg (v ⬝ᵥ J₁ x); linarith
    have h3 : (K₀ M₁ + 2) * (y + e) ≤ G * (y + e) := mul_le_mul_of_nonneg_right
      (by have : (0:ℝ) ≤ M₁ ^ 6 := by positivity
          linarith) (by linarith)
    have h4 : K₀ M₁ * (y + |k ⬝ᵥ J₁ x| + |k ⬝ᵥ f|) = K₀ M₁ * y + K₀ M₁ * (|k ⬝ᵥ J₁ x| + |k ⬝ᵥ f|) := by ring
    rw [h4] at h1
    linarith

/-- The size constant after `ν` steps: `H₀ = 0`, `H_{ν+1}(M) = G(G^ν M)(1 + H_ν(M))`. -/
def sizeConst (G : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | ν + 1, M => G (G^[ν] M) * (1 + sizeConst G ν M)

lemma iterate_isConst {G : ℝ → ℝ} (hG : IsConst G) (hG' : ∀ M, M ≤ G M) (ν : ℕ) :
    Monotone (G^[ν]) ∧ (∀ M, M ≤ G^[ν] M) ∧ ∀ μ, ν ≤ μ → ∀ M, G^[ν] M ≤ G^[μ] M := by
  have h2 : ∀ n M, M ≤ G^[n] M := fun n => by
    induction n with
    | zero => intro M; exact le_rfl
    | succ n ih => intro M; rw [Function.iterate_succ_apply']; exact (ih M).trans (hG' _)
  refine ⟨hG.1.iterate ν, h2 ν, fun μ h M => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact h2 d _

lemma sizeConst_props {G : ℝ → ℝ} (hG : IsConst G) (hG' : ∀ M, M ≤ G M) (ν : ℕ) :
    (∀ M, 0 ≤ sizeConst G ν M) ∧ Monotone (sizeConst G ν) ∧ ∀ μ, ν ≤ μ → ∀ M, sizeConst G ν M ≤ sizeConst G μ M := by
  have h1 : ∀ n M, 0 ≤ sizeConst G n M := fun n => by
    induction n with
    | zero => intro M; exact le_rfl
    | succ n ih =>
      intro M
      have := hG.2 (G^[n] M)
      have := ih M
      simp only [sizeConst]; positivity
  have h2 : ∀ n, Monotone (sizeConst G n) := fun n => by
    induction n with
    | zero => intro M M' _; exact le_rfl
    | succ n ih =>
      intro M M' h
      have h3 := hG.1 ((iterate_isConst hG hG' n).1 h)
      have h4 := ih h
      have h5 := h1 n M
      have h6 := hG.2 (G^[n] M')
      simp only [sizeConst]
      exact mul_le_mul h3 (by linarith) (by linarith) (by linarith)
  have h3 : ∀ n M, sizeConst G n M ≤ sizeConst G (n + 1) M := fun n M => by
    have h4 := hG.2 (G^[n] M)
    have h5 := h1 n M
    simp only [sizeConst]; nlinarith
  exact ⟨h1 ν, h2 ν, fun μ h M => monotone_nat_of_le_succ (f := fun n => sizeConst G n M) (fun n => h3 n M) h⟩

/-- The condition on the state after the patches in `s`, at the point `x`; `ν` of them contain `x`. -/
structure PatchInv {N : ℕ} (g : Pt m → Mat4) (J f : Pt m → Vec4) (b C : Pt m → ℝ) (χ : Fin N → Pt m → ℝ)
    (ℓ : Fin N → Pt m →L[ℝ] ℝ) (G : ℝ → ℝ) (M E ζ : ℝ) (s : Finset (Fin N)) (g₁ : Pt m → Mat4) (J₁ : Pt m → Vec4)
    (x : Pt m) (ν : ℕ) : Prop where
  close : MLe (g₁ x - g x) (E ^ ν * ζ)
  err : StepErr P g J g₁ J₁ (b x) ((∑ i ∈ s, χ i x * C x) • dyad (f x)) x (E ^ ν * ζ)
  phase : ∀ i, x ∈ tsupport (χ i) → |kvec P (ℓ i) ⬝ᵥ J₁ x| + |kvec P (ℓ i) ⬝ᵥ f x| ≤ E ^ ν * ζ
  adm : ∀ M₁, 1 ≤ M₁ → M₁ ≤ M → Adm M₁ (g x) (J x) (f x) (b x) (C x) →
    Adm (G^[ν] M₁) (g₁ x) (J₁ x) (f x) (b x) (C x - ∑ i ∈ s, χ i x * C x) ∧
    StepSize P g J g₁ J₁ x (sizeConst G ν M₁ * (|ip (g x) (J x) (f x)| + √(C x)) + E ^ ν * ζ)

/-- **F3. One term** (Proposition 4.2 with Lemma 4.3). For every admissible term `C f f` with compact support and
every `η > 0` there is a step with error `≤ η`; its size at `x` is `≤ K(M₁)(|g(J,f)| + √C) + η` for every bound
`M₁` of the values at `x`.
Proof: F3a; induction over the set of patches that are done, with `PatchInv`; E4 for the next patch, with the bound
`G^d(M)`, `d = 3^m`; F3b at the points of the patch; at the other points nothing changes (`Move.off_all`). -/
theorem one_term (hP : Dirs P) : ∃ K : ℝ → ℝ, IsConst K ∧ ∀ (M : ℝ) (Ω : Set (Pt m)) (g : Pt m → Mat4)
    (J f : Pt m → Vec4) (b C : Pt m → ℝ), 1 ≤ M → IsOpen Ω → ContDiffOn ℝ ∞ g Ω → ContDiffOn ℝ ∞ J Ω →
    ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ b Ω → ContDiffOn ℝ ∞ C Ω → (∀ x ∈ Ω, IsLorentzian (g x)) →
    IsCompact (tsupport C) → tsupport C ⊆ Ω → (∀ x ∈ tsupport C, Adm M (g x) (J x) (f x) (b x) (C x)) →
    ∀ η : ℝ, 0 < η → ∃ (g' : Pt m → Mat4) (J' : Pt m → Vec4), Move P Ω (tsupport C) η g J g' J' ∧
      ∀ x ∈ tsupport C, StepErr P g J g' J' (b x) (C x • dyad (f x)) x η ∧
        ∀ M₁, 1 ≤ M₁ → Adm M₁ (g x) (J x) (f x) (b x) (C x) →
          StepSize P g J g' J' x (K M₁ * (|ip (g x) (J x) (f x)| + √(C x)) + η) := by
  classical
  obtain ⟨K₀, hK₀, hE4⟩ := patch_step P
  obtain ⟨G, hG, hG', hGK, hch⟩ := term_chain hK₀
  set d := 3 ^ m with hd
  refine ⟨fun M => 1 + sizeConst G d M, ⟨fun M M' h => ?_, fun M => ?_⟩, ?_⟩
  · have := (sizeConst_props hG hG' d).2.1 h; simpa using this
  · have := (sizeConst_props hG hG' d).1 M; linarith
  intro M Ω g J f b C hM hΩ hg hJ hf hb hC hlor hS hSΩ hadm η hη
  set S := tsupport C with hSdef
  -- constants
  set Mt := G^[d] M with hMt
  have hMt1 : 1 ≤ Mt := hM.trans ((iterate_isConst hG hG' d).2.1 M)
  set E := 2 * G Mt with hE
  have hGMt := hG.2 Mt
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hEp : ∀ n : ℕ, 0 < E ^ n := fun n => pow_pos hE0 n
  set ζ := min η 1 / E ^ (d + 1) with hζ
  have hζ0 : 0 < ζ := div_pos (lt_min hη one_pos) (hEp _)
  have hsmall : ∀ ν ≤ d + 1, E ^ ν * ζ ≤ min η 1 := fun ν hν => by
    calc E ^ ν * ζ ≤ E ^ (d + 1) * ζ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE1 hν) hζ0.le
      _ = min η 1 := by rw [hζ]; field_simp
  obtain ⟨N, χ, ℓ, c1, c2, c3, c4, c5, c6, c7⟩ := exists_patches P hP hS (hJ.continuousOn.mono hSΩ)
    (hf.continuousOn.mono hSΩ) hζ0
  -- the accuracy of one patch
  set ηp := ζ / (N + 1) with hηp
  have hN0 : (0:ℝ) < N + 1 := by positivity
  have hηp0 : 0 < ηp := div_pos hζ0 hN0
  have hηp1 : ηp ≤ ζ := div_le_self hζ0.le (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])
  have hC0 : ∀ x ∈ S, 0 ≤ C x := fun x hx => (hadm x hx).c_nonneg
  let cnt : Finset (Fin N) → Pt m → ℕ := fun s x => (s.filter fun i => x ∈ tsupport (fun y => χ i y * C y)).card
  have hcnt : ∀ s x, cnt s x ≤ d := fun s x => c5 x _ fun i hi => by
    have := (Finset.mem_filter.1 hi).2
    exact tsupport_mul_subset_left this
  -- the induction
  have key : ∀ s : Finset (Fin N), ∃ (g₁ : Pt m → Mat4) (J₁ : Pt m → Vec4), Move P Ω S (s.card * ηp) g J g₁ J₁ ∧
      ∀ x ∈ S, PatchInv P g J f b C χ ℓ G M E ζ s g₁ J₁ x (cnt s x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨g, J, Move.refl P (by simp) hg hJ hlor, fun x hx => ?_⟩
      have h0 : cnt ∅ x = 0 := by simp [cnt]
      rw [h0]
      refine ⟨fun a a' => by simpa using hζ0.le, ⟨fun a a' => ?_, ?_, ?_⟩, fun i hi => ?_, fun M₁ h1 h2 h3 => ⟨?_, ?_⟩⟩
      · simp only [Finset.sum_empty, zero_smul, smul_zero, sub_zero, sub_self, Matrix.zero_apply, abs_zero]
        positivity
      · have : gtr (g x) (0 : Mat4) = 0 := by simp [gtr]
        simp only [Finset.sum_empty, zero_smul, this, add_zero, sub_self, abs_zero]; positivity
      · simp only [sub_self, abs_zero]; positivity
      · simpa using c7 i x hi hx
      · simpa using h3
      · refine ⟨fun a => ?_, fun c d' a a' => ?_⟩
        · simp only [sub_self, Pi.zero_apply, abs_zero, sizeConst, zero_mul, zero_add]; positivity
        · simp only [sub_self, abs_zero, sizeConst, zero_mul, zero_add]; positivity
    | insert i s his ih =>
      obtain ⟨g₁, J₁, hm, hinv⟩ := ih
      set Ci : Pt m → ℝ := fun y => χ i y * C y with hCi
      have hsub1 : tsupport Ci ⊆ tsupport (χ i) := tsupport_mul_subset_left
      have hsub2 : tsupport Ci ⊆ S := tsupport_mul_subset_right
      have hcount : ∀ x, x ∈ tsupport Ci → cnt (insert i s) x = cnt s x + 1 := fun x hx => by
        simp only [cnt]
        rw [Finset.filter_insert, if_pos hx, Finset.card_insert_of_notMem]
        simp [his]
      have hcount' : ∀ x, x ∉ tsupport Ci → cnt (insert i s) x = cnt s x := fun x hx => by
        simp only [cnt]
        rw [Finset.filter_insert, if_neg hx]
      have hlt : ∀ x, x ∈ tsupport Ci → cnt s x + 1 ≤ d := fun x hx => by
        rw [← hcount x hx]; exact hcnt _ _
      have hrem : ∀ x ∈ S, χ i x * C x ≤ C x - ∑ i ∈ s, χ i x * C x := fun x hx => by
        have h1 : ∑ i' ∈ insert i s, χ i' x ≤ 1 :=
          (Finset.sum_le_univ_sum_of_nonneg fun i' => c2 i' x).trans (c3 x)
        rw [Finset.sum_insert his] at h1
        rw [← Finset.sum_mul]
        nlinarith [hC0 x hx]
      -- the bound on the patch
      have hadm₁ : ∀ x ∈ tsupport Ci, Adm Mt (g₁ x) (J₁ x) (f x) (b x) (C x - ∑ i ∈ s, χ i x * C x) := fun x hx => by
        have h1 := ((hinv x (hsub2 hx)).adm M hM le_rfl (hadm x (hsub2 hx))).1
        exact h1.mono (hM.trans ((iterate_isConst hG hG' _).2.1 M))
          ((iterate_isConst hG hG' _).2.2 d (hcnt s x) M)
      have hadm₂ : ∀ x ∈ tsupport Ci, Adm Mt (g₁ x) (J₁ x) (f x) (b x) (Ci x) := fun x hx =>
        (hadm₁ x hx).of_le hMt1 (mul_nonneg (c2 i x) (hC0 x (hsub2 hx))) (hrem x (hsub2 hx))
      have hphase : ∀ x ∈ tsupport Ci,
          K₀ Mt * (|kvec P (ℓ i) ⬝ᵥ J₁ x| + |kvec P (ℓ i) ⬝ᵥ f x|) ≤ 1 := fun x hx => by
        have h1 := (hinv x (hsub2 hx)).phase i (hsub1 hx)
        have h2 : K₀ Mt ≤ E := by have := hGK Mt; linarith
        have h3 : 0 ≤ K₀ Mt := by have := hK₀.2 Mt; linarith
        calc _ ≤ E * (E ^ cnt s x * ζ) := mul_le_mul h2 h1 (by positivity) hE0.le
          _ = E ^ (cnt s x + 1) * ζ := by ring
          _ ≤ min η 1 := hsmall _ (by have := hlt x hx; omega)
          _ ≤ 1 := min_le_right _ _
      obtain ⟨g₂, J₂, hm₂, hst⟩ := hE4 Mt Ω g₁ J₁ f b Ci (ℓ i) hMt1 hΩ hm.smooth_g hm.smooth_J hf hb
        ((c1 i).contDiffOn.mul hC) hm.lorentz (hS.of_isClosed_subset (isClosed_tsupport _) hsub2) (hsub2.trans hSΩ)
        hadm₂ (c6 i) hphase ηp hηp0
      refine ⟨g₂, J₂, ?_, fun x hx => ?_⟩
      · have h1 := (hm.trans P hm₂ hΩ hg).mono P (Set.union_subset subset_rfl hsub2) (e' := (insert i s).card * ηp)
          (by rw [Finset.card_insert_of_notMem his]; push_cast; linarith)
        exact h1
      · have hI := hinv x hx
        by_cases hxi : x ∈ tsupport Ci
        · -- a point of the patch
          rw [hcount x hxi]
          set ν := cnt s x with hν
          have hνd := hlt x hxi
          have hxΩ := hSΩ hx
          have he0 : 0 < E ^ ν * ζ := mul_pos (hEp _) hζ0
          have hηe : ηp ≤ E ^ ν * ζ := hηp1.trans (le_mul_of_one_le_left hζ0.le (one_le_pow₀ hE1))
          have hG2 : ∀ M₁, M₁ ≤ M → G (G^[ν] M₁) ≤ G Mt := fun M₁ h =>
            hG.1 (((iterate_isConst hG hG' ν).1 h).trans ((iterate_isConst hG hG' ν).2.2 d (by omega) M))
          have hesucc : ∀ M₁, M₁ ≤ M → G (G^[ν] M₁) * (2 * (E ^ ν * ζ)) ≤ E ^ (ν + 1) * ζ := fun M₁ h => by
            calc _ ≤ G Mt * (2 * (E ^ ν * ζ)) := mul_le_mul_of_nonneg_right (hG2 M₁ h) (by positivity)
              _ = E ^ (ν + 1) * ζ := by rw [hE]; ring
          have hG0 : ∀ y, 0 < G y := fun y => by have := hG.2 y; linarith
          have hesucc' : ∀ M₁, M₁ ≤ M → G (G^[ν] M₁) * (E ^ ν * ζ) ≤ E ^ (ν + 1) * ζ := fun M₁ h =>
            le_trans (mul_le_mul_of_nonneg_left (by linarith) (hG0 _).le) (hesucc M₁ h)
          have hsum : ∑ i' ∈ insert i s, χ i' x * C x = ∑ i' ∈ s, χ i' x * C x + χ i x * C x := by
            rw [Finset.sum_insert his, add_comm]
          have hS0 : 0 ≤ ∑ i' ∈ s, χ i' x * C x :=
            Finset.sum_nonneg fun i' _ => mul_nonneg (c2 i' x) (hC0 x hx)
          -- everything for a bound `M₁ ≤ M` of the initial values
          have main : ∀ M₁, 1 ≤ M₁ → M₁ ≤ M → Adm M₁ (g x) (J x) (f x) (b x) (C x) → _ := fun M₁ h1 h2 h3 =>
            have hMν : 1 ≤ G^[ν] M₁ := h1.trans ((iterate_isConst hG hG' ν).2.1 M₁)
            have hA := hI.adm M₁ h1 h2 h3
            have hA' := hA.1.of_le hMν (mul_nonneg (c2 i x) (hC0 x hx)) (hrem x hx)
            have hst' := hst x hxi _ hMν hA'
            hch P x g g₁ g₂ J J₁ J₂ (f x) (kvec P (ℓ i)) (G^[ν] M₁) (b x) (∑ i' ∈ s, χ i' x * C x)
              (C x - ∑ i' ∈ s, χ i' x * C x) (χ i x * C x) (E ^ ν * ζ) ηp
              (sizeConst G ν M₁ * (|ip (g x) (J x) (f x)| + √(C x)) + E ^ ν * ζ)
              (|ip (g x) (J x) (f x)| + √(C x)) hMν hA.1 (mul_nonneg (c2 i x) (hC0 x hx)) (hrem x hx) hS0
              (hm₂.lorentz x hxΩ) he0
              ((hesucc' M₁ h2).trans ((hsmall _ (by omega)).trans (min_le_right _ _))) hηp0.le hηe
              (add_nonneg (mul_nonneg ((sizeConst_props hG hG' ν).1 M₁) (by positivity)) he0.le) (by positivity)
              (by rw [add_sub_cancel]) hI.close hI.err hA.2 (hI.phase i (hsub1 hxi)) (hm₂.close x hxΩ).1
              hst'.1 hst'.2.1 hst'.2.2
          obtain ⟨-, r2, r3, -, r5⟩ := main M hM le_rfl (hadm x hx)
          refine ⟨r2.mono (hesucc' M le_rfl), ?_, fun i' hi' => ?_, fun M₁ h1 h2 h3 => ?_⟩
          · rw [hsum]
            have h4 := hesucc' M le_rfl
            exact ⟨r3.tensor.mono h4, r3.norm.trans h4, r3.trace.trans h4⟩
          · have h4 : VLe (kvec P (ℓ i')) 1 := (vLe_iff zero_le_one).2 (c6 i').le
            refine (r5 _ h4).trans (le_trans ?_ (hesucc M le_rfl))
            have h5 := hI.phase i' hi'
            exact mul_le_mul_of_nonneg_left (by linarith) (hG0 _).le
          · obtain ⟨t1, -, -, t4, -⟩ := main M₁ h1 h2 h3
            rw [Function.iterate_succ_apply', hsum]
            refine ⟨by rw [← sub_sub]; exact t1, ?_⟩
            have h6 : G (G^[ν] M₁) * ((|ip (g x) (J x) (f x)| + √(C x))
                + (sizeConst G ν M₁ * (|ip (g x) (J x) (f x)| + √(C x)) + E ^ ν * ζ) + E ^ ν * ζ)
                ≤ sizeConst G (ν + 1) M₁ * (|ip (g x) (J x) (f x)| + √(C x)) + E ^ (ν + 1) * ζ := by
              have h7 := hesucc M₁ h2
              simp only [sizeConst]
              linarith [h7]
            exact ⟨t4.cur.mono h6, fun c d' a a' => (t4.d2 c d' a a').trans h6⟩
        · -- a point outside the patch: nothing changes
          rw [hcount' x hxi]
          obtain ⟨o1, o2, -, o4, o5, o6⟩ := hm₂.off_all P (isClosed_tsupport _) hxi
          have h0 : χ i x * C x = 0 := image_eq_zero_of_notMem_tsupport (f := Ci) hxi
          have hsum : ∑ i' ∈ insert i s, χ i' x * C x = ∑ i' ∈ s, χ i' x * C x := by
            rw [Finset.sum_insert his, h0, zero_add]
          have o4' : ∀ c d' a a', pd P c (pd P d' fun y => g₂ y a a') x = pd P c (pd P d' fun y => g₁ y a a') x :=
            fun c d' a a' => congrFun (congrFun (congrFun (congrFun o4 c) d') a) a'
          refine ⟨by rw [o1]; exact hI.close, ?_, fun i' hi' => by rw [o2]; exact hI.phase i' hi',
            fun M₁ h1 h2 h3 => ?_⟩
          · rw [hsum]
            refine ⟨?_, ?_, ?_⟩
            · rw [o2, o5]; exact hI.err.tensor
            · rw [o1, o2]; exact hI.err.norm
            · rw [o6]; exact hI.err.trace
          · rw [hsum, o1, o2]
            refine ⟨(hI.adm M₁ h1 h2 h3).1, ⟨by rw [o2]; exact (hI.adm M₁ h1 h2 h3).2.cur, fun c d' a a' => ?_⟩⟩
            rw [o4']; exact (hI.adm M₁ h1 h2 h3).2.d2 c d' a a'
  -- the end
  obtain ⟨g₁, J₁, hm, hinv⟩ := key Finset.univ
  refine ⟨g₁, J₁, hm.mono P subset_rfl ?_, fun x hx => ?_⟩
  · have h1 := (hsmall 0 (Nat.zero_le _)).trans (min_le_left _ _)
    have h2 : ((Finset.univ : Finset (Fin N)).card : ℝ) * ηp ≤ ζ := by
      rw [Finset.card_univ, Fintype.card_fin, hηp, mul_div_assoc', div_le_iff₀ hN0]
      nlinarith
    linarith
  · have hI := hinv x hx
    have h1 : E ^ cnt Finset.univ x * ζ ≤ η := (hsmall _ (by have := hcnt Finset.univ x; omega)).trans (min_le_left _ _)
    have h2 : ∑ i, χ i x * C x = C x := by rw [← Finset.sum_mul, c4 x hx, one_mul]
    have h3 := hI.err
    rw [h2] at h3
    refine ⟨⟨h3.tensor.mono h1, h3.norm.trans h1, h3.trace.trans h1⟩, fun M₁ hM₁ hA => ?_⟩
    obtain ⟨M₂, m1, m2, m3, m4⟩ : ∃ M₂, 1 ≤ M₂ ∧ M₂ ≤ M ∧ M₂ ≤ M₁ ∧ Adm M₂ (g x) (J x) (f x) (b x) (C x) := by
      rcases le_total M₁ M with h | h
      · exact ⟨M₁, hM₁, h, le_rfl, hA⟩
      · exact ⟨M, hM, le_rfl, h, hadm x hx⟩
    have h4 := (hI.adm M₂ m1 m2 m4).2
    have h5 : sizeConst G (cnt Finset.univ x) M₂ ≤ 1 + sizeConst G d M₁ := by
      have h6 := (sizeConst_props hG hG' _).2.2 d (hcnt Finset.univ x) M₂
      have h7 := (sizeConst_props hG hG' d).2.1 m3
      linarith
    have h8 : sizeConst G (cnt Finset.univ x) M₂ * (|ip (g x) (J x) (f x)| + √(C x)) + E ^ cnt Finset.univ x * ζ
        ≤ (1 + sizeConst G d M₁) * (|ip (g x) (J x) (f x)| + √(C x)) + η :=
      add_le_add (mul_le_mul_of_nonneg_right h5 (by positivity)) h1
    exact ⟨h4.cur.mono h8, fun c d' a a' => (h4.d2 c d' a a').trans h8⟩

/-! ## F4. Finitely many terms -/

/-- `C ≤ 16 M⁴` for admissible values. -/
theorem F4a_amp_le {M : ℝ} {g : Mat4} {J f : Vec4} {b c : ℝ} (h : Adm M g J f b c) (hM : 1 ≤ M) :
    c ≤ 16 * M ^ 4 := by
  have hM0 : 0 < M := by linarith
  have h1 : c * M⁻¹ ≤ c * ip g f f := mul_le_mul_of_nonneg_left h.f_sp h.c_nonneg
  have h2 : |ip g J J| ≤ 16 * (M * (M * M)) := h.g_le.ip h.J_le h.J_le
  have h3 := (neg_le_abs (ip g J J)).trans h2
  have h4 := h.room
  have h5 : 0 < M⁻¹ := inv_pos.2 hM0
  have h6 : c * M⁻¹ ≤ 16 * (M * (M * M)) := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ hM0] at h6
  calc c ≤ 16 * (M * (M * M)) * M := h6
    _ = 16 * M ^ 4 := by ring

/-- `|g(J,f)| + √C ≤ 20 M³` for admissible values. -/
theorem F4a_psi_le {M : ℝ} {g : Mat4} {J f : Vec4} {b c : ℝ} (h : Adm M g J f b c) (hM : 1 ≤ M) :
    |ip g J f| + √c ≤ 20 * M ^ 3 := by
  have h1 : |ip g J f| ≤ 16 * (M * (M * M)) := h.g_le.ip h.J_le h.f_le
  have h3 : √c ≤ 4 * M ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc c ≤ 16 * M ^ 4 := F4a_amp_le h hM
      _ = (4 * M ^ 2) ^ 2 := by ring
  have h4 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  calc |ip g J f| + √c ≤ 16 * (M * (M * M)) + 4 * M ^ 2 := add_le_add h1 h3
    _ = 16 * M ^ 3 + 4 * M ^ 2 := by ring
    _ ≤ 20 * M ^ 3 := by linarith

/-- The trace of `c f f` changes by at most `256 M⁶ e` if the metric changes by `e`. -/
theorem F4a_trace {M : ℝ} {g g₁ : Mat4} {f : Vec4} {c e : ℝ} (hf : VLe f M) (h0 : 0 ≤ c)
    (hc : c ≤ 16 * M ^ 4) (h : MLe (g₁ - g) e) :
    |gtr g₁ (c • dyad f) - gtr g (c • dyad f)| ≤ 256 * M ^ 6 * e := by
  have h1 : gtr g₁ (c • dyad f) - gtr g (c • dyad f) = c * ip (g₁ - g) f f := by
    rw [gtr_smul, gtr_smul, gtr_dyad, gtr_dyad]
    simp only [ip, sub_mulVec, dotProduct_sub]; ring
  rw [h1, abs_mul, abs_of_nonneg h0]
  calc c * |ip (g₁ - g) f f| ≤ 16 * M ^ 4 * (16 * (e * (M * M))) :=
        mul_le_mul hc (h.ip hf hf) (abs_nonneg _) (by positivity)
    _ = 256 * M ^ 6 * e := by ring

/-- `|g₁(J₁,f)| ≤ |g(J,f)| + 32 M² (e + s)`. -/
theorem F4a_cross {M : ℝ} {g g₁ : Mat4} {J J₁ f : Vec4} {e s : ℝ} (hM : 1 ≤ M) (hg : MLe g₁ M) (hJ : VLe J₁ M)
    (hf : VLe f M) (he : 0 ≤ e) (he1 : e ≤ 1) (h : MLe (g₁ - g) e) (h' : VLe (J₁ - J) s) :
    |ip g₁ J₁ f| ≤ |ip g J f| + 32 * M ^ 2 * (e + s) := by
  have h1 : ip g₁ J₁ f = ip g J f + (ip (g₁ - g) J₁ f + ip g (J₁ - J) f) := by
    rw [ip_sub_left]
    simp only [ip, sub_mulVec, dotProduct_sub]; ring
  have h2 : MLe g (2 * M) := fun a b => by
    have h3 : g a b = g₁ a b - (g₁ - g) a b := by simp
    rw [h3]
    have h4 := (abs_sub (g₁ a b) ((g₁ - g) a b)).trans (add_le_add (hg a b) (h a b))
    linarith
  have h5 := h.ip hJ hf
  have h6 := h2.ip h' hf
  have h7 : 0 ≤ M ^ 2 * e := by positivity
  rw [h1]
  calc |ip g J f + (ip (g₁ - g) J₁ f + ip g (J₁ - J) f)|
      ≤ |ip g J f| + (|ip (g₁ - g) J₁ f| + |ip g (J₁ - J) f|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ |ip g J f| + (16 * (e * (M * M)) + 16 * (2 * M * (s * M))) := by linarith
    _ = |ip g J f| + (32 * M ^ 2 * (e + s) - 16 * (M ^ 2 * e)) := by ring
    _ ≤ |ip g J f| + 32 * M ^ 2 * (e + s) := by linarith

/-- The bound of the values for `AdmN.after`: it is also a bound of `J₂ - J₁`. -/
def F4a_N (K₁ : ℝ → ℝ) (M : ℝ) : ℝ := max M 1 + K₁ M * (20 * max M 1 ^ 3) + 1

/-- The constant. `Ka` is the constant of D5. -/
def F4a_G (K₁ Ka : ℝ → ℝ) (M : ℝ) : ℝ :=
  max M 1 + (K₁ M + 1) * Ka (F4a_N K₁ M) + (K₁ M + 2 + 256 * max M 1 ^ 6) + (1 + K₁ M * (32 * max M 1 ^ 2 + 1))

theorem F4a_N_mono {K₁ : ℝ → ℝ} (hK₁ : IsConst K₁) : Monotone (F4a_N K₁) := by
  intro M M' h
  have h1 := max_le_max_right (1:ℝ) h
  have h2 := hK₁.1 h
  have h3 := hK₁.2 M
  have h4 : (0:ℝ) ≤ max M 1 := by positivity
  have h5 : (0:ℝ) ≤ K₁ M := by linarith
  have h6 : (0:ℝ) ≤ K₁ M' := by linarith
  simp only [F4a_N]
  gcongr

theorem F4a_G_mono {K₁ Ka : ℝ → ℝ} (hK₁ : IsConst K₁) (hKa : IsConst Ka) : Monotone (F4a_G K₁ Ka) := by
  intro M M' h
  have h1 := max_le_max_right (1:ℝ) h
  have h2 := hK₁.1 h
  have h3 := hK₁.2 M
  have h4 : (0:ℝ) ≤ max M 1 := by positivity
  have h5 : (0:ℝ) ≤ K₁ M := by linarith
  have h6 : (0:ℝ) ≤ K₁ M' := by linarith
  have h7 := hKa.1 (F4a_N_mono hK₁ h)
  have h8 : (0:ℝ) ≤ Ka (F4a_N K₁ M) := by have := hKa.2 (F4a_N K₁ M); linarith
  simp only [F4a_G]
  gcongr

/-- What is needed of the constant. -/
theorem F4a_G_props {K₁ Ka : ℝ → ℝ} (hK₁ : IsConst K₁) (hKa : IsConst Ka) (M : ℝ) :
    max M 1 ≤ F4a_G K₁ Ka M ∧ (K₁ M + 1) * Ka (F4a_N K₁ M) ≤ F4a_G K₁ Ka M ∧
      Ka (F4a_N K₁ M) ≤ F4a_G K₁ Ka M ∧ K₁ M + 2 + 256 * max M 1 ^ 6 ≤ F4a_G K₁ Ka M ∧
      1 + K₁ M * (32 * max M 1 ^ 2 + 1) ≤ F4a_G K₁ Ka M := by
  have h3 := hK₁.2 M
  have h4 : (1:ℝ) ≤ max M 1 := le_max_right _ _
  have h8 := hKa.2 (F4a_N K₁ M)
  have h9 : Ka (F4a_N K₁ M) ≤ (K₁ M + 1) * Ka (F4a_N K₁ M) := by nlinarith
  have h10 : (0:ℝ) ≤ max M 1 ^ 6 := by positivity
  have h11 : 0 ≤ K₁ M * (32 * max M 1 ^ 2 + 1) := by
    have : (0:ℝ) ≤ K₁ M := by linarith
    positivity
  simp only [F4a_G]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **F4a. One more term, at one point.** `(g,J)` original values, `(g₁,J₁)` values after some terms with sum `R`,
`(g₂,J₂)` after the term `l₀` with the estimates of F3. `ψ` bounds `|g(J,f_{l₀})| + √C_{l₀}`.
Proof: `AdmN.after` with the bound `M₁ + K₁(M₁) 20 M₁³ + 1`, `StepErr.trans`, `StepSize.trans`, D1, `AdmN.psi_le`. -/
theorem terms_chain {K₁ : ℝ → ℝ} (hK₁ : IsConst K₁) : ∃ G : ℝ → ℝ, IsConst G ∧ (∀ M, M ≤ G M) ∧
    ∀ {m : ℕ} (P : Fin 4 → Pt m) (ι : Type) [Fintype ι] [DecidableEq ι] (x : Pt m) (g g₁ g₂ : Pt m → Mat4)
    (J J₁ J₂ : Pt m → Vec4) (act : ι → Prop) (f : ι → Vec4) (c : ι → ℝ) (l₀ : ι) (R : Mat4) (M₁ b e η s ψ : ℝ),
    1 ≤ M₁ → AdmN M₁ (g₁ x) (J₁ x) b act f c → act l₀ → IsLorentzian (g₂ x) → 0 < e → G M₁ * e ≤ 1 → 0 ≤ η →
    η ≤ e → 0 ≤ s → 0 ≤ ψ → |ip (g x) (J x) (f l₀)| + √(c l₀) ≤ ψ →
    MLe (g₁ x - g x) e → StepErr P g J g₁ J₁ b R x e → StepSize P g J g₁ J₁ x s → MLe (g₂ x - g₁ x) η →
    StepErr P g₁ J₁ g₂ J₂ b (c l₀ • dyad (f l₀)) x η →
    StepSize P g₁ J₁ g₂ J₂ x (K₁ M₁ * (|ip (g₁ x) (J₁ x) (f l₀)| + √(c l₀)) + η) →
      AdmN (G M₁) (g₂ x) (J₂ x) b (fun l => act l ∧ l ≠ l₀) f (Function.update c l₀ 0) ∧
      MLe (g₂ x - g x) (G M₁ * e) ∧ StepErr P g J g₂ J₂ b (R + c l₀ • dyad (f l₀)) x (G M₁ * e) ∧
      StepSize P g J g₂ J₂ x (G M₁ * (ψ + s + e)) := by
  obtain ⟨Ka, hKa, hKa', hafter⟩ := AdmN.after
  refine ⟨F4a_G K₁ Ka, ⟨F4a_G_mono hK₁ hKa, fun M => ?_⟩, fun M => ?_, ?_⟩
  · exact (le_max_right M 1).trans (F4a_G_props hK₁ hKa M).1
  · exact (le_max_left M 1).trans (F4a_G_props hK₁ hKa M).1
  intro m P ι _ _ x g g₁ g₂ J J₁ J₂ act f c l₀ R M₁ b e η s ψ hM hAN hl₀ hlor he hGe hη hηe hs hψ hψ' hgg herr hsz
    hgg' herr' hsz'
  have hA := hAN.adm hM hl₀
  obtain ⟨p1, p2, p3, p4, p5⟩ := F4a_G_props hK₁ hKa M₁
  have hN : F4a_N K₁ M₁ = M₁ + K₁ M₁ * (20 * M₁ ^ 3) + 1 := by simp only [F4a_N, max_eq_left hM]
  rw [max_eq_left hM] at p1 p4 p5
  set G := F4a_G K₁ Ka M₁ with hG
  set N := F4a_N K₁ M₁ with hNdef
  have hK1 := hK₁.2 M₁
  have hK0 : 0 ≤ K₁ M₁ := by linarith
  have hKa1 := hKa.2 N
  have hKa0 : 0 < Ka N := by linarith
  have hM0 : 0 < M₁ := by linarith
  have he1 : e ≤ 1 := by nlinarith
  have hMN : M₁ ≤ N := by
    have : 0 ≤ K₁ M₁ * (20 * M₁ ^ 3) := by positivity
    linarith
  have hηs : η ≤ (Ka N)⁻¹ := by
    rw [← one_div, le_div_iff₀ hKa0]
    calc η * Ka N ≤ e * Ka N := mul_le_mul_of_nonneg_right hηe hKa0.le
      _ = Ka N * e := by ring
      _ ≤ G * e := mul_le_mul_of_nonneg_right p3 he.le
      _ ≤ 1 := hGe
  refine ⟨?_, fun a a' => ?_, ?_, ?_⟩
  · -- admissible values
    refine (hafter ι N (g₁ x) (g₂ x) (J₁ x) (J₂ x) b act f c l₀ (hM.trans hMN) (hAN.mono hM hMN) hlor
      (hgg'.mono hηs) (hsz'.cur.mono ?_) ?_).mono hKa1 p3
    · have h2 : K₁ M₁ * (|ip (g₁ x) (J₁ x) (f l₀)| + √(c l₀)) ≤ K₁ M₁ * (20 * M₁ ^ 3) :=
        mul_le_mul_of_nonneg_left (F4a_psi_le hA hM) hK0
      linarith
    · have h1 := herr'.norm
      rw [gtr_smul, gtr_dyad] at h1
      exact h1.trans hηs
  · -- the metric
    have h1 : (g₂ x - g x) a a' = (g₂ x - g₁ x) a a' + (g₁ x - g x) a a' := by simp
    rw [h1]
    have h2 := (abs_add_le ((g₂ x - g₁ x) a a') ((g₁ x - g x) a a')).trans (add_le_add (hgg' a a') (hgg a a'))
    have h3 : 2 * e ≤ G * e := mul_le_mul_of_nonneg_right
      (by have : (0:ℝ) ≤ M₁ ^ 6 := by positivity
          linarith) he.le
    linarith
  · -- the errors
    have h1 := F4a_trace hA.f_le hA.c_nonneg (F4a_amp_le hA hM) hgg
    have h2 := herr.trans P herr' h1 (by positivity)
    have h3 : e + η + 256 * M₁ ^ 6 * e ≤ G * e := by
      have h4 : (K₁ M₁ + 2 + 256 * M₁ ^ 6) * e ≤ G * e := mul_le_mul_of_nonneg_right p4 he.le
      have h5 : 0 ≤ K₁ M₁ * e := by positivity
      linarith
    exact ⟨h2.tensor.mono h3, h2.norm.trans h3, h2.trace.trans h3⟩
  · -- the size
    have h1 := F4a_cross hM hA.g_le hA.J_le hA.f_le he.le he1 hgg hsz.cur
    have h2 := hsz.trans P hsz'
    have h3 : s + (K₁ M₁ * (|ip (g₁ x) (J₁ x) (f l₀)| + √(c l₀)) + η) ≤ G * (ψ + s + e) := by
      have h4 : K₁ M₁ * (|ip (g₁ x) (J₁ x) (f l₀)| + √(c l₀)) ≤ K₁ M₁ * (ψ + 32 * M₁ ^ 2 * (e + s)) :=
        mul_le_mul_of_nonneg_left (by linarith) hK0
      have h5 : (1 + K₁ M₁ * (32 * M₁ ^ 2 + 1)) * (ψ + s + e) ≤ G * (ψ + s + e) :=
        mul_le_mul_of_nonneg_right p5 (by linarith)
      have h6 : 0 ≤ K₁ M₁ * (32 * M₁ ^ 2) * ψ := by positivity
      have h7 : 0 ≤ K₁ M₁ * (s + e) := by positivity
      linarith
    exact ⟨h2.cur.mono h3, fun c' d a a' => (h2.d2 c' d a a').trans h3⟩

/-- The condition on the state after the terms in `s`, at the point `x`; `ν` of them are active at `x`. -/
structure TermInv {ι : Type} [Fintype ι] [DecidableEq ι] (g : Pt m → Mat4) (J : Pt m → Vec4) (b : Pt m → ℝ)
    (f : ι → Pt m → Vec4) (C : ι → Pt m → ℝ) (G : ℝ → ℝ) (M e : ℝ) (s : Finset ι) (g₁ : Pt m → Mat4)
    (J₁ : Pt m → Vec4) (x : Pt m) (ν : ℕ) : Prop where
  close : MLe (g₁ x - g x) e
  err : StepErr P g J g₁ J₁ (b x) (∑ l ∈ s, C l x • dyad (f l x)) x e
  adm : ∀ M₁, 1 ≤ M₁ → M₁ ≤ M →
    AdmN M₁ (g x) (J x) (b x) (fun l => x ∈ tsupport (C l)) (fun l => f l x) (fun l => C l x) →
    AdmN (G^[ν] M₁) (g₁ x) (J₁ x) (b x) (fun l => x ∈ tsupport (C l) ∧ l ∉ s) (fun l => f l x)
      (fun l => if l ∈ s then 0 else C l x) ∧
    ∀ ψ, 0 ≤ ψ → (∀ l, x ∈ tsupport (C l) → |ip (g x) (J x) (f l x)| + √(C l x) ≤ ψ) →
      StepSize P g J g₁ J₁ x (sizeConst G ν M₁ * ψ + e)

/-- **F4. Finitely many terms**, one after the other, always with the same weight `b`. The error is `≤ η` for the
sum `R = ∑_l C_l f_l f_l`. The size at `x` depends only on the bound `M₁` of the values at `x`, on the number `n`
of terms that are active at `x` (`x ∈ tsupport (C l)`) and on the largest `|g(J,f_l)| + √C_l` among them.
Proof: induction over the set of terms that are done, with `TermInv`; F3 for the next term, with the bound
`G^d(M)`, `d` the number of all terms; F4a on its support; elsewhere nothing changes. -/
theorem many_terms (hP : Dirs P) : ∃ K : ℕ → ℝ → ℝ, (∀ n, IsConst (K n)) ∧ (∀ M, Monotone fun n => K n M) ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℝ) (Ω S : Set (Pt m)) (g : Pt m → Mat4) (J : Pt m → Vec4)
    (b : Pt m → ℝ) (f : ι → Pt m → Vec4) (C : ι → Pt m → ℝ), 1 ≤ M → IsOpen Ω → IsCompact S → S ⊆ Ω →
    ContDiffOn ℝ ∞ g Ω → ContDiffOn ℝ ∞ J Ω → ContDiffOn ℝ ∞ b Ω → (∀ l, ContDiffOn ℝ ∞ (f l) Ω) →
    (∀ l, ContDiffOn ℝ ∞ (C l) Ω) → (∀ x ∈ Ω, IsLorentzian (g x)) → (∀ l, tsupport (C l) ⊆ S) →
    (∀ x ∈ S, AdmN M (g x) (J x) (b x) (fun l => x ∈ tsupport (C l)) (fun l => f l x) (fun l => C l x)) →
    ∀ η : ℝ, 0 < η → ∃ (g' : Pt m → Mat4) (J' : Pt m → Vec4), Move P Ω S η g J g' J' ∧
      ∀ x ∈ S, StepErr P g J g' J' (b x) (∑ l, C l x • dyad (f l x)) x η ∧
        ∀ (M₁ ψ : ℝ) (n : ℕ), 1 ≤ M₁ → 0 ≤ ψ →
          AdmN M₁ (g x) (J x) (b x) (fun l => x ∈ tsupport (C l)) (fun l => f l x) (fun l => C l x) →
          (∀ s : Finset ι, (∀ l ∈ s, x ∈ tsupport (C l)) → s.card ≤ n) →
          (∀ l, x ∈ tsupport (C l) → |ip (g x) (J x) (f l x)| + √(C l x) ≤ ψ) →
          StepSize P g J g' J' x (K n M₁ * ψ + η) := by
  classical
  obtain ⟨K₁, hK₁, hF3⟩ := one_term P hP
  obtain ⟨G, hG, hG', hch⟩ := terms_chain hK₁
  refine ⟨fun n M => 1 + sizeConst G n M, fun n => ⟨fun M M' h => ?_, fun M => ?_⟩, fun M n n' h => ?_, ?_⟩
  · have := (sizeConst_props hG hG' n).2.1 h; simpa using this
  · have := (sizeConst_props hG hG' n).1 M; linarith
  · have := (sizeConst_props hG hG' n).2.2 n' h M; simpa using this
  intro ι _ _ M Ω S g J b f C hM hΩ hS hSΩ hg hJ hb hf hC hlor hsupp hadm η hη
  set d := Fintype.card ι with hd
  set Mt := G^[d] M with hMt
  have hMt1 : 1 ≤ Mt := hM.trans ((iterate_isConst hG hG' d).2.1 M)
  set E := 2 * G Mt with hE
  have hGMt := hG.2 Mt
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hEp : ∀ n : ℕ, 0 < E ^ n := fun n => pow_pos hE0 n
  have hG0 : ∀ y, 0 < G y := fun y => by have := hG.2 y; linarith
  set ζ := min η 1 / E ^ (d + 1) with hζ
  have hζ0 : 0 < ζ := div_pos (lt_min hη one_pos) (hEp _)
  have hsmall : ∀ ν ≤ d + 1, E ^ ν * ζ ≤ min η 1 := fun ν hν => by
    calc E ^ ν * ζ ≤ E ^ (d + 1) * ζ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE1 hν) hζ0.le
      _ = min η 1 := by rw [hζ]; field_simp
  set ηp := ζ / (d + 1) with hηp
  have hN0 : (0:ℝ) < d + 1 := by positivity
  have hηp0 : 0 < ηp := div_pos hζ0 hN0
  have hηp1 : ηp ≤ ζ := div_le_self hζ0.le (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])
  let cnt : Finset ι → Pt m → ℕ := fun s x => (s.filter fun l => x ∈ tsupport (C l)).card
  have hcnt : ∀ s x, cnt s x ≤ d := fun s x => Finset.card_le_univ _
  have key : ∀ s : Finset ι, ∃ (g₁ : Pt m → Mat4) (J₁ : Pt m → Vec4), Move P Ω S (s.card * ηp) g J g₁ J₁ ∧
      ∀ x ∈ S, TermInv P g J b f C G M (E ^ cnt s x * ζ) s g₁ J₁ x (cnt s x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨g, J, Move.refl P (by simp) hg hJ hlor, fun x hx => ?_⟩
      have h0 : cnt ∅ x = 0 := by simp [cnt]
      rw [h0]
      refine ⟨fun a a' => by simpa using hζ0.le, ⟨fun a a' => ?_, ?_, ?_⟩, fun M₁ h1 h2 h3 => ⟨?_, fun ψ h4 h5 => ?_⟩⟩
      · simp only [Finset.sum_empty, smul_zero, sub_zero, sub_self, Matrix.zero_apply, abs_zero]
        positivity
      · have : gtr (g x) (0 : Mat4) = 0 := by simp [gtr]
        simp only [Finset.sum_empty, this, add_zero, sub_self, abs_zero]; positivity
      · simp only [sub_self, abs_zero]; positivity
      · simpa using h3
      · refine ⟨fun a => ?_, fun c d' a a' => ?_⟩
        · simp only [sub_self, Pi.zero_apply, abs_zero, sizeConst, zero_mul, zero_add]; positivity
        · simp only [sub_self, abs_zero, sizeConst, zero_mul, zero_add]; positivity
    | insert l₀ s hls ih =>
      obtain ⟨g₁, J₁, hm, hinv⟩ := ih
      have hcount : ∀ x, x ∈ tsupport (C l₀) → cnt (insert l₀ s) x = cnt s x + 1 := fun x hx => by
        simp only [cnt]
        rw [Finset.filter_insert, if_pos hx, Finset.card_insert_of_notMem]
        simp [hls]
      have hcount' : ∀ x, x ∉ tsupport (C l₀) → cnt (insert l₀ s) x = cnt s x := fun x hx => by
        simp only [cnt]
        rw [Finset.filter_insert, if_neg hx]
      have hlt : ∀ x, x ∈ tsupport (C l₀) → cnt s x + 1 ≤ d := fun x hx => by
        rw [← hcount x hx]; exact hcnt _ _
      have hadmN : ∀ x ∈ tsupport (C l₀), ∀ M₁, 1 ≤ M₁ → M₁ ≤ M →
          AdmN M₁ (g x) (J x) (b x) (fun l => x ∈ tsupport (C l)) (fun l => f l x) (fun l => C l x) →
          Adm (G^[cnt s x] M₁) (g₁ x) (J₁ x) (f l₀ x) (b x) (C l₀ x) := fun x hx M₁ h1 h2 h3 => by
        have h4 := (((hinv x (hsupp l₀ hx)).adm M₁ h1 h2 h3).1).adm (l := l₀)
          (h1.trans ((iterate_isConst hG hG' _).2.1 M₁)) ⟨hx, hls⟩
        simpa only [if_neg hls] using h4
      obtain ⟨g₂, J₂, hm₂, hst⟩ := hF3 Mt Ω g₁ J₁ (f l₀) b (C l₀) hMt1 hΩ hm.smooth_g hm.smooth_J (hf l₀) hb (hC l₀)
        hm.lorentz (hS.of_isClosed_subset (isClosed_tsupport _) (hsupp l₀)) ((hsupp l₀).trans hSΩ)
        (fun x hx => (hadmN x hx M hM le_rfl (hadm x (hsupp l₀ hx))).mono
          (hM.trans ((iterate_isConst hG hG' _).2.1 M)) ((iterate_isConst hG hG' _).2.2 d (hcnt s x) M)) ηp hηp0
      refine ⟨g₂, J₂, ?_, fun x hx => ?_⟩
      · exact (hm.trans P hm₂ hΩ hg).mono P (Set.union_subset subset_rfl (hsupp l₀))
          (by rw [Finset.card_insert_of_notMem hls]; push_cast; linarith)
      · have hI := hinv x hx
        by_cases hxi : x ∈ tsupport (C l₀)
        · rw [hcount x hxi]
          set ν := cnt s x with hν
          have hνd := hlt x hxi
          have hxΩ := hSΩ hx
          have he0 : 0 < E ^ ν * ζ := mul_pos (hEp _) hζ0
          have hηe : ηp ≤ E ^ ν * ζ := hηp1.trans (le_mul_of_one_le_left hζ0.le (one_le_pow₀ hE1))
          have hG2 : ∀ M₁, M₁ ≤ M → G (G^[ν] M₁) ≤ G Mt := fun M₁ h =>
            hG.1 (((iterate_isConst hG hG' ν).1 h).trans ((iterate_isConst hG hG' ν).2.2 d (by omega) M))
          have hesucc : ∀ M₁, M₁ ≤ M → G (G^[ν] M₁) * (2 * (E ^ ν * ζ)) ≤ E ^ (ν + 1) * ζ := fun M₁ h => by
            calc _ ≤ G Mt * (2 * (E ^ ν * ζ)) := mul_le_mul_of_nonneg_right (hG2 M₁ h) (by positivity)
              _ = E ^ (ν + 1) * ζ := by rw [hE]; ring
          have hesucc' : ∀ M₁, M₁ ≤ M → G (G^[ν] M₁) * (E ^ ν * ζ) ≤ E ^ (ν + 1) * ζ := fun M₁ h =>
            le_trans (mul_le_mul_of_nonneg_left (by linarith) (hG0 _).le) (hesucc M₁ h)
          have hsum : ∑ l ∈ insert l₀ s, C l x • dyad (f l x)
              = ∑ l ∈ s, C l x • dyad (f l x) + C l₀ x • dyad (f l₀ x) := by
            rw [Finset.sum_insert hls, add_comm]
          have hact : (fun l => x ∈ tsupport (C l) ∧ l ∉ insert l₀ s)
              = fun l => (x ∈ tsupport (C l) ∧ l ∉ s) ∧ l ≠ l₀ := by
            funext l; simp only [Finset.mem_insert, not_or, eq_iff_iff]; tauto
          have hupd : (fun l => if l ∈ insert l₀ s then 0 else C l x)
              = Function.update (fun l => if l ∈ s then 0 else C l x) l₀ 0 := by
            funext l
            by_cases h : l = l₀
            · subst h; simp
            · simp [Finset.mem_insert, h]
          have main : ∀ M₁ ψ, 1 ≤ M₁ → M₁ ≤ M →
              AdmN M₁ (g x) (J x) (b x) (fun l => x ∈ tsupport (C l)) (fun l => f l x) (fun l => C l x) → 0 ≤ ψ →
              (∀ l, x ∈ tsupport (C l) → |ip (g x) (J x) (f l x)| + √(C l x) ≤ ψ) →
              AdmN (G (G^[ν] M₁)) (g₂ x) (J₂ x) (b x) (fun l => (x ∈ tsupport (C l) ∧ l ∉ s) ∧ l ≠ l₀)
                (fun l => f l x) (Function.update (fun l => if l ∈ s then 0 else C l x) l₀ 0) ∧
              MLe (g₂ x - g x) (G (G^[ν] M₁) * (E ^ ν * ζ)) ∧
              StepErr P g J g₂ J₂ (b x) (∑ l ∈ s, C l x • dyad (f l x) + C l₀ x • dyad (f l₀ x)) x
                (G (G^[ν] M₁) * (E ^ ν * ζ)) ∧
              StepSize P g J g₂ J₂ x
                (G (G^[ν] M₁) * (ψ + (sizeConst G ν M₁ * ψ + E ^ ν * ζ) + E ^ ν * ζ)) := by
            intro M₁ ψ h1 h2 h3 h4 h5
            have hMν : 1 ≤ G^[ν] M₁ := h1.trans ((iterate_isConst hG hG' ν).2.1 M₁)
            have hA := hI.adm M₁ h1 h2 h3
            have hst' := hst x hxi
            have := hch P ι x g g₁ g₂ J J₁ J₂ (fun l => x ∈ tsupport (C l) ∧ l ∉ s) (fun l => f l x)
              (fun l => if l ∈ s then 0 else C l x) l₀ (∑ l ∈ s, C l x • dyad (f l x)) (G^[ν] M₁) (b x) (E ^ ν * ζ) ηp
              (sizeConst G ν M₁ * ψ + E ^ ν * ζ) ψ hMν hA.1 ⟨hxi, hls⟩ (hm₂.lorentz x hxΩ) he0
              ((hesucc' M₁ h2).trans ((hsmall _ (by omega)).trans (min_le_right _ _))) hηp0.le hηe
              (add_nonneg (mul_nonneg ((sizeConst_props hG hG' ν).1 M₁) h4) he0.le) h4
              (by simpa only [if_neg hls] using h5 l₀ hxi) hI.close hI.err (hA.2 ψ h4 h5) (hm₂.close x hxΩ).1
              (by simpa only [if_neg hls] using hst'.1)
              (by simpa only [if_neg hls] using hst'.2 _ hMν (hadmN x hxi M₁ h1 h2 h3))
            simpa only [if_neg hls] using this
          obtain ⟨ψ₀, hψ₀, hψ₁⟩ : ∃ ψ : ℝ, 0 ≤ ψ ∧ ∀ l, x ∈ tsupport (C l) →
              |ip (g x) (J x) (f l x)| + √(C l x) ≤ ψ :=
            ⟨20 * M ^ 3, by positivity, fun l hl => (hadm x hx).psi_le hM hl⟩
          obtain ⟨-, r2, r3, -⟩ := main M ψ₀ hM le_rfl (hadm x hx) hψ₀ hψ₁
          have h4 := hesucc' M le_rfl
          refine ⟨r2.mono h4, ?_, fun M₁ h1 h2 h3 => ?_⟩
          · rw [hsum]
            exact ⟨r3.tensor.mono h4, r3.norm.trans h4, r3.trace.trans h4⟩
          · rw [Function.iterate_succ_apply', hact, hupd]
            refine ⟨(main M₁ ψ₀ h1 h2 h3 hψ₀ hψ₁).1, fun ψ h5 h6 => ?_⟩
            have t4 := (main M₁ ψ h1 h2 h3 h5 h6).2.2.2
            have h8 : G (G^[ν] M₁) * (ψ + (sizeConst G ν M₁ * ψ + E ^ ν * ζ) + E ^ ν * ζ)
                ≤ sizeConst G (ν + 1) M₁ * ψ + E ^ (ν + 1) * ζ := by
              have h7 := hesucc M₁ h2
              simp only [sizeConst]
              linarith [h7]
            exact ⟨t4.cur.mono h8, fun c d' a a' => (t4.d2 c d' a a').trans h8⟩
        · rw [hcount' x hxi]
          obtain ⟨o1, o2, -, o4, o5, o6⟩ := hm₂.off_all P (isClosed_tsupport _) hxi
          have h0 : C l₀ x = 0 := image_eq_zero_of_notMem_tsupport hxi
          have hsum : ∑ l ∈ insert l₀ s, C l x • dyad (f l x) = ∑ l ∈ s, C l x • dyad (f l x) := by
            rw [Finset.sum_insert hls, h0, zero_smul, zero_add]
          have o4' : ∀ c d' a a', pd P c (pd P d' fun y => g₂ y a a') x = pd P c (pd P d' fun y => g₁ y a a') x :=
            fun c d' a a' => congrFun (congrFun (congrFun (congrFun o4 c) d') a) a'
          have hact : (fun l => x ∈ tsupport (C l) ∧ l ∉ insert l₀ s) = fun l => x ∈ tsupport (C l) ∧ l ∉ s := by
            funext l
            by_cases h : l = l₀
            · subst h; simp [hxi]
            · simp [Finset.mem_insert, h]
          have hupd : (fun l => if l ∈ insert l₀ s then 0 else C l x) = fun l => if l ∈ s then 0 else C l x := by
            funext l
            by_cases h : l = l₀
            · subst h; simp [h0]
            · simp [Finset.mem_insert, h]
          refine ⟨by rw [o1]; exact hI.close, ?_, fun M₁ h1 h2 h3 => ?_⟩
          · rw [hsum]
            refine ⟨?_, ?_, ?_⟩
            · rw [o2, o5]; exact hI.err.tensor
            · rw [o1, o2]; exact hI.err.norm
            · rw [o6]; exact hI.err.trace
          · rw [hact, hupd, o1, o2]
            obtain ⟨u1, u2⟩ := hI.adm M₁ h1 h2 h3
            refine ⟨u1, fun ψ h5 h6 => ⟨by rw [o2]; exact (u2 ψ h5 h6).cur, fun c d' a a' => ?_⟩⟩
            rw [o4']; exact (u2 ψ h5 h6).d2 c d' a a'
  obtain ⟨g₁, J₁, hm, hinv⟩ := key Finset.univ
  refine ⟨g₁, J₁, hm.mono P subset_rfl ?_, fun x hx => ?_⟩
  · have h1 := (hsmall 0 (Nat.zero_le _)).trans (min_le_left _ _)
    have h2 : ((Finset.univ : Finset ι).card : ℝ) * ηp ≤ ζ := by
      rw [Finset.card_univ, ← hd, hηp, mul_div_assoc', div_le_iff₀ hN0]
      nlinarith
    linarith
  · have hI := hinv x hx
    have h1 : E ^ cnt Finset.univ x * ζ ≤ η :=
      (hsmall _ ((hcnt Finset.univ x).trans (Nat.le_succ _))).trans (min_le_left _ _)
    have h3 := hI.err
    refine ⟨⟨h3.tensor.mono h1, h3.norm.trans h1, h3.trace.trans h1⟩, fun M₁ ψ n hM₁ hψ hA hn hψ' => ?_⟩
    obtain ⟨M₂, m1, m2, m3, m4⟩ : ∃ M₂, 1 ≤ M₂ ∧ M₂ ≤ M ∧ M₂ ≤ M₁ ∧
        AdmN M₂ (g x) (J x) (b x) (fun l => x ∈ tsupport (C l)) (fun l => f l x) (fun l => C l x) := by
      rcases le_total M₁ M with h | h
      · exact ⟨M₁, hM₁, h, le_rfl, hA⟩
      · exact ⟨M, hM, le_rfl, h, hadm x hx⟩
    have h4 := (hI.adm M₂ m1 m2 m4).2 ψ hψ hψ'
    have hcn : cnt Finset.univ x ≤ n := hn _ fun l hl => (Finset.mem_filter.1 hl).2
    have h5 : sizeConst G (cnt Finset.univ x) M₂ ≤ 1 + sizeConst G n M₁ := by
      have h6 := (sizeConst_props hG hG' _).2.2 n hcn M₂
      have h7 := (sizeConst_props hG hG' n).2.1 m3
      linarith
    have h8 : sizeConst G (cnt Finset.univ x) M₂ * ψ + E ^ cnt Finset.univ x * ζ
        ≤ (1 + sizeConst G n M₁) * ψ + η := add_le_add (mul_le_mul_of_nonneg_right h5 hψ) h1
    exact ⟨h4.cur.mono h8, fun c d' a a' => (h4.d2 c d' a a').trans h8⟩

end Flexibility
