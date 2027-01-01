import Flex.BoundaryTerms
import Flex.Decomp

/-!
# Boundary step, part 1c: decomposition with bounded overlap, in units

`far_scaled`: a strict subsolution is decomposed on a compact set into terms `c_l f_l f_l` with constant vectors of
length `≤ 1`, at most `44 · 3^m` of them active at one point, and `g(f_l,f_l) ≥ 1/(200 M)` at every point where
`|A| ≤ M tr A`. `near_scaled`: the twelve terms near a fluid, in units. `decomposition_scaled` puts them together.
-/

open Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise Topology
noncomputable section
namespace Flexibility

section cone
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

/-- `G4a_simplex` with the values of the coefficients at `A₀` (all equal). The proof is that of `G4a_simplex`. -/
theorem simplex_mean [Nonempty ι] (g : Matrix ι ι ℝ) {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.PosDef) (htr : 0 < gtr g A₀) :
    ∃ (f : Option (G4a_SymIdx ι) × ι → ι → ℝ) (c : Option (G4a_SymIdx ι) × ι → (Matrix ι ι ℝ →ᵃ[ℝ] ℝ))
      (N : Set (Matrix ι ι ℝ)), IsOpen N ∧ A₀ ∈ N ∧ (∀ A ∈ N, ∀ l, 0 < c l A ∧ c l A ≤ 1) ∧
      (∀ A ∈ N, A.IsSymm → A = ∑ l, c l A • dyad (f l)) ∧
      (∀ l, gtr g A₀ / (2 * Fintype.card ι) ≤ ip g (f l) (f l)) ∧
      ∀ l, c l A₀ = ((Fintype.card (G4a_SymIdx ι) : ℝ) + 1)⁻¹ := by
  have hsymm₀ : A₀.IsSymm := by
    have := hA₀.isHermitian; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  -- the directions of the vertices
  let V : Option (G4a_SymIdx ι) → Matrix ι ι ℝ := fun j => j.elim (-∑ p, G4a_symUnit p) G4a_symUnit
  have hVsymm : ∀ j, (V j).IsSymm := by
    rintro (_ | p)
    · have : (∑ p : G4a_SymIdx ι, G4a_symUnit p)ᵀ = ∑ p : G4a_SymIdx ι, G4a_symUnit p := by
        rw [Matrix.transpose_sum]; exact Finset.sum_congr rfl fun p _ => G4a_symUnit_isSymm p
      change (-∑ p : G4a_SymIdx ι, G4a_symUnit p)ᵀ = _
      rw [Matrix.transpose_neg, this]; rfl
    · exact G4a_symUnit_isSymm p
  -- a size `ε` for which all vertices are good
  have hgood : ∀ᶠ A in 𝓝 A₀, A.IsSymm → A.PosDef ∧ gtr g A₀ / 2 < gtr g A := by
    filter_upwards [G4a_posDef_eventually hA₀,
      (G4a_gtr_continuous g).continuousAt.eventually (lt_mem_nhds (by linarith : gtr g A₀ / 2 < gtr g A₀))]
      with A h3 h5 h6
    exact ⟨h3 h6, h5⟩
  have hε : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ j, (A₀ + ε • V j).PosDef ∧ gtr g A₀ / 2 < gtr g (A₀ + ε • V j) := by
    rw [Filter.eventually_all]; intro j
    have h1 : Filter.Tendsto (fun ε : ℝ => A₀ + ε • V j) (𝓝[>] 0) (𝓝 A₀) := by
      have h0 : Continuous fun ε : ℝ => A₀ + ε • V j := by fun_prop
      have := h0.tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually hgood] with ε h2 using h2 (hsymm₀.add ((hVsymm j).smul ε))
  obtain ⟨ε, hεj, hε0⟩ := (hε.and self_mem_nhdsWithin).exists
  replace hε0 : 0 < ε := hε0
  -- barycentric coordinates
  set D : ℝ := (Fintype.card (G4a_SymIdx ι) : ℝ) + 1 with hD
  have hD0 : 0 < D := by positivity
  let L₀ : Matrix ι ι ℝ →ₗ[ℝ] ℝ := -((D * ε)⁻¹) • ∑ p : G4a_SymIdx ι, Matrix.entryLinearMap ℝ ℝ p.1.1 p.1.2
  let L : Option (G4a_SymIdx ι) → (Matrix ι ι ℝ →ₗ[ℝ] ℝ) :=
    fun j => j.elim L₀ fun p => L₀ + ε⁻¹ • Matrix.entryLinearMap ℝ ℝ p.1.1 p.1.2
  let μ : Option (G4a_SymIdx ι) → (Matrix ι ι ℝ →ᵃ[ℝ] ℝ) :=
    fun j => (L j).toAffineMap + AffineMap.const ℝ _ (D⁻¹ - L j A₀)
  have hL₀ : ∀ X, L₀ X = -(D * ε)⁻¹ * ∑ p : G4a_SymIdx ι, X p.1.1 p.1.2 := fun X => by
    simp [L₀, LinearMap.sum_apply]
  have hμ : ∀ j A, μ j A = D⁻¹ + L j (A - A₀) := fun j A => by
    simp only [μ, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap, AffineMap.const_apply, map_sub]
    ring
  have hμsum : ∀ A, ∑ j, μ j A = 1 := fun A => by
    simp only [hμ, Finset.sum_add_distrib, Fintype.sum_option]
    have h1 : ∑ p : G4a_SymIdx ι, L (some p) (A - A₀)
        = (Fintype.card (G4a_SymIdx ι) : ℝ) * L₀ (A - A₀) + ε⁻¹ * ∑ p : G4a_SymIdx ι, (A - A₀) p.1.1 p.1.2 := by
      simp only [L, Option.elim, LinearMap.add_apply, LinearMap.smul_apply, Finset.sum_add_distrib,
        Matrix.entryLinearMap_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change D⁻¹ + _ + (L₀ (A - A₀) + _) = 1
    have h2 : (Fintype.card (G4a_SymIdx ι) : ℝ) = D - 1 := by rw [hD]; ring
    rw [h2, hL₀]; field_simp; ring
  have hμA : ∀ A : Matrix ι ι ℝ, A.IsSymm → A = ∑ j, μ j A • (A₀ + ε • V j) := fun A hA => by
    have h1 : ∑ j, μ j A • (A₀ + ε • V j) = (∑ j, μ j A) • A₀ + ∑ j, (μ j A * ε) • V j := by
      rw [Finset.sum_smul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_add, smul_smul]
    have h2 : ∑ j, (μ j A * ε) • V j = A - A₀ := by
      rw [Fintype.sum_option]
      change (μ none A * ε) • (-∑ p, G4a_symUnit p) + ∑ p : G4a_SymIdx ι, (μ (some p) A * ε) • G4a_symUnit p = _
      rw [smul_neg, Finset.smul_sum, neg_add_eq_sub, ← Finset.sum_sub_distrib]
      conv_rhs => rw [G4a_symm_expand (hA.sub hsymm₀)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← sub_smul]; congr 1
      rw [hμ, hμ]
      change (D⁻¹ + (L₀ (A - A₀) + ε⁻¹ * (A - A₀) p.1.1 p.1.2)) * ε - (D⁻¹ + L₀ (A - A₀)) * ε = _
      field_simp; ring
    rw [h1, hμsum, one_smul, h2]; abel
  -- the squares of each vertex
  choose F hF1 hF2 using fun j => G4a_four_squares g (hεj j).1
  refine ⟨fun l => F l.1 l.2, fun l => μ l.1, {A | ∀ j, 0 < μ j A}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : {A : Matrix ι ι ℝ | ∀ j, 0 < μ j A} = ⋂ j, {A | 0 < μ j A} := by ext; simp
    rw [this]
    refine isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ?_
    have h1 : Continuous fun A => D⁻¹ + L j (A - A₀) :=
      continuous_const.add ((L j).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
    exact h1.congr fun A => (hμ j A).symm
  · intro j; rw [hμ, sub_self, map_zero, add_zero]; exact inv_pos.2 hD0
  · intro A hA l
    refine ⟨hA l.1, ?_⟩
    rw [← hμsum A]
    exact Finset.single_le_sum (f := fun j => μ j A) (fun j _ => (hA j).le) (Finset.mem_univ l.1)
  · intro A _ hsymm
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [hμA A hsymm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only
    rw [← Finset.smul_sum, ← hF1 j]
  · intro l
    simp only
    rw [hF2 l.1 l.2, mul_comm 2 (Fintype.card ι : ℝ), ← div_div, div_right_comm]
    exact div_le_div_of_nonneg_right (hεj l.1).2.le hcard.le
  · intro l
    show μ l.1 A₀ = _
    rw [hμ, sub_self, map_zero, add_zero]

end cone

/-- `44` vectors; all coefficients are `1/11` at `A₀`. -/
theorem simplex44_mean {g A₀ : Mat4} (hA₀ : A₀.PosDef) (htr : 0 < gtr g A₀) :
    ∃ (f : Fin 44 → Vec4) (c : Fin 44 → (Mat4 →ᵃ[ℝ] ℝ)) (N : Set Mat4), IsOpen N ∧ A₀ ∈ N ∧
      (∀ A ∈ N, ∀ l, 0 < c l A ∧ c l A ≤ 1) ∧ (∀ A ∈ N, A.IsSymm → A = ∑ l, c l A • dyad (f l)) ∧
      (∀ l, gtr g A₀ / 8 ≤ ip g (f l) (f l)) ∧ ∀ l, c l A₀ = 11⁻¹ := by
  obtain ⟨f, c, N, h1, h2, h3, h4, h5, h7⟩ := simplex_mean g hA₀ htr
  have hcard : Fintype.card (Option (G4a_SymIdx (Fin 4)) × Fin 4) = 44 := by decide
  have hcard2 : Fintype.card (G4a_SymIdx (Fin 4)) = 10 := by decide
  let φ : Fin 44 ≃ Option (G4a_SymIdx (Fin 4)) × Fin 4 := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun l => f (φ l), fun l => c (φ l), N, h1, h2, fun A hA l => h3 A hA _, fun A hA hs => ?_,
    fun l => ?_, fun l => ?_⟩
  · conv_lhs => rw [h4 A hA hs]
    exact (Equiv.sum_comp φ fun l => c l A • dyad (f l)).symm
  · have h6 := h5 (φ l)
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h6
    convert h6 using 2; norm_num
  · rw [h7 (φ l), hcard2]; norm_num

/-- **Local decomposition, normalised.** -/
theorem local_decomp_unit {g₀ A₀ : Mat4} (hA : A₀.PosDef) (htr : 0 < gtr g₀ A₀) :
    ∃ (f : Fin 44 → Vec4) (c : Fin 44 → Mat4 → ℝ) (r : ℝ), 0 < r ∧ (∀ l, ContDiff ℝ ∞ (c l)) ∧ (∀ l, VLe (f l) 1) ∧
      (∀ B : Mat4, B.IsSymm → MLe (B - A₀) r → B = ∑ l, c l B • dyad (f l) ∧ ∀ l, 0 ≤ c l B) ∧
      ∀ g A : Mat4, MLe (g - g₀) r → MLe (A - A₀) r → ∀ l, ∀ M : ℝ, 1 ≤ M → MLe A (M * gtr g A) →
        (200 * M)⁻¹ ≤ ip g (f l) (f l) := by
  obtain ⟨f, c, N, h1, h2, h3, h4, h5, h6⟩ := simplex44_mean hA htr
  set t := gtr g₀ A₀ with ht
  have hsymm : A₀.IsSymm := by
    have := hA.isHermitian; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  -- the largest entry of `A₀`
  obtain ⟨⟨i, j⟩, hij⟩ := Finite.exists_max fun p : Fin 4 × Fin 4 => |A₀ p.1 p.2|
  set a := |A₀ i j| with ha
  have hAa : MLe A₀ a := fun x y => hij (x, y)
  have ha0 : 0 < a := by
    rcases (abs_nonneg (A₀ i j)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h7 : A₀ = 0 := by
        ext x y; have := hAa x y; rw [ha, ← h] at this; exact abs_nonpos_iff.1 this
      rw [ht, h7] at htr; simp [gtr] at htr
  obtain ⟨G, hG1, hG⟩ : ∃ G : ℝ, 1 ≤ G ∧ MLe g₀ G := by
    refine ⟨1 + ∑ x, ∑ y, |g₀ x y|, ?_, fun x y => ?_⟩
    · have : 0 ≤ ∑ x, ∑ y, |g₀ x y| := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun a _ => abs_nonneg _
      linarith
    · have h7 : |g₀ x y| ≤ ∑ y, |g₀ x y| :=
        Finset.single_le_sum (f := fun y => |g₀ x y|) (fun a _ => abs_nonneg _) (Finset.mem_univ y)
      have h8 : ∑ y, |g₀ x y| ≤ ∑ x, ∑ y, |g₀ x y| :=
        Finset.single_le_sum (f := fun x => ∑ y, |g₀ x y|)
          (fun l _ => Finset.sum_nonneg fun a _ => abs_nonneg _) (Finset.mem_univ x)
      linarith
  -- the vectors are bounded by `√(11 a)`
  have hf : ∀ l x, (f l x) ^ 2 ≤ 11 * a := fun l x => by
    have h7 := congrFun (congrFun (h4 A₀ h2 hsymm) x) x
    simp only [Matrix.sum_apply, Matrix.smul_apply, dyad_apply, h6, smul_eq_mul] at h7
    have h8 : (11:ℝ)⁻¹ * (f l x * f l x) ≤ ∑ l, (11:ℝ)⁻¹ * (f l x * f l x) :=
      Finset.single_le_sum (f := fun l => (11:ℝ)⁻¹ * (f l x * f l x))
        (fun l _ => mul_nonneg (by norm_num) (mul_self_nonneg _)) (Finset.mem_univ l)
    have h9 := (le_abs_self _).trans (hAa x x)
    rw [← h7] at h8
    nlinarith
  set q : ℝ := √(11 * a) with hq
  have h11 : 0 < 11 * a := by positivity
  have hq0 : 0 < q := Real.sqrt_pos.2 h11
  have hq2 : q ^ 2 = 11 * a := Real.sq_sqrt h11.le
  have hfu : ∀ l, VLe (q⁻¹ • f l) 1 := fun l x => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hq0), inv_mul_le_iff₀ hq0, mul_one]
    exact Real.abs_le_sqrt (hf l x)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h1 A₀ h2
  have hG0 : 0 < G := by linarith
  set r : ℝ := min (ε / 2) (min (t / (88 * a * 160)) (min (a / 10) (t / (160 * (2 * a + G))))) with hr
  have r1 : r ≤ ε / 2 := min_le_left _ _
  have r2 : r ≤ t / (88 * a * 160) := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : r ≤ a / 10 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have r4 : r ≤ t / (160 * (2 * a + G)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have r0 : 0 < r := by positivity
  refine ⟨fun l => q⁻¹ • f l, fun l A => q ^ 2 * c l A, r, r0, fun l => ?_, hfu, fun B hB hBr => ?_,
    fun g A hg hAr l M hM hcone => ?_⟩
  · have h7 : (fun A => q ^ 2 * c l A) = fun A => q ^ 2 * ((LinearMap.toContinuousLinearMap (c l).linear) A + c l 0) := by
      funext A
      have h7 := congrFun (AffineMap.decomp (c l)) A
      simp only [Pi.add_apply] at h7
      rw [h7]; rfl
    show ContDiff ℝ ∞ fun A => q ^ 2 * c l A
    rw [h7]
    exact contDiff_const.mul ((ContinuousLinearMap.contDiff _).add contDiff_const)
  · have hBN : B ∈ N := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have h7 := (mLe_iff (by positivity)).1 (hBr.mono r1)
      linarith
    refine ⟨?_, fun l => mul_nonneg (sq_nonneg _) (h3 B hBN l).1.le⟩
    conv_lhs => rw [h4 B hBN hB]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dyad_smul, smul_smul]; congr 1; field_simp
  · -- the trace
    have h7 : |gtr g A - t| ≤ t / 10 := by
      have e1 : gtr g A - t = gtr (g - g₀) A + gtr g₀ (A - A₀) := by
        rw [ht]; simp only [gtr, Matrix.sub_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      have hA2 : MLe A (2 * a) := fun x y => by
        have e2 := hAr x y
        have e3 := hAa x y
        rw [Matrix.sub_apply] at e2
        have := abs_le.1 e2
        have := abs_le.1 e3
        rw [abs_le]; constructor <;> linarith
      rw [e1]
      have e4 := hg.gtr hA2
      have e5 := hG.gtr hAr
      have e6 : r * (160 * (2 * a + G)) ≤ t := (le_div_iff₀ (by positivity)).1 r4
      have := abs_add_le (gtr (g - g₀) A) (gtr g₀ (A - A₀))
      linarith
    have h8 := abs_le.1 h7
    -- the cone
    have h9 : 9 / 10 * a ≤ M * gtr g A := by
      have e1 := hcone i j
      have e2 := hAr i j
      rw [Matrix.sub_apply] at e2
      have e3 : a ≤ |A i j| + |A i j - A₀ i j| := by
        have := abs_sub_abs_le_abs_sub (A₀ i j) (A i j)
        rw [abs_sub_comm] at this
        linarith
      linarith
    have hM0 : 0 < M := by linarith
    have h10 : 9 / 10 * a ≤ M * (11 / 10 * t) :=
      h9.trans (mul_le_mul_of_nonneg_left (by linarith) hM0.le)
    -- the norm of the vector
    have h12 : ip g₀ (q⁻¹ • f l) (q⁻¹ • f l) = (11 * a)⁻¹ * ip g₀ (f l) (f l) := by
      rw [ip_smul_left, ip_smul_right, ← mul_assoc, ← hq2]; congr 1; field_simp
    have h13 : t / (88 * a) ≤ ip g₀ (q⁻¹ • f l) (q⁻¹ • f l) := by
      rw [h12]
      calc t / (88 * a) = (11 * a)⁻¹ * (t / 8) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (h5 l) (inv_nonneg.2 h11.le)
    have h14 := (abs_le.1 (hg.ip (hfu l) (hfu l))).1
    rw [G4a_ip_sub] at h14
    have h15 : r * (88 * a * 160) ≤ t := (le_div_iff₀ (by positivity)).1 r2
    have h16 : 16 * r ≤ t / (88 * a) / 10 := by
      rw [div_div, le_div_iff₀ (by positivity)]; linarith
    have h17 : (200 * M)⁻¹ ≤ 9 / 10 * (t / (88 * a)) := by
      rw [← one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

end Flexibility
