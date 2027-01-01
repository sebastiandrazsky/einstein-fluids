import Flex.ExactDecomp
import Flex.ExactMaster

/-!
# Stage with a variable parameter, part 1: algebra at one point

Notation: `E(λ) = presid p w n λ g T J`, `X = g⁻¹ + n⁻² J J`, `b = (w + λ')/n²`.

* `near_strict`: if `|E(λ)| ≤ κ(M) λ²`, then `(g, T, J)` is a strict subsolution.
* `rad_point`: `(λ - λ') X + χ E(λ) = b ∑_l C_l f_l f_l` with twelve terms of size `√λ`, with bounds and transversality. The
  coefficients are `coef12_l((λ-λ') 1 + χ Ê)/b`, where `Ê` are the components of `E` in the frame: no division by `λ - λ'`, so
  they are smooth and vanish where `λ' = λ` and `χ = 0`. They are `≥ 0` if `χ λ ≤ 2 (λ - λ')`.
* `rad_decomp`: the same, smooth on an open set, with functions `λ, λ', χ`.
* `dev_after`: after the terms the deviation for `λ'` is `(1 - χ) E(λ)` up to a small error.
-/

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology
noncomputable section
namespace Flexibility
namespace RadShock
namespace Stg
open Exact Exact.P5

/-! ## 1. Near a fluid every state is strict -/

/-- `tr E(λ) = |J|² (w + λ)/n² - (w + 4λ)`; only the trace of `T` is used. -/
theorem gtr_presid' {p w n : ℝ} {g T : Mat4} {J : Vec4} (hg : IsLorentzian g) (ht : gtr g T = 4 * p - w) (τ : ℝ) :
    gtr g (presid p w n τ g T J) = -(pb w n τ * ip g J J) - (w + 4 * τ) := by
  rw [presid, gtr_sub, gtr_sub, gtr_smul, gtr_smul, gtr_dyad, gtr_inv hg, ht, pb]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  ring

/-- `z = |J|²/n² - 1` satisfies `z (w + λ) = 3λ + tr E(λ)`. -/
theorem nz_eq {p w n τ : ℝ} {g T : Mat4} {J : Vec4} (hg : IsLorentzian g) (ht : gtr g T = 4 * p - w) (hn : 0 < n) :
    (-ip g J J / n ^ 2 - 1) * (w + τ) = 3 * τ + gtr g (presid p w n τ g T J) := by
  rw [gtr_presid' hg ht, pb]; field_simp; ring

/-- **Near a fluid every state is strict.** If the deviation from the near-fluid tensor with the parameter `λ ≤ 1` is at most
`κ(M) λ²`, then `(g, T, J)` is a strict subsolution. -/
theorem near_strict : ∃ κ : ℝ → ℝ, (∀ M, 1 ≤ M → 0 < κ M) ∧ ∀ (M p w n τ : ℝ) (g T : Mat4) (J : Vec4), 1 ≤ M →
    IsLorentzian g → NullG g → T.IsSymm → gtr g T = 4 * p - w → 0 < w → 0 < n → PVal M p w n g J → 0 < τ → τ ≤ 1 →
    MLe (presid p w n τ g T J) (κ M * τ ^ 2) → PStrict p w n g T J := by
  obtain ⟨Kf, hKf, hfl⟩ := fluid_pos
  have hK0 : ∀ M, 0 < Kf M := fun M => by have := hKf.2 M; linarith
  refine ⟨fun M => min (16 * M)⁻¹ (8 * M * Kf (M ^ 2))⁻¹, fun M hM => ?_, ?_⟩
  · have := hK0 (M ^ 2)
    have : 0 < M := by linarith
    positivity
  intro M p w n τ g T J hM hg hN hT ht hw hn hv hτ hτ1 hE
  have hM0 : 0 < M := by linarith
  have hKM := hK0 (M ^ 2)
  set κ := min (16 * M)⁻¹ (8 * M * Kf (M ^ 2))⁻¹ with hκ
  have k0 : 0 < κ := by positivity
  have k1 : κ * (16 * M) ≤ 1 := by
    have h1 : κ ≤ (16 * M)⁻¹ := min_le_left _ _
    rwa [← one_div, le_div_iff₀ (by positivity)] at h1
  have k2 : κ * (8 * M * Kf (M ^ 2)) ≤ 1 := by
    have h1 : κ ≤ (8 * M * Kf (M ^ 2))⁻¹ := min_le_right _ _
    rwa [← one_div, le_div_iff₀ (by positivity)] at h1
  have hτ2 : τ ^ 2 ≤ τ := by nlinarith
  -- the length of `J`
  have htr : |gtr g (presid p w n τ g T J)| ≤ τ := by
    refine (hv.g_le.gtr hE).trans ?_
    calc 16 * (M * (κ * τ ^ 2)) = κ * (16 * M) * τ ^ 2 := by ring
      _ ≤ 1 * τ ^ 2 := by gcongr
      _ ≤ τ := by linarith
  have hz := nz_eq (τ := τ) (J := J) hg ht hn
  have hwτ : 0 < w + τ := by linarith
  have hz1 : τ / M ≤ -ip g J J / n ^ 2 - 1 := by
    refine le_of_mul_le_mul_right ?_ hwτ
    rw [hz]
    have h1 : τ / M * (w + τ) ≤ τ / M * (2 * M) := by
      gcongr; linarith [hv.w_le]
    have h2 : τ / M * (2 * M) = 2 * τ := by field_simp
    linarith [(abs_le.1 htr).1]
  have hz2 : τ / M ≤ 1 := by rw [div_le_one hM0]; linarith
  have hτM : 0 < τ / M := by positivity
  have hl : (1 + τ / M) * n ^ 2 ≤ -ip g J J := by
    have h1 : 1 + τ / M ≤ -ip g J J / n ^ 2 := by linarith
    rwa [le_div_iff₀ (by positivity)] at h1
  have hn2 : 0 < n ^ 2 := by positivity
  have hl2 : n ^ 2 < -ip g J J := by nlinarith [mul_pos hτM hn2]
  have hl3 : (M ^ 2)⁻¹ ≤ -ip g J J := by
    have h1 : (M ^ 2)⁻¹ ≤ n ^ 2 := by rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hv.n_ge 2
    linarith
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hflu := fun v => hfl (M ^ 2) g J v n (τ / M) (one_le_pow₀ hM) hg (hv.g_le.mono hMM) (hv.J_le.mono hMM) hl3 hn
    hτM hz2 hl
  refine ⟨hg, hN, hT, hw, hn, ht, by linarith, ?_, Real.lt_sqrt_of_sq_lt hl2⟩
  -- positivity
  have hsymm : (presid p w n 0 g T J).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, presid, Matrix.transpose_sub, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_smul, hT, inv_isSymm hg.symm, dyad_isSymm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv0 => ?_
  have hvv : 0 < v ⬝ᵥ v := by simpa using Matrix.dotProduct_star_self_pos_iff.2 hv0
  have h2 := (abs_le.1 (H1_quad hE v)).1
  have h3 := hflu v
  have h4 : v ⬝ᵥ (dyad J *ᵥ v) = (v ⬝ᵥ J) ^ 2 := by
    simp only [dotProduct, mulVec, dyad_apply, Fin.sum_univ_four]; ring
  have hA : presid p w n 0 g T J = presid p w n τ g T J + τ • (g⁻¹ + (n ^ 2)⁻¹ • dyad J) := by
    rw [presid_eq p w n τ]; abel
  simp only [star_trivial]
  have h5 : v ⬝ᵥ (presid p w n 0 g T J *ᵥ v) = v ⬝ᵥ (presid p w n τ g T J *ᵥ v)
      + τ * (ip g⁻¹ v v + (n ^ 2)⁻¹ * (v ⬝ᵥ J) ^ 2) := by
    rw [hA, ← h4]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, ip]
  rw [h5]
  have h7 := mul_le_mul_of_nonneg_left h3 hτ.le
  have h8 : 8 * κ * τ ^ 2 ≤ τ * (τ / M / Kf (M ^ 2)) := by
    have h9 : τ * (τ / M / Kf (M ^ 2)) = τ ^ 2 / (M * Kf (M ^ 2)) := by field_simp
    rw [h9, le_div_iff₀ (by positivity)]
    calc 8 * κ * τ ^ 2 * (M * Kf (M ^ 2)) = κ * (8 * M * Kf (M ^ 2)) * τ ^ 2 := by ring
      _ ≤ 1 * τ ^ 2 := by gcongr
      _ = τ ^ 2 := one_mul _
  have h9 := mul_le_mul_of_nonneg_right h8 hvv.le
  have h10 : 0 < κ * τ ^ 2 * (v ⬝ᵥ v) := by positivity
  have h11 : τ * (τ / M / Kf (M ^ 2) * (v ⬝ᵥ v)) = τ * (τ / M / Kf (M ^ 2)) * (v ⬝ᵥ v) := by ring
  rw [h11] at h7
  linarith

/-! ## 2. The twelve terms at one point -/

/-- `z = |J|²/n² - 1`. -/
def nz (n : ℝ) (g : Mat4) (J : Vec4) : ℝ := -ip g J J / n ^ 2 - 1

/-- The components of `E` in the frame `√z û, e_1, e_2, e_3`. -/
def eHat (z : ℝ) (g E : Mat4) (J : Vec4) (e : Fin 3 → Vec4) : Mat4 := Matrix.of fun A B =>
  G3_s z A * G3_s z B * ((g *ᵥ G3_F z g J e A) ⬝ᵥ (E *ᵥ (g *ᵥ G3_F z g J e B)))

/-- `σ 1 + χ Ê`. -/
def rY (σ χ z : ℝ) (g E : Mat4) (J : Vec4) (e : Fin 3 → Vec4) : Mat4 := Matrix.of fun A B =>
  (if A = B then σ else 0) + χ * eHat z g E J e A B

/-- The vectors. -/
def rf (n : ℝ) (g : Mat4) (J : Vec4) (e : Fin 3 → Vec4) (l : Idx12) : Vec4 := G3_col (G3_F (nz n g J) g J e) *ᵥ vec12 l

/-- The coefficients. -/
def rC (p w n τ τ' χ : ℝ) (g T : Mat4) (J : Vec4) (e : Fin 3 → Vec4) (l : Idx12) : ℝ :=
  coef12 l (rY (τ - τ') χ (nz n g J) g (presid p w n τ g T J) J e) / pb w n τ'

/-- Without a change of `λ` and with `χ = 0` there are no terms. -/
lemma rC_zero (p w n τ : ℝ) (g T : Mat4) (J : Vec4) (e : Fin 3 → Vec4) (l : Idx12) : rC p w n τ τ 0 g T J e l = 0 := by
  have h : rY (τ - τ) 0 (nz n g J) g (presid p w n τ g T J) J e = 0 := by
    ext A B; simp [rY]
  rw [rC, h]; simp [coef12]

/-- **The identity**: `σ (g⁻¹ + n⁻² J J) + χ E = ∑_l coef12_l(σ 1 + χ Ê) f_l f_l`. -/
theorem rad_identity {n : ℝ} {g E : Mat4} {J : Vec4} (hg : IsLorentzian g) (hJ : ip g J J < 0) (hE : E.IsSymm)
    {e : Fin 3 → Vec4} (h0 : ∀ i, ip g J (e i) = 0) (h1 : ∀ i j, ip g (e i) (e j) = if i = j then 1 else 0)
    (hn : 0 < n) (hz : 0 < nz n g J) (σ χ : ℝ) :
    σ • (g⁻¹ + (n ^ 2)⁻¹ • dyad J) + χ • E = ∑ l : Idx12, coef12 l (rY σ χ (nz n g J) g E J e) • dyad (rf n g J e l) := by
  set z := nz n g J with hzdef
  have hzd : -ip g J J = n ^ 2 * (1 + z) := by rw [hzdef, nz]; field_simp; ring
  set F := G3_F z g J e with hF
  have hsum : g⁻¹ + (n ^ 2)⁻¹ • dyad J = ∑ A, dyad (F A) := by
    rw [Fin.sum_univ_succ, frame_complete hg hJ h0 h1]
    simp only [hF, G3_F, Fin.cons_zero, Fin.cons_succ]
    rw [dyad_smul, add_assoc, ← add_smul, add_comm]
    congr 2
    rw [div_pow, Real.sq_sqrt hz.le, Real.sq_sqrt (by linarith), hzd]
    have h2 : ip g J J = -(n ^ 2 * (1 + z)) := by linarith
    rw [h2]
    have h3 : (1 + z) ≠ 0 := by positivity
    field_simp
    ring
  have hexp : E = ∑ A, ∑ B, eHat z g E J e A B • (Matrix.of fun a b => F A a * F B b : Mat4) :=
    frame_expand hg hJ h0 h1 hz E
  have hY : (rY σ χ z g E J e).IsSymm := by
    refine Matrix.IsSymm.ext fun A B => ?_
    have h := ip_comm hE (g *ᵥ G3_F z g J e A) (g *ᵥ G3_F z g J e B)
    unfold ip at h
    simp only [rY, eHat, Matrix.of_apply, h, eq_comm (a := A) (b := B)]
    ring
  have hX : σ • (g⁻¹ + (n ^ 2)⁻¹ • dyad J) + χ • E = G3_col F * rY σ χ z g E J e * (G3_col F)ᵀ := by
    rw [hsum, ← G3_sum, G3_one, ← G3_sum]
    conv_lhs => rw [hexp]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [smul_smul, smul_smul]
    refine (add_smul _ _ _).symm.trans ?_
    congr 1
    simp only [rY, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [hX, G3_rank _ hY]
  rfl

/-- `|Ê| ≤ λ/64`. -/
theorem eHat_bound {g E : Mat4} {J : Vec4} {M z τ : ℝ} (hM : 1 ≤ M) (hgM : MLe g M) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hz : τ / M ≤ z) {e : Fin 3 → Vec4} (hF : ∀ A, VLe (G3_F z g J e A) (2 * M ^ 2))
    (hE : MLe E (τ ^ 3 / (65536 * M ^ 8))) (A B : Fin 4) : |eHat z g E J e A B| ≤ τ / 64 := by
  have hM0 : 0 < M := by linarith
  have hτM : 0 < τ / M := by positivity
  have hs : ∀ A, |G3_s z A| ≤ M / τ := fun A => by
    refine Fin.cases ?_ (fun i => ?_) A
    · simp only [G3_s, Fin.cons_zero, abs_neg]
      rw [abs_of_nonneg (inv_nonneg.2 (hτM.le.trans hz)), show M / τ = (τ / M)⁻¹ by rw [inv_div]]
      exact inv_anti₀ hτM hz
    · simp only [G3_s, Fin.cons_succ, abs_one]
      rw [one_le_div hτ]; linarith
  have h1 := (hgM.mulVec (hF A)).dot (hE.mulVec (hgM.mulVec (hF B)))
  simp only [eHat, Matrix.of_apply]
  rw [abs_mul, abs_mul]
  calc _ ≤ M / τ * (M / τ) * (4 * (4 * (M * (2 * M ^ 2)) *
        (4 * (τ ^ 3 / (65536 * M ^ 8) * (4 * (M * (2 * M ^ 2))))))) := by
        gcongr
        · exact hs A
        · exact hs B
    _ = τ / 64 := by field_simp; ring

/-- The coefficients of a matrix near `σ 1` lie between `0` and `σ`. -/
theorem coef_near {Y : Mat4} {σ : ℝ} (hσ : 0 ≤ σ) (hY : ∀ A B, |Y A B - if A = B then σ else 0| ≤ σ / 32) (l : Idx12) :
    0 ≤ coef12 l Y ∧ coef12 l Y ≤ σ := by
  obtain ⟨⟨⟨i, j⟩, hij⟩, b⟩ := l
  have hne : i ≠ j := ne_of_lt hij
  have h1 := abs_le.1 (hY i i)
  have h2 := abs_le.1 (hY j j)
  have h3 := abs_le.1 (hY i j)
  have d : ∀ a, σ - σ / 32 ≤ Y a a ∧ Y a a ≤ σ + σ / 32 := fun a => by
    have := abs_le.1 (hY a a); simp only [ite_true] at this
    constructor <;> linarith [this.1, this.2]
  simp only [ite_true] at h1 h2
  rw [ite_eq_right hne] at h3
  have h4 : ∑ a, Y a a ≤ 4 * (σ + σ / 32) ∧ 4 * (σ - σ / 32) ≤ ∑ a, Y a a := by
    rw [Fin.sum_univ_four]
    constructor <;> linarith [(d 0).1, (d 1).1, (d 2).1, (d 3).1, (d 0).2, (d 1).2, (d 2).2, (d 3).2]
  simp only [coef12]
  cases b <;> constructor <;>
    simp only [ite_true, Bool.false_eq_true, ite_false] <;>
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- `λ/M ≤ z ≤ 4Mλ`, as in `G3_z_bounds`. -/
theorem nz_bounds {p w n τ M : ℝ} {g T : Mat4} {J : Vec4} (h : PStrict p w n g T J) (hM : 1 ≤ M) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hv : PVal M p w n g J) (htr : |gtr g (presid p w n τ g T J)| ≤ τ) : τ / M ≤ nz n g J ∧ nz n g J ≤ 4 * M * τ := by
  have hM0 : 0 < M := by linarith
  have hz := nz_eq (τ := τ) (J := J) h.lor h.trace h.n_pos
  change nz n g J * _ = _ at hz
  have hw := h.w_pos
  have hwτ : 0 < w + τ := by linarith
  have h2 := abs_le.1 htr
  constructor
  · refine le_of_mul_le_mul_right ?_ hwτ
    rw [hz]
    have h1 : τ / M * (w + τ) ≤ τ / M * (2 * M) := by
      gcongr; linarith [hv.w_le]
    have h3 : τ / M * (2 * M) = 2 * τ := by field_simp
    linarith [h2.1]
  · refine le_of_mul_le_mul_right ?_ hwτ
    rw [hz]
    have h5 : 1 ≤ M * w := by
      calc (1:ℝ) = M * M⁻¹ := (mul_inv_cancel₀ hM0.ne').symm
        _ ≤ _ := by have := hv.w_ge; gcongr
    have h6 : 0 ≤ 4 * M * τ * τ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h5 hτ.le]

/-- The room: `|J|² - tr R` is bounded below, if `b R = (λ - λ') X + χ E`. -/
theorem rad_room {p w n : ℝ} {g T : Mat4} {J : Vec4} (h : PStrict p w n g T J) {M τ τ' χ z s : ℝ} (hM : 1 ≤ M)
    (hτ : 0 < τ) (hz0 : 0 < z) (hz : z = nz n g J) (hkτ : ∀ k, k ≤ 8 → 1000 * (M ^ k * τ) ≤ 1)
    (hpm : ∀ k, k ≤ 8 → M ^ k ≤ M ^ 8) (hj : (M ^ 2)⁻¹ ≤ -ip g J J) (b1 : (M ^ 3)⁻¹ ≤ pb w n τ')
    (htr : |gtr g (presid p w n τ g T J)| ≤ τ) (hτ' : 0 < τ') (hττ : τ' ≤ τ) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1)
    (hs : pb w n τ' * s = gtr g ((τ - τ') • (g⁻¹ + (n ^ 2)⁻¹ • dyad J) + χ • presid p w n τ g T J)) :
    (1000 * M ^ 8)⁻¹ ≤ -ip g J J - s := by
  have hM0 : 0 < M := by linarith
  have hn := h.n_pos
  have hb0 : 0 < pb w n τ' := (by positivity : (0:ℝ) < (M ^ 3)⁻¹).trans_le b1
  rw [gtr_add, gtr_smul, gtr_smul, gtr_add, gtr_smul, gtr_dyad, gtr_inv h.lor] at hs
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hs
  have h3 : (n ^ 2)⁻¹ * ip g J J = -(1 + z) := by rw [hz, nz]; field_simp; ring
  rw [h3] at hs
  have h4 : pb w n τ' * s ≤ 4 * τ := by
    have h5 : χ * gtr g (presid p w n τ g T J) ≤ τ :=
      (mul_le_mul_of_nonneg_left (abs_le.1 htr).2 hχ0).trans (mul_le_of_le_one_left hτ.le hχ1)
    have h6 : 0 ≤ (τ - τ') * z := mul_nonneg (by linarith) hz0.le
    rw [hs]; linarith
  have h5 : s ≤ 4 * (M ^ 3 * τ) := by
    refine le_of_mul_le_mul_left (h4.trans ?_) hb0
    calc 4 * τ = (M ^ 3)⁻¹ * (4 * (M ^ 3 * τ)) := by field_simp
      _ ≤ _ := by gcongr
  have h6 : 4 * (M ^ 3 * τ) ≤ (M ^ 2)⁻¹ / 2 := by
    rw [le_div_iff₀ (by norm_num), ← one_div, le_div_iff₀ (by positivity)]
    have h7 := hkτ 5 (by norm_num)
    have h8 : 0 ≤ M ^ 5 * τ := by positivity
    calc 4 * (M ^ 3 * τ) * 2 * M ^ 2 = 8 * (M ^ 5 * τ) := by ring
      _ ≤ 1 := by linarith
  have h7 : (1000 * M ^ 8)⁻¹ ≤ (M ^ 2)⁻¹ / 2 := by
    have h8 : (M ^ 2)⁻¹ / 2 = (2 * M ^ 2)⁻¹ := by field_simp
    rw [h8]
    exact inv_anti₀ (by positivity) (by linarith [hpm 2 (by norm_num), pow_pos hM0 8])
  linarith

/-- The size of one term. -/
theorem term_size {M τ z j C y : ℝ} (hM : 1 ≤ M) (hτ : 0 < τ) (z2 : z ≤ 4 * M * τ) (hj : j ≤ 2 * M ^ 2)
    (hj0 : 0 ≤ j) (hC : C ≤ M ^ 3 * τ) (p2 : |y| ≤ √(z * j)) : |y| + √C ≤ 1000 * M ^ 8 * √τ := by
  have hM0 : 0 < M := by linarith
  have hsq : √τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have h34 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have h2 : √(z * j) ≤ 3 * M ^ 2 * √τ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h3 : (3 * M ^ 2 * √τ) ^ 2 = 9 * M ^ 4 * τ := by rw [mul_pow, hsq]; ring
    rw [h3]
    calc z * j ≤ (4 * M * τ) * (2 * M ^ 2) := by gcongr
      _ = 8 * (M ^ 3 * τ) := by ring
      _ ≤ 9 * (M ^ 4 * τ) := by
        have h4 := mul_le_mul_of_nonneg_right h34 hτ.le
        have h5 : 0 ≤ M ^ 4 * τ := by positivity
        linarith
      _ = 9 * M ^ 4 * τ := by ring
  have h6 : √C ≤ M ^ 2 * √τ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h3 : (M ^ 2 * √τ) ^ 2 = M ^ 4 * τ := by rw [mul_pow, hsq]; ring
    rw [h3]
    exact hC.trans (mul_le_mul_of_nonneg_right h34 hτ.le)
  have h8 : M ^ 2 * √τ ≤ M ^ 8 * √τ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) (Real.sqrt_nonneg _)
  have h9 : 0 ≤ M ^ 8 * √τ := by positivity
  linarith [p2.trans h2]

/-- Transversality of one term, as in `near_point`. -/
theorem term_trans {p w n : ℝ} {g T : Mat4} {J : Vec4} (h : PStrict p w n g T J) {M : ℝ} (hM : 1 ≤ M)
    (hv : PVal M p w n g J) {e : Fin 3 → Vec4} {α z : ℝ} (h0 : ∀ i, ip g J (e i) = 0)
    (h1 : ∀ i j, ip g (e i) (e j) = if i = j then 1 else 0) (hα : α ^ 2 = (J 1) ^ 2 / (-ip g J J))
    (hα' : ∀ i, ip g (Pi.single 0 1) (e i) = α * (![2, 3, 6] i / 7)) (hj : (M ^ 2)⁻¹ ≤ -ip g J J)
    (hF : ∀ A, VLe (G3_F z g J e A) (2 * M ^ 2)) (l : Idx12) :
    Trans (1000 * M ^ 8) J (G3_col (G3_F z g J e) *ᵥ vec12 l) := by
  have hM0 : 0 < M := by linarith
  have hfb : ∀ i, VLe (e i) (2 * M ^ 2) := fun i => by
    simpa only [G3_F, Fin.cons_succ] using hF i.succ
  have hαl : (33 * M ^ 3)⁻¹ ≤ |α| := by
    refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
    rw [sq_abs, hα]
    refine le_trans ?_ (alpha_lower h.lor h.null hM hv.g_le hv.J_le hj)
    rw [inv_pow]
    exact inv_anti₀ (by positivity) (by nlinarith [pow_pos hM0 6])
  obtain ⟨m, hm⟩ := exists_orth (z := z) h.lor h0 h1 l
  obtain ⟨k, k1, k2, k3, k4⟩ := trans_of_frame h.lor hM hv.g_le (hfb m) (h0 m) (hα' m) hαl hm
  have h68 : M ^ 6 ≤ M ^ 8 := pow_le_pow_right₀ hM (by norm_num)
  exact ⟨k, k1, k2, k3, (inv_anti₀ (by positivity) (by nlinarith [pow_pos hM0 8])).trans k4⟩

/-- **The twelve terms at one point**, for `0 ≤ χ ≤ 1`, `χ λ ≤ 2 (λ - λ')`. -/
theorem rad_point {p w n : ℝ} {g T : Mat4} {J : Vec4} (h : PStrict p w n g T J) {e : Fin 3 → Vec4} {α : ℝ}
    (h0 : ∀ i, ip g J (e i) = 0) (h1 : ∀ i j, ip g (e i) (e j) = if i = j then 1 else 0)
    (hα : α ^ 2 = (J 1) ^ 2 / (-ip g J J)) (hα' : ∀ i, ip g (Pi.single 0 1) (e i) = α * (![2, 3, 6] i / 7))
    {M τ τ' χ : ℝ} (hM : 1 ≤ M) (hτ : 0 < τ) (hsm : 1000 * M ^ 8 * √τ ≤ 1) (hv : PVal M p w n g J)
    (hE : MLe (presid p w n τ g T J) (τ ^ 3 / (65536 * M ^ 8))) (hτ' : 0 < τ') (hττ : τ' ≤ τ) (hχ0 : 0 ≤ χ)
    (hχ1 : χ ≤ 1) (hχ : χ * τ ≤ 2 * (τ - τ')) :
    0 < nz n g J ∧
      pb w n τ' • ∑ l, rC p w n τ τ' χ g T J e l • dyad (rf n g J e l)
        = (τ - τ') • (g⁻¹ + (n ^ 2)⁻¹ • dyad J) + χ • presid p w n τ g T J ∧
      (∀ l, 0 ≤ rC p w n τ τ' χ g T J e l ∧ VLe (rf n g J e l) (1000 * M ^ 8) ∧
        (1000 * M ^ 8)⁻¹ ≤ ip g (rf n g J e l) (rf n g J e l) ∧
        |ip g J (rf n g J e l)| + √(rC p w n τ τ' χ g T J e l) ≤ 1000 * M ^ 8 * √τ ∧
        Trans (1000 * M ^ 8) J (rf n g J e l)) ∧
      (1000 * M ^ 8)⁻¹ ≤ -ip g J J - ∑ l, rC p w n τ τ' χ g T J e l * ip g (rf n g J e l) (rf n g J e l) ∧
      (1000 * M ^ 8)⁻¹ ≤ pb w n τ' ∧ pb w n τ' ≤ 1000 * M ^ 8 := by
  have hM0 : 0 < M := by linarith
  have hp : ∀ k, 1 ≤ M ^ k := fun k => one_le_pow₀ hM
  have hpm : ∀ k, k ≤ 8 → M ^ k ≤ M ^ 8 := fun k hk => pow_le_pow_right₀ hM hk
  have hM8 : 0 < M ^ 8 := by positivity
  have hMM : M ≤ M ^ 8 := by simpa using hpm 1 (by norm_num)
  have hs0 := Real.sqrt_nonneg τ
  have hsq : √τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hτs : 1000 * M ^ 8 * τ ≤ 1 := by
    have h2 : √τ ≤ 1 := by nlinarith [hp 8]
    calc 1000 * M ^ 8 * τ = 1000 * M ^ 8 * √τ * √τ := by
          rw [show 1000 * M ^ 8 * √τ * √τ = 1000 * M ^ 8 * √τ ^ 2 by ring, hsq]
      _ ≤ 1 * 1 := mul_le_mul hsm h2 hs0 zero_le_one
      _ = 1 := one_mul 1
  have hkτ : ∀ k, k ≤ 8 → 1000 * (M ^ k * τ) ≤ 1 := fun k hk => by
    have := mul_le_mul_of_nonneg_right (hpm k hk) hτ.le; linarith
  have hτ1 : τ ≤ 1 := by have := hkτ 0 (by norm_num); simp at this; linarith
  have hw := h.w_pos
  have hn := h.n_pos
  have hJ := h.timelike
  have hn2 : (M ^ 2)⁻¹ ≤ n ^ 2 := by rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hv.n_ge 2
  have hn3 : n ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hn.le hv.n_le 2
  -- the trace of `E`
  have htr : |gtr g (presid p w n τ g T J)| ≤ τ := by
    refine (hv.g_le.gtr hE).trans ?_
    have h2 : 16 * (M * (τ ^ 3 / (65536 * M ^ 8))) = τ * (τ ^ 2 / (4096 * M ^ 7)) := by field_simp; ring
    rw [h2]
    have h3 : τ ^ 2 / (4096 * M ^ 7) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h5 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le hτ1
      linarith [hp 7]
    nlinarith
  obtain ⟨z1, z2⟩ := nz_bounds h hM hτ hτ1 hv htr
  have hzdef : nz n g J = -ip g J J / n ^ 2 - 1 := rfl
  set z := nz n g J with hzs
  have hz0 : 0 < z := (by positivity : 0 < τ / M).trans_le z1
  have hz2 : z ≤ 1 / 2 := by have := hkτ 1 (by norm_num); rw [pow_one] at this; linarith
  have hzd : -ip g J J = n ^ 2 * (1 + z) := by rw [hzdef]; field_simp; ring
  have hj1 : n ^ 2 ≤ -ip g J J := by rw [hzd]; nlinarith [sq_nonneg n]
  have hj : (M ^ 2)⁻¹ ≤ -ip g J J := hn2.trans hj1
  obtain ⟨b1, b2, -⟩ := pb_bounds hM hv hw hn hτ' (hττ.trans hτ1)
  have hb0 : 0 < pb w n τ' := (by positivity : (0:ℝ) < (M ^ 3)⁻¹).trans_le b1
  have hσ : 0 ≤ τ - τ' := by linarith
  have hF := G3_frame_bound h.lor hM hv.inv_le hv.J_le hj hz0 (by linarith) h0 h1
  -- the coefficients
  have hY : ∀ A B, |rY (τ - τ') χ z g (presid p w n τ g T J) J e A B - if A = B then τ - τ' else 0| ≤ (τ - τ') / 32 :=
    fun A B => by
    have h2 := eHat_bound hM hv.g_le hτ hτ1 z1 hF hE A B
    have h3 : rY (τ - τ') χ z g (presid p w n τ g T J) J e A B - (if A = B then τ - τ' else 0)
        = χ * eHat z g (presid p w n τ g T J) J e A B := by simp [rY]
    rw [h3, abs_mul, abs_of_nonneg hχ0]
    have h4 := mul_le_mul_of_nonneg_left h2 hχ0
    linarith
  have hCb : ∀ l, 0 ≤ rC p w n τ τ' χ g T J e l ∧ rC p w n τ τ' χ g T J e l ≤ M ^ 3 * τ := fun l => by
    obtain ⟨c1, c2⟩ := coef_near hσ hY l
    refine ⟨div_nonneg c1 hb0.le, ?_⟩
    rw [rC, div_le_iff₀ hb0]
    calc _ ≤ τ - τ' := c2
      _ ≤ τ := by linarith
      _ = M ^ 3 * τ * (M ^ 3)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  have hid : pb w n τ' • ∑ l, rC p w n τ τ' χ g T J e l • dyad (rf n g J e l)
      = (τ - τ') • (g⁻¹ + (n ^ 2)⁻¹ • dyad J) + χ • presid p w n τ g T J := by
    rw [rad_identity h.lor hJ (presid_symm h τ) h0 h1 hn hz0, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, rC, mul_div_cancel₀ _ hb0.ne']
  refine ⟨hz0, hid, fun l => ?_, ?_, ?_, ?_⟩
  · -- one term
    have hf : rf n g J e l = G3_F z g J e l.1.1.1 + (if l.2 then (1:ℝ) else -1) • G3_F z g J e l.1.1.2 := G3_col_vec _ l
    have hc : (if l.2 then (1:ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
    have hc' : |(if l.2 then (1:ℝ) else -1)| = 1 := by split_ifs <;> norm_num
    obtain ⟨p1, p2⟩ := G3_ip h.lor hJ hz0 h0 h1 l.1.2 hc
    rw [← hf] at p1 p2
    refine ⟨(hCb l).1, ?_, ?_, ?_, ?_⟩
    · rw [hf]
      refine ((hF _).add ((hF _).smul _)).mono ?_
      rw [hc']; linarith [hpm 2 (by norm_num)]
    · refine le_trans ?_ p1
      calc (1000 * M ^ 8)⁻¹ ≤ (2:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [hp 8])
        _ ≤ 1 - z := by linarith
    · exact term_size hM hτ z2 (by rw [hzd]; nlinarith [sq_nonneg n]) (by linarith) (hCb l).2 p2
    · exact term_trans h hM hv h0 h1 hα hα' (z := z) hj hF l
  · -- the room
    refine rad_room h hM hτ hz0 hzs hkτ hpm hj b1 htr hτ' hττ hχ0 hχ1 ?_
    rw [← gtr_sum_dyad, ← gtr_smul, hid]
  · exact (inv_anti₀ (by positivity) (by linarith [hpm 3 (by norm_num)])).trans b1
  · linarith [hpm 3 (by norm_num)]

/-! ## 3. The twelve terms on an open set -/

section smooth
variable {Ω : Set (Pt 4)} {p w n lam lam' χ : Pt 4 → ℝ} {g T : Pt 4 → Mat4} {J : Pt 4 → Vec4}

/-- The terms are smooth where `z > 0`. -/
theorem rad_smooth (h : PField Ω p w n g T J) (hl : ContDiffOn ℝ ∞ lam Ω) (hl' : ContDiffOn ℝ ∞ lam' Ω)
    (hl0 : ∀ x ∈ Ω, 0 < lam' x) (hχ : ContDiffOn ℝ ∞ χ Ω) {e : Fin 3 → Pt 4 → Vec4} (he : ∀ i, ContDiffOn ℝ ∞ (e i) Ω)
    (hz : ∀ x ∈ Ω, 0 < nz (n x) (g x) (J x)) (l : Idx12) :
    ContDiffOn ℝ ∞ (fun x => rf (n x) (g x) (J x) (fun i => e i x) l) Ω ∧
    ContDiffOn ℝ ∞ (fun x => rC (p x) (w x) (n x) (lam x) (lam' x) (χ x) (g x) (T x) (J x) (fun i => e i x) l) Ω := by
  have hj : ∀ x ∈ Ω, ip (g x) (J x) (J x) < 0 := fun x hx => (h.strict x hx).timelike
  have hjj := (contDiffOn_ip h.sg h.sJ h.sJ).neg
  have hzs : ContDiffOn ℝ ∞ (fun x => nz (n x) (g x) (J x)) Ω := (hjj.div (h.sn.pow 2) h.sn2).sub contDiffOn_const
  have hb : ContDiffOn ℝ ∞ (fun x => pb (w x) (n x) (lam' x)) Ω := (h.sw.add hl').div (h.sn.pow 2) h.sn2
  have hbl : ContDiffOn ℝ ∞ (fun x => pb (w x) (n x) (lam x)) Ω := (h.sw.add hl).div (h.sn.pow 2) h.sn2
  have hb0 : ∀ x ∈ Ω, pb (w x) (n x) (lam' x) ≠ 0 := fun x hx =>
    (pb_pos (h.strict x hx).w_pos (h.strict x hx).n_pos (hl0 x hx).le).ne'
  have hE : ContDiffOn ℝ ∞ (fun x => presid (p x) (w x) (n x) (lam x) (g x) (T x) (J x)) Ω :=
    (h.sT.sub ((h.sp.add hl).smul h.sinv)).sub (hbl.smul (contDiffOn_dyad h.sJ))
  have hF : ∀ A, ContDiffOn ℝ ∞ (fun x => G3_F (nz (n x) (g x) (J x)) (g x) (J x) (fun i => e i x) A) Ω := by
    intro A
    refine Fin.cases ?_ (fun i => ?_) A
    · simp only [G3_F, Fin.cons_zero]
      have h1 : ContDiffOn ℝ ∞ (fun x => √(nz (n x) (g x) (J x))) Ω := hzs.sqrt fun x hx => (hz x hx).ne'
      have h2 : ContDiffOn ℝ ∞ (fun x => √(-ip (g x) (J x) (J x))) Ω :=
        hjj.sqrt fun x hx => by have := hj x hx; linarith
      exact (h1.div h2 fun x hx => (Real.sqrt_pos.2 (by have := hj x hx; linarith)).ne').smul h.sJ
    · simp only [G3_F, Fin.cons_succ]; exact he i
  have hs : ∀ A, ContDiffOn ℝ ∞ (fun x => G3_s (nz (n x) (g x) (J x)) A) Ω := by
    intro A
    refine Fin.cases ?_ (fun i => ?_) A
    · simp only [G3_s, Fin.cons_zero]; exact (hzs.inv fun x hx => (hz x hx).ne').neg
    · simp only [G3_s, Fin.cons_succ]; exact contDiffOn_const
  have hY : ∀ A B, ContDiffOn ℝ ∞ (fun x => rY (lam x - lam' x) (χ x) (nz (n x) (g x) (J x)) (g x)
      (presid (p x) (w x) (n x) (lam x) (g x) (T x) (J x)) (J x) (fun i => e i x) A B) Ω := by
    intro A B
    simp only [rY, eHat, Matrix.of_apply]
    refine ContDiffOn.add ?_ (hχ.mul (((hs A).mul (hs B)).mul
      (contDiffOn_dotProduct (contDiffOn_mulVec h.sg (hF A)) (contDiffOn_mulVec hE (contDiffOn_mulVec h.sg (hF B))))))
    by_cases hAB : A = B
    · simpa only [ite_eq_left hAB] using hl.sub hl'
    · simpa only [ite_eq_right hAB] using contDiffOn_const
  constructor
  · unfold rf
    refine contDiffOn_mulVec (contDiffOn_mat.2 fun a A => ?_) contDiffOn_const
    simp only [G3_col, Matrix.of_apply]
    exact contDiffOn_vec.1 (hF A) a
  · unfold rC coef12
    exact ((((((hY _ _).add (hY _ _)).div_const _).sub
      ((ContDiffOn.sum fun a _ => hY a a).div_const _)).add (contDiffOn_const.mul (hY _ _)) |>.div_const _)).div hb hb0

/-- **The twelve terms on an open set**, with functions `λ, λ', χ`. Where `λ' = λ` and `χ = 0`, all coefficients vanish (also at
points outside `Ω`). -/
theorem rad_decomp (h : PField Ω p w n g T J) (hl : ContDiffOn ℝ ∞ lam Ω) (hl' : ContDiffOn ℝ ∞ lam' Ω)
    (hχ : ContDiffOn ℝ ∞ χ Ω) {M : ℝ} (hM : 1 ≤ M)
    (hx : ∀ x ∈ Ω, 0 < lam x ∧ 1000 * M ^ 8 * √(lam x) ≤ 1 ∧ PVal M (p x) (w x) (n x) (g x) (J x) ∧
      MLe (presid (p x) (w x) (n x) (lam x) (g x) (T x) (J x)) (lam x ^ 3 / (65536 * M ^ 8)))
    (hx' : ∀ x ∈ Ω, 0 < lam' x ∧ lam' x ≤ lam x ∧ 0 ≤ χ x ∧ χ x ≤ 1 ∧ χ x * lam x ≤ 2 * (lam x - lam' x)) :
    ∃ (f : Idx12 → Pt 4 → Vec4) (C : Idx12 → Pt 4 → ℝ), (∀ l, ContDiffOn ℝ ∞ (f l) Ω ∧ ContDiffOn ℝ ∞ (C l) Ω) ∧
      (∀ x, lam' x = lam x → χ x = 0 → ∀ l, C l x = 0) ∧
      ∀ x ∈ Ω, pb (w x) (n x) (lam' x) • ∑ l, C l x • dyad (f l x)
          = (lam x - lam' x) • ((g x)⁻¹ + (n x ^ 2)⁻¹ • dyad (J x))
            + χ x • presid (p x) (w x) (n x) (lam x) (g x) (T x) (J x) ∧
        (∀ act : Idx12 → Prop, (∀ l, ¬act l → C l x = 0) →
          AdmN (1000 * M ^ 8) (g x) (J x) (pb (w x) (n x) (lam' x)) act (fun l => f l x) (fun l => C l x)) ∧
        ∀ l, Trans (1000 * M ^ 8) (J x) (f l x) ∧ |ip (g x) (J x) (f l x)| + √(C l x) ≤ 1000 * M ^ 8 * √(lam x) := by
  obtain ⟨e, he⟩ := P5.nullFrame
  have hfr := fun x hxΩ => he (g x) (J x) (h.strict x hxΩ).lor (h.strict x hxΩ).null (h.strict x hxΩ).timelike
  have hpt := fun x hxΩ => rad_point (h.strict x hxΩ) (hfr x hxΩ).2.1 (hfr x hxΩ).2.2.1
    (Classical.choose_spec (hfr x hxΩ).2.2.2).1 (Classical.choose_spec (hfr x hxΩ).2.2.2).2 hM (hx x hxΩ).1
    (hx x hxΩ).2.1 (hx x hxΩ).2.2.1 (hx x hxΩ).2.2.2 (hx' x hxΩ).1 (hx' x hxΩ).2.1 (hx' x hxΩ).2.2.1
    (hx' x hxΩ).2.2.2.1 (hx' x hxΩ).2.2.2.2
  have hes : ∀ i, ContDiffOn ℝ ∞ (fun x => e i (g x, J x)) Ω := fun i x hxΩ =>
    ((hfr x hxΩ).1 i).comp_contDiffWithinAt x ((h.sg x hxΩ).prodMk (h.sJ x hxΩ))
  refine ⟨fun l x => rf (n x) (g x) (J x) (fun i => e i (g x, J x)) l,
    fun l x => rC (p x) (w x) (n x) (lam x) (lam' x) (χ x) (g x) (T x) (J x) (fun i => e i (g x, J x)) l,
    fun l => rad_smooth h hl hl' (fun x hxΩ => (hx' x hxΩ).1) hχ hes (fun x hxΩ => (hpt x hxΩ).1) l,
    fun x h1 h2 l => by simp only [h1, h2]; exact rC_zero _ _ _ _ _ _ _ _ _, fun x hxΩ => ?_⟩
  obtain ⟨-, q1, q2, q3, q4, q5⟩ := hpt x hxΩ
  have hv := (hx x hxΩ).2.2.1
  have hMM : M ≤ 1000 * M ^ 8 := by
    have : M ≤ M ^ 8 := le_self_pow₀ hM (by norm_num)
    linarith
  exact ⟨q1, fun act hact => ⟨(h.strict x hxΩ).lor, hv.g_le.mono hMM, hv.inv_le.mono hMM, hv.J_le.mono hMM,
    fun l _ => (q2 l).2.1, fun l _ => (q2 l).2.2.1, q4, q5, fun l => (q2 l).1, hact, q3⟩,
    fun l => ⟨(q2 l).2.2.2.2, (q2 l).2.2.2.1⟩⟩

end smooth

/-! ## 4. The deviation after the terms -/

/-- **The new deviation** is `(1 - χ) E(λ)` up to `(1 + 64 M³) e`. -/
theorem dev_after {M p w n τ τ' χ e : ℝ} {g T g' T' R : Mat4} {J J' : Vec4} (hM : 1 ≤ M) (hv : PVal M p w n g J)
    (hg : IsLorentzian g) (hg' : IsLorentzian g') (hτ' : 0 < τ') (hτ1 : τ' ≤ 1)
    (hR : pb w n τ' • R = (τ - τ') • (g⁻¹ + (n ^ 2)⁻¹ • dyad J) + χ • presid p w n τ g T J) (hc : MLe (g' - g) e)
    (he : e ≤ (32 * M)⁻¹) (ht : MLe (T' - pb w n τ' • dyad J' - (T - pb w n τ' • dyad J - pb w n τ' • R)) e) {B : ℝ}
    (hB : MLe ((1 - χ) • presid p w n τ g T J) B) :
    MLe (presid p w n τ' g' T' J') (B + (1 + 64 * M ^ 3) * e) := by
  have hM0 : 0 < M := by linarith
  have he0 : 0 ≤ e := (abs_nonneg _).trans (hc 0 0)
  have hgi' := inv_bound hM hg.isUnit_det hg'.isUnit_det hv.inv_le (hc.mono he)
  have h1 := (H1_inv_diff hg.isUnit_det hg'.isUnit_det hv.inv_le hgi' hc).smul (p + τ')
  have h2 : presid p w n τ' g' T' J' = (1 - χ) • presid p w n τ g T J
      + ((T' - pb w n τ' • dyad J' - (T - pb w n τ' • dyad J - pb w n τ' • R)) + (p + τ') • (g⁻¹ - g'⁻¹)) := by
    rw [hR]
    ext a b
    simp only [presid, pb, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h2]
  refine (hB.add (ht.add h1)).mono ?_
  have h3 : |p + τ'| ≤ 2 * M := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hτ']; linarith [hv.p_le]
  have h4 : |p + τ'| * (32 * M ^ 2 * e) ≤ 2 * M * (32 * M ^ 2 * e) := by gcongr
  have h5 : 2 * M * (32 * M ^ 2 * e) = 64 * M ^ 3 * e := by ring
  linarith

end Stg
end RadShock
end Flexibility
