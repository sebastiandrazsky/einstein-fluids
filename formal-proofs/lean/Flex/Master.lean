import Flex.Term
import Flex.Decomp

/-!
# Group H: one stage of the iteration (Propositions 5.2 and 5.3 together)
-/

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

/-! Helper lemmas for H1. -/

/-- A small matrix gives a small quadratic form. -/
theorem H1_quad {S : Mat4} {ε : ℝ} (hS : MLe S ε) (v : Vec4) : |v ⬝ᵥ (S *ᵥ v)| ≤ 4 * ε * (v ⬝ᵥ v) := by
  have h0 : v ⬝ᵥ (S *ᵥ v) = ∑ a, ∑ b, S a b * (v a * v b) := ip_eq_sum S v v
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hS 0 0)
  rw [h0]
  calc |∑ a, ∑ b, S a b * (v a * v b)| ≤ ∑ a, ∑ b, |S a b * (v a * v b)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ a, ∑ b, ε * ((v a ^ 2 + v b ^ 2) / 2) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul]
        refine mul_le_mul (hS a b) ?_ (abs_nonneg _) hε
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (v a + v b), sq_nonneg (v a - v b)]
    _ = 4 * ε * (v ⬝ᵥ v) := by
        simp only [dotProduct, Fin.sum_univ_four]; ring

/-- Difference of the inverses. -/
theorem H1_inv_diff {g g' : Mat4} {M η : ℝ} (hd : IsUnit g.det) (hd' : IsUnit g'.det)
    (hi : MLe g⁻¹ M) (hi' : MLe g'⁻¹ (2 * M)) (h : MLe (g' - g) η) :
    MLe (g⁻¹ - g'⁻¹) (32 * M ^ 2 * η) := by
  have h1 : g⁻¹ - g'⁻¹ = g⁻¹ * (g' - g) * g'⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul g hd, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv g' hd', Matrix.mul_one]
  rw [h1]
  exact ((hi.mul h).mul hi').mono (le_of_eq (by ring))

/-- The new `resid τ'` is `(1-θ)` times the old one, plus four small terms. -/
theorem H1_split (L : Law) (τ θ : ℝ) (g T g' T' : Mat4) (J J' : Vec4) (hb : L.bfun τ (gtr g T) ≠ 0) :
    L.resid τ g' T' J' = (1 - θ) • L.resid τ g T J
      + ((T' - L.bfun τ (gtr g T) • dyad J' - (T - L.bfun τ (gtr g T) • dyad J
        - L.bfun τ (gtr g T) • ((θ * (L.bfun τ (gtr g T))⁻¹) • L.resid τ g T J)))
        + (L.p (gtr g T) + τ) • (g⁻¹ - g'⁻¹) + (L.p (gtr g T) - L.p (gtr g' T')) • g'⁻¹
        + (L.bfun τ (gtr g T) - L.bfun τ (gtr g' T')) • dyad J') := by
  have h1 : L.bfun τ (gtr g T) • ((θ * (L.bfun τ (gtr g T))⁻¹) • L.resid τ g T J) = θ • L.resid τ g T J := by
    rw [smul_smul]; congr 1; field_simp
  rw [h1, L.resid_eq τ g T J, L.resid_eq τ g' T' J']
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The square of the new length. -/
theorem H1_length (L : Law) {τ θ z η : ℝ} {g T : Mat4} {J : Vec4} {s : ℝ} (hg : IsLorentzian g)
    (ht : gtr g T ∈ L.I) (hτ : 0 < τ) (hθ : θ ≤ 1) (hE : 0 ≤ gtr g (L.resid τ g T J))
    (hz : z * (L.w (gtr g T) + τ) ≤ τ)
    (h : |s - (ip g J J + gtr g ((θ * (L.bfun τ (gtr g T))⁻¹) • L.resid τ g T J))| ≤ η) :
    (1 + 3 * z) * L.n (gtr g T) ^ 2 - η ≤ -s := by
  have hn := L.n_pos _ ht
  have hw := L.w_pos ht
  have hb : 0 < L.bfun τ (gtr g T) := div_pos (by linarith) (by positivity)
  have hbn : L.bfun τ (gtr g T) * L.n (gtr g T) ^ 2 = L.w (gtr g T) + τ :=
    div_mul_cancel₀ _ (pow_pos hn 2).ne'
  have hG := L.gtr_resid τ J hg ht
  rw [gtr_smul] at h
  set b := L.bfun τ (gtr g T)
  set G := gtr g (L.resid τ g T J)
  set N := L.n (gtr g T) ^ 2
  set w := L.w (gtr g T)
  have h1 : b * (ip g J J + θ * b⁻¹ * G + (1 + 3 * z) * N) ≤ 0 := by
    have h2 : b * (ip g J J + θ * b⁻¹ * G + (1 + 3 * z) * N) = b * ip g J J + θ * G + (1 + 3 * z) * (b * N) := by
      field_simp
    rw [h2, hbn]
    nlinarith [mul_nonneg (sub_nonneg.2 hθ) hE]
  have h3 : ip g J J + θ * b⁻¹ * G + (1 + 3 * z) * N ≤ 0 := by
    by_contra hc
    exact absurd h1 (not_le.2 (mul_pos hb (not_le.1 hc)))
  have h4 := (abs_le.1 h).2
  linarith

/-- Positivity of the new tensor `A`. -/
theorem H1_posDef (L : Law) {τ ε μ θ : ℝ} {g' T' E S : Mat4} {J' : Vec4} (hg : g'.IsSymm) (hT : T'.IsSymm)
    (hθ : θ ≤ 1) (hE : E.PosSemidef) (hS : MLe S ε) (hτ : 0 < τ)
    (hsplit : L.resid τ g' T' J' = (1 - θ) • E + S)
    (hμ : ∀ v : Vec4, μ * (v ⬝ᵥ v) ≤ ip g'⁻¹ v v + (L.n (gtr g' T') ^ 2)⁻¹ * (v ⬝ᵥ J') ^ 2)
    (hε : 4 * ε < τ * μ) : (L.A g' T' J').PosDef := by
  have hA : L.A g' T' J' = (1 - θ) • E + S + τ • (g'⁻¹ + (L.n (gtr g' T') ^ 2)⁻¹ • dyad J') := by
    rw [← hsplit, Law.resid]; abel
  have hsymm : (L.A g' T' J').IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Law.A, Matrix.transpose_sub, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_smul, hT, inv_isSymm hg, dyad_isSymm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv => ?_
  have hvv : 0 < v ⬝ᵥ v := by
    have := Matrix.dotProduct_star_self_pos_iff.2 hv
    simpa using this
  have h1 := hE.dotProduct_mulVec_nonneg v
  have h2 := (abs_le.1 (H1_quad hS v)).1
  have h3 := hμ v
  have h4 : v ⬝ᵥ (dyad J' *ᵥ v) = (v ⬝ᵥ J') ^ 2 := by
    simp only [dotProduct, mulVec, dyad_apply, Fin.sum_univ_four]; ring
  simp only [star_trivial] at h1 ⊢
  have h5 : v ⬝ᵥ (L.A g' T' J' *ᵥ v) = (1 - θ) * (v ⬝ᵥ (E *ᵥ v)) + v ⬝ᵥ (S *ᵥ v)
      + τ * (ip g'⁻¹ v v + (L.n (gtr g' T') ^ 2)⁻¹ * (v ⬝ᵥ J') ^ 2) := by
    rw [hA, ← h4]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, ip]
  rw [h5]
  have h6 := mul_nonneg (sub_nonneg.2 hθ) h1
  have h7 := mul_le_mul_of_nonneg_left h3 hτ.le
  have h8 := mul_lt_mul_of_pos_right hε hvv
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **H1. The new state is a strict subsolution, and near a fluid where `θ = 1`** (one point; the constant `η₀` is
uniform for traces in a compact subset `I₀` of `I`). With `R = θ κ_{τ'}⁻¹ resid τ'` a step of error `η₀` gives
`T' - p g'⁻¹ - κ J'J' = τ'(g⁻¹ + n⁻² J'J') + (1-θ) resid τ' + small`, and
`|J'|² ≥ (w + 4τ')/κ_{τ'} - η₀ = n² (w+4τ')/(w+τ') - η₀ > n²`, so the first term is positive definite with a lower
bound that depends on `M, τ'` only. -/
theorem strict_after (L : Law) {I₀ : Set ℝ} (hI₀ : IsCompact I₀) (hI : I₀ ⊆ L.I) {M τ' om' : ℝ} (hM : 1 ≤ M)
    (hτ' : 0 < τ') (hom' : 0 < om') :
    ∃ η₀ > 0, ∀ (g T g' T' : Mat4) (J J' : Vec4) (θ : ℝ), IsLorentzian g → IsLorentzian g' → T'.IsSymm →
      gtr g T ∈ I₀ → MLe g M → MLe g⁻¹ M → VLe J M → VLe J' M → 0 ≤ θ → θ ≤ 1 →
      (L.resid τ' g T J).PosSemidef → 0 ≤ gtr g (L.resid τ' g T J) → MLe (g' - g) η₀ →
      |gtr g' T' - gtr g T| ≤ η₀ →
      |ip g' J' J' - (ip g J J + gtr g ((θ * (L.bfun τ' (gtr g T))⁻¹) • L.resid τ' g T J))| ≤ η₀ →
      MLe (T' - L.bfun τ' (gtr g T) • dyad J' - (T - L.bfun τ' (gtr g T) • dyad J
        - L.bfun τ' (gtr g T) • ((θ * (L.bfun τ' (gtr g T))⁻¹) • L.resid τ' g T J))) η₀ →
      L.StrictAt g' T' J' ∧ (θ = 1 → MLe (L.resid τ' g' T' J') om') := by
  have hM0 : 0 < M := by linarith
  have cp : ContinuousOn L.p L.I := L.smooth_p.continuousOn
  have cn : ContinuousOn L.n L.I := L.smooth_n.continuousOn
  have cw : ContinuousOn L.w L.I := (L.smooth_ε.add L.smooth_p).continuousOn
  have cn2 : ContinuousOn (fun t => L.n t ^ 2) L.I := cn.pow 2
  have cb : ContinuousOn (L.bfun τ') L.I :=
    (cw.add continuousOn_const).div cn2 fun t ht => (pow_pos (L.n_pos t ht) 2).ne'
  obtain ⟨P, hP, bP⟩ := exists_bound hI₀ (cp.mono hI)
  obtain ⟨W, hW, bW⟩ := exists_bound hI₀ (cw.mono hI)
  obtain ⟨q, hq, bq⟩ := exists_pos_lower hI₀ (cn2.mono hI) fun t ht => pow_pos (L.n_pos t (hI ht)) 2
  obtain ⟨Kf, hKf, hfl⟩ := fluid_pos
  set z : ℝ := τ' / (W + τ') with hz
  have hWτ : 0 < W + τ' := by linarith
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 := (div_le_one hWτ).2 (by linarith)
  have hzW : z * (W + τ') = τ' := div_mul_cancel₀ _ hWτ.ne'
  set N : ℝ := max (2 * M) q⁻¹ with hN
  have hN1 : 2 * M ≤ N := le_max_left _ _
  have hN2 : N⁻¹ ≤ q := by
    have := inv_anti₀ (inv_pos.2 hq) (le_max_right (2 * M) q⁻¹)
    rwa [inv_inv] at this
  have hK1 : 1 ≤ Kf N := hKf.2 N
  have hK0 : 0 < Kf N := by linarith
  set μ : ℝ := z / Kf N with hμ
  have hμ0 : 0 < μ := by positivity
  set ε : ℝ := min om' (τ' * μ / 8) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ om' := min_le_left _ _
  have hε2 : ε ≤ τ' * μ / 8 := min_le_right _ _
  have hε3 : 4 * ε < τ' * μ := by
    have : 0 < τ' * μ := by positivity
    linarith
  set δ : ℝ := min (ε / (8 * M ^ 2)) (z * q / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ * (8 * M ^ 2) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have hδ2 : δ ≤ z * q / 2 := min_le_right _ _
  obtain ⟨δp, hδp, Np⟩ := near_compact L.isOpen_I hI₀ hI cp hδ0
  obtain ⟨δb, hδb, Nb⟩ := near_compact L.isOpen_I hI₀ hI cb hδ0
  obtain ⟨δn, hδn, Nn⟩ := near_compact L.isOpen_I hI₀ hI cn2 hδ0
  have hPτ : 0 < P + τ' := by linarith
  set η₀ : ℝ := min (min (min (32 * M)⁻¹ (ε / 4)) (min (ε / (128 * M ^ 2 * (P + τ'))) (z * q)))
    (min δp (min δb δn)) with hη
  have a1 : η₀ ≤ (32 * M)⁻¹ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have a2 : η₀ ≤ ε / 4 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have a3 : η₀ ≤ ε / (128 * M ^ 2 * (P + τ')) :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have a4 : η₀ ≤ z * q := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have a5 : η₀ ≤ δp := (min_le_right _ _).trans (min_le_left _ _)
  have a6 : η₀ ≤ δb := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have a7 : η₀ ≤ δn := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have a0 : 0 < η₀ := by positivity
  have a8 : (32 * M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have a9 : η₀ * (128 * M ^ 2 * (P + τ')) ≤ ε := (le_div_iff₀ (by positivity)).1 a3
  clear_value η₀ δ ε μ N z
  refine ⟨η₀, a0, ?_⟩
  intro g T g' T' J J' θ hg hg' hT' ht hgM hgi hJ hJ' hθ0 hθ1 hE hGE hgg htt hlen hten
  have htI := hI ht
  obtain ⟨ht'I, p1⟩ := Np _ ht _ (htt.trans a5)
  obtain ⟨-, b1⟩ := Nb _ ht _ (htt.trans a6)
  obtain ⟨-, n1⟩ := Nn _ ht _ (htt.trans a7)
  have hn := L.n_pos _ htI
  have hn' := L.n_pos _ ht'I
  have hw := L.w_pos htI
  have hb : 0 < L.bfun τ' (gtr g T) := div_pos (by linarith) (by positivity)
  -- bounds of the new metric
  have hgM' : MLe g' N := fun a b => by
    have h1 := hgM a b
    have h2 := hgg a b
    have h3 : g' a b = g a b + (g' - g) a b := by simp
    rw [h3]
    calc |g a b + (g' - g) a b| ≤ |g a b| + |(g' - g) a b| := abs_add_le _ _
      _ ≤ N := by linarith
  have hgi' : MLe g'⁻¹ (2 * M) := inv_bound hM hg.isUnit_det hg'.isUnit_det hgi (hgg.mono a1)
  -- the length of the new current
  have hzw : z * (L.w (gtr g T) + τ') ≤ τ' := by
    have h1 := (abs_le.1 (bW _ ht)).2
    calc z * (L.w (gtr g T) + τ') ≤ z * (W + τ') := by gcongr
      _ = τ' := hzW
  have hl := H1_length L hg htI hτ' hθ1 hGE hzw hlen
  have hqn := bq _ ht
  have hnn := (abs_le.1 n1).2
  have hzq : z * q ≤ z * L.n (gtr g T) ^ 2 := by gcongr
  have hl2 : (1 + z) * L.n (gtr g' T') ^ 2 ≤ -ip g' J' J' := by
    have h1 : (1 + z) * L.n (gtr g' T') ^ 2 ≤ (1 + z) * (L.n (gtr g T) ^ 2 + δ) := by
      gcongr; linarith
    have h2 : z * δ ≤ δ := mul_le_of_le_one_left hδ0.le hz1
    have h3 : (1 + z) * (L.n (gtr g T) ^ 2 + δ) = L.n (gtr g T) ^ 2 + z * L.n (gtr g T) ^ 2 + δ + z * δ := by ring
    have h4 : (1 + 3 * z) * L.n (gtr g T) ^ 2 = L.n (gtr g T) ^ 2 + 3 * (z * L.n (gtr g T) ^ 2) := by ring
    linarith
  have hl3 : q ≤ -ip g' J' J' := by
    have h4 : (1 + 3 * z) * L.n (gtr g T) ^ 2 = L.n (gtr g T) ^ 2 + 3 * (z * L.n (gtr g T) ^ 2) := by ring
    have h5 : 0 < z * q := by positivity
    linarith
  have hl4 : L.n (gtr g' T') ^ 2 < -ip g' J' J' := by
    have h1 : 0 < z * L.n (gtr g' T') ^ 2 := by positivity
    have h2 : (1 + z) * L.n (gtr g' T') ^ 2 = L.n (gtr g' T') ^ 2 + z * L.n (gtr g' T') ^ 2 := by ring
    linarith
  -- the small part
  have hsplit := H1_split L τ' θ g T g' T' J J' hb.ne'
  set S : Mat4 := (T' - L.bfun τ' (gtr g T) • dyad J' - (T - L.bfun τ' (gtr g T) • dyad J
        - L.bfun τ' (gtr g T) • ((θ * (L.bfun τ' (gtr g T))⁻¹) • L.resid τ' g T J)))
        + (L.p (gtr g T) + τ') • (g⁻¹ - g'⁻¹) + (L.p (gtr g T) - L.p (gtr g' T')) • g'⁻¹
        + (L.bfun τ' (gtr g T) - L.bfun τ' (gtr g' T')) • dyad J' with hSdef
  have hS : MLe S ε := by
    have s1 := (H1_inv_diff hg.isUnit_det hg'.isUnit_det hgi hgi' hgg).smul (L.p (gtr g T) + τ')
    have s2 := hgi'.smul (L.p (gtr g T) - L.p (gtr g' T'))
    have s3 := hJ'.dyad.smul (L.bfun τ' (gtr g T) - L.bfun τ' (gtr g' T'))
    refine (((hten.add s1).add s2).add s3).mono ?_
    have r1 : |L.p (gtr g T) + τ'| ≤ P + τ' := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos hτ']; linarith [bP _ ht]
    have r2 : |L.p (gtr g T) - L.p (gtr g' T')| ≤ δ := by rw [abs_sub_comm]; exact p1
    have r3 : |L.bfun τ' (gtr g T) - L.bfun τ' (gtr g' T')| ≤ δ := by rw [abs_sub_comm]; exact b1
    have q1 : |L.p (gtr g T) + τ'| * (32 * M ^ 2 * η₀) ≤ (P + τ') * (32 * M ^ 2 * η₀) := by gcongr
    have q2 : |L.p (gtr g T) - L.p (gtr g' T')| * (2 * M) ≤ δ * (2 * M) := by gcongr
    have q3 : |L.bfun τ' (gtr g T) - L.bfun τ' (gtr g' T')| * (M * M) ≤ δ * (M * M) := by gcongr
    have q4 : δ * (2 * M) ≤ δ * (2 * M ^ 2) := by
      gcongr; nlinarith
    have q5 : (P + τ') * (32 * M ^ 2 * η₀) = η₀ * (128 * M ^ 2 * (P + τ')) / 4 := by ring
    have q6 : δ * (2 * M ^ 2) = δ * (8 * M ^ 2) / 4 := by ring
    have q7 : δ * (M * M) = δ * (8 * M ^ 2) / 8 := by ring
    linarith
  have hflu := fun v => hfl N g' J' v (L.n (gtr g' T')) z (by linarith) hg' hgM' (hJ'.mono (by linarith))
    (hN2.trans hl3) hn' hz0 hz1 hl2
  rw [← hμ] at hflu
  refine ⟨⟨by linarith, ht'I, H1_posDef L hg'.symm hT' hθ1 hE hS hτ' hsplit hflu hε3, ?_⟩, fun h => ?_⟩
  · exact Real.lt_sqrt_of_sq_lt hl4
  · rw [hsplit, h, sub_self, zero_smul, zero_add]
    exact hS.mono hε1

/-! Helper lemmas for H2. -/

/-- Upper and lower bound on a compact set, also slightly outside of it, for a positive continuous function. -/
theorem H2_bounds {I I₀ : Set ℝ} (hI : IsOpen I) (h₀ : IsCompact I₀) (h : I₀ ⊆ I) {F : ℝ → ℝ}
    (hF : ContinuousOn F I) (hpos : ∀ t ∈ I, 0 < F t) :
    ∃ B δ : ℝ, 1 ≤ B ∧ 0 < δ ∧ ∀ t ∈ I₀, ∀ t', |t' - t| ≤ δ → t' ∈ I ∧ B⁻¹ ≤ F t' ∧ F t' ≤ B := by
  obtain ⟨c, hc, hlow⟩ := exists_pos_lower h₀ (hF.mono h) fun t ht => hpos t (h ht)
  obtain ⟨B, hB, hup⟩ := exists_bound h₀ (hF.mono h)
  obtain ⟨δ, hδ, hn⟩ := near_compact hI h₀ h hF (half_pos hc)
  refine ⟨max (B + c / 2) (c / 2)⁻¹, δ, ?_, hδ, fun t ht t' htt => ?_⟩
  · exact le_trans (by linarith) (le_max_left _ _)
  · obtain ⟨h1, h2⟩ := hn t ht t' htt
    have h3 := abs_le.1 h2
    have h4 := hlow t ht
    have h5 := (abs_le.1 (hup t ht)).2
    refine ⟨h1, ?_, ?_⟩
    · have h6 : (max (B + c / 2) (c / 2)⁻¹)⁻¹ ≤ ((c / 2)⁻¹)⁻¹ := inv_anti₀ (by positivity) (le_max_right _ _)
      rw [inv_inv] at h6
      linarith [h3.1]
    · exact le_trans (by linarith [h3.2]) (le_max_left _ _)

/-- **H2. Bounds of the new values.** If the trace moves by at most `η₀` it stays in a compact subset of `I`, where
`n, w` are bounded. -/
theorem val_after (L : Law) {I₀ : Set ℝ} (hI₀ : IsCompact I₀) (hI : I₀ ⊆ L.I) {M : ℝ} (hM : 1 ≤ M) :
    ∃ M' η₀ : ℝ, 1 ≤ M' ∧ 0 < η₀ ∧ ∀ (g g' : Mat4) (J' : Vec4) (t t' : ℝ), t ∈ I₀ → IsLorentzian g →
      IsLorentzian g' → MLe g M → MLe g⁻¹ M → VLe J' M → MLe (g' - g) η₀ → |t' - t| ≤ η₀ → L.Val M' g' J' t' := by
  have hM0 : 0 < M := by linarith
  have hw : ContinuousOn L.w L.I := (L.smooth_ε.add L.smooth_p).continuousOn
  obtain ⟨Bn, δn, hBn, hδn, Hn⟩ := H2_bounds L.isOpen_I hI₀ hI L.smooth_n.continuousOn L.n_pos
  obtain ⟨Bw, δw, hBw, hδw, Hw⟩ := H2_bounds L.isOpen_I hI₀ hI hw fun t ht => L.w_pos ht
  set M' : ℝ := max (2 * M) (max Bn Bw) with hM'
  have m1 : 2 * M ≤ M' := le_max_left _ _
  have m2 : Bn ≤ M' := (le_max_left _ _).trans (le_max_right _ _)
  have m3 : Bw ≤ M' := (le_max_right _ _).trans (le_max_right _ _)
  set η₀ : ℝ := min (32 * M)⁻¹ (min δn δw) with hη
  have e1 : η₀ ≤ (32 * M)⁻¹ := min_le_left _ _
  have e2 : η₀ ≤ δn := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : η₀ ≤ δw := (min_le_right _ _).trans (min_le_right _ _)
  have e4 : (32 * M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨M', η₀, by linarith, lt_min (by positivity) (lt_min hδn hδw), ?_⟩
  intro g g' J' t t' ht hg hg' hgM hgi hJ' hgg htt
  obtain ⟨hmem, n1, n2⟩ := Hn t ht t' (htt.trans e2)
  obtain ⟨-, w1, w2⟩ := Hw t ht t' (htt.trans e3)
  refine ⟨fun a b => ?_, ?_, hJ'.mono (by linarith), hmem, ?_, n2.trans m2, ?_, w2.trans m3⟩
  · have h1 := hgM a b
    have h2 := hgg a b
    have h3 : g' a b = g a b + (g' - g) a b := by simp
    rw [h3]
    calc |g a b + (g' - g) a b| ≤ |g a b| + |(g' - g) a b| := abs_add_le _ _
      _ ≤ M' := by linarith
  · exact (inv_bound hM hg.isUnit_det hg'.isUnit_det hgi (hgg.mono e1)).mono m1
  · exact (inv_anti₀ (by linarith) m2).trans n1
  · exact (inv_anti₀ (by linarith) m3).trans w1

variable {m : ℕ} (P : Fin 4 → Pt m)

lemma card_idx12 : Fintype.card Idx12 = 12 := by decide

/-- **H3. One stage.** Let `(g,J)` be a strict subsolution on `Ω`; on the compact set `S₀` it is near a fluid with
parameter `τ`. Then on a larger compact set `S₁` it can be brought near a fluid with any small parameter `τ'`, by a
change with compact support `S₂` in `Ω` that is as small as we like in `C¹`; on `L₀ ⊆ interior S₀` the current and
the second derivatives of the metric change by at most `K(M) √τ + η`. The bound `M'` of the new values, `S₂` and `τ₀`
are known before `τ'` and `η` are chosen. For `S₀ = L₀ = ∅` this is the first step, Proposition 5.2.
Proof: G5, then F4 with `R = θ κ⁻¹ resid τ'`, then H1, H2 and `Move.conserved`; outside `S₂` nothing changes. -/
theorem master_step (hP : Dirs P) (L : Law) : ∃ (om : ℝ → ℝ → ℝ) (K : ℝ → ℝ), IsConst K ∧
    (∀ M τ, 1 ≤ M → 0 < τ → 0 < om M τ) ∧ ∀ (Ω : Set (Pt m)) (g : Pt m → Mat4) (J : Pt m → Vec4)
    (L₀ S₀ S₁ : Set (Pt m)) (M τ : ℝ), IsOpen Ω → StrictSub P L Ω g J → IsCompact L₀ → IsCompact S₀ → IsCompact S₁ →
    L₀ ⊆ interior S₀ → S₀ ⊆ S₁ → S₁ ⊆ Ω → 1 ≤ M → 0 < τ → K M * √τ ≤ 1 →
    (∀ x ∈ S₀, L.Val M (g x) (J x) (trT P g x) ∧ MLe (L.resid τ (g x) (energy P g x) (J x)) (om M τ)) →
    ∃ (S₂ : Set (Pt m)) (M' τ₀ : ℝ), IsCompact S₂ ∧ S₂ ⊆ Ω ∧ 1 ≤ M' ∧ 0 < τ₀ ∧
      ∀ τ' η : ℝ, 0 < τ' → τ' < τ₀ → 0 < η → ∃ (g' : Pt m → Mat4) (J' : Pt m → Vec4),
        StrictSub P L Ω g' J' ∧ Move P Ω S₂ η g J g' J' ∧ (∀ x ∈ Ω, |trT P g' x - trT P g x| ≤ η) ∧
        (∀ x, x ∉ S₂ → trT P g' x = trT P g x) ∧
        (∀ x ∈ S₁, L.Val M' (g' x) (J' x) (trT P g' x) ∧ MLe (L.resid τ' (g' x) (energy P g' x) (J' x)) η) ∧
        ∀ x ∈ L₀, VLe (J' x - J x) (K M * √τ + η) ∧ D2Le P g g' x (K M * √τ + η) := by
  obtain ⟨om, Kd, hKd, hom, D⟩ := decomposition P L
  obtain ⟨Kt, hKt, -, T⟩ := many_terms P hP
  have hKd0 : ∀ M, 0 < Kd M := fun M => by have := hKd.2 M; linarith
  have hKt0 : ∀ n M, 0 < Kt n M := fun n M => by have := (hKt n).2 M; linarith
  refine ⟨om, fun M => Kt 12 (Kd M) * Kd M, ⟨fun M M' h => ?_, fun M => ?_⟩, hom, ?_⟩
  · exact mul_le_mul ((hKt 12).1 (hKd.1 h)) (hKd.1 h) (hKd0 _).le (hKt0 _ _).le
  · exact one_le_mul_of_one_le_of_one_le ((hKt 12).2 _) (hKd.2 M)
  intro Ω g J L₀ S₀ S₁ M τ hΩ hS hL₀ hS₀ hS₁ h01 h02 h03 hM hτ hsmall hnear
  have hsm : Kd M * √τ ≤ 1 := by
    refine le_trans ?_ hsmall
    have h1 : Kd M * √τ ≤ Kt 12 (Kd M) * (Kd M * √τ) :=
      le_mul_of_one_le_left (mul_nonneg (hKd0 M).le (Real.sqrt_nonneg _)) ((hKt 12).2 _)
    simpa only [mul_assoc] using h1
  obtain ⟨N, S₂, Md, τd, hS₂, hS₁₂, hS₂Ω, hMd, hτd, D⟩ := D Ω g J L₀ S₀ S₁ M τ hΩ hS hL₀ hS₀ hS₁ h01 h02 h03 hM hτ
    hsm hnear
  have hMd0 : 0 < Md := by linarith
  have hdet : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (hS.lorentz x hx).isUnit_det.ne_zero
  have htc := (contDiffOn_energy P hΩ hS.smooth_g hdet).2
  have hI₀ : IsCompact (trT P g '' S₂) := hS₂.image_of_continuousOn (htc.continuousOn.mono hS₂Ω)
  have hI : trT P g '' S₂ ⊆ L.I := by
    rintro _ ⟨x, hx, rfl⟩; exact (hS.strict x (hS₂Ω hx)).mem
  set MJ : ℝ := Md + (Kt (12 + N) Md * (20 * Md ^ 3) + 1) with hMJ
  have hMJ1 : Md ≤ MJ := by
    have : 0 < Kt (12 + N) Md * (20 * Md ^ 3) := mul_pos (hKt0 _ _) (by positivity)
    linarith
  have hMJ2 : 1 ≤ MJ := hMd.trans hMJ1
  obtain ⟨M', η₂, hM', hη₂, V⟩ := val_after L hI₀ hI hMJ2
  refine ⟨S₂, M', τd, hS₂, hS₂Ω, hM', hτd, fun τ' η hτ' hτ'd hη => ?_⟩
  obtain ⟨θ, f, C, hsmooth, hθ, hθ1, hdec, hL⟩ := D τ' hτ' hτ'd
  obtain ⟨η₁, hη₁, V'⟩ := strict_after L hI₀ hI hMJ2 hτ' hη
  have hw : ∀ x ∈ Ω, 0 < L.w (trT P g x) := fun x hx => L.w_pos (hS.strict x hx).mem
  have hn : ∀ x ∈ Ω, 0 < L.n (trT P g x) := fun x hx => L.n_pos _ (hS.strict x hx).mem
  have hb0 : ∀ x ∈ Ω, 0 < L.bfun τ' (trT P g x) := fun x hx =>
    div_pos (add_pos (hw x hx) hτ') (pow_pos (hn x hx) 2)
  have hbs : ContDiffOn ℝ ∞ (fun x => L.bfun τ' (trT P g x)) Ω := by
    have hm : Set.MapsTo (trT P g) Ω L.I := fun x hx => (hS.strict x hx).mem
    have h1 : ContDiffOn ℝ ∞ (fun x => L.w (trT P g x)) Ω :=
      (L.smooth_ε.add L.smooth_p).comp htc hm
    have h2 : ContDiffOn ℝ ∞ (fun x => L.n (trT P g x)) Ω := L.smooth_n.comp htc hm
    exact (h1.add contDiffOn_const).div (h2.pow 2) fun x hx => (pow_pos (hn x hx) 2).ne'
  set e := min η (min η₁ (min η₂ 1)) with he
  have e1 : e ≤ η := min_le_left _ _
  have e2 : e ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : e ≤ η₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : e ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have e0 : 0 < e := lt_min hη (lt_min hη₁ (lt_min hη₂ one_pos))
  obtain ⟨g', J', hmove, hstep⟩ := T (Idx12 ⊕ Fin N) Md Ω S₂ g J (fun x => L.bfun τ' (trT P g x)) f C hMd hΩ hS₂ hS₂Ω
    hS.smooth_g hS.smooth_J hbs (fun l => (hsmooth l).1) (fun l => (hsmooth l).2.1) hS.lorentz
    (fun l => (hsmooth l).2.2) (fun x hx => (hdec x hx).2.1) e e0
  -- the tensor `R`
  have hR : ∀ x ∈ S₂, ∑ l, C l x • dyad (f l x)
      = (θ x * (L.bfun τ' (trT P g x))⁻¹) • L.resid τ' (g x) (energy P g x) (J x) := fun x hx => by
    rw [mul_comm, mul_smul, ← (hdec x hx).1, smul_smul, inv_mul_cancel₀ (hb0 x (hS₂Ω hx)).ne', one_smul]
  -- size of the new current
  have hJ' : ∀ x ∈ S₂, VLe (J' x) MJ := fun x hx a => by
    have h1 := ((hstep x hx).2 Md (20 * Md ^ 3) (12 + N) hMd (by positivity) (hdec x hx).2.1
      (fun s _ => (Finset.card_le_univ s).trans
        (by rw [Fintype.card_sum, card_idx12, Fintype.card_fin]))
      (fun l hl => (hdec x hx).2.1.psi_le hMd hl)).cur a
    have h2 := (hdec x hx).2.1.J_le a
    calc |J' x a| = |J x a + (J' x - J x) a| := by simp
      _ ≤ |J x a| + |(J' x - J x) a| := abs_add_le _ _
      _ ≤ MJ := by rw [hMJ]; linarith
  have hsymm' : ∀ x ∈ Ω, (energy P g' x).IsSymm := fun x hx => by
    have hx' := hΩ.mem_nhds hx
    refine energy_isSymm P ((hmove.smooth_g.contDiffAt hx').of_le (WithTop.coe_le_coe.2 le_top)) ?_
      (hmove.lorentz x hx).isUnit_det.ne_zero
    filter_upwards [hx'] with y hy using (hmove.lorentz y hy).symm
  have hafter : ∀ x ∈ S₂, L.StrictAt (g' x) (energy P g' x) (J' x) ∧
      (θ x = 1 → MLe (L.resid τ' (g' x) (energy P g' x) (J' x)) η) := fun x hx => by
    have hxΩ := hS₂Ω hx
    have hA := (hdec x hx).2.1
    have hE := (hstep x hx).1
    have hE1 := hE.tensor
    have hE2 := hE.norm
    simp only [hR x hx] at hE1 hE2
    exact V' (g x) (energy P g x) (g' x) (energy P g' x) (J x) (J' x) (θ x) (hS.lorentz x hxΩ) (hmove.lorentz x hxΩ)
      (hsymm' x hxΩ) ⟨x, hx, rfl⟩ (hA.g_le.mono hMJ1) (hA.inv_le.mono hMJ1) (hA.J_le.mono hMJ1) (hJ' x hx) (hθ x).1
      (hθ x).2 (hdec x hx).2.2.1 (hdec x hx).2.2.2 ((hmove.close x hxΩ).1.mono e2) (hE.trace.trans e2)
      (hE2.trans e2) (hE1.mono e2)
  have hoff := fun x (hx : x ∉ S₂) => hmove.off_all P hS₂.isClosed hx
  refine ⟨g', J', ⟨hmove.smooth_g, hmove.smooth_J, hmove.lorentz,
    hmove.conserved P hΩ hS.smooth_g hS.smooth_J hS.lorentz hS.conserved, fun x hx => ?_⟩,
    hmove.mono P subset_rfl e1, fun x hx => ?_, fun x hx => (hoff x hx).2.2.2.2.2, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hx2 : x ∈ S₂
    · exact (hafter x hx2).1
    · obtain ⟨o1, o2, -, -, o3, -⟩ := hoff x hx2
      rw [o1, o2, o3]; exact hS.strict x hx
  · by_cases hx2 : x ∈ S₂
    · exact (hstep x hx2).1.trace.trans e1
    · rw [(hoff x hx2).2.2.2.2.2]; simpa using hη.le
  · have hx2 := hS₁₂ hx
    have hxΩ := hS₂Ω hx2
    have hA := (hdec x hx2).2.1
    exact ⟨V (g x) (g' x) (J' x) (trT P g x) (trT P g' x) ⟨x, hx2, rfl⟩ (hS.lorentz x hxΩ) (hmove.lorentz x hxΩ)
      (hA.g_le.mono hMJ1) (hA.inv_le.mono hMJ1) (hJ' x hx2) ((hmove.close x hxΩ).1.mono e3)
      ((hstep x hx2).1.trace.trans e3), (hafter x hx2).2 (hθ1 x hx)⟩
  · have hx2 := hS₁₂ (h02 (interior_subset (h01 hx)))
    obtain ⟨a1, a2, a3⟩ := hL x hx
    have h1 := (hstep x hx2).2 (Kd M) (Kd M * √τ) 12 (hKd.2 M) (mul_nonneg (hKd0 M).le (Real.sqrt_nonneg _)) a2
      (fun s hs => by
        have h2 : s ⊆ Finset.univ.map Function.Embedding.inl := fun l hl => by
          obtain ⟨i, rfl⟩ := a1 l (hs l hl); simp
        calc s.card ≤ _ := Finset.card_le_card h2
          _ = 12 := by rw [Finset.card_map, Finset.card_univ, card_idx12]) a3
    have h3 : Kt 12 (Kd M) * (Kd M * √τ) + e ≤ Kt 12 (Kd M) * Kd M * √τ + η := by
      rw [mul_assoc]; linarith
    exact ⟨h1.cur.mono h3, fun c d a b => (h1.d2 c d a b).trans h3⟩

end Flexibility
