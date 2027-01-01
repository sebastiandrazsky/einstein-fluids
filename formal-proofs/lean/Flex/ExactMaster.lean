import Flex.ExactStatement

/-!
# Package 6, part 1: one stage with prescribed functions (`MasterExact`)

`TermsExactB` is `TermsExact` with a bound of the new current that is known before the parameters of the stage are
chosen; `TermsExact` does not give such a bound where a far term is active, and the stage needs it.

`masterExact : TermsExactB → DecompExact → CompactExact → MasterExact`.

The pointwise part is `strict_after` for the law of dust: `T̃ = T - p g⁻¹`, `J̃ = (w/n) J` satisfy the conditions of a
strict subsolution for `Law.dust`, with `resid τ g T̃ J̃ = presid p w n τ g T J`. In the part of the tube outside the
supports it is used with `θ = 0`, `J' = J`.
-/

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Exact

/-! ## 1. The corrected statement of package 4 -/

/-- **P4, corrected.** As `TermsExact`, with a bound `|J'| ≤ Kc M M' N` of the new current on `S`. -/
def TermsExactB : Prop := ∃ (K : ℝ → ℝ) (Kc : ℝ → ℝ → ℕ → ℝ), IsConst K ∧
    ∀ (M M' ψ b : ℝ) (N : ℕ) (Ω S : Set (Pt 4)) (g : Pt 4 → Mat4)
    (J : Pt 4 → Vec4) (β : Pt 4 → ℝ) (f : Idx12 → Pt 4 → Vec4) (C : Idx12 → Pt 4 → ℝ) (h : Fin N → Vec4)
    (D : Fin N → Pt 4 → ℝ), 1 ≤ M → 1 ≤ M' → 0 ≤ ψ → K M * ψ ≤ 1 → IsOpen Ω → Fwd Ω b → IsCompact S → S ⊆ Ω →
    (∀ x ∈ S, x 0 < b) → ContDiffOn ℝ ∞ g Ω → ContDiffOn ℝ ∞ J Ω → ContDiffOn ℝ ∞ β Ω →
    (∀ l, ContDiffOn ℝ ∞ (f l) Ω ∧ ContDiffOn ℝ ∞ (C l) Ω ∧ tsupport (C l) ⊆ S) →
    (∀ i, ContDiffOn ℝ ∞ (D i) Ω ∧ tsupport (D i) ⊆ S) → (∀ x ∈ Ω, IsLorentzian (g x) ∧ NullG (g x)) →
    (∀ x ∈ S, AdmN M' (g x) (J x) (β x) (Sum.elim (fun l => x ∈ tsupport (C l)) fun i => x ∈ tsupport (D i))
      (Sum.elim (fun l => f l x) h) (Sum.elim (fun l => C l x) fun i => D i x)) →
    (∀ l, ∀ x ∈ tsupport (C l), AdmN M (g x) (J x) (β x) (fun l => x ∈ tsupport (C l)) (fun l => f l x)
      (fun l => C l x) ∧ Trans M (J x) (f l x) ∧ |ip (g x) (J x) (f l x)| + √(C l x) ≤ ψ) →
    ∀ e : ℝ, 0 < e → ∃ (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4), XMove Ω S b e g J g' J' ∧
      (∀ x ∈ S, VLe (J' x) (Kc M M' N)) ∧
      ∀ x ∈ S, StepErr std g J g' J' (β x) (∑ l, C l x • dyad (f l x) + ∑ i, D i x • dyad (h i)) x e ∧
        ((∀ i, x ∉ tsupport (D i)) → StepSize std g J g' J' x (K M * ψ + e))

/-- It contains the original statement. -/
theorem TermsExactB.toTermsExact (h : TermsExactB) : TermsExact := by
  obtain ⟨K, Kc, hK, h⟩ := h
  refine ⟨K, hK, ?_⟩
  intro M M' ψ b N Ω S g J β f C hh D a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 e he
  obtain ⟨g', J', h1, -, h2⟩ := h M M' ψ b N Ω S g J β f C hh D a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
    a17 e he
  exact ⟨g', J', h1, h2⟩

/-! ## 2. Prescribed functions and the law of dust -/

/-- The trace of `T - p g⁻¹`. -/
lemma gtr_dustT {p w : ℝ} {g T : Mat4} (hg : IsLorentzian g) (ht : gtr g T = 4 * p - w) :
    gtr g (T - p • g⁻¹) = -w := by
  rw [gtr_sub, gtr_smul, gtr_inv hg, ht]
  simp only [Fintype.card_fin, Nat.cast_ofNat]; ring

lemma dust_bfun (τ w : ℝ) : Law.dust.bfun τ (-w) = (w + τ) / w ^ 2 := by
  simp only [Law.bfun, Law.w, Law.dust, neg_neg, add_zero]

/-- The weight of `J̃ J̃` is the weight `(w + τ)/n²` of `J J`. -/
lemma dust_dyad {w n : ℝ} (hw : 0 < w) (hn : 0 < n) (τ : ℝ) (J : Vec4) :
    Law.dust.bfun τ (-w) • dyad ((w / n) • J) = pb w n τ • dyad J := by
  rw [dust_bfun, dyad_smul, smul_smul, pb]
  congr 1
  field_simp

/-- **The deviation from a near fluid is the one of dust** for `T̃ = T - p g⁻¹`, `J̃ = (w/n) J`. -/
lemma dust_resid {p w n : ℝ} {g T : Mat4} (hw : 0 < w) (hn : 0 < n) (hg : IsLorentzian g)
    (ht : gtr g T = 4 * p - w) (τ : ℝ) (J : Vec4) :
    Law.dust.resid τ g (T - p • g⁻¹) ((w / n) • J) = presid p w n τ g T J := by
  rw [Law.resid_eq, gtr_dustT hg ht, dust_dyad hw hn, presid, pb]
  have h1 : Law.dust.p (-w) = 0 := rfl
  rw [h1]
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma dust_A {p w n : ℝ} {g T : Mat4} (hw : 0 < w) (hn : 0 < n) (hg : IsLorentzian g)
    (ht : gtr g T = 4 * p - w) (J : Vec4) :
    Law.dust.A g (T - p • g⁻¹) ((w / n) • J) = presid p w n 0 g T J := by
  rw [← dust_resid hw hn hg ht 0 J, Law.resid, zero_smul, sub_zero]

/-- A strict subsolution for dust gives one for the prescribed values. -/
lemma pstrict_of_dust {p w n : ℝ} {g T : Mat4} {J : Vec4} (hg : IsLorentzian g) (hN : NullG g) (hT : T.IsSymm)
    (hw : 0 < w) (hn : 0 < n) (ht : gtr g T = 4 * p - w)
    (h : Law.dust.StrictAt g (T - p • g⁻¹) ((w / n) • J)) : PStrict p w n g T J := by
  have hr : 0 < w / n := div_pos hw hn
  have h1 : ip g ((w / n) • J) ((w / n) • J) = (w / n) ^ 2 * ip g J J := by
    rw [ip_smul_left, ip_smul_right]; ring
  have h2 := h.timelike
  rw [h1] at h2
  have hJ : ip g J J < 0 := by
    by_contra hc
    exact absurd h2 (not_lt.2 (mul_nonneg (sq_nonneg _) (not_lt.1 hc)))
  refine ⟨hg, hN, hT, hw, hn, ht, hJ, ?_, ?_⟩
  · rw [← dust_A hw hn hg ht]; exact h.posDef
  · have h3 := h.flow
    rw [gtr_dustT hg ht] at h3
    have h4 : Law.dust.n (-w) = w := neg_neg w
    have h5 : tlen g ((w / n) • J) = w / n * tlen g J := by
      rw [tlen, h1, ← mul_neg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]; rfl
    rw [h4, h5, div_mul_eq_mul_div, lt_div_iff₀ hn] at h3
    exact lt_of_mul_lt_mul_left h3 hw.le

/-- **H1 for prescribed values.** A step with a small error `η₀` gives again a strict subsolution, near a fluid where
`θ = 1`. The trace does not change. -/
theorem pstrict_after {M τ' om' : ℝ} (hM : 1 ≤ M) (hτ' : 0 < τ') (hom' : 0 < om') :
    ∃ η₀ > 0, ∀ (p w n : ℝ) (g T g' T' R : Mat4) (J J' : Vec4) (θ : ℝ), PVal M p w n g J → PStrict p w n g T J →
      IsLorentzian g' → NullG g' → T'.IsSymm → gtr g' T' = gtr g T → VLe J' M → 0 ≤ θ → θ ≤ 1 →
      (presid p w n τ' g T J).PosSemidef → 0 ≤ gtr g (presid p w n τ' g T J) →
      pb w n τ' • R = θ • presid p w n τ' g T J → MLe (g' - g) η₀ →
      |ip g' J' J' - (ip g J J + gtr g R)| ≤ η₀ →
      MLe (T' - pb w n τ' • dyad J' - (T - pb w n τ' • dyad J - pb w n τ' • R)) η₀ →
      PStrict p w n g' T' J' ∧ (θ = 1 → MLe (presid p w n τ' g' T' J') om') := by
  have hM0 : 0 < M := by linarith
  have hpow : ∀ k, 1 ≤ M ^ k := fun k => one_le_pow₀ hM
  have hI : Set.Icc (-M) (-M⁻¹) ⊆ Law.dust.I := fun t ht =>
    Set.mem_Iio.2 (lt_of_le_of_lt ht.2 (neg_neg_of_pos (inv_pos.2 hM0)))
  obtain ⟨η₁, hη₁, V⟩ := strict_after Law.dust isCompact_Icc hI (hpow 3) hτ' hom'
  refine ⟨min (32 * M)⁻¹ (η₁ / (33 * M ^ 4)), by positivity, ?_⟩
  intro p w n g T g' T' R J J' θ hv hs hg' hN' hT' htr hJ' hθ0 hθ1 hE hGE hR hgg hlen hten
  set η₀ := min (32 * M)⁻¹ (η₁ / (33 * M ^ 4)) with hη
  have hη0 : 0 < η₀ := by positivity
  have e1 : η₀ ≤ (32 * M)⁻¹ := min_le_left _ _
  have e2 : η₀ * (33 * M ^ 4) ≤ η₁ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have e3 : η₀ ≤ η₁ := by nlinarith [hpow 4]
  have e4 : η₀ * M ^ 4 ≤ η₁ := by nlinarith [hpow 4, mul_pos hη0 (pow_pos hM0 4)]
  have e5 : η₀ + M * (32 * M ^ 2 * η₀) ≤ η₁ := by
    have h1 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
    have h2 : η₀ * M ^ 3 ≤ η₀ * M ^ 4 := mul_le_mul_of_nonneg_left h1 hη0.le
    have h3 : η₀ * 1 ≤ η₀ * M ^ 4 := mul_le_mul_of_nonneg_left (hpow 4) hη0.le
    have h4 : M * (32 * M ^ 2 * η₀) = 32 * (η₀ * M ^ 3) := by ring
    rw [h4]; linarith
  have hg := hs.lor
  have hw := hs.w_pos
  have hn := hs.n_pos
  have ht := hs.trace
  have ht' : gtr g' T' = 4 * p - w := htr.trans ht
  have hMM : M ≤ M ^ 3 := le_self_pow₀ hM (by norm_num)
  have hni : n⁻¹ ≤ M := by
    have := inv_anti₀ (inv_pos.2 hM0) hv.n_ge
    rwa [inv_inv] at this
  have hr0 : 0 < w / n := div_pos hw hn
  have hr : w / n ≤ M ^ 2 := by
    rw [div_eq_mul_inv, sq]
    exact mul_le_mul hv.w_le hni (inv_pos.2 hn).le hM0.le
  have hJt : ∀ {v : Vec4}, VLe v M → VLe ((w / n) • v) (M ^ 3) := fun {v} h => by
    refine (h.smul (w / n)).mono ?_
    rw [abs_of_pos hr0]
    calc w / n * M ≤ M ^ 2 * M := by gcongr
      _ = M ^ 3 := by ring
  have hsm : ∀ {g₁ : Mat4} {T₁ : Mat4}, IsLorentzian g₁ → T₁.IsSymm → (T₁ - p • g₁⁻¹).IsSymm := fun h1 h2 => by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_sub, Matrix.transpose_smul, h2, inv_isSymm h1.symm]
  have hb : 0 < Law.dust.bfun τ' (-w) := by rw [dust_bfun]; positivity
  have hpb : 0 < pb w n τ' := by unfold pb; positivity
  have hRt : (θ * (Law.dust.bfun τ' (-w))⁻¹) • presid p w n τ' g T J = (w / n) ^ 2 • R := by
    have h1 : R = (pb w n τ')⁻¹ • (θ • presid p w n τ' g T J) := by
      rw [← hR, smul_smul, inv_mul_cancel₀ hpb.ne', one_smul]
    rw [h1, smul_smul, smul_smul]
    congr 1
    rw [dust_bfun, pb]
    field_simp
  have key := V g (T - p • g⁻¹) g' (T' - p • g'⁻¹) ((w / n) • J) ((w / n) • J') θ hg hg' (hsm hg' hT')
    (by rw [gtr_dustT hg ht]; exact ⟨neg_le_neg hv.w_le, neg_le_neg hv.w_ge⟩) (hv.g_le.mono hMM)
    (hv.inv_le.mono hMM) (hJt hv.J_le) (hJt hJ') hθ0 hθ1
    (by rw [dust_resid hw hn hg ht]; exact hE) (by rw [dust_resid hw hn hg ht]; exact hGE) (hgg.mono e3)
    (by rw [gtr_dustT hg ht, gtr_dustT hg' ht', sub_self, abs_zero]; exact hη₁.le)
    (by
      rw [gtr_dustT hg ht, dust_resid hw hn hg ht, hRt, gtr_smul, ip_smul_left, ip_smul_right, ip_smul_left,
        ip_smul_right]
      have h1 : w / n * (w / n * ip g' J' J') - (w / n * (w / n * ip g J J) + (w / n) ^ 2 * gtr g R)
          = (w / n) ^ 2 * (ip g' J' J' - (ip g J J + gtr g R)) := by ring
      rw [h1, abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc (w / n) ^ 2 * |ip g' J' J' - (ip g J J + gtr g R)| ≤ (M ^ 2) ^ 2 * η₀ := by gcongr
        _ = η₀ * M ^ 4 := by ring
        _ ≤ η₁ := e4)
    (by
      rw [gtr_dustT hg ht, dust_resid hw hn hg ht, dust_dyad hw hn, dust_dyad hw hn, smul_smul, mul_comm θ,
        ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul, ← hR]
      have hgi' := inv_bound hM hg.isUnit_det hg'.isUnit_det hv.inv_le (hgg.mono e1)
      have h1 := (H1_inv_diff hg.isUnit_det hg'.isUnit_det hv.inv_le hgi' hgg).smul p
      have h2 : T' - p • g'⁻¹ - pb w n τ' • dyad J' - (T - p • g⁻¹ - pb w n τ' • dyad J - pb w n τ' • R)
          = (T' - pb w n τ' • dyad J' - (T - pb w n τ' • dyad J - pb w n τ' • R)) + p • (g⁻¹ - g'⁻¹) := by
        rw [smul_sub]; abel
      rw [h2]
      refine (hten.add h1).mono (le_trans ?_ e5)
      have := hv.p_le
      gcongr)
  refine ⟨pstrict_of_dust hg' hN' hT' hw hn ht' key.1, fun h => ?_⟩
  have := key.2 h
  rwa [dust_resid hw hn hg' ht'] at this

/-! ## 3. Exact moves -/

/-- Away from the tube the metric does not change, also not its derivatives. -/
theorem XMove.eventually_eq {Ω S : Set (Pt 4)} {b e : ℝ} {g g' : Pt 4 → Mat4} {J J' : Pt 4 → Vec4}
    (h : XMove Ω S b e g J g' J') (hΩ : IsOpen Ω) (hS : IsCompact S) {x : Pt 4} (hx : x ∈ Ω) (hb : x 0 < b)
    (ht : x ∉ tube S b) : g' =ᶠ[nhds x] g := by
  filter_upwards [hΩ.mem_nhds hx, (isOpen_level b).mem_nhds hb, (tube_compact hS b).isClosed.isOpen_compl.mem_nhds ht]
    with y h1 h2 h3 using h.off_g y h1 h2 h3

/-- For `x⁰ < b` an exact move is a move in the sense of Theorem A, without information on the support. -/
theorem XMove.toMove {Ω S : Set (Pt 4)} {b e : ℝ} {g g' : Pt 4 → Mat4} {J J' : Pt 4 → Vec4}
    (h : XMove Ω S b e g J g' J') : Move std (Ω ∩ {x | x 0 < b}) Set.univ e g J g' J' where
  smooth_g := h.smooth_g.mono Set.inter_subset_left
  smooth_J := h.smooth_J.mono Set.inter_subset_left
  lorentz x hx := (h.lorentz x hx.1).1
  off x hx := absurd (Set.mem_univ x) hx
  close x hx := h.close x hx.1 hx.2
  current := by
    obtain ⟨β, h1, h2, -, h4, h5⟩ := h.current
    exact ⟨β, h1, h2, fun x hx => absurd (Set.mem_univ x) hx, h4, fun x hx a => h5 x hx.1 a⟩

/-- Bounds of the values after a small change of `g`. -/
lemma PVal.after {M p w n : ℝ} {g g' : Mat4} {J J' : Vec4} (hM : 1 ≤ M) (h : PVal M p w n g J) (hg : IsLorentzian g)
    (hg' : IsLorentzian g') (hgg : MLe (g' - g) (32 * M)⁻¹) (hJ' : VLe J' M) : PVal (2 * M) p w n g' J' := by
  have hM0 : 0 < M := by linarith
  have h1 : (32 * M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h2 : (2 * M)⁻¹ ≤ M⁻¹ := inv_anti₀ hM0 (by linarith)
  refine ⟨fun a b => ?_, inv_bound hM hg.isUnit_det hg'.isUnit_det h.inv_le hgg, hJ'.mono (by linarith),
    h.p_le.trans (by linarith), h2.trans h.w_ge, h.w_le.trans (by linarith), h2.trans h.n_ge,
    h.n_le.trans (by linarith)⟩
  have h3 : g' a b = g a b + (g' - g) a b := by simp
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  linarith [h.g_le a b, hgg a b]

lemma PVal.mono {M M' p w n : ℝ} {g : Mat4} {J : Vec4} (hM : 1 ≤ M) (h : PVal M p w n g J) (hMM : M ≤ M') :
    PVal M' p w n g J := by
  have h2 : M'⁻¹ ≤ M⁻¹ := inv_anti₀ (by linarith) hMM
  exact ⟨h.g_le.mono hMM, h.inv_le.mono hMM, h.J_le.mono hMM, h.p_le.trans hMM, h2.trans h.w_ge, h.w_le.trans hMM,
    h2.trans h.n_ge, h.n_le.trans hMM⟩

/-! ## 4. One stage -/

/-- **P6a. One stage.** Decomposition, all terms, then `pstrict_after`: on `S₂` with the terms, in the rest of the tube
with `θ = 0`, outside the tube nothing changes. -/
theorem masterExact (hT : TermsExactB) (hD : DecompExact) (hC : CompactExact) : MasterExact := by
  obtain ⟨Kt, Kc, hKt, hT⟩ := hT
  obtain ⟨om, Kd, hKd, hom, hD⟩ := hD
  have hKd0 : ∀ M, 0 < Kd M := fun M => by have := hKd.2 M; linarith
  have hKt0 : ∀ M, 0 < Kt M := fun M => by have := hKt.2 M; linarith
  refine ⟨om, fun M => Kt (Kd M) * Kd M, ⟨fun M M' h => ?_, fun M => ?_⟩, hom, ?_⟩
  · exact mul_le_mul (hKt.1 (hKd.1 h)) (hKd.1 h) (hKd0 _).le (hKt0 _).le
  · exact one_le_mul_of_one_le_of_one_le (hKt.2 _) (hKd.2 M)
  intro Ω b p w n g J L₀ S₀ S₁ M τ hΩ hF hS hL₀ hS₀ hS₁ h01 h02 h03 hM hτ hsmall hnear
  have hψ0 : 0 ≤ Kd M * √τ := mul_nonneg (hKd0 M).le (Real.sqrt_nonneg _)
  have hsmall' : Kt (Kd M) * (Kd M * √τ) ≤ 1 := by rw [← mul_assoc]; exact hsmall
  have hsm : Kd M * √τ ≤ 1 := (le_mul_of_one_le_left hψ0 (hKt.2 _)).trans hsmall'
  have hU : IsOpen (Ω ∩ {x | x 0 < b}) := hΩ.inter (isOpen_level b)
  have hlor : ∀ x ∈ Ω, IsLorentzian (g x) ∧ NullG (g x) := fun x hx => ⟨(hS.strict x hx).lor, (hS.strict x hx).null⟩
  have hdet : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (hlor x hx).1.isUnit_det.ne_zero
  have hTs := (contDiffOn_energy std hΩ hS.smooth_g hdet).1
  obtain ⟨N, S₂, Md, τd, h, hS₂, hS₁₂, hS₂U, hMd, hτd, hD⟩ := hD Ω (Ω ∩ {x | x 0 < b}) p w n g (energy std g) J
    L₀ S₀ S₁ M τ hΩ hS.smooth_p hS.smooth_w hS.smooth_n hS.smooth_g hTs hS.smooth_J hS.strict hU
    Set.inter_subset_left hL₀ hS₀ hS₁ h01 h02 h03 hM hτ hsm hnear
  have hS₂Ω : S₂ ⊆ Ω := hS₂U.trans Set.inter_subset_left
  have hS₂b : ∀ x ∈ S₂, x 0 < b := fun x hx => (hS₂U hx).2
  have hS₂t : S₂ ⊆ tube S₂ b := fun x hx => subset_tube hx (hS₂b x hx).le
  have htΩ : tube S₂ b ⊆ Ω := tube_subset hF hS₂Ω
  obtain ⟨Mv, τv, hMv, hτv, hval⟩ := hC Ω (tube S₂ b) p w n g (energy std g) J hΩ hS.smooth_p hS.smooth_w hS.smooth_n
    hS.smooth_g hTs hS.smooth_J hS.strict (tube_compact hS₂ b) htΩ
  set MJ : ℝ := max Mv (Kc (Kd M) Md N) with hMJ
  have hMJ1 : Mv ≤ MJ := le_max_left _ _
  have hMJ2 : 1 ≤ MJ := hMv.trans hMJ1
  have hMJ0 : 0 < MJ := by linarith
  refine ⟨S₂, 2 * MJ, min τd τv, hS₂, hS₂U, by linarith, lt_min hτd hτv, fun τ' e hτ' hτ'0 he => ?_⟩
  obtain ⟨θ, f, C, D, hfC, hDs, hθ, hθ1, hdec, hnr, hL⟩ := hD τ' hτ' (hτ'0.trans_le (min_le_left _ _))
  have hτv' : τ' < τv := hτ'0.trans_le (min_le_right _ _)
  obtain ⟨η₁, hη₁, hafter⟩ := pstrict_after hMJ2 hτ' he
  have hbs : ContDiffOn ℝ ∞ (fun x => pb (w x) (n x) τ') Ω :=
    (hS.smooth_w.add contDiffOn_const).div (hS.smooth_n.pow 2) fun x hx => (pow_pos (hS.strict x hx).n_pos 2).ne'
  set e' : ℝ := min e (min (η₁ / (16 * MJ ^ 2)) (32 * MJ)⁻¹) with he'
  have e0 : 0 < e' := by positivity
  have e1 : e' ≤ e := min_le_left _ _
  have e2 : e' * (16 * MJ ^ 2) ≤ η₁ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : e' ≤ η₁ := by nlinarith [one_le_pow₀ (n := 2) hMJ2]
  have e4 : e' ≤ (32 * MJ)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨g', J', hmove, hcur, hstep⟩ := hT (Kd M) Md (Kd M * √τ) b N Ω S₂ g J (fun x => pb (w x) (n x) τ') f C h D
    (hKd.2 M) hMd hψ0 hsmall' hΩ hF hS₂ hS₂Ω hS₂b hS.smooth_g hS.smooth_J hbs hfC hDs hlor
    (fun x hx => (hdec x hx).2) hnr e' e0
  have hsymm' : ∀ x ∈ Ω, (energy std g' x).IsSymm := fun x hx => by
    have hx' := hΩ.mem_nhds hx
    refine energy_isSymm std ((hmove.smooth_g.contDiffAt hx').of_le (WithTop.coe_le_coe.2 le_top)) ?_
      (hmove.lorentz x hx).1.isUnit_det.ne_zero
    filter_upwards [hx'] with y hy using (hmove.lorentz y hy).1.symm
  have hJ' : ∀ x ∈ tube S₂ b, VLe (J' x) MJ := fun x hx => by
    by_cases hx2 : x ∈ S₂
    · exact (hcur x hx2).mono (le_max_right _ _)
    · rw [hmove.off_J x hx2]; exact (hval x hx).1.J_le.mono hMJ1
  have hv : ∀ x ∈ tube S₂ b, PVal MJ (p x) (w x) (n x) (g x) (J x) := fun x hx => (hval x hx).1.mono hMv hMJ1
  -- on `S₂`
  have hA2 : ∀ x ∈ S₂, PStrict (p x) (w x) (n x) (g' x) (energy std g' x) (J' x) ∧
      (θ x = 1 → MLe (presid (p x) (w x) (n x) τ' (g' x) (energy std g' x) (J' x)) e) := fun x hx => by
    have hxΩ := hS₂Ω hx
    have hE := (hstep x hx).1
    obtain ⟨v1, v2⟩ := (hval x (hS₂t hx)).2 τ' hτ' hτv'
    exact hafter (p x) (w x) (n x) (g x) (energy std g x) (g' x) (energy std g' x) _ (J x) (J' x) (θ x)
      (hv x (hS₂t hx)) (hS.strict x hxΩ) (hmove.lorentz x hxΩ).1 (hmove.lorentz x hxΩ).2 (hsymm' x hxΩ)
      (hmove.trace x hxΩ (hS₂b x hx)) (hJ' x (hS₂t hx)) (hθ x).1 (hθ x).2 v1 v2 (hdec x hx).1
      ((hmove.close x hxΩ (hS₂b x hx)).1.mono e3) (hE.norm.trans e3) (hE.tensor.mono e3)
  -- in the rest of the tube
  have hA1 : ∀ x ∈ tube S₂ b, x 0 < b → x ∉ S₂ →
      PStrict (p x) (w x) (n x) (g' x) (energy std g' x) (J' x) := fun x hx hxb hx2 => by
    have hxΩ := htΩ hx
    obtain ⟨v1, v2⟩ := (hval x hx).2 τ' hτ' hτv'
    have hq := (hmove.quiet x hxΩ hxb hx2).2
    have hc := (hmove.close x hxΩ hxb).1
    have hJJ := hmove.off_J x hx2
    refine (hafter (p x) (w x) (n x) (g x) (energy std g x) (g' x) (energy std g' x) 0 (J x) (J' x) 0
      (hv x hx) (hS.strict x hxΩ) (hmove.lorentz x hxΩ).1 (hmove.lorentz x hxΩ).2 (hsymm' x hxΩ)
      (hmove.trace x hxΩ hxb) (hJ' x hx) le_rfl zero_le_one v1 v2 (by simp) (hc.mono e3) ?_ ?_).1
    · have h1 : ip (g' x) (J x) (J x) - (ip (g x) (J x) (J x) + gtr (g x) 0) = ip (g' x - g x) (J x) (J x) := by
        simp only [ip, gtr, Matrix.sub_mulVec, dotProduct_sub, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
          add_zero]
      rw [hJJ, h1]
      refine (hc.ip (hv x hx).J_le (hv x hx).J_le).trans (le_trans (le_of_eq ?_) e2)
      ring
    · have h1 : energy std g' x - pb (w x) (n x) τ' • dyad (J x)
          - (energy std g x - pb (w x) (n x) τ' • dyad (J x) - pb (w x) (n x) τ' • (0 : Mat4))
          = energy std g' x - energy std g x := by rw [smul_zero]; abel
      rw [hJJ, h1]
      exact hq.mono e3
  refine ⟨g', J', ⟨hS.smooth_p.mono Set.inter_subset_left, hS.smooth_w.mono Set.inter_subset_left,
    hS.smooth_n.mono Set.inter_subset_left, hmove.toMove.smooth_g, hmove.toMove.smooth_J, ?_, ?_⟩,
    hmove.mono subset_rfl e1, fun x hx => ?_, fun x hx => ?_⟩
  · exact hmove.toMove.conserved std hU (hS.smooth_g.mono Set.inter_subset_left)
      (hS.smooth_J.mono Set.inter_subset_left) (fun x hx => (hlor x hx.1).1) fun x hx => hS.conserved x hx.1
  · intro x hx
    by_cases hx2 : x ∈ S₂
    · exact (hA2 x hx2).1
    · by_cases hxt : x ∈ tube S₂ b
      · exact hA1 x hxt hx.2 hx2
      · have h1 := hmove.eventually_eq hΩ hS₂ hx.1 hx.2 hxt
        rw [(energy_congr std h1).1, h1.self_of_nhds, hmove.off_J x hx2]
        exact hS.strict x hx.1
  · have hx2 := hS₁₂ hx
    have hxΩ := hS₂Ω hx2
    exact ⟨(hv x (hS₂t hx2)).after hMJ2 (hlor x hxΩ).1 (hmove.lorentz x hxΩ).1
      ((hmove.close x hxΩ (hS₂b x hx2)).1.mono e4) (hJ' x (hS₂t hx2)), (hA2 x hx2).2 (hθ1 x hx)⟩
  · have hx2 := hS₁₂ (h02 (interior_subset (h01 hx)))
    have h1 := (hstep x hx2).2 (hL x hx)
    have h3 : Kt (Kd M) * (Kd M * √τ) + e' ≤ Kt (Kd M) * Kd M * √τ + e := by
      rw [mul_assoc]; linarith
    exact ⟨h1.cur.mono h3, fun c d a b => (h1.d2 c d a b).trans h3⟩

end Exact
end Flexibility
