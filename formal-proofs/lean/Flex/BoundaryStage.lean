import Flex.BoundaryMaster

/-!
# Boundary step, part 1f: `master_step_scaled`
-/

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

variable {m : ℕ} (P : Fin 4 → Pt m)

/-- **One stage of the iteration with bounds in units.** As `master_step`; in addition the change is supported in the
given open set `U`, and at every point a state of the class `M₁` goes to a state of the class `F(M₁)`, with
`|J' - J| ≤ F(M₁) n(x)` and `|∂∂(g'-g)| ≤ F(M₁) w(x)`. The functions `om, K, F` do not depend on `L, Ω, g, J`. -/
theorem master_step_scaled (hP : Dirs P) : ∃ (om : ℝ → ℝ → ℝ) (K F : ℝ → ℝ), IsConst K ∧ IsConst F ∧
    (∀ M, M ≤ F M) ∧ (∀ M τ, 1 ≤ M → 0 < τ → 0 < om M τ) ∧ ∀ (L : Law) (Ω U : Set (Pt m)) (g : Pt m → Mat4) (J : Pt m → Vec4)
    (L₀ S₀ S₁ : Set (Pt m)) (M τ : ℝ), IsOpen Ω → StrictSub P L Ω g J → IsCompact L₀ → IsCompact S₀ → IsCompact S₁ →
    L₀ ⊆ interior S₀ → S₀ ⊆ S₁ → S₁ ⊆ U → IsOpen U → U ⊆ Ω → 1 ≤ M → 0 < τ → K M * √τ ≤ 1 →
    (∀ x ∈ S₀, L.Val M (g x) (J x) (trT P g x) ∧ MLe (L.resid τ (g x) (energy P g x) (J x)) (om M τ)) →
    ∃ (S₂ : Set (Pt m)) (M' τ₀ : ℝ), IsCompact S₂ ∧ S₂ ⊆ U ∧ 1 ≤ M' ∧ 0 < τ₀ ∧
      ∀ τ' η : ℝ, 0 < τ' → τ' < τ₀ → 0 < η → ∃ (g' : Pt m → Mat4) (J' : Pt m → Vec4),
        StrictSub P L Ω g' J' ∧ Move P Ω S₂ η g J g' J' ∧ (∀ x ∈ Ω, |trT P g' x - trT P g x| ≤ η) ∧
        (∀ x, x ∉ S₂ → trT P g' x = trT P g x) ∧
        (∀ x ∈ S₁, L.Val M' (g' x) (J' x) (trT P g' x) ∧ MLe (L.resid τ' (g' x) (energy P g' x) (J' x)) η) ∧
        (∀ x ∈ Ω, ∀ M₁, 1 ≤ M₁ → SCl P L M₁ g J x → SCl P L (F M₁) g' J' x ∧
          VLe (J' x - J x) (F M₁ * stn P L g x) ∧ D2Le P g g' x (F M₁ * stw P L g x)) ∧
        ∀ x ∈ L₀, VLe (J' x - J x) (stn P L g x * (K M * √τ) + η) ∧
          D2Le P g g' x (stw P L g x * (K M * √τ) + η) := by
  classical
  obtain ⟨om, Kd, hKd, hom, D⟩ := decomposition_scaled P
  obtain ⟨Kt, hKt, T⟩ := many_terms_scaled P hP
  have hKd0 : ∀ M, 0 < Kd M := fun M => by have := hKd.2 M; linarith
  have hKt0 : ∀ n M, 0 < Kt n M := fun n M => by have := (hKt n).2 M; linarith
  set nn : ℕ := 3 ^ m * 56 with hnn
  -- the size of a big step in units
  let kk : ℝ → ℝ := fun M => Kt nn (Kd M) * (20 * Kd M ^ 3) + 1
  have hkk1 : ∀ M, 1 ≤ kk M := fun M => by
    have : 0 < Kt nn (Kd M) * (20 * Kd M ^ 3) := mul_pos (hKt0 _ _) (by have := hKd0 M; positivity)
    show 1 ≤ Kt nn (Kd M) * (20 * Kd M ^ 3) + 1
    linarith
  have hkkm : Monotone kk := fun M M' h => by
    have h1 := hKd.1 h
    have h2 := (hKt nn).1 h1
    have h3 := pow_le_pow_left₀ (hKd0 M).le h1 3
    show Kt nn (Kd M) * (20 * Kd M ^ 3) + 1 ≤ Kt nn (Kd M') * (20 * Kd M' ^ 3) + 1
    have h4 := mul_le_mul h2 (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 20))
      (by have := hKd0 M; positivity) (hKt0 _ _).le
    linarith
  let F : ℝ → ℝ := fun M => 12 * (max M 1 + (max M 1 + kk M)) ^ 2
  have hFk : ∀ M, kk M ≤ F M := fun M => by
    have h1 : 1 ≤ max M 1 := le_max_right _ _
    have h2 := hkk1 M
    show kk M ≤ 12 * (max M 1 + (max M 1 + kk M)) ^ 2
    nlinarith
  have hF : IsConst F := by
    refine ⟨fun M M' h => ?_, fun M => (hkk1 M).trans (hFk M)⟩
    have h1 := max_le_max_right (1:ℝ) h
    have h2 := hkkm h
    have h3 : 1 ≤ max M 1 := le_max_right _ _
    have h4 := hkk1 M
    show 12 * (max M 1 + (max M 1 + kk M)) ^ 2 ≤ 12 * (max M' 1 + (max M' 1 + kk M')) ^ 2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by norm_num)
  have hFM : ∀ M, M ≤ F M := fun M => by
    have h1 : 1 ≤ max M 1 := le_max_right _ _
    have h2 := hkk1 M
    have h3 : M ≤ max M 1 := le_max_left _ _
    show M ≤ 12 * (max M 1 + (max M 1 + kk M)) ^ 2
    nlinarith
  refine ⟨om, fun M => Kt nn (Kd (Kd M)) * Kd M, F, ⟨fun M M' h => ?_, fun M => ?_⟩, hF, hFM, hom, ?_⟩
  · exact mul_le_mul ((hKt nn).1 (hKd.1 (hKd.1 h))) (hKd.1 h) (hKd0 _).le (hKt0 _ _).le
  · exact one_le_mul_of_one_le_of_one_le ((hKt nn).2 _) (hKd.2 M)
  intro L Ω U g J L₀ S₀ S₁ M τ hΩ hS hL₀ hS₀ hS₁ h01 h02 h03 hU hUΩ hM hτ hsmall hnear
  have hsm : Kd M * √τ ≤ 1 := by
    refine le_trans ?_ hsmall
    have h1 : Kd M * √τ ≤ Kt nn (Kd (Kd M)) * (Kd M * √τ) :=
      le_mul_of_one_le_left (mul_nonneg (hKd0 M).le (Real.sqrt_nonneg _)) ((hKt nn).2 _)
    simpa only [mul_assoc] using h1
  obtain ⟨N, S₂, Mv, τd, νl, σl, hS₂, hS₁₂, hS₂U, hMv, hτd, hl0, hcv, D⟩ := D L Ω U g J L₀ S₀ S₁ M τ hΩ hS hL₀ hS₀ hS₁
    h01 h02 h03 hU hUΩ hM hτ hsm hnear
  have hS₂Ω : S₂ ⊆ Ω := hS₂U.trans hUΩ
  have hMv0 : 0 < Mv := by linarith
  have hdet : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (hS.lorentz x hx).isUnit_det.ne_zero
  have htc := (contDiffOn_energy P hΩ hS.smooth_g hdet).2
  have hI₀ : IsCompact (trT P g '' S₂) := hS₂.image_of_continuousOn (htc.continuousOn.mono hS₂Ω)
  have hI : trT P g '' S₂ ⊆ L.I := by
    rintro _ ⟨x, hx, rfl⟩; exact (hS.strict x (hS₂Ω hx)).mem
  set Md : ℝ := max (Kd Mv) Mv with hMd
  have hMd1 : 1 ≤ Md := (hKd.2 _).trans (le_max_left _ _)
  have hMd0 : 0 < Md := by linarith
  have hMdv : Mv ≤ Md := le_max_right _ _
  set MJ : ℝ := (Mv + kk Mv) * Mv with hMJ
  have hkv := hkk1 Mv
  have hMJ1 : Mv ≤ MJ := by rw [hMJ]; nlinarith
  have hMJ2 : 1 ≤ MJ := hMv.trans hMJ1
  obtain ⟨M', η₂, hM', hη₂, V⟩ := val_after L hI₀ hI hMJ2
  refine ⟨S₂, M', τd, hS₂, hS₂U, hM', hτd, fun τ' η hτ' hτ'd hη => ?_⟩
  obtain ⟨θ, f, C, hsmooth, hθ, hθ1, hcmp, hcard, hdec, hKcl, hL⟩ := D τ' hτ' hτ'd
  obtain ⟨η₁, hη₁, V'⟩ := strict_after L hI₀ hI hMJ2 hτ' hη
  obtain ⟨η₃, hη₃, VC⟩ := cl_after L hI₀ hI hMJ2 hτ'
  have hw : ∀ x ∈ Ω, 0 < stw P L g x := fun x hx => L.w_pos (hS.strict x hx).mem
  have hn : ∀ x ∈ Ω, 0 < stn P L g x := fun x hx => L.n_pos _ (hS.strict x hx).mem
  have hb0 : ∀ x ∈ Ω, 0 < L.bfun τ' (trT P g x) := fun x hx =>
    div_pos (add_pos (hw x hx) hτ') (pow_pos (hn x hx) 2)
  have hbs : ContDiffOn ℝ ∞ (fun x => L.bfun τ' (trT P g x)) Ω := by
    have hm : Set.MapsTo (trT P g) Ω L.I := fun x hx => (hS.strict x hx).mem
    have h1 : ContDiffOn ℝ ∞ (fun x => L.w (trT P g x)) Ω :=
      (L.smooth_ε.add L.smooth_p).comp htc hm
    have h2 : ContDiffOn ℝ ∞ (fun x => L.n (trT P g x)) Ω := L.smooth_n.comp htc hm
    exact (h1.add contDiffOn_const).div (h2.pow 2) fun x hx => (pow_pos (hn x hx) 2).ne'
  set e := min (min η η₃) (min η₁ (min η₂ Mv⁻¹)) with he
  have e1 : e ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have e5 : e ≤ η₃ := (min_le_left _ _).trans (min_le_right _ _)
  have e2 : e ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : e ≤ η₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : e ≤ Mv⁻¹ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have e0 : 0 < e := lt_min (lt_min hη hη₃) (lt_min hη₁ (lt_min hη₂ (inv_pos.2 hMv0)))
  have hvn : ∀ x ∈ S₂, Mv⁻¹ ≤ stn P L g x ∧ stn P L g x ≤ Mv ∧ Mv⁻¹ ≤ stw P L g x ∧ stw P L g x ≤ Mv := fun x hx =>
    ⟨(hcv x hx).2.n_ge, (hcv x hx).2.n_le, (hcv x hx).2.w_ge, (hcv x hx).2.w_le⟩
  have hMdi : Md⁻¹ ≤ Mv⁻¹ := inv_anti₀ hMv0 hMdv
  obtain ⟨g', J', hmove, hstep⟩ := T (Fin N × (Idx12 ⊕ Fin 44)) Md Ω S₂ g J (fun x => L.bfun τ' (trT P g x)) f C
    (stn P L g) (stw P L g) (fun l => νl l.1) (fun l => σl l.1) hMd1 hΩ hS₂ hS₂Ω
    hS.smooth_g hS.smooth_J hbs (fun l => (hsmooth l).1) (fun l => (hsmooth l).2.1) hS.lorentz
    (fun l => (hsmooth l).2.2)
    (fun x hx => ⟨hMdi.trans (hvn x hx).1, (hvn x hx).2.1.trans hMdv, hMdi.trans (hvn x hx).2.2.1,
      (hvn x hx).2.2.2.trans hMdv⟩)
    (fun l => hl0 l.1) hcmp
    (fun x hx => AdmN.mono ((hdec x hx).2.1 Mv hMv (hcv x hx).1) (hKd.2 _) (le_max_left _ _)) e e0
  -- the tensor `R`
  have hR : ∀ x ∈ S₂, ∑ l, C l x • dyad (f l x)
      = (θ x * (L.bfun τ' (trT P g x))⁻¹) • L.resid τ' (g x) (energy P g x) (J x) := fun x hx => by
    rw [mul_comm, mul_smul, ← (hdec x hx).1, smul_smul, inv_mul_cancel₀ (hb0 x (hS₂Ω hx)).ne', one_smul]
  -- the size of a big step
  have hbig : ∀ x ∈ S₂, ∀ M₁, 1 ≤ M₁ → SCl P L M₁ g J x → VLe (J' x - J x) (kk M₁ * stn P L g x) ∧
      D2Le P g g' x (kk M₁ * stw P L g x) := fun x hx M₁ hM₁ hc => by
    have hA := (hdec x hx).2.1 M₁ hM₁ hc
    have hK1 := hKd.2 M₁
    have h1 := (hstep x hx).2 (Kd M₁) (20 * Kd M₁ ^ 3) nn hK1 (by positivity) hA (fun s hs => hcard x s hs)
      (fun l hl => AdmN.psi_le hA hK1 hl)
    refine ⟨h1.1.mono ?_, fun c d a b => (h1.2 c d a b).trans ?_⟩
    · have h2 : e ≤ stn P L g x := e4.trans (hvn x hx).1
      show _ ≤ (Kt nn (Kd M₁) * (20 * Kd M₁ ^ 3) + 1) * stn P L g x
      linarith
    · have h2 : e ≤ stw P L g x := e4.trans (hvn x hx).2.2.1
      show _ ≤ (Kt nn (Kd M₁) * (20 * Kd M₁ ^ 3) + 1) * stw P L g x
      linarith
  have hJn : ∀ x ∈ S₂, ∀ M₁, 1 ≤ M₁ → SCl P L M₁ g J x → VLe (J' x) ((M₁ + kk M₁) * stn P L g x) :=
      fun x hx M₁ hM₁ hc a => by
    have h1 := (hbig x hx M₁ hM₁ hc).1 a
    have h2 : |J x a| ≤ M₁ * stn P L g x := hc.J_le a
    calc |J' x a| = |J x a + (J' x - J x) a| := by simp
      _ ≤ |J x a| + |(J' x - J x) a| := abs_add_le _ _
      _ ≤ (M₁ + kk M₁) * stn P L g x := by linarith
  have hJ' : ∀ x ∈ S₂, VLe (J' x) MJ := fun x hx => (hJn x hx Mv hMv (hcv x hx).1).mono
    (mul_le_mul_of_nonneg_left (hvn x hx).2.1 (by linarith))
  have hsymm' : ∀ x ∈ Ω, (energy P g' x).IsSymm := fun x hx => by
    have hx' := hΩ.mem_nhds hx
    refine energy_isSymm P ((hmove.smooth_g.contDiffAt hx').of_le (WithTop.coe_le_coe.2 le_top)) ?_
      (hmove.lorentz x hx).isUnit_det.ne_zero
    filter_upwards [hx'] with y hy using (hmove.lorentz y hy).symm
  have hafter : ∀ x ∈ S₂, (L.StrictAt (g' x) (energy P g' x) (J' x) ∧
      (θ x = 1 → MLe (L.resid τ' (g' x) (energy P g' x) (J' x)) η)) ∧
      ∀ M₁, 1 ≤ M₁ → SCl P L M₁ g J x → SCl P L (F M₁) g' J' x := fun x hx => by
    have hxΩ := hS₂Ω hx
    have hv := (hcv x hx).2
    have hE := (hstep x hx).1
    have hE1 := hE.tensor
    have hE2 := hE.norm
    simp only [hR x hx] at hE1 hE2
    obtain ⟨p1, p2, p3⟩ := (hdec x hx).2.2
    have hc := (hcv x hx).1
    have htr : 0 ≤ gtr (g x) (L.resid τ' (g x) (energy P g x) (J x)) :=
      (div_nonneg (hc.tr_nonneg hMv) two_pos.le).trans p3
    refine ⟨V' (g x) (energy P g x) (g' x) (energy P g' x) (J x) (J' x) (θ x) (hS.lorentz x hxΩ) (hmove.lorentz x hxΩ)
      (hsymm' x hxΩ) ⟨x, hx, rfl⟩ (hv.g_le.mono hMJ1) (hv.inv_le.mono hMJ1) (hv.J_le.mono hMJ1) (hJ' x hx) (hθ x).1
      (hθ x).2 p2 htr ((hmove.close x hxΩ).1.mono e2) (hE.trace.trans e2)
      (hE2.trans e2) (hE1.mono e2), fun M₁ hM₁ hc₁ => ?_⟩
    have h1 := VC (g x) (energy P g x) (g' x) (energy P g' x) (J x) (J' x) (θ x) (hS.lorentz x hxΩ)
      (hmove.lorentz x hxΩ) ⟨x, hx, rfl⟩ (hc.mono hMv hMJ1 (hn x hxΩ).le) (hJ' x hx) (hθ x).1 (hθ x).2 p1 p3
      ((hmove.close x hxΩ).1.mono e5) (hE.trace.trans e5) (hE1.mono e5) M₁ (M₁ + kk M₁) hM₁
      (by linarith [hkk1 M₁]) hc₁ (hJn x hx M₁ hM₁ hc₁)
    have h2 : F M₁ = 12 * (M₁ + (M₁ + kk M₁)) ^ 2 := by simp only [F, max_eq_left hM₁]
    show L.Cl (F M₁) _ _ _
    rw [h2]; exact h1
  have hoff := fun x (hx : x ∉ S₂) => hmove.off_all P hS₂.isClosed hx
  refine ⟨g', J', ⟨hmove.smooth_g, hmove.smooth_J, hmove.lorentz,
    hmove.conserved P hΩ hS.smooth_g hS.smooth_J hS.lorentz hS.conserved, fun x hx => ?_⟩,
    hmove.mono P subset_rfl e1, fun x hx => ?_, fun x hx => (hoff x hx).2.2.2.2.2, fun x hx => ?_,
    fun x hx M₁ hM₁ hc => ?_, fun x hx => ?_⟩
  · by_cases hx2 : x ∈ S₂
    · exact (hafter x hx2).1.1
    · obtain ⟨o1, o2, -, -, o3, -⟩ := hoff x hx2
      rw [o1, o2, o3]; exact hS.strict x hx
  · by_cases hx2 : x ∈ S₂
    · exact (hstep x hx2).1.trace.trans e1
    · rw [(hoff x hx2).2.2.2.2.2]; simpa using hη.le
  · have hx2 := hS₁₂ hx
    have hxΩ := hS₂Ω hx2
    have hv := (hcv x hx2).2
    exact ⟨V (g x) (g' x) (J' x) (trT P g x) (trT P g' x) ⟨x, hx2, rfl⟩ (hS.lorentz x hxΩ) (hmove.lorentz x hxΩ)
      (hv.g_le.mono hMJ1) (hv.inv_le.mono hMJ1) (hJ' x hx2) ((hmove.close x hxΩ).1.mono e3)
      ((hstep x hx2).1.trace.trans e3), (hafter x hx2).1.2 (hθ1 x hx)⟩
  · have hF0 : 0 ≤ F M₁ := by have := hF.2 M₁; linarith
    by_cases hx2 : x ∈ S₂
    · obtain ⟨h1, h2⟩ := hbig x hx2 M₁ hM₁ hc
      exact ⟨(hafter x hx2).2 M₁ hM₁ hc, h1.mono (mul_le_mul_of_nonneg_right (hFk M₁) (hn x hx).le),
        fun c d a b => (h2 c d a b).trans (mul_le_mul_of_nonneg_right (hFk M₁) (hw x hx).le)⟩
    · obtain ⟨o1, o2, -, o4, o3, -⟩ := hoff x hx2
      refine ⟨?_, fun a => ?_, fun c d a b => ?_⟩
      · have h1 := Law.Cl.mono hc hM₁ (hFM M₁) (hn x hx).le
        show L.Cl (F M₁) (g' x) (energy P g' x) (J' x)
        rw [o1, o2, o3]; exact h1
      · rw [o2]; simpa using mul_nonneg hF0 (hn x hx).le
      · rw [show pd P c (pd P d fun y => g' y a b) x = pd P c (pd P d fun y => g y a b) x from
          congrFun (congrFun (congrFun (congrFun o4 c) d) a) b]
        simpa using mul_nonneg hF0 (hw x hx).le
  · have hxS := h02 (interior_subset (h01 hx))
    have hx2 := hS₁₂ hxS
    have hxΩ := hS₂Ω hx2
    have hc := hKcl x (interior_subset (h01 hx))
    have hA := (hdec x hx2).2.1 (Kd M) (hKd.2 M) hc
    have h1 := (hstep x hx2).2 (Kd (Kd M)) (Kd M * √τ) nn (hKd.2 _) (mul_nonneg (hKd0 M).le (Real.sqrt_nonneg _)) hA
      (fun s hs => hcard x s hs) (hL x hx)
    have h3 : Kt nn (Kd (Kd M)) * (Kd M * √τ) = Kt nn (Kd (Kd M)) * Kd M * √τ := by ring
    rw [h3] at h1
    exact ⟨h1.1.mono (by linarith), fun c d a b => (h1.2 c d a b).trans (by linarith)⟩

end Flexibility
