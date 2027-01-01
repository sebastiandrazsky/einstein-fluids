import Flex.Master
import Flex.LocalTerm
import Flex.LocalDecomp

/-!
# Locality of one stage, part 5: the stage H3 for a finite family of states

`master_step_family` is `master_step` (H3) for finitely many states at the same time. All constants are common. If the
states coincide on the open set `V`, so do the new ones.
-/

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Loc

variable {m : ℕ} (P : Fin 4 → Pt m)

/-- What H3 says about the step from `(g, J)` to `(g', J')`. -/
def StageEst (L : Law) (Ω : Set (Pt m)) (L₀ S₁ S₂ : Set (Pt m)) (M' τ' η s : ℝ) (g : Pt m → Mat4) (J : Pt m → Vec4)
    (g' : Pt m → Mat4) (J' : Pt m → Vec4) : Prop :=
  StrictSub P L Ω g' J' ∧ Move P Ω S₂ η g J g' J' ∧ (∀ x ∈ Ω, |trT P g' x - trT P g x| ≤ η) ∧
  (∀ x, x ∉ S₂ → trT P g' x = trT P g x) ∧
  (∀ x ∈ S₁, L.Val M' (g' x) (J' x) (trT P g' x) ∧ MLe (L.resid τ' (g' x) (energy P g' x) (J' x)) η) ∧
  ∀ x ∈ L₀, VLe (J' x - J x) (s + η) ∧ D2Le P g g' x (s + η)

/-- H3 for one state, when the decomposition and the new state of F4 are given. The proof is the second part of the
proof of `master_step`. -/
theorem master_core {L : Law} {Kt : ℕ → ℝ → ℝ} {Kd : ℝ → ℝ} (hKt : ∀ n, IsConst (Kt n)) (hKd : IsConst Kd)
    {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J : Pt m → Vec4} (hS : StrictSub P L Ω g J)
    {L₀ S₀ S₁ S₂ : Set (Pt m)} {M τ τ' Md M' MJ η₁ η₂ η e : ℝ} (h01 : L₀ ⊆ interior S₀) (h02 : S₀ ⊆ S₁)
    (hS₂ : IsCompact S₂) (hS₁₂ : S₁ ⊆ S₂) (hS₂Ω : S₂ ⊆ Ω) (hMd : 1 ≤ Md) (hτ' : 0 < τ') (hη : 0 < η) {N : ℕ}
    (hMJ : MJ = Md + (Kt (12 + N) Md * (20 * Md ^ 3) + 1))
    (V : ∀ (g₁ g' : Mat4) (J' : Vec4) (t t' : ℝ), t ∈ trT P g '' S₂ → IsLorentzian g₁ →
      IsLorentzian g' → MLe g₁ MJ → MLe g₁⁻¹ MJ → VLe J' MJ → MLe (g' - g₁) η₂ → |t' - t| ≤ η₂ → L.Val M' g' J' t')
    {θ : Pt m → ℝ} {f : Idx12 ⊕ Fin N → Pt m → Vec4} {C : Idx12 ⊕ Fin N → Pt m → ℝ}
    (D : DecompEst P L Ω g J L₀ S₁ S₂ (Kd M) Md τ τ' θ f C)
    (V' : ∀ (g₁ T g' T' : Mat4) (J₁ J' : Vec4) (θ : ℝ), IsLorentzian g₁ → IsLorentzian g' → T'.IsSymm →
      gtr g₁ T ∈ trT P g '' S₂ → MLe g₁ MJ → MLe g₁⁻¹ MJ → VLe J₁ MJ → VLe J' MJ → 0 ≤ θ → θ ≤ 1 →
      (L.resid τ' g₁ T J₁).PosSemidef → 0 ≤ gtr g₁ (L.resid τ' g₁ T J₁) → MLe (g' - g₁) η₁ →
      |gtr g' T' - gtr g₁ T| ≤ η₁ →
      |ip g' J' J' - (ip g₁ J₁ J₁ + gtr g₁ ((θ * (L.bfun τ' (gtr g₁ T))⁻¹) • L.resid τ' g₁ T J₁))| ≤ η₁ →
      MLe (T' - L.bfun τ' (gtr g₁ T) • dyad J' - (T - L.bfun τ' (gtr g₁ T) • dyad J₁
        - L.bfun τ' (gtr g₁ T) • ((θ * (L.bfun τ' (gtr g₁ T))⁻¹) • L.resid τ' g₁ T J₁))) η₁ →
      L.StrictAt g' T' J' ∧ (θ = 1 → MLe (L.resid τ' g' T' J') η))
    (e1 : e ≤ η) (e2 : e ≤ η₁) (e3 : e ≤ η₂) (e4 : e ≤ 1)
    {g' : Pt m → Mat4} {J' : Pt m → Vec4} (hmove : Move P Ω S₂ e g J g' J')
    (hstep : TermsEst P Kt e S₂ g J (fun x => L.bfun τ' (trT P g x)) f C g' J') :
    StageEst P L Ω L₀ S₁ S₂ M' τ' η (Kt 12 (Kd M) * Kd M * √τ) g J g' J' := by
  obtain ⟨hsmooth, hθ, hθ1, hdec, hL⟩ := D
  have hKd0 : ∀ M, 0 < Kd M := fun M => by have := hKd.2 M; linarith
  have hKt0 : ∀ n M, 0 < Kt n M := fun n M => by have := (hKt n).2 M; linarith
  have hMd0 : 0 < Md := by linarith
  have hMJ1 : Md ≤ MJ := by
    have : 0 < Kt (12 + N) Md * (20 * Md ^ 3) := mul_pos (hKt0 _ _) (by positivity)
    linarith
  have hw : ∀ x ∈ Ω, 0 < L.w (trT P g x) := fun x hx => L.w_pos (hS.strict x hx).mem
  have hn : ∀ x ∈ Ω, 0 < L.n (trT P g x) := fun x hx => L.n_pos _ (hS.strict x hx).mem
  have hb0 : ∀ x ∈ Ω, 0 < L.bfun τ' (trT P g x) := fun x hx =>
    div_pos (add_pos (hw x hx) hτ') (pow_pos (hn x hx) 2)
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
  refine ⟨⟨hmove.smooth_g, hmove.smooth_J, hmove.lorentz,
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


/-- **H3 for a finite family of states.** The compact set `S₂`, the bounds `M'`, `τ₀` and the parameters `τ'`, `η` are
common. The new states coincide on every open set `V ⊆ Ω` on which the old ones do. -/
theorem master_step_family (hP : Dirs P) (L : Law) : ∃ (om : ℝ → ℝ → ℝ) (K : ℝ → ℝ),
    IsConst K ∧ (∀ M τ, 1 ≤ M → 0 < τ → 0 < om M τ) ∧ ∀ {o : Type} [Fintype o] (Ω V : Set (Pt m))
    (g : o → Pt m → Mat4) (J : o → Pt m → Vec4) (L₀ S₀ S₁ : Set (Pt m)) (M τ : ℝ), IsOpen Ω → IsOpen V → V ⊆ Ω →
    (∀ i, StrictSub P L Ω (g i) (J i)) → (∀ i j, Same V (g i) (g j) (J i) (J j)) →
    IsCompact L₀ → IsCompact S₀ → IsCompact S₁ →
    L₀ ⊆ interior S₀ → S₀ ⊆ S₁ → S₁ ⊆ Ω → 1 ≤ M → 0 < τ → K M * √τ ≤ 1 →
    (∀ i, ∀ x ∈ S₀, L.Val M (g i x) (J i x) (trT P (g i) x) ∧
      MLe (L.resid τ (g i x) (energy P (g i) x) (J i x)) (om M τ)) →
    ∃ (S₂ : Set (Pt m)) (M' τ₀ : ℝ), IsCompact S₂ ∧ S₂ ⊆ Ω ∧ 1 ≤ M' ∧ 0 < τ₀ ∧
      ∀ τ' η : ℝ, 0 < τ' → τ' < τ₀ → 0 < η → ∃ (g' : o → Pt m → Mat4) (J' : o → Pt m → Vec4),
        (∀ i, StageEst P L Ω L₀ S₁ S₂ M' τ' η (K M * √τ) (g i) (J i) (g' i) (J' i)) ∧
        ∀ i j, Same V (g' i) (g' j) (J' i) (J' j) := by
  obtain ⟨om, Kd, hKd, hom, D⟩ := decomposition_family P L
  obtain ⟨Kt, hKt, -, T⟩ := many_terms_family P hP
  have hKd0 : ∀ M, 0 < Kd M := fun M => by have := hKd.2 M; linarith
  have hKt0 : ∀ n M, 0 < Kt n M := fun n M => by have := (hKt n).2 M; linarith
  refine ⟨om, fun M => Kt 12 (Kd M) * Kd M, ⟨fun M M' h => ?_, fun M => ?_⟩, hom, ?_⟩
  · exact mul_le_mul ((hKt 12).1 (hKd.1 h)) (hKd.1 h) (hKd0 _).le (hKt0 _ _).le
  · exact one_le_mul_of_one_le_of_one_le ((hKt 12).2 _) (hKd.2 M)
  intro o _ Ω V₀ g J L₀ S₀ S₁ M τ hΩ hV₀ hVΩ hS hs hL₀ hS₀ hS₁ h01 h02 h03 hM hτ hsmall hnear
  have hsm : Kd M * √τ ≤ 1 := by
    refine le_trans ?_ hsmall
    have h1 : Kd M * √τ ≤ Kt 12 (Kd M) * (Kd M * √τ) :=
      le_mul_of_one_le_left (mul_nonneg (hKd0 M).le (Real.sqrt_nonneg _)) ((hKt 12).2 _)
    simpa only [mul_assoc] using h1
  obtain ⟨N, S₂, Md, τd, hS₂, hS₁₂, hS₂Ω, hMd, hτd, D⟩ := D Ω V₀ g J L₀ S₀ S₁ M τ hΩ hV₀ hVΩ hS hs hL₀ hS₀ hS₁ h01 h02
    h03 hM hτ hsm hnear
  have hMd0 : 0 < Md := by linarith
  have hdet : ∀ i, ∀ x ∈ Ω, (g i x).det ≠ 0 := fun i x hx => ((hS i).lorentz x hx).isUnit_det.ne_zero
  have htc := fun i => (contDiffOn_energy P hΩ (hS i).smooth_g (hdet i)).2
  have hI₀ : ∀ i, IsCompact (trT P (g i) '' S₂) := fun i =>
    hS₂.image_of_continuousOn ((htc i).continuousOn.mono hS₂Ω)
  have hI : ∀ i, trT P (g i) '' S₂ ⊆ L.I := by
    rintro i _ ⟨x, hx, rfl⟩; exact ((hS i).strict x (hS₂Ω hx)).mem
  obtain ⟨MJ, hMJ⟩ : ∃ MJ, MJ = Md + (Kt (12 + N) Md * (20 * Md ^ 3) + 1) := ⟨_, rfl⟩
  have hMJ1 : Md ≤ MJ := by
    have : 0 < Kt (12 + N) Md * (20 * Md ^ 3) := mul_pos (hKt0 _ _) (by positivity)
    linarith
  have hMJ2 : 1 ≤ MJ := hMd.trans hMJ1
  choose M'' η₂' hM'' hη₂' V using fun i => val_after L (hI₀ i) (hI i) hMJ2
  obtain ⟨M', hM', hMM⟩ := exists_upper M''
  obtain ⟨η₂, hη₂, hη₂''⟩ := exists_lower' η₂' hη₂'
  refine ⟨S₂, M', τd, hS₂, hS₂Ω, hM', hτd, fun τ' η hτ' hτ'd hη => ?_⟩
  obtain ⟨θ, f, C, hdec, hterm⟩ := D τ' hτ' hτ'd
  choose η₁' hη₁' V' using fun i => strict_after L (hI₀ i) (hI i) hMJ2 hτ' hη
  obtain ⟨η₁, hη₁, hη₁''⟩ := exists_lower' η₁' hη₁'
  have hw : ∀ i, ∀ x ∈ Ω, 0 < L.w (trT P (g i) x) := fun i x hx => L.w_pos ((hS i).strict x hx).mem
  have hn : ∀ i, ∀ x ∈ Ω, 0 < L.n (trT P (g i) x) := fun i x hx => L.n_pos _ ((hS i).strict x hx).mem
  have hbs : ∀ i, ContDiffOn ℝ ∞ (fun x => L.bfun τ' (trT P (g i) x)) Ω := fun i => by
    have hm : Set.MapsTo (trT P (g i)) Ω L.I := fun x hx => ((hS i).strict x hx).mem
    have h1 : ContDiffOn ℝ ∞ (fun x => L.w (trT P (g i) x)) Ω :=
      (L.smooth_ε.add L.smooth_p).comp (htc i) hm
    have h2 : ContDiffOn ℝ ∞ (fun x => L.n (trT P (g i) x)) Ω := L.smooth_n.comp (htc i) hm
    exact (h1.add contDiffOn_const).div (h2.pow 2) fun x hx => (pow_pos (hn i x hx) 2).ne'
  obtain ⟨e, he⟩ : ∃ e, e = min η (min η₁ (min η₂ 1)) := ⟨_, rfl⟩
  have e1 : e ≤ η := by rw [he]; exact min_le_left _ _
  have e2 : e ≤ η₁ := by rw [he]; exact (min_le_right _ _).trans (min_le_left _ _)
  have e3 : e ≤ η₂ := by rw [he]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : e ≤ 1 := by rw [he]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have e0 : 0 < e := by rw [he]; exact lt_min hη (lt_min hη₁ (lt_min hη₂ one_pos))
  obtain ⟨g', J', h1, h2⟩ := T (o := o) (Idx12 ⊕ Fin N) Md Ω S₂ V₀ g J (fun i x => L.bfun τ' (trT P (g i) x)) f C hMd hΩ
    hS₂ hS₂Ω hV₀ hVΩ (fun i => (hS i).smooth_g) (fun i => (hS i).smooth_J) hbs (fun i l => ((hdec i).1 l).1)
    (fun i l => ((hdec i).1 l).2.1) (fun i => (hS i).lorentz) (fun i l => ((hdec i).1 l).2.2)
    (fun i x hx => ((hdec i).2.2.2.1 x hx).2.1) hs
    (fun i j x hx => by simp only [((hs i j).energy P hV₀ hx).2]) hterm e e0
  exact ⟨g', J', fun i => master_core P hKt hKd hΩ (hS i) h01 h02 hS₂ hS₁₂ hS₂Ω hMd hτ' hη hMJ
    (fun g₁ g₂ J₂ t t' a1 a2 a3 a4 a5 a6 a7 a8 => val_mono (V i g₁ g₂ J₂ t t' a1 a2 a3 a4 a5 a6 a7 a8) (hM'' i) (hMM i))
    (hdec i) (V' i) e1 (e2.trans (hη₁'' i)) (e3.trans (hη₂'' i)) e4 (h1 i).1 (h1 i).2, h2⟩

end Loc
end Flexibility
