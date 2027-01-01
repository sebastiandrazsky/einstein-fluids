import Flex.BoundaryEnergy

/-!
# Boundary step, part 6: the stationary case

`boundary_step_stationary`: if the data depend on `y = (x¹, x², x³)` only, the glued solution on `ℝ × Ω` can be chosen independent of
`x⁰`. The field `∂_0` need not be timelike.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

lemma proj_norm (x y : Pt 4) : ‖proj x - proj y‖ ≤ ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  exact norm_le_pi_norm (x - y) i.succ

lemma sCl_lift {L : Law} {M : ℝ} {g : Pt 3 → Mat4} {J : Pt 3 → Vec4} {x : Pt 4} :
    SCl std L M (fun x => g (proj x)) (fun x => J (proj x)) x ↔ SCl statP L M g J (proj x) := by
  unfold SCl; rw [energy_lift]

lemma boundedBy_lift {L : Law} {K : ℝ → ℝ} {g₀ g : Pt 3 → Mat4} {J₀ u : Pt 3 → Vec4} {x : Pt 4}
    (h : BoundedBy statP L K g₀ J₀ g u (proj x)) :
    BoundedBy std L K (fun x => g₀ (proj x)) (fun x => J₀ (proj x)) (fun x => g (proj x)) (fun x => u (proj x)) x := by
  intro M hM hc
  obtain ⟨h1, h2, h3⟩ := h M hM (sCl_lift.1 hc)
  have hp : ∀ (g : Pt 3 → Mat4) c d a b, pd std c (pd std d fun y => g (proj y) a b) x
      = pd statP c (pd statP d fun y => g y a b) (proj x) := fun g c d a b => by
    have e1 : pd std d (fun y => g (proj y) a b) = fun y => pd statP d (fun y => g y a b) (proj y) :=
      funext fun y => pd_lift d (fun z => g z a b) y
    rw [e1]; exact pd_lift c (pd statP d fun y => g y a b) x
  rw [trT_lift]
  refine ⟨fun c d a b => ?_, h2, ?_⟩
  · rw [hp, hp]; exact h1 c d a b
  · have e2 : current std L (fun x => g (proj x)) (fun x => u (proj x)) x = current statP L g u (proj x) := by
      simp only [current, trT_lift]
    rw [e2]; exact h3

/-- `C^{1,1}` functions of `y` are `C^{1,1}` functions of `x`. -/
lemma c11_lift {M : Set (Pt 3)} (hM : IsOpen M) {f : Pt 3 → ℝ} (h : C11On f M) :
    C11On (fun x => f (proj x)) (proj ⁻¹' M) := by
  have hd : ∀ x ∈ proj ⁻¹' M, HasFDerivAt (fun x => f (proj x)) ((fderiv ℝ f (proj x)).comp projL) x := fun x hx =>
    HasFDerivAt.comp (g := f) (f := fun y => proj y) x
      ((h.diff _ hx).differentiableAt (hM.mem_nhds hx)).hasFDerivAt projL.hasFDerivAt
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, fun x hx => ?_⟩
  obtain ⟨K, t, ht, h1⟩ := h.lip hx
  rw [hM.nhdsWithin_eq hx] at ht
  refine ⟨K * ‖projL‖₊, proj ⁻¹' t ∩ proj ⁻¹' M, mem_nhdsWithin_of_mem_nhds (inter_mem
    (S4_continuous_proj.continuousAt.preimage_mem_nhds ht) ((hM.preimage S4_continuous_proj).mem_nhds hx)),
    LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  rw [(hd y hy.2).fderiv, (hd z hz.2).fderiv, dist_eq_norm, ← ContinuousLinearMap.sub_comp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h2 := h1.dist_le_mul _ hy.1 _ hz.1
  rw [dist_eq_norm, dist_eq_norm] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left (proj_norm y z) K.coe_nonneg)
  rw [dist_eq_norm]
  push_cast
  calc _ ≤ K * ‖y - z‖ * ‖projL‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ = _ := by ring

/-- **The boundary step in the stationary case.** `M ⊆ ℝ³` is open, `Ω ⊆ M` is open; `g₀, J₀, j₀, η` are functions of `y ∈ ℝ³`. On
`ℝ × M ⊆ ℝ⁴` the hypotheses of `boundary_step` hold. Then there is a solution as in `boundary_step` that does not depend on `x⁰`. -/
theorem boundary_step_stationary : ∃ K : ℝ → ℝ, IsConst K ∧ ∀ (L : Law) (M Ω : Set (Pt 3)) (g₀ : Pt 3 → Mat4)
    (J₀ j₀ : Pt 3 → Vec4) (η : Pt 3 → ℝ), IsOpen M → IsOpen Ω → Ω ⊆ M →
    StrictSub std L (proj ⁻¹' Ω) (fun x => g₀ (proj x)) (fun x => J₀ (proj x)) →
    (∀ a b, C11On (fun y => g₀ y a b) M) → (∀ y ∈ M, IsLorentzian (g₀ y)) →
    WeakDivFree std (proj ⁻¹' M) (fun x => j₀ (proj x)) → (∀ y ∈ Ω, ∀ a, j₀ y a = dens g₀ J₀ y a) →
    EdgeBound std L (proj ⁻¹' M) (proj ⁻¹' Ω) (fun x => g₀ (proj x)) (fun x => J₀ (proj x)) →
    ContinuousOn η Ω → (∀ y ∈ Ω, 0 < η y) →
    ∃ (g : Pt 3 → Mat4) (u : Pt 3 → Vec4) (B : Pt 3 → Mat4),
      Filled std L (proj ⁻¹' M) (proj ⁻¹' Ω) (fun x => g₀ (proj x)) (fun x => j₀ (proj x)) (fun x => η (proj x))
        (fun x => g (proj x)) (fun x => u (proj x)) (fun x => B (proj x)) ∧
      (∀ x ∈ proj ⁻¹' Ω, BoundedBy std L K (fun x => g₀ (proj x)) (fun x => J₀ (proj x)) (fun x => g (proj x))
        (fun x => u (proj x)) x) ∧
      Future (proj ⁻¹' Ω) (fun x => g₀ (proj x)) (fun x => J₀ (proj x)) (fun x => g (proj x)) (fun x => u (proj x)) ∧
      (ContDiffOn ℝ 2 g₀ M → (∀ x ∈ proj ⁻¹' M, x ∉ proj ⁻¹' Ω →
          Tendsto (fun y => L.w (trT std (fun x => g₀ (proj x)) y)) (𝓝[proj ⁻¹' Ω] x) (𝓝 0)) →
        ContDiffOn ℝ 2 (fun x => g (proj x)) (proj ⁻¹' M)) := by
  obtain ⟨K, hK, hmain⟩ := flexibility_bounded statP dirs_statP
  refine ⟨K, hK, ?_⟩
  intro L M Ω g₀ J₀ j₀ η hM hΩ hΩM h hg₀ hlor hj₀ hjJ hE hη hη0
  have hs := strictSub_of_lift h
  obtain ⟨η₁, o1, o2, o3⟩ := orientation_of_close statP hΩ hs hη hη0
  obtain ⟨η', e1, e2, e3⟩ := exists_bdry_radius hΩ o1 fun x hx => (o2 x hx).1
  obtain ⟨g', u, B', hC, hB⟩ := hmain L Ω g₀ J₀ η' hΩ hs e1 fun x hx => (e2 x hx).1
  have hF := o3 g' u B' (hC.mono fun x hx => (e2 x hx).2)
  have key := filled_of_solution std dirs_std hK (M := proj ⁻¹' M) (Ω := proj ⁻¹' Ω) (g₀ := fun x => g₀ (proj x))
    (J₀ := fun x => J₀ (proj x)) (j₀ := fun x => j₀ (proj x)) (η := fun x => η (proj x)) (η' := fun x => η' (proj x))
    (hM.preimage S4_continuous_proj) (hΩ.preimage S4_continuous_proj) (Set.preimage_mono hΩM) h
    (fun a b => c11_lift hM (hg₀ a b)) (fun x hx => hlor _ hx) hj₀ (fun x hx a => hjJ _ hx a) hE
    (fun x hx => ⟨(e2 _ hx).1, (e2 _ hx).2.trans (o2 _ hx).2⟩)
    (fun x hx y hy => (e3 _ hx (proj y) hy).trans (pow_le_pow_left₀ (norm_nonneg _) (proj_norm x y) 2))
    (conclusion_lift hΩ hs hC) (fun x hx => boundedBy_lift (hB _ hx))
  have eg : glueMet (proj ⁻¹' Ω) (fun x => g₀ (proj x)) (fun x => g' (proj x)) = fun x => glueMet Ω g₀ g' (proj x) := rfl
  have eB : (proj ⁻¹' Ω).indicator (fun x => B' (proj x)) = fun x => Ω.indicator B' (proj x) := rfl
  rw [eg, eB] at key
  refine ⟨glueMet Ω g₀ g', u, Ω.indicator B', key.1, key.2.1, fun x hx => ?_, fun h1 h2 => ?_⟩
  · show ip (glueMet Ω g₀ g' (proj x)) (J₀ (proj x)) (J₀ (proj x)) < 0 ∧ ip (glueMet Ω g₀ g' (proj x)) (u (proj x)) (J₀ (proj x)) < 0 ∧
      ip (g₀ (proj x)) (u (proj x)) (J₀ (proj x)) < 0
    rw [show glueMet Ω g₀ g' (proj x) = g' (proj x) from glueMet_in (Ω := Ω) hx]; exact hF _ hx
  · exact key.2.2 (h1.comp projL.contDiff.contDiffOn fun x hx => hx) h2

end Flexibility
