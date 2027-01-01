import Flex.Oriented
import Flex.Closure

/-!
# The solutions of Theorem A converge in the sense of Theorem C, direction of time included
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise ENNReal
noncomputable section
set_option autoImplicit false
namespace Flexibility
namespace Closure

section Oriented
variable {m : ℕ} {P : Fin 4 → Pt m} {L : Law} {Ω : Set (Pt m)}
/-- A strict subsolution is a limit of exact solutions with continuous velocities in the time cone of `J`; the currents converge
as distributions. -/
theorem isLimitT_oriented (hP : Dirs P) (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J : Pt m → Vec4}
    (h : StrictSub P L Ω g J) :
    ∃ (gs : ℕ → Pt m → Mat4) (us : ℕ → Pt m → Vec4), Conv P L Ω gs us g ∧ (∀ n, ContinuousOn (us n) Ω) ∧
      (∀ n, ∀ x ∈ Ω, ip (gs n x) (J x) (J x) < 0 ∧ ip (gs n x) (us n x) (J x) < 0) ∧
      ∀ φ, IsTest Ω φ → ∀ a, Tendsto (fun n => ∫ x, current P L (gs n) (us n) x a * φ x) atTop (𝓝 (∫ x, J x a * φ x)) := by
  choose gs us B hC using fun n : ℕ => flexibility_oriented P hP L hΩ h (η := fun _ => 1 / ((n : ℝ) + 1)) continuousOn_const
    fun _ _ => by positivity
  have hlim : C1Lim P Ω gs g := fun a b => ⟨tlu_of_le fun n x hx => (hC n).1.close_g x hx a b,
    fun c => tlu_of_le fun n x hx => (hC n).1.close_dg x hx c a b⟩
  have htr : TendstoLocallyUniformlyOn (fun n => trT P (gs n)) (trT P g) atTop Ω :=
    tlu_of_le fun n x hx => (hC n).1.close_t x hx
  have hC2 : ContDiffOn ℝ 2 g Ω := h.smooth_g.of_le (by norm_cast)
  have H : Conv P L Ω gs us g :=
    ⟨fun n => Conclusion.isFluid (hC n).1, hC2, h.lorentz, hlim, htr, fun x hx => (h.strict x hx).mem⟩
  refine ⟨gs, us, H, fun n => (hC n).1.velocity_cont, fun n x hx => ⟨((hC n).2 x hx).1, ((hC n).2 x hx).2.1⟩, fun φ hφ a => ?_⟩
  have hn := H.lu hΩ L.smooth_n.continuousOn
  have hsq := lu_sqrtDet (H.entry hΩ)
  have hcJ : ∀ n, ContinuousOn (fun x => current P L (gs n) (us n) x a) Ω := fun n =>
    (hn.cont n).mul (continuousOn_pi.1 (hC n).1.velocity_cont a)
  have hcd : ContinuousOn (fun x => dens g J x a) Ω := hsq.cont'.mul (continuousOn_pi.1 h.smooth_J.continuousOn a)
  -- the densities converge
  have h1 : D0 Ω (fun n x => dens (gs n) (current P L (gs n) (us n)) x a) (fun x => dens g J x a) := by
    refine ((H.dom hΩ a).mul_lu hΩ hsq).of_dom (fun n => LI.of_cont ((hsq.cont n).mul (hcJ n))) (LI.of_cont hcd)
      (fun n x hx => ?_) fun φ hφ => ?_
    · rw [dens, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (H.dom_le a n hx) (Real.sqrt_nonneg _)
    · have hB : ∀ b, LU Ω (fun n x => B n x a b) (fun _ => 0) := fun b =>
        LU.of_tlu (fun n => (contDiffOn_entry (contDiffOn_zero.2 (hC n).1.potential_cont) a b).continuousOn)
          continuousOn_const (tlu_of_le fun n x hx => by rw [sub_zero]; exact (hC n).1.potential_small x hx a b)
      have h2 : Tendsto (fun n => ∫ x, ∑ b, B n x a b * pd P b φ x) atTop (𝓝 0) := by
        have h3 : ∀ n, ∫ x, ∑ b, B n x a b * pd P b φ x = ∑ b, ∫ x, B n x a b * pd P b φ x := fun n =>
          integral_finsetSum _ fun b _ => int_mul hΩ ((hB b).cont n) (test_pd P hφ b).1 (test_pd P hφ b).2.1
            (test_pd P hφ b).2.2
        simp only [h3]
        have h4 := tendsto_finsetSum Finset.univ fun b _ =>
          (hB b).test hΩ (test_pd P hφ b).1 (test_pd P hφ b).2.1 (test_pd P hφ b).2.2
        simpa using h4
      have h5 : ∀ n, ∫ x, dens (gs n) (current P L (gs n) (us n)) x a * φ x
          = (∫ x, dens g J x a * φ x) - ∫ x, ∑ b, B n x a b * pd P b φ x := fun n => by
        have h6 := (hC n).1.potential_eq φ hφ a
        have h7 : ∫ x, (dens (gs n) (current P L (gs n) (us n)) x a - dens g J x a) * φ x
            = (∫ x, dens (gs n) (current P L (gs n) (us n)) x a * φ x) - ∫ x, dens g J x a * φ x := by
          rw [← integral_sub (int_mul hΩ (F := fun x => dens (gs n) (current P L (gs n) (us n)) x a)
              ((hsq.cont n).mul (hcJ n)) hφ.1.continuous hφ.2.1 hφ.2.2)
            (int_mul hΩ hcd hφ.1.continuous hφ.2.1 hφ.2.2)]
          exact integral_congr_ae (Eventually.of_forall fun x => by simp only [dens]; ring)
        rw [h7] at h6; linarith
      simp only [h5]
      simpa using (tendsto_const_nhds (x := ∫ x, dens g J x a * φ x)).sub h2
  -- division by `√|det g_n|`
  have hpos : ∀ {M : Mat4}, M.det ≠ 0 → √|M.det| ≠ 0 := fun hd => (Real.sqrt_pos.2 (abs_pos.2 hd)).ne'
  have hinv : LU Ω (fun n x => (√|(gs n x).det|)⁻¹) (fun x => (√|(g x).det|)⁻¹) :=
    ⟨fun n => (hsq.cont n).inv₀ fun x hx => hpos (H.det n x hx), hsq.cont'.inv₀ fun x hx => hpos (H.det' x hx),
      fun x hx => (hsq.lim x hx).inv₀ (hpos (H.det' x hx))⟩
  refine ((h1.mul_lu hΩ hinv).congr (fun n x hx => ?_) fun x hx => ?_).lim φ hφ
  · rw [dens, inv_mul_cancel_left₀ (hpos (H.det n x hx))]
  · rw [dens, inv_mul_cancel_left₀ (hpos (H.det' x hx))]

/-- **A strict subsolution is a limit of exact solutions in the sense of Theorem C**, for every law, with all hypotheses of
`theoremA4` (take `θ = J`): exact solutions `(g_n, u_n)` with continuous `u_n` in the time cone of `J`, `g_n → g` in `C¹_loc`,
`t_n → t` locally uniformly and `n(t_n) u_n → J` weakly in `L²_loc`. -/
theorem weakL2_oriented (hP : Dirs P) (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J : Pt m → Vec4} (h : StrictSub P L Ω g J) :
    ∃ (gs : ℕ → Pt m → Mat4) (us : ℕ → Pt m → Vec4), Conv P L Ω gs us g ∧ (∀ n, ContinuousOn (us n) Ω) ∧
      (∀ n, ∀ x ∈ Ω, ip (gs n x) (J x) (J x) < 0 ∧ ip (gs n x) (us n x) (J x) < 0) ∧
      ∀ a, WeakL2loc Ω (fun n x => current P L (gs n) (us n) x a) (fun x => J x a) := by
  obtain ⟨gs, us, H, h1, h2, h4⟩ := isLimitT_oriented hP hΩ h
  exact ⟨gs, us, H, h1, h2,
    weakL2_of_limit hΩ H (fun n => ((h1 n).aestronglyMeasurable hΩ.measurableSet).aemeasurable) h.smooth_J.continuousOn h4⟩
end Oriented
end Closure
end Flexibility
