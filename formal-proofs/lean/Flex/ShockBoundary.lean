import Flex.ShockPrep
import Flex.BoundaryState

/-!
# The boundary step for the theorem on shocks, part 1

`class_compact`: near a compact set on which the pointwise conditions of a strict subsolution hold, the state is in the class
`Law.Cl` with one bound. The conservation of the current is not needed for this.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Shock

theorem class_compact {L : Law} {V Q : Set (Pt 4)} (hV : IsOpen V) (hQ : IsCompact Q) (hQV : Q ⊆ V) {g₀ : Pt 4 → Mat4}
    {J₀ : Pt 4 → Vec4} (hg : ContDiffOn ℝ ∞ g₀ V) (hJ : ContDiffOn ℝ ∞ J₀ V) (hl : ∀ x ∈ V, IsLorentzian (g₀ x))
    (hs : ∀ x ∈ V, L.StrictAt (g₀ x) (energy std g₀ x) (J₀ x)) :
    ∃ M W : ℝ, 1 ≤ M ∧ ∀ x ∈ Q, SCl std L M g₀ J₀ x ∧ L.w (trT std g₀ x) ≤ W := by
  have hd : ∀ x ∈ V, (g₀ x).det ≠ 0 := fun x hx => (hl x hx).isUnit_det.ne_zero
  obtain ⟨hE, ht⟩ := contDiffOn_energy std hV hg hd
  have hI : Set.MapsTo (trT std g₀) V L.I := fun x hx => (hs x hx).mem
  have hn : ContDiffOn ℝ ∞ (fun x => L.n (trT std g₀ x)) V := L.smooth_n.comp ht hI
  have hp : ContDiffOn ℝ ∞ (fun x => L.p (trT std g₀ x)) V := L.smooth_p.comp ht hI
  have hε : ContDiffOn ℝ ∞ (fun x => L.ε (trT std g₀ x)) V := L.smooth_ε.comp ht hI
  have hw : ContDiffOn ℝ ∞ (fun x => L.w (trT std g₀ x)) V := hε.add hp
  have hn0 : ∀ x ∈ V, L.n (trT std g₀ x) ^ 2 ≠ 0 := fun x hx => (pow_pos (L.n_pos _ (hI hx)) 2).ne'
  have hi := contDiffOn_inv hg hd
  have hκ : ContDiffOn ℝ ∞ (fun x => L.κ (trT std g₀ x)) V := hw.div (hn.pow 2) hn0
  have hA : ContDiffOn ℝ ∞ (stA std L g₀ J₀) V := (hE.sub (hp.smul hi)).sub (hκ.smul (contDiffOn_dyad hJ))
  have hcl : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Pt 4 → E}, ContDiffOn ℝ ∞ f V →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Q, ‖f x‖ ≤ B := fun hf => by
    obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn (hf.continuousOn.mono hQV)
    exact ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩
  obtain ⟨B₁, b1, h1⟩ := hcl hg
  obtain ⟨B₂, b2, h2⟩ := hcl hi
  obtain ⟨B₃, b3, h3⟩ := hcl hJ
  obtain ⟨B₄, b4, h4⟩ := hcl hA
  obtain ⟨B₅, b5, h5⟩ := hcl hw
  obtain ⟨n₀, n0, h6⟩ := exists_pos_lower hQ (hn.continuousOn.mono hQV) fun x hx => L.n_pos _ (hI (hQV hx))
  obtain ⟨a₀, a0, h7⟩ := exists_pos_lower hQ ((contDiffOn_gtr hg hA).continuousOn.mono hQV) fun x hx =>
    (trace_stress_pos_iff L (hl x (hQV hx)) (hs x (hQV hx)).timelike (hs x (hQV hx)).mem).2 (hs x (hQV hx)).flow
  have k3 : 0 ≤ B₃ / n₀ := by positivity
  have k4 : 0 ≤ B₄ / a₀ := by positivity
  set M := 1 + B₁ + B₂ + B₃ / n₀ + B₄ / a₀ with hM
  refine ⟨M, B₅, by linarith, fun x hx => ⟨⟨?_, ?_, fun a => ?_, fun a b => ?_⟩, (le_abs_self _).trans (h5 x hx)⟩⟩
  · exact ((mLe_iff b1).2 (h1 x hx)).mono (by linarith)
  · exact ((mLe_iff b2).2 (h2 x hx)).mono (by linarith)
  · have e1 : n₀ ≤ L.n (gtr (g₀ x) (energy std g₀ x)) := h6 x hx
    calc |J₀ x a| ≤ B₃ := (norm_le_pi_norm (J₀ x) a).trans (h3 x hx)
      _ = B₃ / n₀ * n₀ := by field_simp
      _ ≤ M * L.n (gtr (g₀ x) (energy std g₀ x)) := mul_le_mul (by linarith) e1 n0.le (by linarith)
  · have e1 : a₀ ≤ gtr (g₀ x) (stA std L g₀ J₀ x) := h7 x hx
    calc |stA std L g₀ J₀ x a b| ≤ B₄ := (mLe_iff b4).2 (h4 x hx) a b
      _ = B₄ / a₀ * a₀ := by field_simp
      _ ≤ M * gtr (g₀ x) (stA std L g₀ J₀ x) := mul_le_mul (by linarith) e1 a0.le (by linarith)

end Shock
end Flexibility
