import Flex.Decomp

/-!
# Locality of one stage, part 3: the decomposition near a fluid (G3) as a function of the values

`near_decomp_form` is `near_decomp` with the information that the vectors and the coefficients at `x` are fixed
functions of `g(x)`, `T(x)`, `J(x)`. The proof is that of `near_decomp`.
-/

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology
noncomputable section
namespace Flexibility
namespace Loc

/-- **G3 with functions of the values.** -/
theorem near_decomp_form (L : Law) : ∃ (om : ℝ → ℝ → ℝ) (K : ℝ → ℝ) (F : Mat4 → Mat4 → Vec4 → Idx12 → Vec4)
    (Q : ℝ → ℝ → Mat4 → Mat4 → Vec4 → Idx12 → ℝ), IsConst K ∧ (∀ M τ, 1 ≤ M → 0 < τ → 0 < om M τ) ∧
    ∀ (m : ℕ) (U : Set (Pt m)) (g T : Pt m → Mat4) (J : Pt m → Vec4) (M τ τ' : ℝ), IsOpen U →
    ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ T U → ContDiffOn ℝ ∞ J U →
    (∀ x ∈ U, IsLorentzian (g x) ∧ ip (g x) (J x) (J x) < 0 ∧ (T x).IsSymm) → 1 ≤ M → 0 < τ → K M * √τ ≤ 1 →
    (∀ x ∈ U, L.Val M (g x) (J x) (gtr (g x) (T x)) ∧ MLe (L.resid τ (g x) (T x) (J x)) (om M τ)) →
    0 < τ' → τ' ≤ τ / 2 →
    (∀ l, ContDiffOn ℝ ∞ (fun x => F (g x) (T x) (J x) l) U ∧ ContDiffOn ℝ ∞ (fun x => Q τ τ' (g x) (T x) (J x) l) U) ∧
      ∀ x ∈ U, L.resid τ' (g x) (T x) (J x)
          = L.bfun τ' (gtr (g x) (T x)) • ∑ l, Q τ τ' (g x) (T x) (J x) l • dyad (F (g x) (T x) (J x) l) ∧
        ∀ l, 0 ≤ Q τ τ' (g x) (T x) (J x) l ∧ VLe (F (g x) (T x) (J x) l) (K M) ∧
          (K M)⁻¹ ≤ ip (g x) (F (g x) (T x) (J x) l) (F (g x) (T x) (J x) l) ∧
          |ip (g x) (J x) (F (g x) (T x) (J x) l)| + √(Q τ τ' (g x) (T x) (J x) l) ≤ K M * √τ := by
  obtain ⟨e, he⟩ := exists_frame
  refine ⟨fun M τ => τ ^ 3 / (16384 * M ^ 8), fun M => 8 * (max M 1) ^ 2,
    fun g T J l => G3_f L g T J (fun i => e i (g, J)) l, fun τ τ' g T J l => G3_C L τ τ' g T J (fun i => e i (g, J)) l,
    ⟨fun M M' h => ?_, fun M => ?_⟩,
    fun M τ hM hτ => ?_, ?_⟩
  · have h1 := max_le_max_right (1:ℝ) h
    show 8 * (max M 1) ^ 2 ≤ 8 * (max M' 1) ^ 2
    gcongr
  · have h1 : (1:ℝ) ≤ (max M 1) ^ 2 := one_le_pow₀ (le_max_right _ _)
    show 1 ≤ 8 * (max M 1) ^ 2
    linarith
  · have : 0 < M := by linarith
    show 0 < τ ^ 3 / (16384 * M ^ 8)
    positivity
  intro m U g T J M τ τ' _ hg hT hJ hx hM hτ hsm hv hτ' hττ
  simp only [max_eq_left hM] at hsm hv ⊢
  have hfr := fun x hxU => he (g x) (J x) (hx x hxU).1 (hx x hxU).2.1
  have hpt := fun x hxU => G3_point L (hx x hxU).1 (hx x hxU).2.1 (hx x hxU).2.2 (hfr x hxU).2.1 (hfr x hxU).2.2
    hM hτ hsm (hv x hxU).1 (hv x hxU).2 hτ' hττ
  have hes : ∀ i, ContDiffOn ℝ ∞ (fun x => e i (g x, J x)) U := fun i x hxU =>
    ((hfr x hxU).1 i).comp_contDiffWithinAt x ((hg x hxU).prodMk (hJ x hxU))
  exact ⟨fun l => G3_smooth L hg hT hJ hes (fun x hxU => (hx x hxU).1) (fun x hxU => (hx x hxU).2.1)
      (fun x hxU => (hv x hxU).1.mem) (fun x hxU => (hpt x hxU).1) hτ' l,
    fun x hxU => (hpt x hxU).2⟩


end Loc
end Flexibility
