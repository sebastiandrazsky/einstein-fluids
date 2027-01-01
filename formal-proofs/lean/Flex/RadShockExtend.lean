import Flex.RadShockMain
import Flex.BoundaryMollify

/-!
# Radiation solutions on the union of two open sets

`RadSolution.union`: a triple `(g, p, u)` that is a radiation solution on the open sets `A` and `B` is one on `A ∪ B`. For the entropy
inequality a test function is divided into two. `RadSolution.extend`: a solution on `M'` that is equal to the given solution on `M`
outside an open set `O` is a solution on `M` without the closed set `closure O \ M'`. `RadSolution.of_local`: being a radiation solution is a local property.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
open Exact Shock Loc

/-- Nonnegative divergence is a local property. -/
theorem weakDiv_union {A B : Set (Pt 4)} (hA : IsOpen A) (hB : IsOpen B) {w : Pt 4 → Pt 4} (h1 : WeakDivNonneg A w)
    (h2 : WeakDivNonneg B w) : WeakDivNonneg (A ∪ B) w := by
  refine ⟨fun x hx => ?_, fun φ hφ hφ0 => ?_⟩
  · rcases hx with hx | hx
    · obtain ⟨s, hs, hi⟩ := h1.locInt x hx
      rw [hA.nhdsWithin_eq hx] at hs
      exact ⟨s, mem_nhdsWithin_of_mem_nhds hs, hi⟩
    · obtain ⟨s, hs, hi⟩ := h2.locInt x hx
      rw [hB.nhdsWithin_eq hx] at hs
      exact ⟨s, mem_nhdsWithin_of_mem_nhds hs, hi⟩
  · obtain ⟨K₁, K₂, c1, c2, s1, s2, hK⟩ := hφ.2.1.isCompact.binary_compact_cover hA hB hφ.2.2
    obtain ⟨θ, t1, t2, t3, t4, V, hV, hKV, t5⟩ := exists_cutoff c1 hA s1
    have k1 : IsTest A fun x => θ x * φ x :=
      ⟨t1.mul hφ.1, hφ.2.1.mul_left, (tsupport_mul_subset_left (f := θ) (g := φ)).trans t4⟩
    have k2 : IsTest B fun x => (1 - θ x) * φ x := by
      refine ⟨(contDiff_const.sub t1).mul hφ.1, hφ.2.1.mul_left, fun x hx => s2 ?_⟩
      have e1 : x ∈ tsupport φ := tsupport_mul_subset_right (f := fun x => 1 - θ x) (g := φ) hx
      have e2 : x ∉ V := fun hxV => by
        refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hx
        filter_upwards [hV.mem_nhds hxV] with y hy
        show (1 - θ y) * φ y = 0
        rw [t5 y hy, sub_self, zero_mul]
      rw [hK] at e1
      exact e1.resolve_left fun h => e2 (hKV h)
    have l1 := h1.le _ k1 fun x => mul_nonneg (t2 x).1 (hφ0 x)
    have l2 := h2.le _ k2 fun x => mul_nonneg (sub_nonneg.2 (t2 x).2) (hφ0 x)
    have hd : ∀ x, fderiv ℝ φ x (w x) = fderiv ℝ (fun x => θ x * φ x) x (w x) + fderiv ℝ (fun x => (1 - θ x) * φ x) x (w x) :=
      fun x => by
      have d1 : DifferentiableAt ℝ (fun x => θ x * φ x) x := (k1.1.differentiable (by simp)).differentiableAt
      have d2 : DifferentiableAt ℝ (fun x => (1 - θ x) * φ x) x := (k2.1.differentiable (by simp)).differentiableAt
      rw [← _root_.add_apply, ← fderiv_fun_add d1 d2]
      congr 2
      ext y; ring
    -- integrability
    have hint : ∀ {C : Set (Pt 4)} {ψ : Pt 4 → ℝ}, WeakDivNonneg C w → IsTest C ψ → Integrable fun x => fderiv ℝ ψ x (w x) :=
      fun {C ψ} hC hψ => by
      have i1 : IntegrableOn w (tsupport ψ) := hC.locInt.integrableOn_compact_subset hψ.2.2 hψ.2.1
      have cψ : Continuous (fderiv ℝ ψ) := hψ.1.continuous_fderiv (by simp)
      obtain ⟨D, hD⟩ := hψ.2.1.isCompact.exists_bound_of_continuousOn cψ.continuousOn
      have i2 : IntegrableOn (fun x => fderiv ℝ ψ x (w x)) (tsupport ψ) := by
        refine (i1.norm.const_mul D).mono' ?_ ?_
        · exact (ContinuousLinearMap.apply ℝ ℝ).flip.aestronglyMeasurable_comp₂ cψ.aestronglyMeasurable i1.aestronglyMeasurable
        · refine (ae_restrict_iff' (isClosed_tsupport ψ).measurableSet).2 (Eventually.of_forall fun x hx => ?_)
          exact ((fderiv ℝ ψ x).le_opNorm (w x)).trans (mul_le_mul_of_nonneg_right (hD x hx) (norm_nonneg _))
      refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 i2
      by_contra hcon
      exact hx (by show fderiv ℝ ψ x (w x) = 0; rw [fderiv_of_notMem_tsupport ℝ hcon]; simp)
    simp only [hd]
    rw [integral_add (hint h1 k1) (hint h2 k2)]
    linarith

/-- **A radiation solution on `A` and on `B` is one on `A ∪ B`.** -/
theorem RadSolution.union {Λ : ℝ} {A B : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} (hA : IsOpen A)
    (hB : IsOpen B) (h1 : RadSolution Λ A g p u) (h2 : RadSolution Λ B g p u) : RadSolution Λ (A ∪ B) g p u where
  c11 a b := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases hx with hx | hx
      · exact (((h1.c11 a b).diff x hx).differentiableAt (hA.mem_nhds hx)).differentiableWithinAt
      · exact (((h2.c11 a b).diff x hx).differentiableAt (hB.mem_nhds hx)).differentiableWithinAt
    · rcases hx with hx | hx
      · obtain ⟨K, s, hs, hL⟩ := (h1.c11 a b).lip hx
        rw [hA.nhdsWithin_eq hx] at hs
        exact ⟨K, s, mem_nhdsWithin_of_mem_nhds hs, hL⟩
      · obtain ⟨K, s, hs, hL⟩ := (h2.c11 a b).lip hx
        rw [hB.nhdsWithin_eq hx] at hs
        exact ⟨K, s, mem_nhdsWithin_of_mem_nhds hs, hL⟩
  lorentz x hx := hx.elim (h1.lorentz x) (h2.lorentz x)
  unit x hx := hx.elim (h1.unit x) (h2.unit x)
  nonneg x hx := hx.elim (h1.nonneg x) (h2.nonneg x)
  meas_p := aestronglyMeasurable_union_iff.2 ⟨h1.meas_p, h2.meas_p⟩
  meas_u := aestronglyMeasurable_union_iff.2 ⟨h1.meas_u, h2.meas_u⟩
  bdd x hx := by
    have key : ∀ {C : Set (Pt 4)}, IsOpen C → x ∈ C → (∃ K : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ C → p y ≤ K ∧ ‖u y‖ ≤ K) →
        ∃ K : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ A ∪ B → p y ≤ K ∧ ‖u y‖ ≤ K := fun {C} hC hxC h => by
      obtain ⟨K, r, hr, h⟩ := h
      obtain ⟨s, hs, hsC⟩ := Metric.isOpen_iff.1 hC x hxC
      exact ⟨K, min r s, lt_min hr hs, fun y hy _ => h y (Metric.ball_subset_ball (min_le_left _ _) hy)
        (hsC (Metric.ball_subset_ball (min_le_right _ _) hy))⟩
    exact hx.elim (fun hx => key hA hx (h1.bdd x hx)) fun hx => key hB hx (h2.bdd x hx)
  einstein_eq := by
    filter_upwards [h1.einstein_eq, h2.einstein_eq] with x k1 k2 hx using hx.elim k1 k2
  entropy φ hφ hφ0 := by
    have h3 := (weakDiv_union hA hB (h1.weakDiv hA) (h2.weakDiv hB)).le φ hφ hφ0
    simpa only [Shock.fderiv_eq_sum_pd] using h3

/-- **Extension.** `(g', p', u')` is a radiation solution on `M'` and equal to the solution `(g, p, u)` on `M` outside `O`. Then it is a
solution on `M` without the set `closure O \ M'`. -/
theorem RadSolution.extend {Λ : ℝ} {M M' O : Set (Pt 4)} {g g' : Pt 4 → Mat4} {p p' : Pt 4 → ℝ} {u u' : Pt 4 → Vec4} (hM : IsOpen M)
    (hM' : IsOpen M') (h : RadSolution Λ M g p u) (h' : RadSolution Λ M' g' p' u')
    (he : ∀ x, x ∉ O → g' x = g x ∧ p' x = p x ∧ u' x = u x) : RadSolution Λ (M \ (closure O \ M')) g' p' u' := by
  have hB : IsOpen (M \ closure O) := hM.sdiff isClosed_closure
  have h2 : RadSolution Λ (M \ closure O) g' p' u' :=
    (h.mono Set.sdiff_subset).congr hB fun x hx => he x fun hxO => hx.2 (subset_closure hxO)
  refine (h'.union hM' hB h2).mono fun x hx => ?_
  by_cases hxM' : x ∈ M'
  · exact Or.inl hxM'
  · exact Or.inr ⟨hx.1, fun hxO => hx.2 ⟨hxO, hxM'⟩⟩

/-! ## Locality -/

/-- The conditions are empty on the empty set. -/
lemma RadSolution.empty {Λ : ℝ} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} : RadSolution Λ ∅ g p u where
  c11 a b := ⟨differentiableOn_empty, fun x hx => hx.elim⟩
  lorentz x hx := hx.elim
  unit x hx := hx.elim
  nonneg x hx := hx.elim
  meas_p := by rw [Measure.restrict_empty]; exact aestronglyMeasurable_zero_measure _
  meas_u := by rw [Measure.restrict_empty]; exact aestronglyMeasurable_zero_measure _
  bdd x hx := hx.elim
  einstein_eq := Eventually.of_forall fun x hx => hx.elim
  entropy φ hφ _ := by
    have h1 : ∀ x a, pd std a φ x = 0 := fun x a => pd_eq_zero_of_notMem std (fun h => (hφ.2.2 h).elim) a
    simp [h1]

/-- **Being a radiation solution is a local property.** -/
theorem RadSolution.of_local {Λ : ℝ} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4}
    (h : ∀ x ∈ M, ∃ V, IsOpen V ∧ x ∈ V ∧ RadSolution Λ V g p u) : RadSolution Λ M g p u := by
  choose! V hV hxV hS using h
  -- compact subsets
  have hcomp : ∀ K, IsCompact K → K ⊆ M → ∃ A, IsOpen A ∧ K ⊆ A ∧ RadSolution Λ A g p u := fun K hK hKM => by
    refine hK.induction_on (p := fun K => ∃ A, IsOpen A ∧ K ⊆ A ∧ RadSolution Λ A g p u) ⟨∅, isOpen_empty, subset_rfl, .empty⟩
      (fun s t hst ⟨A, h1, h2, h3⟩ => ⟨A, h1, hst.trans h2, h3⟩)
      (fun s t ⟨A, h1, h2, h3⟩ ⟨B, k1, k2, k3⟩ => ⟨A ∪ B, h1.union k1, Set.union_subset_union h2 k2, h3.union h1 k1 k3⟩)
      fun x hx => ⟨V x, mem_nhdsWithin_of_mem_nhds ((hV x (hKM hx)).mem_nhds (hxV x (hKM hx))), V x, hV x (hKM hx), subset_rfl,
        hS x (hKM hx)⟩
  -- countably many of the sets are enough
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : M => V x) fun x => hV x x.2
  have : Countable T := hT.to_subtype
  have hcov : M ⊆ ⋃ i : T, V i.1 := fun x hx => by
    have h1 : x ∈ ⋃ i ∈ T, V (i : M) := by rw [hTU]; exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxV x hx⟩
    obtain ⟨i, hi, h2⟩ := Set.mem_iUnion₂.1 h1
    exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, h2⟩
  refine ⟨fun a b => ⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx => (hS x hx).lorentz x (hxV x hx), fun x hx => (hS x hx).unit x (hxV x hx),
    fun x hx => (hS x hx).nonneg x (hxV x hx), ?_, ?_, fun x hx => ?_, ?_, fun φ hφ hφ0 => ?_⟩
  · exact ((((hS x hx).c11 a b).diff x (hxV x hx)).differentiableAt ((hV x hx).mem_nhds (hxV x hx))).differentiableWithinAt
  · obtain ⟨K, s, hs, hL⟩ := ((hS x hx).c11 a b).lip (hxV x hx)
    rw [(hV x hx).nhdsWithin_eq (hxV x hx)] at hs
    exact ⟨K, s, mem_nhdsWithin_of_mem_nhds hs, hL⟩
  · exact (aestronglyMeasurable_iUnion_iff.2 fun i : T => (hS i.1 i.1.2).meas_p).mono_measure (Measure.restrict_mono hcov le_rfl)
  · exact (aestronglyMeasurable_iUnion_iff.2 fun i : T => (hS i.1 i.1.2).meas_u).mono_measure (Measure.restrict_mono hcov le_rfl)
  · obtain ⟨K, r, hr, h1⟩ := (hS x hx).bdd x (hxV x hx)
    obtain ⟨s, hs, hsV⟩ := Metric.isOpen_iff.1 (hV x hx) x (hxV x hx)
    exact ⟨K, min r s, lt_min hr hs, fun y hy _ => h1 y (Metric.ball_subset_ball (min_le_left _ _) hy)
      (hsV (Metric.ball_subset_ball (min_le_right _ _) hy))⟩
  · filter_upwards [ae_all_iff.2 fun i : T => (hS i.1 i.1.2).einstein_eq] with x h1 hxM
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hxM)
    exact h1 i hi
  · obtain ⟨A, hA, hKA, hSA⟩ := hcomp _ hφ.2.1 hφ.2.2
    exact hSA.entropy φ ⟨hφ.1, hφ.2.1, hKA⟩ hφ0

end RadShock
end Flexibility
