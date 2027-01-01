import Flex.RadShockBag

/-!
# Tests of the statements

1. The hypotheses of the main theorem and of the theorem in null coordinates can be satisfied (`hypotheses_ok`, `null_hypotheses_ok`),
   also for the bag model (`bag_hypotheses_ok`).
2. `InDomain` is the notion that is meant: in Minkowski space every point with `x⁰ > 0` is in the domain of dependence of `x⁰ = 0`
   (`mink_domain`); if the points with `x⁰ ≤ 1/2` are taken away, the point `(1,0,0,0)` is not (`mink_not_domain`).
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
open Exact Shock Loc

/-- All packages, without hypotheses. -/
example : NearStage ∧ BoundedExact ∧ EntropyConserved ∧ RadStart ∧ WedgeFlux ∧ RadGlue ∧ Wedge ∧ RadExample ∧ SmoothFlow ∧
    NullCoord ∧ EinsteinCov ∧ RadCov ∧ PullClose ∧ Transfer ∧ RadShockNull ∧ RadShockLoss :=
  ⟨nearStage, boundedExact nearStage, entropyConserved, radStart entropyConserved, wedgeFlux, radGlue, wedge, radExample, smoothFlow,
    nullCoord_of_smoothFlow smoothFlow, einsteinCov, radCov einsteinCov, pullClose, transfer, radShockNull, radShockLoss⟩

/-! ## 1. The hypotheses can be satisfied -/

theorem hypotheses_ok : ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) (F : Pt 4 → ℝ) (U : Set (Pt 4))
    (gb : Pt 4 → Mat4) (pb : Pt 4 → ℝ) (ub : Pt 4 → Vec4) (pa : Pt 4 → ℝ) (ua : Pt 4 → Vec4) (q : Pt 4),
    IsOpen M ∧ RadSolution 0 M g p u ∧ q ∈ M ∧ RadShockPoint g p u F U gb pb ub pa ua q := by
  obtain ⟨M, g, p, u, hM, hS, H⟩ := radExample
  obtain ⟨hq, U, gb, pb, ub, pa, ua, h⟩ := H 0 rfl
  exact ⟨M, g, p, u, _, U, gb, pb, ub, pa, ua, 0, hM, hS, hq, h⟩

theorem null_hypotheses_ok : ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4)
    (F : Pt 4 → ℝ) (U : Set (Pt 4)) (gb : Pt 4 → Mat4) (pb : Pt 4 → ℝ) (ub : Pt 4 → Vec4) (pa : Pt 4 → ℝ) (ua : Pt 4 → Vec4)
    (q : Pt 4), IsOpen M ∧ RadSolution 0 M g p u ∧ q ∈ M ∧ RadShockPoint g p u F U gb pb ub pa ua q ∧ (∀ x ∈ U, NullG (gb x)) ∧
      0 < pd std 0 F q ∧ pd std 0 F q < 2 * ub q 1 * fderiv ℝ F q (ub q) :=
  null_example (nullCoord_of_smoothFlow smoothFlow) (radCov einsteinCov)

/-- For the bag model with every `B`, here with `Λ = -8πB`. -/
theorem bag_hypotheses_ok (B : ℝ) : ∃ (Λ : ℝ) (M : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) (F : Pt 4 → ℝ)
    (U : Set (Pt 4)) (gb : Pt 4 → Mat4) (pb : Pt 4 → ℝ) (ub : Pt 4 → Vec4) (pa : Pt 4 → ℝ) (ua : Pt 4 → Vec4) (q : Pt 4),
    IsOpen M ∧ BagSolution B Λ M g p u ∧ q ∈ M ∧ RadShockPoint g (fun x => p x + B) u F U gb pb ub pa ua q := by
  obtain ⟨M, g, p, u, F, U, gb, pb, ub, pa, ua, q, hM, hS, hq, h⟩ := hypotheses_ok
  refine ⟨-(8 * Real.pi * B), M, g, fun x => p x - B, u, F, U, gb, pb, ub, pa, ua, q, hM, bag_iff.2 ?_, hq, ?_⟩
  · simpa only [sub_add_cancel, neg_add_cancel] using hS
  · simpa only [sub_add_cancel] using h

/-! ## 2. The domain of dependence in Minkowski space -/

/-- The metric of Minkowski space. -/
def eta : Mat4 := Matrix.diagonal ![-1, 1, 1, 1]

lemma ip_eta (v : Vec4) : ip eta v v = -v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  simp [ip_eq_sum, eta, Matrix.diagonal_apply, Fin.sum_univ_four]
  ring

lemma fderiv_x0 (x v : Pt 4) : fderiv ℝ (fun x : Pt 4 => x 0) x v = v 0 := by
  have h1 : HasFDerivAt (fun x : Pt 4 => x 0) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
  rw [h1.fderiv]; rfl

theorem mink_domain {x : Pt 4} (hx : 0 < x 0) : InDomain Set.univ (fun _ => eta) (fun x => x 0) x := by
  refine mem_domain (q := x) (ρ := x 0 + 1) (C := 1) isOpen_univ (by fun_prop) (Set.subset_univ _) zero_le_one (fun y _ v hv => ?_) hx
    (by rw [dist_self]; linarith)
  rw [fderiv_x0, one_mul]
  rw [ip_eta] at hv
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun k => ?_
  rw [Real.norm_eq_abs]
  refine sq_le_sq.1 ?_
  have := sq_nonneg (v 1); have := sq_nonneg (v 2); have := sq_nonneg (v 3)
  fin_cases k <;> simp <;> linarith

theorem mink_not_domain : ¬ InDomain {x | 1 / 2 < x 0} (fun _ => eta) (fun x => x 0) (Pi.single 0 1) := by
  intro h
  have hc : ∀ s : ℝ, (Pi.single 0 1 - s • Pi.single 0 1 : Pt 4) 0 = 1 - s := fun s => by simp
  have key : ∃ s ∈ Set.Ico (0:ℝ) (1 / 2), (Pi.single 0 1 - s • Pi.single 0 1 : Pt 4) 0 = 0 := by
    refine h (1 / 2) (fun s => Pi.single 0 1 - s • Pi.single 0 1) (by norm_num) (by simp) (by fun_prop)
      (fun s hs => ⟨by rw [Set.mem_ofPred_eq, hc]; linarith [hs.2], -Pi.single 0 1, ?_, ?_, ?_⟩) ?_
    · have h2 := ((hasDerivAt_id s).smul_const (Pi.single 0 1 : Pt 4)).const_sub (Pi.single 0 1 : Pt 4)
      simpa using h2.hasDerivWithinAt
    · rw [ip_eta]; simp
    · rw [fderiv_x0]; simp
    · rintro ⟨y, hy, h2⟩
      have h3 : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] (1 / 2)) (𝓝 (y 0)) := (tendsto_pi_nhds.1 h2 0).congr hc
      have h4 : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] (1 / 2)) (𝓝 (1 - 1 / 2)) :=
        ((continuous_const.sub continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
      have h5 := tendsto_nhds_unique h3 h4
      have h6 : 1 / 2 < y 0 := hy
      linarith
  obtain ⟨s, hs, h1⟩ := key
  rw [hc] at h1
  linarith [hs.2]

end RadShock
end Flexibility

open Flexibility.RadShock
#print axioms radShockNull
#print axioms radShockLoss
#print axioms radShock_continuum
#print axioms rad_example
#print axioms radShock_indeterminism
#print axioms rad_example_indeterminism
#print axioms bag_iff
#print axioms bag_entropy_density
#print axioms bag_bits
#print axioms bag_bursts
#print axioms radShock_bursts
#print axioms rad_example_bursts
#print axioms radShock_bits
#print axioms InDomain.extend
#print axioms RadSolution.of_local
#print axioms Member.ne
#print axioms Member.ne_old
#print axioms hypotheses_ok
#print axioms null_hypotheses_ok
#print axioms bag_hypotheses_ok
#print axioms mink_domain
#print axioms mink_not_domain
#print axioms pressure_of_metric
