import Flex.RadShockStatement
import Flex.RadGlueOn

/-!
# Gluing of radiation solutions

`radGlue : RadGlue` (Package 3b of `RadShockStatement.lean`): in the open set `O ⊆ M` a radiation solution is replaced by an exact
solution with prescribed pressure that is near to it of second order at the points of `M ∖ O`. The result is a radiation solution on
`M`, and at the points of `M ∖ O` the metric and its first derivatives are the old ones. Nothing is assumed at the boundary of `M`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
open Exact Shock Loc

lemma RadSolution.contDiffOn_metric {Λ : ℝ} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} (hM : IsOpen M)
    (h : RadSolution Λ M g p u) : ContDiffOn ℝ 1 g M :=
  contDiffOn_mat.2 fun a b => (h.c11 a b).contDiffOn hM

/-- The density of the entropy current is locally integrable. -/
lemma entropy_locInt {M : Set (Pt 4)} (hM : IsOpen M) {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} (hg : ContinuousOn g M)
    (hp0 : ∀ x ∈ M, 0 ≤ p x) (hp : AEStronglyMeasurable p (volume.restrict M)) (hu : AEStronglyMeasurable u (volume.restrict M))
    (hb : ∀ x ∈ M, ∃ K : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ M → p y ≤ K ∧ ‖u y‖ ≤ K) (a : Fin 4) :
    LocallyIntegrableOn (fun x => dens g (entropyVec p u) x a) M := by
  refine dens_locInt hM hg (J := entropyVec p u)
    (((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 3 / 4)).comp_aestronglyMeasurable hp).smul hu) (fun x hx => ?_) a
  obtain ⟨K, r, hr, hK⟩ := hb x hx
  refine ⟨K ^ (3 / 4 : ℝ) * K, r, hr, fun y hy hyM => ?_⟩
  obtain ⟨h1, h2⟩ := hK y hy hyM
  have h3 := hp0 y hyM
  have hK0 : 0 ≤ K := h3.trans h1
  rw [entropyVec, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h3 _)]
  exact mul_le_mul (Real.rpow_le_rpow h3 h1 (by norm_num)) h2 (norm_nonneg _) (Real.rpow_nonneg hK0 _)

/-- **P3b. Gluing.** -/
theorem radGlue : RadGlue := by
  intro Λ M O g p u P η J₀ g' u' B K hM h hO hOM hgs hP hPK C hη hb hent
  set gh := mix O g' g with hgh
  set ph := mix O P p with hph
  set uh := mix O u' u with huh
  have hnh : ∀ x ∈ O, gh =ᶠ[𝓝 x] g' := fun x hx => mix_nhds hO hx
  have hpd : ∀ x ∈ O, ∀ c a b, pd std c (fun y => gh y a b) x = pd std c (fun y => g' y a b) x := fun x hx c a b =>
    pd_congr std ((hnh x hx).mono fun y hy => by simp only [hy])
  have hpd2 : ∀ x ∈ O, ∀ c d a b, pd std c (pd std d fun y => gh y a b) x = pd std c (pd std d fun y => g' y a b) x :=
    fun x hx c d a b => pd_congr std (by filter_upwards [hO.mem_nhds hx] with y hy using hpd y hy d a b)
  -- the metric
  have hglue : GluedOn std M O g gh := by
    refine ⟨hM, hO, hOM, fun x _ hx => mix_off hx, hgs, C.metric_C2.congr fun x hx => mix_on hx,
      fun x hx y hyM hy => ⟨fun a b => ?_, fun c a b => ?_⟩⟩
    · rw [hgh, mix_on hx, Matrix.sub_apply]; exact (C.close_g x hx a b).trans (hη x hx y hyM hy)
    · rw [hpd x hx]; exact (C.close_dg x hx c a b).trans (hη x hx y hyM hy)
  have hc11 := hglue.c11 dirs_std h.c11 fun x _ => ⟨K, 1, one_pos, fun y _ hy c d a b => by
    rw [hpd2 y hy]; exact (hb y hy).1 c d a b⟩
  have hgh1 : ContDiffOn ℝ 1 gh M := contDiffOn_mat.2 fun a b => (hc11 a b).contDiffOn hM
  -- pressure and velocity
  have m_p : AEStronglyMeasurable ph (volume.restrict M) :=
    mix_meas hO (hP.continuousOn.aestronglyMeasurable hO.measurableSet) h.meas_p
  have m_u : AEStronglyMeasurable uh (volume.restrict M) :=
    mix_meas hO (C.velocity_cont.aestronglyMeasurable hO.measurableSet) h.meas_u
  have hnn : ∀ x ∈ M, 0 ≤ ph x := fun x hx => by
    by_cases hxO : x ∈ O
    · rw [hph, mix_on hxO]; exact (hPK x hxO).1.le
    · rw [hph, mix_off hxO]; exact h.nonneg x hx
  have hbdd : ∀ x ∈ M, ∃ K : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ M → ph y ≤ K ∧ ‖uh y‖ ≤ K := fun x hx => by
    obtain ⟨K₁, r, hr, h1⟩ := h.bdd x hx
    refine ⟨max K₁ K, r, hr, fun y hy hyM => ?_⟩
    by_cases hyO : y ∈ O
    · have hK0 : 0 ≤ K := (hPK y hyO).1.le.trans (hPK y hyO).2
      rw [hph, huh, mix_on hyO, mix_on hyO]
      exact ⟨(hPK y hyO).2.trans (le_max_right _ _),
        ((pi_norm_le_iff_of_nonneg hK0).2 fun a => (hb y hyO).2 a).trans (le_max_right _ _)⟩
    · rw [hph, huh, mix_off hyO, mix_off hyO]
      exact ⟨(h1 y hy hyM).1.trans (le_max_left _ _), (h1 y hy hyM).2.trans (le_max_left _ _)⟩
  refine ⟨⟨hc11, fun x hx => ?_, fun x hx => ?_, hnn, m_p, m_u, hbdd, ?_, fun φ hφ hφ0 => ?_⟩, fun x hxM hx => ?_⟩
  · by_cases hxO : x ∈ O
    · rw [hgh, mix_on hxO]; exact C.lorentz x hxO
    · rw [hgh, mix_off hxO]; exact h.lorentz x hx
  · by_cases hxO : x ∈ O
    · rw [hgh, huh, mix_on hxO, mix_on hxO]; exact C.unit x hxO
    · rw [hgh, huh, mix_off hxO, mix_off hxO]; exact h.unit x hx
  · -- Einstein's equations
    filter_upwards [h.einstein_eq] with x hx hxM a b
    by_cases hxO : x ∈ O
    · have h1 := (energy_congr std (hnh x hxO)).1
      have h2 : einstein std gh x = einstein std g' x := by
        simp only [energy] at h1
        exact smul_right_injective _ (inv_ne_zero (by positivity : (8 * Real.pi) ≠ 0)) h1
      rw [h2, C.einstein_eq x hxO, hgh, hph, huh, mix_on hxO, mix_on hxO, mix_on hxO]
      have hpi := Real.pi_ne_zero
      field_simp
      ring
    · rw [hglue.einstein_off hxM hxO ((h.contDiffOn_metric hM).contDiffAt (hM.mem_nhds hxM)) (h.lorentz x hxM).isUnit_det.ne_zero,
        hgh, hph, huh, mix_off hxO, mix_off hxO, mix_off hxO]
      exact hx hxM a b
  · -- the entropy current
    have hjon : ∀ x ∈ O, dens gh (entropyVec ph uh) x = dens g' (fun y => P y ^ (3 / 4 : ℝ) • u' y) x := fun x hx => by
      ext a
      simp only [dens, entropyVec, hgh, hph, huh, mix_on hx]
    have h1 := glue_currentOn std (M := M) (O := O) hO (j₀ := mix O (dens g J₀) (dens g (entropyVec p u)))
      (j := dens gh (entropyVec ph uh)) (B := B) (fun a x hx => ?_)
      (entropy_locInt hM hgh1.continuousOn hnn m_p m_u hbdd) (fun x hx => ?_) C.potential_cont C.potential_antisymm (fun x hx => ?_)
      (fun a b x hx y hyM hy => (C.potential_small x hx a b).trans (hη x hx y hyM hy)) (fun ψ hψ a => ?_) hφ
    · rw [h1]
      have h2 := hent.le φ hφ hφ0
      simp only [Shock.fderiv_eq_sum_pd] at h2
      exact h2
    · obtain ⟨t, ht, h2⟩ := hent.locInt x hx
      exact ⟨t, ht, Integrable.eval h2 a⟩
    · rw [mix_off hx]
      ext a
      simp only [dens, entropyVec, hgh, hph, huh, mix_off hx]
    · by_cases hxO : x ∈ O
      · have h2 : ContinuousAt B x := C.potential_cont.continuousAt (hO.mem_nhds hxO)
        obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h2.norm.eventually (gt_mem_nhds (lt_add_one ‖B x‖)))
        exact ⟨‖B x‖ + 1, r, hr, fun y hy _ a b => (Matrix.norm_entry_le_entrywise_sup_norm (B y)).trans (h3 y hy).le⟩
      · refine ⟨1, 1, one_pos, fun y hy hyO a b => ((C.potential_small y hyO a b).trans (hη y hyO x hx hxO)).trans ?_⟩
        rw [Metric.mem_ball, dist_eq_norm] at hy
        exact pow_le_one₀ (norm_nonneg _) hy.le
    · rw [← C.potential_eq ψ hψ a]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ O
      · simp only [hjon x hx, mix_on hx]
      · have h2 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hψ.2.2 h)
        simp only [h2, mul_zero]
  · refine ⟨fun a b => ?_, fun c a b => ?_⟩
    · rw [hgh, mix_off hx, sub_self, Matrix.zero_apply, abs_zero]
    · rw [hglue.pd_off hxM hx, sub_self, abs_zero]

end RadShock
end Flexibility
