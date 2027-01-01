import Flex.RadShockTest
import Flex.BoundaryExample

/-!
# Tests of the theorem on radiation shocks, and the theorem with the direction of time

1. `smooth_solution`: every smooth radiation solution is a `RadSolution`, and its entropy production is zero. `universe_solution`: the radiation
   universe is one (`Λ = 0`). `deSitter_solution`: de Sitter space with `H = 1` is one with `p = 0`, `Λ = 3`. So normalisation and signs are the usual ones.
2. The statements `Site`, `Member`, `Indeterminism` do not say that `t` increases along the fluid. `IndeterminismO` adds this: `u` and `u'` are
   future directed with respect to `t` in `O`, and `u` is timelike for the new metric, so "the same time cone" has its usual meaning.
   `radShock_indeterminismO`: it holds at every shock point. For all bursts together see `AuditSecondBursts.lean`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace AuditSecond
open Exact Shock Loc RadShock

/-! ## 1. Explicit solutions -/

/-- **Smooth solutions are solutions**, and they produce no entropy. -/
theorem smooth_solution {Λ : ℝ} {U : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (hp : ContDiffOn ℝ ∞ p U) (hu : ContDiffOn ℝ ∞ u U)
    (h : ∀ x ∈ U, IsLorentzian (g x) ∧ ip (g x) (u x) (u x) = -1 ∧ 0 < p x ∧
      ∀ a b, einstein std g x a b = 8 * Real.pi * (4 * p x * (u x a * u x b) + p x * (g x)⁻¹ a b) - Λ * (g x)⁻¹ a b) :
    RadSolution Λ U g p u ∧ ∀ φ, IsTest U φ → ∫ x, ∑ a, dens g (entropyVec p u) x a * pd std a φ x = 0 := by
  have hs : ContDiffOn ℝ ∞ (entropyVec p u) U := (hp.rpow_const_of_ne fun x hx => (h x hx).2.2.1.ne').smul hu
  have hd := (weakDivFree_dens (P := std) hU hg hs (fun x hx => (h x hx).1.isUnit_det.ne_zero)
    (entropyConserved Λ U g p u hU hg hp hu h)).eq
  refine ⟨?_, hd⟩
  exact {
    c11 := c11_metric hU (hg.of_le (WithTop.coe_le_coe.2 le_top))
    lorentz := fun x hx => (h x hx).1
    unit := fun x hx => (h x hx).2.1
    nonneg := fun x hx => (h x hx).2.2.1.le
    meas_p := hp.continuousOn.aestronglyMeasurable hU.measurableSet
    meas_u := hu.continuousOn.aestronglyMeasurable hU.measurableSet
    bdd := fun x hx => by
      have c1 := (hp.continuousOn.continuousAt (hU.mem_nhds hx)).eventually (gt_mem_nhds (lt_add_one (p x)))
      have c2 := (hu.continuousOn.continuousAt (hU.mem_nhds hx)).norm.eventually (gt_mem_nhds (lt_add_one ‖u x‖))
      obtain ⟨r, hr, k⟩ := Metric.eventually_nhds_iff_ball.1 (c1.and c2)
      exact ⟨max (p x + 1) (‖u x‖ + 1), r, hr, fun y hy _ => ⟨(k y hy).1.le.trans (le_max_left _ _), (k y hy).2.le.trans (le_max_right _ _)⟩⟩
    einstein_eq := Eventually.of_forall fun x hx => (h x hx).2.2.2
    entropy := fun φ hφ _ => (hd φ hφ).le }

/-- **The radiation universe** (in null coordinates, `p = (72π)⁻¹ t^{-4/3}`) is a solution with `Λ = 0`. -/
theorem universe_solution : RadSolution 0 {x : Pt 4 | 0 < x 0} radG radP radU := by
  refine (smooth_solution (P1.rΩ_open) P1.smooth_radG P1.smooth_radP P1.smooth_radU fun x hx => ⟨P1.radG_lorentzian hx, P1.rad_unit hx,
    P1.radP_pos hx, fun a b => ?_⟩).1
  have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 := congrFun (congrFun (P1.rad_energy hx) a) b
  rw [energy, Matrix.smul_apply, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ h8] at h1
  rw [h1]
  simp only [Matrix.add_apply, Matrix.smul_apply, dyad_apply, smul_eq_mul]
  ring

/-- **De Sitter space** `-dt² + e^{2t}(dx² + dy² + dz²)` is a solution with `p = 0` and `Λ = 3`: the sign of `Λ` is the usual one. -/
theorem deSitter_solution : RadSolution 3 Set.univ (frw fun t => 2 * t) (fun _ => 0) (fun _ => Pi.single 0 1) := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 2 * t) ((fun _ => 2 : ℝ → ℝ) t) t := fun t => by simpa using (hasDerivAt_id t).const_mul (2:ℝ)
  have h2 : ∀ t : ℝ, HasDerivAt (fun _ => 2 : ℝ → ℝ) ((fun _ => 0 : ℝ → ℝ) t) t := fun t => hasDerivAt_const t _
  have hg : ContDiff ℝ 2 (frw fun t => 2 * t) := by
    refine contDiff_pi.2 fun a => contDiff_pi.2 fun c => ?_
    have h3 : ContDiff ℝ 2 fun x : Pt 4 => Real.exp (2 * x 0) := by fun_prop
    fin_cases a <;> fin_cases c <;> first | simpa [frw, frwE] using h3 | simpa [frw, frwE] using contDiff_const
  exact {
    c11 := c11_metric isOpen_univ hg.contDiffOn
    lorentz := fun x _ => frwE_lorentzian _
    unit := fun x _ => by simp [ip_eq_sum, frw, frwE, Fin.sum_univ_four]
    nonneg := fun x _ => le_rfl
    meas_p := aestronglyMeasurable_const
    meas_u := aestronglyMeasurable_const
    bdd := fun x _ => ⟨max 0 ‖(Pi.single 0 1 : Vec4)‖, 1, one_pos, fun y _ _ => ⟨le_max_left _ _, le_max_right _ _⟩⟩
    einstein_eq := Eventually.of_forall fun x _ a b => by
      have hinv : (frw (fun t => 2 * t) x)⁻¹ = _ := frwE_inv (2 * x 0)
      rw [einstein_frw h1 h2 x, hinv]
      fin_cases a <;> fin_cases b <;> simp <;> ring
    entropy := fun φ _ _ => by
      have h3 : ∀ x a, dens (frw fun t => 2 * t) (entropyVec (fun _ => 0) fun _ => Pi.single 0 1) x a = 0 := fun x a => by
        simp [dens, entropyVec, Real.zero_rpow (show (3 / 4 : ℝ) ≠ 0 by norm_num)]
      simp [h3] }

/-! ## 2. The direction of time -/

/-- A timelike covector has the same sign on two timelike vectors of the same cone. -/
lemma cone_sign {A : Mat4} (hA : IsLorentzian A) {ξ v w : Vec4} (hξ : ip A⁻¹ ξ ξ < 0) (hv : ip A v v < 0) (hw : ip A w w < 0)
    (hvw : ip A v w < 0) (h : 0 < ξ ⬝ᵥ v) : 0 < ξ ⬝ᵥ w := by
  by_contra hc
  rw [not_lt] at hc
  set a := ξ ⬝ᵥ v with ha
  obtain ⟨b, hb⟩ : ∃ b, b = -(ξ ⬝ᵥ w) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by linarith
  have h1 : ξ ⬝ᵥ (b • v + a • w) = 0 := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← ha]
    have : ξ ⬝ᵥ w = -b := by linarith
    rw [this]; ring
  have h2 : ip A (b • v + a • w) (b • v + a • w) < 0 := by
    have e : ip A (b • v + a • w) (b • v + a • w) = b ^ 2 * ip A v v + 2 * (a * b) * ip A v w + a ^ 2 * ip A w w := by
      simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right]
      rw [ip_comm hA.symm w v]; ring
    rw [e]
    have k1 : b ^ 2 * ip A v v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hv.le
    have k2 : 2 * (a * b) * ip A v w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hvw.le
    have k3 : a ^ 2 * ip A w w < 0 := mul_neg_of_pos_of_neg (by positivity) hw
    linarith
  have h3 : b • v + a • w ≠ 0 := fun h => by rw [h] at h2; simp at h2
  exact causal_ne hA hξ h2.le h3 h1

/-- `g'(v,v) ≤ g(v,v) + 16 δ B²` if `|g' - g| ≤ δ`, `|v| ≤ B`. -/
lemma ip_near {A G : Mat4} {v : Vec4} {δ B : ℝ} (hB : ‖v‖ ≤ B) (h : MLe (A - G) δ) : ip A v v ≤ ip G v v + 16 * δ * B ^ 2 := by
  have h0 : ∀ a, |v a| ≤ B := fun a => (norm_le_pi_norm v a).trans hB
  have hB0 : 0 ≤ B := (norm_nonneg v).trans hB
  have h1 : ∀ a b, A a b * (v a * v b) ≤ G a b * (v a * v b) + δ * B ^ 2 := fun a b => by
    have hab : |A a b - G a b| ≤ δ := h a b
    have k1 : |(A a b - G a b) * (v a * v b)| ≤ δ * (B * B) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul hab (mul_le_mul (h0 a) (h0 b) (abs_nonneg _) hB0) (by positivity) ((abs_nonneg _).trans hab)
    have := le_abs_self ((A a b - G a b) * (v a * v b))
    nlinarith
  rw [ip_eq_sum, ip_eq_sum]
  calc _ ≤ ∑ a, ∑ b, (G a b * (v a * v b) + δ * B ^ 2) := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h1 a b
    _ = _ := by simp [Finset.sum_add_distrib]; ring

/-- The velocity of a solution is bounded on compact sets. -/
lemma bound_u {Λ : ℝ} {M C : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} (h : RadSolution Λ M g p u) (hM : IsOpen M)
    (hC : IsCompact C) (hCM : C ⊆ M) : ∃ B : ℝ, 0 < B ∧ ∀ x ∈ C, ‖u x‖ ≤ B := by
  refine hC.induction_on (p := fun C => ∃ B : ℝ, 0 < B ∧ ∀ x ∈ C, ‖u x‖ ≤ B) ⟨1, one_pos, fun x hx => hx.elim⟩
    (fun s t hst ⟨B, h0, h1⟩ => ⟨B, h0, fun x hx => h1 x (hst hx)⟩)
    (fun s t ⟨B, h0, h1⟩ ⟨B', k0, k1⟩ => ⟨max B B', lt_max_of_lt_left h0, fun x hx => hx.elim (fun hx => (h1 x hx).trans (le_max_left _ _))
      fun hx => (k1 x hx).trans (le_max_right _ _)⟩) fun x hx => ?_
  obtain ⟨K, r, hr, k⟩ := h.bdd x (hCM hx)
  exact ⟨Metric.ball x r ∩ M, mem_nhdsWithin_of_mem_nhds (inter_mem (Metric.ball_mem_nhds x hr) (hM.mem_nhds (hCM hx))), max K 1,
    lt_max_of_lt_right one_pos, fun y hy => (k y hy.1 hy.2).2.trans (le_max_left _ _)⟩

section
variable {Λ : ℝ} {M N M' O W : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} {F t : Pt 4 → ℝ} {q : Pt 4}

/-- If `u` is timelike for the new metric and future directed, then the new velocity is future directed. -/
theorem _root_.Flexibility.RadShock.Member.future {η y : ℝ} {g' : Pt 4 → Mat4} {p' : Pt 4 → ℝ} {u' : Pt 4 → Vec4}
    (m : Member Λ M M' O W t g p u η y g' p' u') (h : Site M N g p F q M' O W t) {x : Pt 4} (hx : x ∈ O)
    (hu : ip (g' x) (u x) (u x) < 0) (hf : 0 < fderiv ℝ t x (u x)) : 0 < fderiv ℝ t x (u' x) := by
  have hl := m.sol.lorentz x (h.O_sub hx)
  have hu' : ip (g' x) (u' x) (u' x) < 0 := by rw [m.sol.unit x (h.O_sub hx)]; norm_num
  rw [fderiv_grad] at hf ⊢
  exact cone_sign hl (m.time.2 x (h.sub_O hx)) hu hu' (by rw [ip_comm hl.symm]; exact m.cone x hx) hf

/-- **`Indeterminism` with the direction of time**: in `O` the function `t` increases along the old and the new velocity, and the old velocity is
timelike for the new metric. -/
def IndeterminismO (Λ : ℝ) (M : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) (F : Pt 4 → ℝ) (q : Pt 4) : Prop :=
  ∀ N ∈ 𝓝 q, ∃ (M' O W : Set (Pt 4)) (t : Pt 4 → ℝ) (y₀ : ℝ), Site M N g p F q M' O W t ∧ (∀ x ∈ O, 0 < fderiv ℝ t x (u x)) ∧
    0 < y₀ ∧ y₀ < 1 ∧ ∀ y, y₀ < y → y < 1 → ∀ η > 0, ∃ g' p' u', Member Λ M M' O W t g p u η y g' p' u' ∧
      (∀ x ∈ O, ip (g' x) (u x) (u x) < 0) ∧ ∀ x ∈ O, 0 < fderiv ℝ t x (u' x)

/-- From `Loss` to the oriented form. The proof is that of `Loss.indeterminism` in `RadShockTheorem.lean`, with the direction of time kept,
and with `η` made so small that `u` is timelike for the new metrics too. -/
theorem loss_oriented (hM : IsOpen M) (hS : RadSolution Λ M g p u) (h : Loss Λ M g p u F q) : IndeterminismO Λ M g p u F q := by
  intro N hN
  obtain ⟨M₁, O₁, t, y₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, hy0, hy1, H⟩ := h N hN
  have hM₁ : M₁ ⊆ M := fun x hx => (h3 hx).1
  have hS₁ := hS.mono hM₁
  have hgc := (hS₁.contDiffOn h1).continuousOn
  obtain ⟨ρ, hρ, C, hC, δ, hδ, hball, hcone⟩ := exists_cones h1 h2 hgc (hS₁.lorentz q h2) h7
  have hρ2 := half_pos hρ
  set M' := Metric.ball q (ρ / 2) with hM'
  have hMb : M' ⊆ Metric.ball q ρ := Metric.ball_subset_ball (half_le_self hρ.le)
  have hM1 : M' ⊆ M₁ := hMb.trans hball
  have hqM' : q ∈ M' := Metric.mem_ball_self hρ2
  have hM'o : IsOpen M' := Metric.isOpen_ball
  have ht1 : ContDiffOn ℝ 1 t M' := (h7.1.of_le (by simp)).mono hM1
  have hcl : closure M' ⊆ Metric.closedBall q (ρ / 2) := Metric.closure_ball_subset_closedBall
  set O := O₁ ∩ M' with hO
  have hOo : IsOpen O := h4.inter hM'o
  set W := M' ∩ (fun x => dist x q + C * t x) ⁻¹' Set.Iio (ρ / 2) with hW
  have hcV : ContinuousOn (fun x => dist x q + C * t x) M' :=
    (continuous_id.dist continuous_const).continuousOn.add (continuousOn_const.mul ht1.continuousOn)
  have hWo : IsOpen W := hcV.isOpen_inter_preimage hM'o isOpen_Iio
  have hqW : q ∈ W := ⟨hqM', by show dist q q + C * t q < ρ / 2; rw [dist_self, h8]; simpa using hρ⟩
  have hdom : ∀ g' : Pt 4 → Mat4, (∀ y ∈ M', ∀ v : Vec4, ip (g' y) v v ≤ 0 → ‖v‖ ≤ C * |fderiv ℝ t y v|) →
      ∀ x ∈ O ∩ W, InDomain M' g' t x := fun g' hg' x hx =>
    mem_domain hM'o ht1 subset_rfl hC.le hg' (h9 x hx.1.1).2.1 hx.2.2
  have hsite : Site M N g p F q M' O W t := {
    isOpen_M' := hM'o
    mem := hqM'
    compact := (isCompact_closedBall q (ρ / 2)).of_isClosed_subset isClosed_closure hcl
    sub := fun x hx => h3 (hball (Metric.closedBall_subset_ball (half_lt_self hρ) (hcl hx)))
    time := ⟨h7.1.mono hM1, fun x hx => h7.2 x (hM1 hx)⟩
    time_q := h8
    isOpen_O := hOo
    sub_O := Set.inter_subset_right
    closure_O := by
      rw [mem_closure_iff_nhds] at h6 ⊢
      intro A hA
      obtain ⟨z, hz, hzO⟩ := h6 _ (inter_mem hA (hM'o.mem_nhds hqM'))
      exact ⟨z, hz.1, hzO, hz.2⟩
    behind := fun x hx => ⟨(h9 x hx.1).1, (h9 x hx.1).2.1, (h9 x hx.1).2.2.1⟩
    nhds_W := hWo.mem_nhds hqW
    domain := hdom g fun y hy => (hcone y (hMb hy) (g y) fun a b => by
      rw [sub_self, Matrix.zero_apply, abs_zero]; exact hδ.le).2
    null_tip := by
      refine measure_mono_null (t := Metric.sphere q (ρ / 2)) (fun x hx => ?_) (Measure.addHaar_sphere_of_ne_zero _ _ hρ2.ne')
      have k1 := hcl (closure_mono Set.inter_subset_right hx.1)
      have k2 := hx.2
      rw [Metric.mem_closedBall] at k1
      rw [hM', Metric.mem_ball, not_lt] at k2
      exact Metric.mem_sphere.2 (le_antisymm k1 k2) }
  have hfut : ∀ x ∈ O, 0 < fderiv ℝ t x (u x) := fun x hx => (h9 x hx.1).2.2.2
  obtain ⟨B, hB0, hB⟩ := bound_u hS hM hsite.compact fun x hx => (hsite.sub hx).1
  refine ⟨M', O, W, t, y₀, hsite, hfut, hy0, hy1, fun y hy hy' η hη => ?_⟩
  set δ' := min δ (1 / (32 * B ^ 2)) with hδ'
  have hδ0 : 0 < δ' := lt_min hδ (by positivity)
  obtain ⟨g₁, p₁, u₁, K⟩ := H y hy hy' (min η δ') (lt_min hη hδ0)
  set G := mix M' g₁ g with hG
  have hon : ∀ x ∈ M', G x = g₁ x ∧ mix M' p₁ p x = p₁ x ∧ mix M' u₁ u x = u₁ x := fun x hx => ⟨mix_on hx, mix_on hx, mix_on hx⟩
  have hoff : ∀ x, x ∉ O → G x = g x ∧ mix M' p₁ p x = p x ∧ mix M' u₁ u x = u x := fun x hx => by
    by_cases hxM : x ∈ M'
    · obtain ⟨e1, e2, e3⟩ := hon x hxM
      obtain ⟨k1, k2, k3⟩ := K.off x fun h => hx ⟨h, hxM⟩
      exact ⟨e1.trans k1, e2.trans k2, e3.trans k3⟩
    · exact ⟨mix_off hxM, mix_off hxM, mix_off hxM⟩
  have hsol' : RadSolution Λ M' G (mix M' p₁ p) (mix M' u₁ u) := (K.sol.mono hM1).congr hM'o hon
  have hc : ∀ x ∈ M', C1Le std g G x (min η δ') := fun x hx =>
    c1Le_congr (K.close x (hM1 hx)) EventuallyEq.rfl (mix_nhds hM'o hx)
  have hc' : ∀ x ∈ M', MLe (G x - g x) δ := fun x hx a b => ((hc x hx).1 a b).trans ((min_le_right _ _).trans (min_le_left _ _))
  have m : Member Λ M M' O W t g p u η y G (mix M' p₁ p) (mix M' u₁ u) := {
    sol := RadSolution.extend hM hM'o hS hsol' hoff
    off := hoff
    close := fun x hx => by
      by_cases hxM : x ∈ M'
      · exact ⟨fun a b => ((hc x hxM).1 a b).trans (min_le_left _ _), fun c a b => ((hc x hxM).2 c a b).trans (min_le_left _ _)⟩
      · have hxO : x ∈ (closure O)ᶜ := fun h => hx.2 ⟨h, hxM⟩
        have k0 : C1Le std g g x η := ⟨fun a b => by rw [sub_self, Matrix.zero_apply, abs_zero]; exact hη.le,
          fun c a b => by rw [sub_self, abs_zero]; exact hη.le⟩
        refine c1Le_congr k0 EventuallyEq.rfl ?_
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxO] with z hz using (hoff z fun h => hz (subset_closure h)).1
    time := ⟨h7.1.mono hM1, fun x hx => (hcone x (hMb hx) _ (hc' x hx)).1⟩
    domain := hdom _ fun x hx => (hcone x (hMb hx) _ (hc' x hx)).2
    pressure := fun x hx => (hon x hx.2).2.1.trans (K.inside x hx.1).1
    smooth := ⟨(K.smooth.1.mono Set.inter_subset_left).congr fun x hx => (hon x hx.2).1,
      (K.smooth.2.mono Set.inter_subset_left).congr fun x hx => (hon x hx.2).2.2⟩
    cone := fun x hx => by rw [(hon x hx.2).1, (hon x hx.2).2.2]; exact (K.inside x hx.1).2 }
  have hu' : ∀ x ∈ O, ip (G x) (u x) (u x) < 0 := fun x hx => by
    have k1 := ip_near (hB x (subset_closure (hsite.sub_O hx))) fun a b =>
      ((hc x (hsite.sub_O hx)).1 a b).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [hS.unit x (hsite.sub_M (hsite.sub_O hx))] at k1
    have k2 : 16 * (1 / (32 * B ^ 2)) * B ^ 2 = 1 / 2 := by have := hB0.ne'; field_simp; norm_num
    linarith
  exact ⟨G, mix M' p₁ p, mix M' u₁ u, m, hu', fun x hx => m.future hsite hx (hu' x hx) (hfut x hx)⟩

/-- It contains the statement of `RadShockTheorem.lean`. -/
theorem IndeterminismO.weaken (h : IndeterminismO Λ M g p u F q) : Indeterminism Λ M g p u F q := fun N hN => by
  obtain ⟨M', O, W, t, y₀, h1, -, h2, h3, H⟩ := h N hN
  exact ⟨M', O, W, t, y₀, h1, h2, h3, fun y hy hy' η hη => by obtain ⟨g', p', u', m, -⟩ := H y hy hy' η hη; exact ⟨g', p', u', m⟩⟩

end

/-- **The main theorem for one point, with the direction of time.** -/
theorem radShock_indeterminismO {Λ : ℝ} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} {F : Pt 4 → ℝ}
    {U : Set (Pt 4)} {gb : Pt 4 → Mat4} {pb : Pt 4 → ℝ} {ub : Pt 4 → Vec4} {pa : Pt 4 → ℝ} {ua : Pt 4 → Vec4} {q : Pt 4}
    (hM : IsOpen M) (h : RadSolution Λ M g p u) (hq : q ∈ M) (hs : RadShockPoint g p u F U gb pb ub pa ua q) :
    IndeterminismO Λ M g p u F q :=
  loss_oriented hM h (radShockLoss Λ M g p u F U gb pb ub pa ua q hM h hq hs)

end AuditSecond
end Flexibility

open Flexibility
#print axioms AuditSecond.smooth_solution
#print axioms AuditSecond.universe_solution
#print axioms AuditSecond.deSitter_solution
#print axioms AuditSecond.radShock_indeterminismO
#print axioms RadShock.radShock_bursts
#print axioms RadShock.radShock_bits
#print axioms RadShock.bag_bits
