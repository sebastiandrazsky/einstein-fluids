import Flex.BoundaryMain
import Flex.BoundaryGlue
import Flex.BoundaryCurrent

/-!
# Boundary step, part 3: the form in which the applications use it

`boundary_step`: a strict subsolution on an open `Ω ⊆ M` whose data stay in a class near the points of `M ∖ Ω` is
replaced in `Ω` by an exact solution, and nothing is changed outside. The new metric is `C^{1,1}` on `M` (and `C²` if
`w₀ → 0` at `M ∖ Ω`), there is no layer on the boundary: the Einstein tensor at every point outside `Ω`, boundary points
included, is that of `g₀`, and the current is conserved on `M`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

variable {m : ℕ} (P : Fin 4 → Pt m)

/-- **The condition at the boundary.** Near every point of `M` outside `Ω` the data `(g₀, J₀)` on `Ω` are in one class
(`|g₀|, |g₀⁻¹| ≤ K₀`, `|J₀| ≤ K₀ n₀`, `|A₀| ≤ K₀ tr A₀`), and `w₀, n₀ ≤ K₀`. The constant may depend on the point. -/
def EdgeBound (L : Law) (M Ω : Set (Pt m)) (g₀ : Pt m → Mat4) (J₀ : Pt m → Vec4) : Prop :=
  ∀ x ∈ M, x ∉ Ω → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ Ω →
    SCl P L K₀ g₀ J₀ y ∧ L.w (trT P g₀ y) ≤ K₀ ∧ L.n (trT P g₀ y) ≤ K₀

/-- The current density of the glued solution: `√|g| n u` in `Ω`, the given `j₀` outside. -/
def gluedCurrent (L : Law) (Ω : Set (Pt m)) (j₀ : Pt m → Vec4) (g : Pt m → Mat4) (u : Pt m → Vec4) (x : Pt m) : Vec4 :=
  open Classical in if x ∈ Ω then fun a => dens g (current P L g u) x a else j₀ x

/-- **An exact solution in `Ω`, glued into `g₀` without a layer.** -/
structure Filled (L : Law) (M Ω : Set (Pt m)) (g₀ : Pt m → Mat4) (j₀ : Pt m → Vec4) (η : Pt m → ℝ)
    (g : Pt m → Mat4) (u : Pt m → Vec4) (B : Pt m → Mat4) : Prop where
  /-- nothing changes outside `Ω` -/
  off : ∀ x, x ∉ Ω → g x = g₀ x
  /-- `|g - g₀|, |∂(g - g₀)| ≤ dist(x, Ωᶜ)²` -/
  glued : Glued P Ω g₀ g
  /-- `g` is `C^{1,1}` on `M` -/
  c11 : ∀ a b, C11On (fun x => g x a b) M
  /-- `g` is Lorentzian on `M` -/
  lorentz : ∀ x ∈ M, IsLorentzian (g x)
  /-- `g` is `C²` in `Ω`, the velocity is continuous there and a unit vector -/
  metric_C2 : ContDiffOn ℝ 2 g Ω
  velocity_cont : ContinuousOn u Ω
  unit : ∀ x ∈ Ω, ip (g x) (u x) (u x) = -1
  trace_mem : ∀ x ∈ Ω, trT P g x ∈ L.I
  /-- Einstein's equations at every point of `Ω` -/
  einstein_in : ∀ x ∈ Ω, ∀ a b, einstein P g x a b
    = 8 * Real.pi * ((L.ε (trT P g x) + L.p (trT P g x)) * (u x a * u x b) + L.p (trT P g x) * (g x)⁻¹ a b)
  /-- the Einstein tensor at every point outside `Ω` -/
  einstein_out : ∀ x ∈ M, x ∉ Ω → einstein P g x = einstein P g₀ x
  /-- closeness on `Ω` -/
  close : ∀ x ∈ Ω, C1Le P g₀ g x (η x) ∧ |trT P g x - trT P g₀ x| ≤ η x
  /-- the current is conserved on `M` -/
  conserved : WeakDivFree P M (gluedCurrent P L Ω j₀ g u)
  /-- it differs from `j₀` by the divergence of a small antisymmetric potential -/
  potential_off : ∀ x, x ∉ Ω → B x = 0
  potential_cont : ContinuousOn B Ω
  potential_antisymm : ∀ x a b, B x a b = -B x b a
  potential_small : ∀ x ∈ Ω, ∀ a b, |B x a b| ≤ η x
  potential_eq : ∀ φ, IsTest M φ → ∀ a, ∫ x, (gluedCurrent P L Ω j₀ g u x a - j₀ x a) * φ x
    = -∫ x, ∑ b, B x a b * pd P b φ x

/-- The condition at the boundary holds near every point of `M`. -/
lemma EdgeBound.all {L : Law} {M Ω : Set (Pt m)} {g₀ : Pt m → Mat4} {J₀ : Pt m → Vec4} (hΩ : IsOpen Ω)
    (h : StrictSub P L Ω g₀ J₀) (hE : EdgeBound P L M Ω g₀ J₀) (x : Pt m) (hx : x ∈ M) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ Ω →
      SCl P L K₀ g₀ J₀ y ∧ L.w (trT P g₀ y) ≤ K₀ ∧ L.n (trT P g₀ y) ≤ K₀ := by
  by_cases hxΩ : x ∈ Ω
  · obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hxΩ)
    obtain ⟨K₀, _, k1, _, k2⟩ := cl_compact P hΩ h (isCompact_closedBall x r) hr'
    exact ⟨K₀, k1, r, hr, fun y hy _ => by
      obtain ⟨c1, c2, -⟩ := k2 y (Metric.ball_subset_closedBall hy)
      exact ⟨c1, c2.w_le, c2.n_le⟩⟩
  · exact hE x hx hxΩ

/-- A radius that is small at the boundary. -/
lemma exists_bdry_radius {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {η : Pt m → ℝ} (hη : ContinuousOn η Ω)
    (hη0 : ∀ x ∈ Ω, 0 < η x) :
    ∃ η' : Pt m → ℝ, ContinuousOn η' Ω ∧ (∀ x ∈ Ω, 0 < η' x ∧ η' x ≤ η x) ∧ BdrySmall Ω η' := by
  rcases Set.eq_empty_or_nonempty Ωᶜ with he | hne
  · refine ⟨η, hη, fun x hx => ⟨hη0 x hx, le_rfl⟩, fun x _ y hy => ?_⟩
    exact absurd (show y ∈ Ωᶜ from hy) (by rw [he]; exact Set.notMem_empty y)
  · refine ⟨fun x => min (η x) (Metric.infDist x Ωᶜ ^ 2),
      hη.inf ((Metric.continuous_infDist_pt _).pow 2).continuousOn, fun x hx => ⟨lt_min (hη0 x hx) ?_, min_le_left _ _⟩,
      fun x _ y hy => (min_le_right _ _).trans ?_⟩
    · have h1 : x ∉ Ωᶜ := fun h => h hx
      have := (hΩ.isClosed_compl.notMem_iff_infDist_pos hne).1 h1
      positivity
    · rw [← dist_eq_norm]
      exact pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hy) 2

lemma abs_det_bound {S : Set (Pt m)} {g : Pt m → Mat4} {x : Pt m} (hx : x ∈ S) (hS : IsOpen S)
    (hg : ContinuousOn g S) : ∃ D : ℝ, 0 ≤ D ∧ ∃ r > 0, ∀ y ∈ Metric.ball x r, √|(g y).det| ≤ D := by
  have h1 : ContinuousAt (fun y => √|(g y).det|) x := by
    have h2 : ContinuousAt g x := hg.continuousAt (hS.mem_nhds hx)
    exact ((continuous_id.matrix_det.continuousAt (x := g x)).comp h2).abs.sqrt
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1
    (h1.eventually (gt_mem_nhds (show √|(g x).det| < √|(g x).det| + 1 by linarith)))
  exact ⟨√|(g x).det| + 1, by positivity, r, hr, fun y hy => (h3 y hy).le⟩

/-- `g'` in `Ω`, `g₀` outside. -/
def glueMet (Ω : Set (Pt m)) (g₀ g' : Pt m → Mat4) (x : Pt m) : Mat4 := open Classical in if x ∈ Ω then g' x else g₀ x

lemma glueMet_in {Ω : Set (Pt m)} {g₀ g' : Pt m → Mat4} {x : Pt m} (hx : x ∈ Ω) : glueMet Ω g₀ g' x = g' x := ite_eq_left hx
lemma glueMet_out {Ω : Set (Pt m)} {g₀ g' : Pt m → Mat4} {x : Pt m} (hx : x ∉ Ω) : glueMet Ω g₀ g' x = g₀ x := ite_eq_right hx

/-- A solution on `Ω` with the bounds of `flexibility_bounded` that is close enough to `g₀` at the boundary is glued into `g₀`. -/
theorem filled_of_solution (hP : Dirs P) {K : ℝ → ℝ} (hK : IsConst K) {L : Law} {M Ω : Set (Pt m)} {g₀ : Pt m → Mat4}
    {J₀ j₀ : Pt m → Vec4} {η η' : Pt m → ℝ} (hM : IsOpen M) (hΩ : IsOpen Ω) (_hΩM : Ω ⊆ M) (h : StrictSub P L Ω g₀ J₀)
    (hg₀ : ∀ a b, C11On (fun x => g₀ x a b) M) (hlor : ∀ x ∈ M, IsLorentzian (g₀ x))
    (hj₀ : WeakDivFree P M j₀) (hjJ : ∀ x ∈ Ω, ∀ a, j₀ x a = dens g₀ J₀ x a) (hE : EdgeBound P L M Ω g₀ J₀)
    (e2 : ∀ x ∈ Ω, 0 < η' x ∧ η' x ≤ η x) (e3 : BdrySmall Ω η') {g' : Pt m → Mat4} {u : Pt m → Vec4} {B' : Pt m → Mat4}
    (hC : Conclusion P L Ω g₀ J₀ η' g' u B') (hB : ∀ x ∈ Ω, BoundedBy P L K g₀ J₀ g' u x) :
    Filled P L M Ω g₀ j₀ η (glueMet Ω g₀ g') u (Ω.indicator B') ∧
      (∀ x ∈ Ω, BoundedBy P L K g₀ J₀ (glueMet Ω g₀ g') u x) ∧
      (ContDiffOn ℝ 2 g₀ M → (∀ x ∈ M, x ∉ Ω → Tendsto (fun y => L.w (trT P g₀ y)) (𝓝[Ω] x) (𝓝 0)) →
        ContDiffOn ℝ 2 (glueMet Ω g₀ g') M) := by
  classical
  have hK0 : ∀ M, 0 ≤ K M := fun M => by have := hK.2 M; linarith
  -- the glued metric
  set g : Pt m → Mat4 := glueMet Ω g₀ g'
  have hgi : ∀ x ∈ Ω, g x = g' x := fun x hx => glueMet_in hx
  have hgo : ∀ x, x ∉ Ω → g x = g₀ x := fun x hx => glueMet_out hx
  have hev : ∀ x ∈ Ω, ∀ᶠ y in 𝓝 x, g y = g' y := fun x hx => by
    filter_upwards [hΩ.mem_nhds hx] with y hy using hgi y hy
  have hpd : ∀ x ∈ Ω, ∀ a b, (fun y => g y a b) =ᶠ[𝓝 x] fun y => g' y a b := fun x hx a b => by
    filter_upwards [hev x hx] with y hy; rw [hy]
  have hpd2 : ∀ x ∈ Ω, ∀ c d a b, pd P c (pd P d fun y => g y a b) x = pd P c (pd P d fun y => g' y a b) x :=
    fun x hx c d a b => by
      refine pd_congr P ?_
      filter_upwards [(hpd x hx a b).eventuallyEq_nhds] with y hy
      exact pd_congr P hy
  have hen : ∀ x ∈ Ω, energy P g x = energy P g' x ∧ trT P g x = trT P g' x := fun x hx => energy_congr P (hev x hx)
  have hei : ∀ x ∈ Ω, einstein P g x = einstein P g' x := fun x hx => by
    have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 := (hen x hx).1
    rw [energy, energy] at h1
    exact smul_right_injective _ (inv_ne_zero h8) h1
  have hg2 : ContDiffOn ℝ 2 g Ω := hC.metric_C2.congr hgi
  have hclose : ∀ x ∈ Ω, C1Le P g₀ g x (η' x) := fun x hx => by
    refine ⟨fun a b => ?_, fun c a b => ?_⟩
    · show |g x a b - g₀ x a b| ≤ _
      rw [hgi x hx]; exact hC.close_g x hx a b
    · rw [pd_congr P (hpd x hx a b)]; exact hC.close_dg x hx c a b
  have hG : Glued P Ω g₀ g := by
    refine ⟨hΩ, hgo, h.smooth_g.of_le two_le_infty, hg2, fun x hx y hy => ⟨?_, fun c a b => ?_⟩⟩
    · exact (hclose x hx).1.mono (e3 x hx y hy)
    · exact ((hclose x hx).2 c a b).trans (e3 x hx y hy)
  have hD2 : ∀ x ∈ Ω, ∀ N, 1 ≤ N → SCl P L N g₀ J₀ x → D2Le P g₀ g x (K N * L.w (trT P g₀ x)) := fun x hx N hN hc => by
    intro c d a b
    rw [hpd2 x hx]; exact (hB x hx N hN hc).1 c d a b
  have hall := EdgeBound.all P hΩ h hE
  have hc11 := hG.c11 hP hM hg₀ (fun x hx => by
    obtain ⟨K₀, k1, r, hr, k2⟩ := hall x hx
    refine ⟨K K₀ * K₀, r, hr, fun y hy hyΩ c d a b => ?_⟩
    obtain ⟨c1, c2, -⟩ := k2 y hy hyΩ
    exact (hD2 y hyΩ K₀ k1 c1 c d a b).trans (mul_le_mul_of_nonneg_left c2 (hK0 _)))
  have hcont : ∀ {q : Pt m → Mat4}, (∀ a b, C11On (fun x => q x a b) M) → ContinuousOn q M := fun hq =>
    continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => (hq a b).diff.continuousOn
  have hgc := hcont hc11
  have hg₀c := hcont hg₀
  -- the current
  set j : Pt m → Vec4 := gluedCurrent P L Ω j₀ g u with hj
  have hcu : ∀ x ∈ Ω, current P L g u x = current P L g' u x := fun x hx => by
    simp only [current, (hen x hx).2]
  have hji : ∀ x ∈ Ω, ∀ a, j x a = dens g' (current P L g' u) x a := fun x hx a => by
    simp only [hj, gluedCurrent, ite_eq_left hx, dens, hcu x hx, hgi x hx]
  have hjo : ∀ x, x ∉ Ω → j x = j₀ x := fun x hx => by simp only [hj, gluedCurrent, ite_eq_right hx]
  have hdet' : ∀ x ∈ Ω, (g' x).det ≠ 0 := fun x hx => (hC.lorentz x hx).isUnit_det.ne_zero
  have htc : ContinuousOn (trT P g') Ω := (continuousOn_energy P hΩ hC.metric_C2 hdet').2
  have hnc : ContinuousOn (fun x => L.n (trT P g' x)) Ω := L.smooth_n.continuousOn.comp htc hC.trace_mem
  have hdc : ∀ a, ContinuousOn (fun x => dens g' (current P L g' u) x a) Ω := fun a => by
    have h1 : ContinuousOn (fun x => √|(g' x).det|) Ω :=
      ((continuous_id.matrix_det.comp_continuousOn hC.metric_C2.continuousOn).abs).sqrt
    exact h1.mul (hnc.mul (continuousOn_pi.1 hC.velocity_cont a))
  have hdc₀ : ∀ a, ContinuousOn (fun x => dens g₀ J₀ x a) Ω := fun a => by
    have h1 : ContinuousOn (fun x => √|(g₀ x).det|) Ω :=
      ((continuous_id.matrix_det.comp_continuousOn h.smooth_g.continuousOn).abs).sqrt
    exact h1.mul (continuousOn_pi.1 h.smooth_J.continuousOn a)
  have hloc : ∀ a, LocallyIntegrableOn (fun x => j x a) M := fun a => by
    have h1 : (fun x => j x a) = fun x => Ω.indicator (fun x => dens g' (current P L g' u) x a - dens g₀ J₀ x a) x
        + j₀ x a := by
      ext x
      by_cases hx : x ∈ Ω
      · rw [Set.indicator_of_mem hx, hji x hx, hjJ x hx]; ring
      · rw [Set.indicator_of_notMem hx, hjo x hx, zero_add]
    rw [h1]
    refine (locInt_indicator hΩ ((hdc a).sub (hdc₀ a)) fun x hx => ?_).add (hj₀.locInt a)
    obtain ⟨K₀, k1, r, hr, k2⟩ := hall x hx
    obtain ⟨D, d0, r₁, hr₁, d1⟩ := abs_det_bound hx hM hgc
    obtain ⟨D', d0', r₂, hr₂, d2⟩ := abs_det_bound hx hM hg₀c
    refine ⟨D * (K K₀ * K₀) + D' * (K₀ * K₀), min r (min r₁ r₂), by positivity, fun y hy hyΩ => ?_⟩
    have y1 : y ∈ Metric.ball x r := Metric.ball_subset_ball (min_le_left _ _) hy
    have y2 : y ∈ Metric.ball x r₁ := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy
    have y3 : y ∈ Metric.ball x r₂ := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy
    obtain ⟨c1, -, c3⟩ := k2 y y1 hyΩ
    have b1 : |current P L g' u y a| ≤ K K₀ * K₀ :=
      ((hB y hyΩ K₀ k1 c1).2.2 a).trans (mul_le_mul_of_nonneg_left c3 (hK0 _))
    have b2 : |J₀ y a| ≤ K₀ * K₀ := (c1.J_le a).trans (mul_le_mul_of_nonneg_left c3 (by linarith))
    have b3 := d1 y y2
    have b4 := d2 y y3
    rw [hgi y hyΩ] at b3
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · show |√|(g' y).det| * current P L g' u y a| ≤ _
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul b3 b1 (abs_nonneg _) d0
    · show |√|(g₀ y).det| * J₀ y a| ≤ _
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul b4 b2 (abs_nonneg _) d0'
  obtain ⟨k1, k2⟩ := glue_conserved P (M := M) hΩ (j₀ := j₀) (j := j) (B := B') hj₀ hjo hloc hC.potential_cont
    hC.potential_antisymm (fun a b x hx y hy => (hC.potential_small x hx a b).trans (e3 x hx y hy))
    (fun φ hφ a => by
      rw [← hC.potential_eq φ hφ a]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport φ
      · simp only [hji x (hφ.2.2 hx), hjJ x (hφ.2.2 hx)]
      · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero])
  have hBin : ∀ x a b, Ω.indicator B' x a b = Ω.indicator (fun x => B' x a b) x := fun x a b => by
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; rfl
  refine ⟨⟨hgo, hG, hc11, fun x hx => ?_, hg2, hC.velocity_cont, fun x hx => ?_, fun x hx => ?_,
    fun x hx a b => ?_, fun x hx hxΩ => ?_, fun x hx => ⟨⟨(hclose x hx).1.mono (e2 x hx).2, fun c a b =>
      ((hclose x hx).2 c a b).trans (e2 x hx).2⟩, ?_⟩, k2, fun x hx => Set.indicator_of_notMem hx _,
    hC.potential_cont.congr fun x hx => Set.indicator_of_mem hx _, fun x a b => ?_,
    fun x hx a b => ?_, fun φ hφ a => ?_⟩, fun x hx N hN hc => ⟨hD2 x hx N hN hc, (hB x hx N hN hc).2.1, ?_⟩,
    fun hg₀2 hw => ?_⟩
  · by_cases hxΩ : x ∈ Ω
    · rw [hgi x hxΩ]; exact hC.lorentz x hxΩ
    · rw [hgo x hxΩ]; exact hlor x hx
  · rw [hgi x hx]; exact hC.unit x hx
  · rw [(hen x hx).2]; exact hC.trace_mem x hx
  · rw [hei x hx, (hen x hx).2, hgi x hx]; exact hC.einstein_eq x hx a b
  · have h1 : ContDiffAt ℝ 1 g₀ x := by
      refine contDiffAt_pi.2 fun a => contDiffAt_pi.2 fun b => ?_
      exact ((hg₀ a b).contDiffOn hM).contDiffAt (hM.mem_nhds hx)
    exact (hG.einstein_off hxΩ h1 (hlor x hx).isUnit_det.ne_zero).1
  · rw [(hen x hx).2]; exact (hC.close_t x hx).trans (e2 x hx).2
  · by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx]; exact hC.potential_antisymm x a b
    · rw [Set.indicator_of_notMem hx]; simp
  · rw [Set.indicator_of_mem hx]; exact (hC.potential_small x hx a b).trans (e2 x hx).2
  · rw [k1 φ hφ a]
    simp only [hBin]
  · rw [hcu x hx]; exact (hB x hx N hN hc).2.2
  · refine hG.c2 hP hM hg₀2 fun x hx hxΩ ε hε => ?_
    obtain ⟨K₀, k1, r, hr, k2⟩ := hall x hx
    have h1 : ∀ᶠ y in 𝓝[Ω] x, L.w (trT P g₀ y) < ε / K K₀ :=
      (hw x hx hxΩ).eventually (gt_mem_nhds (div_pos hε (by have := hK.2 K₀; linarith)))
    obtain ⟨r', hr', h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min r r', by positivity, fun y hy hyΩ c d a b => ?_⟩
    obtain ⟨c1, -, -⟩ := k2 y (Metric.ball_subset_ball (min_le_left _ _) hy) hyΩ
    have h3 : L.w (trT P g₀ y) < ε / K K₀ := h2 ⟨Metric.ball_subset_ball (min_le_right _ _) hy, hyΩ⟩
    refine (hD2 y hyΩ K₀ k1 c1 c d a b).trans ?_
    have h4 : 0 < K K₀ := by have := hK.2 K₀; linarith
    calc K K₀ * L.w (trT P g₀ y) ≤ K K₀ * (ε / K K₀) := mul_le_mul_of_nonneg_left h3.le h4.le
      _ = ε := by field_simp

/-- `boundary_step` without the direction of time. -/
theorem boundary_step_aux (hP : Dirs P) : ∃ K : ℝ → ℝ, IsConst K ∧ ∀ (L : Law) (M Ω : Set (Pt m)) (g₀ : Pt m → Mat4)
    (J₀ j₀ : Pt m → Vec4) (η : Pt m → ℝ), IsOpen M → IsOpen Ω → Ω ⊆ M → StrictSub P L Ω g₀ J₀ →
    (∀ a b, C11On (fun x => g₀ x a b) M) → (∀ x ∈ M, IsLorentzian (g₀ x)) →
    WeakDivFree P M j₀ → (∀ x ∈ Ω, ∀ a, j₀ x a = dens g₀ J₀ x a) → EdgeBound P L M Ω g₀ J₀ →
    ContinuousOn η Ω → (∀ x ∈ Ω, 0 < η x) →
    ∃ g u B, Filled P L M Ω g₀ j₀ η g u B ∧ (∀ x ∈ Ω, BoundedBy P L K g₀ J₀ g u x) ∧
      (ContDiffOn ℝ 2 g₀ M → (∀ x ∈ M, x ∉ Ω → Tendsto (fun y => L.w (trT P g₀ y)) (𝓝[Ω] x) (𝓝 0)) →
        ContDiffOn ℝ 2 g M) := by
  obtain ⟨K, hK, hmain⟩ := flexibility_bounded P hP
  refine ⟨K, hK, ?_⟩
  intro L M Ω g₀ J₀ j₀ η hM hΩ hΩM h hg₀ hlor hj₀ hjJ hE hη hη0
  obtain ⟨η', e1, e2, e3⟩ := exists_bdry_radius hΩ hη hη0
  obtain ⟨g', u, B', hC, hB⟩ := hmain L Ω g₀ J₀ η' hΩ h e1 fun x hx => (e2 x hx).1
  exact ⟨_, u, _, filled_of_solution P hP hK hM hΩ hΩM h hg₀ hlor hj₀ hjJ hE e2 e3 hC hB⟩

variable {P}

/-- A glued solution is on `Ω` a solution in the sense of Theorem A. -/
theorem Filled.conclusion {L : Law} {M Ω : Set (Pt m)} {g₀ g : Pt m → Mat4} {J₀ j₀ : Pt m → Vec4} {η : Pt m → ℝ}
    {u : Pt m → Vec4} {B : Pt m → Mat4} (h : Filled P L M Ω g₀ j₀ η g u B) (hΩM : Ω ⊆ M)
    (hj : ∀ x ∈ Ω, ∀ a, j₀ x a = dens g₀ J₀ x a) : Conclusion P L Ω g₀ J₀ η g u B := by
  have ht : ∀ φ, IsTest Ω φ → IsTest M φ := fun φ hφ => ⟨hφ.1, hφ.2.1, hφ.2.2.trans hΩM⟩
  refine ⟨h.metric_C2, h.velocity_cont, fun x hx => h.lorentz x (hΩM hx), h.unit, h.trace_mem, h.einstein_in,
    fun φ hφ => ?_, fun x hx => (h.close x hx).1.1, fun x hx => (h.close x hx).1.2, fun x hx => (h.close x hx).2,
    h.potential_cont, h.potential_antisymm, h.potential_small, fun φ hφ a => ?_⟩
  · rw [← h.conserved.eq φ (ht φ hφ)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show ∑ a, dens g (current P L g u) x a * pd P a φ x = ∑ a, gluedCurrent P L Ω j₀ g u x a * pd P a φ x
    by_cases hx : x ∈ Ω
    · simp only [gluedCurrent, ite_eq_left hx]
    · simp only [pd_eq_zero_of_notMem P fun h => hx (hφ.2.2 h), mul_zero]
  · rw [← h.potential_eq φ (ht φ hφ) a]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (dens g (current P L g u) x a - dens g₀ J₀ x a) * φ x = (gluedCurrent P L Ω j₀ g u x a - j₀ x a) * φ x
    by_cases hx : x ∈ Ω
    · simp only [gluedCurrent, ite_eq_left hx, hj x hx a]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h), mul_zero, mul_zero]

/-- **No default values.** Where `g₀` is twice differentiable, `g` is twice differentiable, at every point of the space, points of
the boundary of `Ω` included: all derivatives in the curvature formulas exist. -/
theorem Filled.twice_differentiable {L : Law} {M Ω : Set (Pt m)} {g₀ g : Pt m → Mat4} {j₀ : Pt m → Vec4} {η : Pt m → ℝ}
    {u : Pt m → Vec4} {B : Pt m → Mat4} (h : Filled P L M Ω g₀ j₀ η g u B) {x : Pt m}
    (h₀ : ∀ a b, DifferentiableAt ℝ (fun y => g₀ y a b) x ∧ ∀ d, DifferentiableAt ℝ (pd P d fun y => g₀ y a b) x) (a b : Fin 4) :
    DifferentiableAt ℝ (fun y => g y a b) x ∧ ∀ d, DifferentiableAt ℝ (pd P d fun y => g y a b) x := by
  have hG := h.glued
  by_cases hx : x ∈ Ω
  · have h1 := hG.at₁ hx a b
    exact ⟨h1.differentiableAt two_ne_zero, fun d => B1_pd_differentiableAt P h1 d⟩
  · have key : ∀ {f f₀ : Pt m → ℝ}, DifferentiableAt ℝ f₀ x → (∀ y, |f y - f₀ y| ≤ ‖y - x‖ ^ 2) → DifferentiableAt ℝ f x :=
      fun {f f₀} h1 h2 => by
        have h3 : (fun y => f y - f₀ y) =O[𝓝 x] fun y => ‖y - x‖ ^ 2 := by
          refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)
          rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖y - x‖ ^ 2), one_mul]; exact h2 y
        have h4 := h1.add (h3.hasFDerivAt one_lt_two).differentiableAt
        exact h4.congr_of_eventuallyEq (Eventually.of_forall fun y => by
          show f y = f₀ y + (f y - f₀ y)
          ring)
    exact ⟨key (h₀ a b).1 fun y => (hG.close_all hx y).1 a b, fun d => key ((h₀ a b).2 d) fun y => (hG.close_all hx y).2 d a b⟩

/-- A smaller radius is better. -/
theorem Filled.mono {L : Law} {M Ω : Set (Pt m)} {g₀ g : Pt m → Mat4} {j₀ : Pt m → Vec4} {η η' : Pt m → ℝ}
    {u : Pt m → Vec4} {B : Pt m → Mat4} (h : Filled P L M Ω g₀ j₀ η' g u B) (hη : ∀ x ∈ Ω, η' x ≤ η x) :
    Filled P L M Ω g₀ j₀ η g u B :=
  { h with
    close := fun x hx => ⟨⟨(h.close x hx).1.1.mono (hη x hx), fun c a b => ((h.close x hx).1.2 c a b).trans (hη x hx)⟩,
      (h.close x hx).2.trans (hη x hx)⟩
    potential_small := fun x hx a b => (h.potential_small x hx a b).trans (hη x hx) }

/-- **The matter moves into the future defined by `J₀`**: on `Ω` the field `J₀` is timelike for `g`, and `u` is in the same time cone
of `g` as `J₀`; also `g₀(u, J₀) < 0`. -/
def Future (Ω : Set (Pt m)) (g₀ : Pt m → Mat4) (J₀ : Pt m → Vec4) (g : Pt m → Mat4) (u : Pt m → Vec4) : Prop :=
  ∀ x ∈ Ω, ip (g x) (J₀ x) (J₀ x) < 0 ∧ ip (g x) (u x) (J₀ x) < 0 ∧ ip (g₀ x) (u x) (J₀ x) < 0

variable (P)

/-- **The boundary step** (Lemmas 5.4 and 5.5 of the paper, for the solutions of Theorem A). `M` is open, `Ω ⊆ M` is
open, `g₀` is a Lorentzian metric of class `C^{1,1}` on `M`, `j₀` a conserved current density on `M`; on `Ω` they come
from a strict subsolution `(g₀, J₀)` that satisfies the condition at the boundary. Then for every positive continuous
`η` on `Ω` there is an exact solution in `Ω` that is glued into `g₀` without a layer; the matter moves into the future defined
by `J₀`. If moreover `g₀` is `C²` on `M` and `w₀ → 0` at the points of `M` outside `Ω`, then `g` is `C²` on `M`. The function `K`
depends on `P` only. -/
theorem boundary_step (hP : Dirs P) : ∃ K : ℝ → ℝ, IsConst K ∧ ∀ (L : Law) (M Ω : Set (Pt m)) (g₀ : Pt m → Mat4)
    (J₀ j₀ : Pt m → Vec4) (η : Pt m → ℝ), IsOpen M → IsOpen Ω → Ω ⊆ M → StrictSub P L Ω g₀ J₀ →
    (∀ a b, C11On (fun x => g₀ x a b) M) → (∀ x ∈ M, IsLorentzian (g₀ x)) →
    WeakDivFree P M j₀ → (∀ x ∈ Ω, ∀ a, j₀ x a = dens g₀ J₀ x a) → EdgeBound P L M Ω g₀ J₀ →
    ContinuousOn η Ω → (∀ x ∈ Ω, 0 < η x) →
    ∃ g u B, Filled P L M Ω g₀ j₀ η g u B ∧ (∀ x ∈ Ω, BoundedBy P L K g₀ J₀ g u x) ∧ Future Ω g₀ J₀ g u ∧
      (ContDiffOn ℝ 2 g₀ M → (∀ x ∈ M, x ∉ Ω → Tendsto (fun y => L.w (trT P g₀ y)) (𝓝[Ω] x) (𝓝 0)) →
        ContDiffOn ℝ 2 g M) := by
  obtain ⟨K, hK, h⟩ := boundary_step_aux P hP
  refine ⟨K, hK, ?_⟩
  intro L M Ω g₀ J₀ j₀ η hM hΩ hΩM hs hg₀ hlor hj₀ hjJ hE hη hη0
  obtain ⟨η', e1, e2, e3⟩ := orientation_of_close P hΩ hs hη hη0
  obtain ⟨g, u, B, h1, h2, h3⟩ := h L M Ω g₀ J₀ j₀ η' hM hΩ hΩM hs hg₀ hlor hj₀ hjJ hE e1 fun x hx => (e2 x hx).1
  exact ⟨g, u, B, h1.mono fun x hx => (e2 x hx).2, h2, e3 g u B (h1.conclusion hΩM hjJ), h3⟩

end Flexibility
