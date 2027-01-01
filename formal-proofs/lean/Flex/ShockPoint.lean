import Flex.ShockPrep
import Flex.LocalPerturb

/-!
# The situation near a point of a shock

`Behind`: the hypotheses at a point `q` of the surface `F = 0` on the side `F > 0` (behind the shock).
`Behind.local_data`: in a small ball the smooth fields behind the shock, continued across the surface, satisfy the pointwise
conditions of a strict subsolution for the isentrope `s = s₁`, and all signs are fixed with constants.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Shock

/-- **Behind a shock.** `q` is a point of the surface `F = 0`. On the side `F > 0` of the surface in the open set `U ∋ q`
the metric `g` and the fluid `f` are equal to fields `gb`, `z = (ε, n)`, `ub`, which are smooth in `U` ("smooth up to the
surface"). The state `z(q)` belongs to the gas, and the fluid crosses the surface from `F < 0` to `F > 0`: `u^a ∂_a F > 0`. -/
structure Behind (G : Gas) (g : Pt 4 → Mat4) (f : Fluid) (F : Pt 4 → ℝ) (U : Set (Pt 4)) (gb : Pt 4 → Mat4)
    (z : Pt 4 → ℝ × ℝ) (ub : Pt 4 → Vec4) (q : Pt 4) : Prop where
  isOpen_U : IsOpen U
  mem_U : q ∈ U
  smooth_F : ContDiff ℝ ∞ F
  F_q : F q = 0
  smooth_g : ContDiffOn ℝ ∞ gb U
  symm_g : ∀ x ∈ U, (gb x).IsSymm
  smooth_z : ContDiffOn ℝ ∞ z U
  smooth_u : ContDiffOn ℝ ∞ ub U
  eq_g : ∀ x ∈ U, 0 < F x → g x = gb x
  eq_f : ∀ x ∈ U, 0 < F x → f.ε x = (z x).1 ∧ f.n x = (z x).2 ∧ f.u x = ub x
  state : z q ∈ G.D
  cross : 0 < fderiv ℝ F q (ub q)

/-- **Ahead of the shock**, on the side `F < 0` in `U`, almost everywhere: the entropy per particle is at most `s₁`, or there
is no matter, and the current crosses the surface in the same direction, `n u^a ∂_a F ≥ c |n u|`. -/
def Ahead (f : Fluid) (F : Pt 4 → ℝ) (U : Set (Pt 4)) (s₁ : ℝ) : Prop :=
  ∃ c > 0, ∀ᵐ x, x ∈ U → F x < 0 → (f.n x = 0 ∨ f.s x ≤ s₁) ∧ c * ‖f.J x‖ ≤ fderiv ℝ F x (f.J x)

namespace Behind
variable {G : Gas} {g : Pt 4 → Mat4} {f : Fluid} {F : Pt 4 → ℝ} {U : Set (Pt 4)} {gb : Pt 4 → Mat4} {z : Pt 4 → ℝ × ℝ}
  {ub : Pt 4 → Vec4} {q : Pt 4} {M : Set (Pt 4)}

lemma nhds_U (h : Behind G g f F U gb z ub q) : U ∈ 𝓝 q := h.isOpen_U.mem_nhds h.mem_U
lemma cont_g (h : Behind G g f F U gb z ub q) : ContinuousAt gb q := h.smooth_g.continuousOn.continuousAt h.nhds_U
lemma cont_z (h : Behind G g f F U gb z ub q) : ContinuousAt z q := h.smooth_z.continuousOn.continuousAt h.nhds_U
lemma cont_u (h : Behind G g f F U gb z ub q) : ContinuousAt ub q := h.smooth_u.continuousOn.continuousAt h.nhds_U

/-- Points of the side `F > 0` come arbitrarily near to `q`. -/
lemma tendsto_ray (h : Behind G g f F U gb z ub q) :
    Tendsto (fun t : ℝ => q + t • ub q) (𝓝[>] 0) (𝓝 q) ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < F (q + t • ub q) := by
  refine ⟨?_, eventually_pos_ray h.smooth_F h.F_q h.cross⟩
  have h1 : Continuous fun t : ℝ => q + t • ub q := by fun_prop
  have h2 := (h1.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using h2

/-- The gas behind the shock: pressure and entropy are functions of `z = (ε, n)`. -/
lemma law_eq (h : Behind G g f F U gb z ub q) (hS : GasSolution G M g f) {x : Pt 4} (hx : x ∈ U) (hF : 0 < F x)
    (hM : x ∈ M) (hz : z x ∈ G.D) : f.p x = G.p (z x) ∧ f.s x = G.s (z x) := by
  obtain ⟨h1, h2, -⟩ := h.eq_f x hx hF
  have h3 := hS.law x hM
  rw [h1, h2] at h3
  rcases h3 with ⟨-, h4, h5⟩ | ⟨-, -, h4⟩
  · exact ⟨h4, h5⟩
  · exact absurd h4 (G.n_pos _ hz).ne'

/-- The part of `U` behind the shock where the state belongs to the gas. -/
def side (_h : Behind G g f F U gb z ub q) (M : Set (Pt 4)) : Set (Pt 4) := {x | x ∈ U ∩ M ∧ 0 < F x ∧ z x ∈ G.D}

lemma isOpen_side (h : Behind G g f F U gb z ub q) (hM : IsOpen M) : IsOpen (h.side M) := by
  have h1 : h.side M = (U ∩ z ⁻¹' G.D) ∩ (M ∩ F ⁻¹' Set.Ioi 0) := by
    ext x; simp only [side, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]; tauto
  rw [h1]
  exact (h.smooth_z.continuousOn.isOpen_inter_preimage h.isOpen_U G.isOpen_D).inter
    (hM.inter (isOpen_Ioi.preimage h.smooth_F.continuous))

/-- Behind the shock Einstein's equations hold at every point. -/
theorem energy_eq (h : Behind G g f F U gb z ub q) (hM : IsOpen M) (hS : GasSolution G M g f) :
    ∀ x ∈ h.side M, energy std gb x = fluidT (gb x) (z x).1 (G.p (z x)) (ub x) ∧
      energy std g x = fluidT (g x) (f.ε x) (f.p x) (f.u x) := by
  have ho := h.isOpen_side hM
  have hsub : h.side M ⊆ U := fun x hx => hx.1.1
  have hgg : ∀ x ∈ h.side M, g x = gb x := fun x hx => h.eq_g x hx.1.1 hx.2.1
  have hdet : ∀ x ∈ h.side M, (gb x).det ≠ 0 := fun x hx => by
    rw [← hgg x hx]; exact (hS.lorentz x hx.1.2).isUnit_det.ne_zero
  have hE := (contDiffOn_energy std ho (h.smooth_g.mono hsub) hdet).1
  have hpc : ContinuousOn (fun x => G.p (z x)) (h.side M) :=
    G.smooth_p.continuousOn.comp (h.smooth_z.continuousOn.mono hsub) fun x hx => hx.2.2
  have hzc : ContinuousOn z (h.side M) := h.smooth_z.continuousOn.mono hsub
  have hic : ContinuousOn (fun x => (gb x)⁻¹) (h.side M) := fun x hx => by
    refine ContinuousAt.comp_continuousWithinAt (g := fun A : Mat4 => A⁻¹) (f := gb) ?_
      ((h.smooth_g.continuousOn.mono hsub) x hx)
    exact continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hdet x hx))
  have huc : ∀ a, ContinuousOn (fun x => ub x a) (h.side M) := fun a =>
    (continuous_apply a).comp_continuousOn (h.smooth_u.continuousOn.mono hsub)
  have hcongr : ∀ x ∈ h.side M, energy std g x = energy std gb x := fun x hx =>
    (energy_congr std (by filter_upwards [ho.mem_nhds hx] with y hy using hgg y hy)).1
  have key : ∀ x ∈ h.side M, energy std gb x = fluidT (gb x) (z x).1 (G.p (z x)) (ub x) := fun x hx => by
    ext a b
    refine eq_of_ae ho (A := fun x => energy std gb x a b) (B := fun x => fluidT (gb x) (z x).1 (G.p (z x)) (ub x) a b)
      (contDiffOn_entry hE a b).continuousOn ?_ ?_ x hx
    · simp only [fluidT, Matrix.add_apply, Matrix.smul_apply, dyad_apply, smul_eq_mul]
      exact (((continuous_fst.comp_continuousOn hzc).add hpc).mul ((huc a).mul (huc b))).add
        (hpc.mul ((continuous_apply b).comp_continuousOn ((continuous_apply a).comp_continuousOn hic)))
    · filter_upwards [hS.einstein_eq] with y hy hys
      obtain ⟨e1, e2, e3⟩ := h.eq_f y hys.1.1 hys.2.1
      have h1 := energy_of_einstein (hy hys.1.2)
      rw [hcongr y hys, hgg y hys, e1, e3, (h.law_eq hS hys.1.1 hys.2.1 hys.1.2 hys.2.2).1] at h1
      rw [h1]
  refine fun x hx => ⟨key x hx, ?_⟩
  obtain ⟨e1, e2, e3⟩ := h.eq_f x hx.1.1 hx.2.1
  rw [hcongr x hx, key x hx, hgg x hx, e1, e3, (h.law_eq hS hx.1.1 hx.2.1 hx.1.2 hx.2.2).1]

/-- The values at the point `q` itself. -/
theorem at_q (h : Behind G g f F U gb z ub q) (hM : IsOpen M) (hS : GasSolution G M g f) (hq : q ∈ M) :
    IsLorentzian (gb q) ∧ ip (gb q) (ub q) (ub q) = -1 ∧
      energy std gb q = fluidT (gb q) (z q).1 (G.p (z q)) (ub q) := by
  obtain ⟨hr, hrF⟩ := h.tendsto_ray
  have hside : ∀ᶠ t in 𝓝[>] (0:ℝ), q + t • ub q ∈ h.side M := by
    filter_upwards [hrF, hr.eventually h.nhds_U, hr.eventually (hM.mem_nhds hq),
      hr.eventually (h.cont_z.eventually (G.isOpen_D.mem_nhds h.state))] with t h1 h2 h3 h4
    exact ⟨⟨h2, h3⟩, h1, h4⟩
  have hgq : gb q = g q := by
    have h1 : Tendsto (fun t : ℝ => g (q + t • ub q)) (𝓝[>] 0) (𝓝 (g q)) :=
      ((hS.continuousOn hM).continuousOn.continuousAt (hM.mem_nhds hq)).tendsto.comp hr
    have h2 : Tendsto (fun t : ℝ => gb (q + t • ub q)) (𝓝[>] 0) (𝓝 (gb q)) := h.cont_g.tendsto.comp hr
    refine tendsto_nhds_unique (h2.congr' ?_) h1
    filter_upwards [hside] with t ht using (h.eq_g _ ht.1.1 ht.2.1).symm
  have hl : IsLorentzian (gb q) := hgq ▸ hS.lorentz q hq
  refine ⟨hl, ?_, ?_⟩
  · have h1 : Tendsto (fun x => ip (gb x) (ub x) (ub x)) (𝓝 q) (𝓝 (ip (gb q) (ub q) (ub q))) :=
      tendsto_ip h.cont_g.tendsto h.cont_u.tendsto h.cont_u.tendsto
    refine tendsto_nhds_unique (h1.comp hr) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hside] with t ht
    have h2 := hS.unit _ ht.1.2
    rw [h.eq_g _ ht.1.1 ht.2.1, (h.eq_f _ ht.1.1 ht.2.1).2.2] at h2
    exact h2.symm
  · -- a neighbourhood where the determinant is not zero
    have hdq : (gb q).det ≠ 0 := hl.isUnit_det.ne_zero
    set V := U ∩ (fun x => (gb x).det) ⁻¹' {0}ᶜ with hV
    have hVo : IsOpen V := (continuous_id.matrix_det.comp_continuousOn h.smooth_g.continuousOn).isOpen_inter_preimage
      h.isOpen_U isOpen_compl_singleton
    have hE := (contDiffOn_energy std hVo (h.smooth_g.mono Set.inter_subset_left) fun x hx => hx.2).1
    have hEq : Tendsto (energy std gb) (𝓝 q) (𝓝 (energy std gb q)) :=
      hE.continuousOn.continuousAt (hVo.mem_nhds ⟨h.mem_U, hdq⟩)
    have hpq : Tendsto (fun x => G.p (z x)) (𝓝 q) (𝓝 (G.p (z q))) :=
      ((G.smooth_p.continuousOn.continuousAt (G.isOpen_D.mem_nhds h.state)).tendsto).comp h.cont_z.tendsto
    have hiq : Tendsto (fun x => (gb x)⁻¹) (𝓝 q) (𝓝 (gb q)⁻¹) :=
      (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdq)).tendsto.comp
        h.cont_g.tendsto
    ext a b
    have h1 : Tendsto (fun x => energy std gb x a b) (𝓝 q) (𝓝 (energy std gb q a b)) :=
      ((continuous_apply b).tendsto _).comp (((continuous_apply a).tendsto _).comp hEq)
    have h2 : Tendsto (fun x => fluidT (gb x) (z x).1 (G.p (z x)) (ub x) a b) (𝓝 q)
        (𝓝 (fluidT (gb q) (z q).1 (G.p (z q)) (ub q) a b)) := by
      have hu : ∀ a, Tendsto (fun x => ub x a) (𝓝 q) (𝓝 (ub q a)) := fun a =>
        ((continuous_apply a).tendsto _).comp h.cont_u.tendsto
      simp only [fluidT, Matrix.add_apply, Matrix.smul_apply, dyad_apply, smul_eq_mul]
      exact ((((continuous_fst.tendsto _).comp h.cont_z.tendsto).add hpq).mul ((hu a).mul (hu b))).add
        (hpq.mul (((continuous_apply b).tendsto _).comp (((continuous_apply a).tendsto _).comp hiq)))
    refine tendsto_nhds_unique (h1.comp hr) ((h2.comp hr).congr' ?_)
    filter_upwards [hside] with t ht
    simp only [Function.comp_apply]
    rw [(h.energy_eq hM hS _ ht).1]

/-- **The local data.** In a ball around `q` with radius `ρ`: the fields behind the shock are the smooth data of a strict
subsolution for the isentrope `L` with the entropy `s₁`; the flow crosses all surfaces `F = const`; and for traces with
distance `≤ d` from the given one the state of the isentrope has smaller `ε, p, n`, by at least `κ`, and bounds `w₀, K`. -/
theorem local_data (h : Behind G g f F U gb z ub q) (hM : IsOpen M) (hS : GasSolution G M g f) (hq : q ∈ M) {s₁ : ℝ}
    {z' : ℝ × ℝ} (hs : s₁ < G.s (z q)) (hW : G.CondW (z q) s₁ z') {N : Set (Pt 4)} (hN : N ∈ 𝓝 q) :
    ∃ (L : Law) (ρ c κ d w₀ K : ℝ), G.IsIsentrope s₁ L ∧ 0 < ρ ∧ 0 < c ∧ 0 < κ ∧ 0 < d ∧ 0 < w₀ ∧
      ∀ x ∈ Metric.ball q ρ, x ∈ U ∩ M ∩ N ∧ z x ∈ G.D ∧ s₁ ≤ G.s (z x) ∧ IsLorentzian (gb x) ∧
        L.StrictAt (gb x) (energy std gb x) ((z x).2 • ub x) ∧ 0 < fderiv ℝ F x (ub q) ∧
        c * ‖ub x‖ ≤ fderiv ℝ F x (ub x) ∧
        ∀ t, |t - trT std gb x| ≤ d → L.ε t ≤ (z x).1 - κ ∧ L.p t ≤ G.p (z x) - κ ∧ L.n t ≤ (z x).2 - κ ∧
          w₀ ≤ L.ε t + L.p t ∧ |L.ε t| ≤ K ∧ |L.p t| ≤ K ∧ |L.n t| ≤ K := by
  obtain ⟨hl, hu, hT⟩ := h.at_q hM hS hq
  obtain ⟨L, hL, l1, l2, l3, l4⟩ := G.exists_isentrope hW.mem hW.sound
  have htr : 3 * G.p z' - z'.1 = 3 * G.p (z q) - (z q).1 := by linarith [hW.trace]
  rw [htr] at l1 l2 l3 l4
  rw [hW.entropy] at hL
  set t₀ := 3 * G.p (z q) - (z q).1 with ht₀
  have hstr := strictAt_of_condW h.state hW l1 l2 l3 l4 hl hu
  rw [← hT] at hstr
  have hdq : (gb q).det ≠ 0 := hl.isUnit_det.ne_zero
  have htq : trT std gb q = t₀ := by rw [trT, hT, gtr_fluidT hl hu]
  -- continuity at `q`
  set V := U ∩ (fun x => (gb x).det) ⁻¹' {0}ᶜ with hV
  have hVo : IsOpen V := (continuous_id.matrix_det.comp_continuousOn h.smooth_g.continuousOn).isOpen_inter_preimage
    h.isOpen_U isOpen_compl_singleton
  have hVq : V ∈ 𝓝 q := hVo.mem_nhds ⟨h.mem_U, hdq⟩
  obtain ⟨hE, hEt⟩ := contDiffOn_energy std hVo (h.smooth_g.mono Set.inter_subset_left) fun x hx => hx.2
  have cE : Tendsto (energy std gb) (𝓝 q) (𝓝 (energy std gb q)) := hE.continuousOn.continuousAt hVq
  have ct : Tendsto (trT std gb) (𝓝 q) (𝓝 t₀) := htq ▸ (hEt.continuousOn.continuousAt hVq).tendsto
  have c1 : Tendsto (fun x => (z x).1) (𝓝 q) (𝓝 (z q).1) := (continuous_fst.tendsto _).comp h.cont_z.tendsto
  have c2 : Tendsto (fun x => (z x).2) (𝓝 q) (𝓝 (z q).2) := (continuous_snd.tendsto _).comp h.cont_z.tendsto
  have cp : Tendsto (fun x => G.p (z x)) (𝓝 q) (𝓝 (G.p (z q))) :=
    ((G.smooth_p.continuousOn.continuousAt (G.isOpen_D.mem_nhds h.state)).tendsto).comp h.cont_z.tendsto
  have cs : Tendsto (fun x => G.s (z x)) (𝓝 q) (𝓝 (G.s (z q))) :=
    ((G.smooth_s.continuousOn.continuousAt (G.isOpen_D.mem_nhds h.state)).tendsto).comp h.cont_z.tendsto
  have cd1 : Tendsto (fun x => fderiv ℝ F x (ub q)) (𝓝 q) (𝓝 (fderiv ℝ F q (ub q))) :=
    ((h.smooth_F.continuous_fderiv (by simp)).clm_apply continuous_const).tendsto q
  have cd2 : Tendsto (fun x => fderiv ℝ F x (ub x)) (𝓝 q) (𝓝 (fderiv ℝ F q (ub q))) :=
    ((h.smooth_F.continuous_fderiv (by simp)).continuousAt.clm_apply h.cont_u).tendsto
  have cn : Tendsto (fun x => ‖ub x‖) (𝓝 q) (𝓝 ‖ub q‖) := h.cont_u.tendsto.norm
  -- the constants
  set A := fderiv ℝ F q (ub q) with hA
  have hA0 : 0 < A := h.cross
  have hk1 := hW.ε_lt; have hk2 := hW.p_lt; have hk3 := hW.n_lt
  set κ := min ((z q).1 - z'.1) (min (G.p (z q) - G.p z') ((z q).2 - z'.2)) / 3 with hκ
  have hκ0 : 0 < κ := div_pos (lt_min (by linarith) (lt_min (by linarith) (by linarith))) (by norm_num)
  have hκ1 : 3 * κ ≤ (z q).1 - z'.1 := by rw [hκ, mul_div_cancel₀ _ (by norm_num)]; exact min_le_left _ _
  have hκ2 : 3 * κ ≤ G.p (z q) - G.p z' := by
    rw [hκ, mul_div_cancel₀ _ (by norm_num)]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : 3 * κ ≤ (z q).2 - z'.2 := by
    rw [hκ, mul_div_cancel₀ _ (by norm_num)]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hw' : 0 < z'.1 + G.p z' := G.w_pos _ hW.mem
  have hI := L.isOpen_I.mem_nhds l1
  have lε : Tendsto L.ε (𝓝 t₀) (𝓝 z'.1) := l2 ▸ (L.smooth_ε.continuousOn.continuousAt hI).tendsto
  have lp : Tendsto L.p (𝓝 t₀) (𝓝 (G.p z')) := l3 ▸ (L.smooth_p.continuousOn.continuousAt hI).tendsto
  have ln : Tendsto L.n (𝓝 t₀) (𝓝 z'.2) := l4 ▸ (L.smooth_n.continuousOn.continuousAt hI).tendsto
  set K := |z'.1| + |G.p z'| + |z'.2| + 1 with hK
  have e1 : ∀ᶠ t in 𝓝 t₀, L.ε t < z'.1 + κ ∧ L.p t < G.p z' + κ ∧ L.n t < z'.2 + κ ∧
      (z'.1 + G.p z') / 2 < L.ε t + L.p t ∧ |L.ε t| < K ∧ |L.p t| < K ∧ |L.n t| < K := by
    have a1 := abs_nonneg z'.1; have a2 := abs_nonneg (G.p z'); have a3 := abs_nonneg z'.2
    filter_upwards [lε.eventually (gt_mem_nhds (by linarith : z'.1 < z'.1 + κ)),
      lp.eventually (gt_mem_nhds (by linarith : G.p z' < G.p z' + κ)),
      ln.eventually (gt_mem_nhds (by linarith : z'.2 < z'.2 + κ)),
      (lε.add lp).eventually (lt_mem_nhds (by linarith : (z'.1 + G.p z') / 2 < z'.1 + G.p z')),
      lε.abs.eventually (gt_mem_nhds (by linarith : |z'.1| < K)),
      lp.abs.eventually (gt_mem_nhds (by linarith : |G.p z'| < K)),
      ln.abs.eventually (gt_mem_nhds (by linarith : |z'.2| < K))] with t b1 b2 b3 b4 b5 b6 b7
    exact ⟨b1, b2, b3, b4, b5, b6, b7⟩
  obtain ⟨e, he, he'⟩ := Metric.eventually_nhds_iff.1 e1
  have hu0 : 0 < ‖ub q‖ + 1 := by positivity
  set c := A / 2 / (‖ub q‖ + 1) with hc
  have hc0 : 0 < c := by positivity
  have hsym : ∀ᶠ x in 𝓝 q, (gb x).IsSymm := by filter_upwards [h.nhds_U] with x hx using h.symm_g x hx
  have ev : ∀ᶠ x in 𝓝 q, x ∈ U ∩ M ∩ N ∧ z x ∈ G.D ∧ s₁ ≤ G.s (z x) ∧ IsLorentzian (gb x) ∧
        L.StrictAt (gb x) (energy std gb x) ((z x).2 • ub x) ∧ 0 < fderiv ℝ F x (ub q) ∧
        c * ‖ub x‖ ≤ fderiv ℝ F x (ub x) ∧
        ∀ t, |t - trT std gb x| ≤ e / 2 → L.ε t ≤ (z x).1 - κ ∧ L.p t ≤ G.p (z x) - κ ∧ L.n t ≤ (z x).2 - κ ∧
          (z'.1 + G.p z') / 2 ≤ L.ε t + L.p t ∧ |L.ε t| ≤ K ∧ |L.p t| ≤ K ∧ |L.n t| ≤ K := by
    have g1 := h.cont_g.tendsto.eventually (D2_lorentzian_eventually hl)
    have g2 := Loc.strictAt_eventually L hstr hdq h.cont_g.tendsto cE (c2.smul h.cont_u.tendsto)
    have g3 : ∀ᶠ x in 𝓝 q, |trT std gb x - t₀| < e / 2 := by
      have := Metric.tendsto_nhds.1 ct (e / 2) (half_pos he)
      simpa [Real.dist_eq] using this
    filter_upwards [h.nhds_U, hM.mem_nhds hq, hN, h.cont_z.eventually (G.isOpen_D.mem_nhds h.state),
      cs.eventually (lt_mem_nhds hs), hsym, hsym.eventually_nhds, g1, g2, g3, cd1.eventually (lt_mem_nhds hA0),
      cd2.eventually (lt_mem_nhds (half_lt_self hA0)), cn.eventually (gt_mem_nhds (by linarith : ‖ub q‖ < ‖ub q‖ + 1)),
      c1.eventually (lt_mem_nhds (by linarith : (z q).1 - κ < (z q).1)),
      cp.eventually (lt_mem_nhds (by linarith : G.p (z q) - κ < G.p (z q))),
      c2.eventually (lt_mem_nhds (by linarith : (z q).2 - κ < (z q).2))]
      with x x1 x2 x3 x4 x5 x6 x6' x7 x8 x9 x10 x11 x12 x13 x14 x15
    have hlx := x7 x6
    refine ⟨⟨⟨x1, x2⟩, x3⟩, x4, x5.le, hlx, x8 x6 ?_, x10, ?_, fun t ht => ?_⟩
    · exact energy_isSymm std ((h.smooth_g.contDiffAt (h.isOpen_U.mem_nhds x1)).of_le (by simp)) x6'
        hlx.isUnit_det.ne_zero
    · refine le_trans ?_ x11.le
      calc c * ‖ub x‖ ≤ c * (‖ub q‖ + 1) := mul_le_mul_of_nonneg_left x12.le hc0.le
        _ = A / 2 := by rw [hc, div_mul_cancel₀ _ hu0.ne']
    · have h1 : dist t t₀ < e := by
        rw [Real.dist_eq]
        calc |t - t₀| ≤ |t - trT std gb x| + |trT std gb x - t₀| := abs_sub_le _ _ _
          _ < e := by linarith
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := he' h1
      exact ⟨by linarith, by linarith, by linarith, b4.le, b5.le, b6.le, b7.le⟩
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff_ball.1 ev
  exact ⟨L, ρ, c, κ, e / 2, (z'.1 + G.p z') / 2, K, hL, hρ, hc0, hκ0, half_pos he, half_pos hw', hρ'⟩

end Behind
end Shock
end Flexibility
