import Flex.DataAssemblyOut

/-!
# Package 5 (Assembly), part 3: the exact solutions

`Back b K₀` collects what the packages 1 to 4 say about the background on `slab b`. `exists_back` obtains it. `exists_exact` applies
`boundary_step` in the mixing region with the isentrope `s = K`. `Exact.sol`: with the cold gas outside and the entropy `K` inside
the result is a solution on the slab, with entropy production `≥ 0`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Data
open Shock Loc
namespace Asm

/-- The part of the mixing region in the slab. -/
def mixR (b : ℝ) : Set (Pt 4) := slab b ∩ wedge

lemma isOpen_mixR (b : ℝ) : IsOpen (mixR b) := (isOpen_slab b).inter isOpen_wedge
lemma mixR_subset (b : ℝ) : mixR b ⊆ slab b := Set.inter_subset_left

/-- **The background on `slab b`**, as the packages 1 to 4 give it. -/
structure Back (b K₀ : ℝ) : Prop where
  dust : DustStatement
  b_pos : 0 < b
  K_ge : 1 ≤ K₀
  sub : ∀ (K : ℝ) (hK : K ∈ Set.Ioc (0:ℝ) 1), StrictSub std (isen K hK.1.le) (mixR b) bG bJ
  edge : ∀ (K : ℝ) (hK : K ∈ Set.Ioc (0:ℝ) 1), ∀ x ∈ mixR b, SCl std (isen K hK.1.le) K₀ bG bJ x ∧
    (isen K hK.1.le).w (trT std bG x) ≤ K₀ ∧ (isen K hK.1.le).n (trT std bG x) ≤ K₀
  c11 : ∀ a c, C11On (fun x => bG x a c) (slab b)
  lor : ∀ x ∈ slab b, IsLorentzian (bG x)
  near : ∀ x ∈ slab b, MLe (bG x - mink) (1 / 100)
  out : ∀ x ∈ slab b, x ∉ wedge → 0 < str (x 0) |x 1| ∧ 0 < rad (x 0) |x 1|
  null : volume (wedgeC \ wedge) = 0
  mas_pos : ∀ x ∈ slab b, 0 < 5 * |x 1| + 4 * x 0 → 0 < mas (psi (x 0) |x 1|)
  cur : WeakDivFree std (slab b) bj
  dens : ∀ x ∈ mixR b, ∀ a, bj x a = dens bG bJ x a
  J_pos : ∀ x ∈ mixR b, 0 < bJ x 0
  inflow : ∀ φ, IsTest (slab b) φ → (∀ x, 0 ≤ φ x) → ∫ x in wedge, ∑ a, bj x a * pd std a φ x ≤ 0

/-- **The packages 1 to 4 give the background for a small `b`.** -/
theorem exists_back (hD : DustStatement) (hS : StrictStatement) (hM : MetricStatement) (hC : CurrentStatement) :
    ∃ b K₀, Back b K₀ := by
  obtain ⟨hMF, b₀, hb₀, h3⟩ := hM hD
  obtain ⟨hCF, b₁, hb₁, h4⟩ := hC
  obtain ⟨τ, hτ, K₀, hK₀, h2⟩ := hS.2 bG bj hMF hCF fun x _ => blk_symm _ _ _ _
  set b := min b₀ (min b₁ τ) with hb
  have hb0 : 0 < b := lt_min hb₀ (lt_min hb₁ hτ)
  obtain ⟨m1, m2, m3, m4⟩ := h3 b ⟨hb0, min_le_left _ _⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := h4 b ⟨hb0, (min_le_right _ _).trans (min_le_left _ _)⟩
  have ht : ∀ x ∈ mixR b, x 0 < τ := fun x hx =>
    ((le_abs_self _).trans_lt hx.1.1).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hdet : ∀ x ∈ slab b, (bG x).det ≠ 0 := fun x hx => (m3 x hx).1.isUnit_det.ne_zero
  have hdens : ∀ x ∈ mixR b, ∀ a, bj x a = Flexibility.dens bG bJ x a := fun x hx a =>
    (undens_dens (hdet x hx.1) a).symm
  have hJ : ContDiffOn ℝ ∞ bJ (mixR b) := by
    have h5 : ContDiffOn ℝ ∞ (fun x => √|(bG x).det|) (mixR b) := contDiffOn_sqrtDet m2 fun x hx => hdet x hx.1
    exact (h5.inv fun x hx => (Real.sqrt_pos.2 (abs_pos.2 (hdet x hx.1))).ne').smul c1
  refine ⟨b, K₀, hD, hb0, hK₀, fun K hK => ⟨m2, hJ, fun x hx => (m3 x hx.1).1, fun x hx => ?_, fun x hx =>
    (h2 K hK x hx.2 (ht x hx)).2.1⟩, fun K hK x hx => (h2 K hK x hx.2 (ht x hx)).2.2, m1, fun x hx => (m3 x hx).1,
    fun x hx => (m3 x hx).2.1, fun x hx hxw => ?_, m4, c3, c4, hdens, fun x hx => ?_, c5⟩
  · rw [← (c2 x hx).1]
    refine Finset.sum_congr rfl fun a _ => pd_congr std ?_
    filter_upwards [(isOpen_mixR b).mem_nhds hx] with y hy using (hdens y hy a).symm
  · obtain ⟨-, -, h5, h6⟩ := m3 x hx
    rw [bS, ite_eq_right hxw] at h5 h6
    exact ⟨by linarith, by linarith⟩
  · have h5 := (c2 x hx).2
    show 0 < (√|(bG x).det|)⁻¹ * bj x 0
    have := Real.sqrt_pos.2 (abs_pos.2 (hdet x hx.1))
    positivity

/-- **The exact solution for the entropy `K`** in the mixing region, glued into the background. -/
structure Exact (b C K : ℝ) (hK : K ∈ Set.Ioc (0:ℝ) 1) (g : Pt 4 → Mat4) (u : Pt 4 → Vec4) : Prop where
  fill : ∃ B, Filled std (isen K hK.1.le) (slab b) (mixR b) bG bj (fun _ => 1 / 100) g u B
  vel_le : ∀ x ∈ mixR b, VLe (u x) C
  fut : Future (mixR b) bG bJ g u

theorem exists_exact {b K₀ : ℝ} (h : Back b K₀) : ∃ C, ∀ (K : ℝ) (hK : K ∈ Set.Ioc (0:ℝ) 1), ∃ g u, Exact b C K hK g u := by
  obtain ⟨Kf, -, H⟩ := boundary_step std dirs_std
  refine ⟨Kf K₀, fun K hK => ?_⟩
  have hE : EdgeBound std (isen K hK.1.le) (slab b) (mixR b) bG bJ := fun x _ _ =>
    ⟨K₀, h.K_ge, 1, one_pos, fun y _ hy => h.edge K hK y hy⟩
  obtain ⟨g, u, B, h1, h2, h3, -⟩ := H (isen K hK.1.le) (slab b) (mixR b) bG bJ bj (fun _ => 1 / 100) (isOpen_slab b)
    (isOpen_mixR b) (mixR_subset b) (h.sub K hK) h.c11 h.lor h.cur h.dens hE continuousOn_const fun _ _ => by norm_num
  exact ⟨g, u, ⟨B, h1⟩, fun x hx => (h2 x hx K₀ h.K_ge (h.edge K hK x hx).1).2.1, h3⟩

/-! ## The fluid -/

/-- The cold gas and the vacuum outside the mixing region. -/
def cold : Fluid := ⟨rho, fun _ => 0, rho, fun _ => 0, vel⟩

/-- The gas with entropy `K` in the mixing region; its trace `3p - ε = -n` is that of the metric. -/
def hotF (K : ℝ) (g : Pt 4 → Mat4) (u : Pt 4 → Vec4) : Fluid where
  ε x := -trT std g x + K * (-trT std g x) ^ (4 / 3 : ℝ)
  p x := K * (-trT std g x) ^ (4 / 3 : ℝ) / 3
  n x := -trT std g x
  s _ := K
  u := u

/-- The fluid of the solution with the entropy `K`. -/
def fl (b K : ℝ) (g : Pt 4 → Mat4) (u : Pt 4 → Vec4) : Fluid := (hotF K g u).mix (mixR b) cold

lemma fl_in {b K : ℝ} {g : Pt 4 → Mat4} {u : Pt 4 → Vec4} {x : Pt 4} (hx : x ∈ mixR b) :
    (fl b K g u).ε x = -trT std g x + K * (-trT std g x) ^ (4 / 3 : ℝ) ∧
    (fl b K g u).p x = K * (-trT std g x) ^ (4 / 3 : ℝ) / 3 ∧ (fl b K g u).n x = -trT std g x ∧ (fl b K g u).s x = K ∧
    (fl b K g u).u x = u x := Fluid.mix_on hx

lemma fl_out {b K : ℝ} {g : Pt 4 → Mat4} {u : Pt 4 → Vec4} {x : Pt 4} (hx : x ∉ mixR b) :
    (fl b K g u).ε x = rho x ∧ (fl b K g u).p x = 0 ∧ (fl b K g u).n x = rho x ∧ (fl b K g u).s x = 0 ∧
    (fl b K g u).u x = vel x := ⟨mix_off hx, mix_off hx, mix_off hx, mix_off hx, mix_off hx⟩

lemma notMem_wedge {b : ℝ} {x : Pt 4} (hx : x ∈ slab b) (h : x ∉ mixR b) : x ∉ wedge := fun hw => h ⟨hx, hw⟩

namespace Exact
variable {b K₀ C K : ℝ} {hK : K ∈ Set.Ioc (0:ℝ) 1} {g : Pt 4 → Mat4} {u : Pt 4 → Vec4}

lemma off (e : Exact b C K hK g u) {x : Pt 4} (hx : x ∉ mixR b) : g x = bG x := by
  obtain ⟨B, h⟩ := e.fill; exact h.off x hx

lemma lor (e : Exact b C K hK g u) {x : Pt 4} (hx : x ∈ slab b) : IsLorentzian (g x) := by
  obtain ⟨B, h⟩ := e.fill; exact h.lorentz x hx

/-- The metrics are near Minkowski space. -/
lemma near (h : Back b K₀) (e : Exact b C K hK g u) {x : Pt 4} (hx : x ∈ slab b) : MLe (g x - mink) (1 / 50) := by
  obtain ⟨B, hF⟩ := e.fill
  intro a c
  have h1 := abs_le.1 (h.near x hx a c)
  by_cases hxm : x ∈ mixR b
  · have h2 := abs_le.1 ((hF.close x hxm).1.1 a c)
    rw [Matrix.sub_apply] at h1 h2 ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [e.off hxm]; exact abs_le.2 ⟨by linarith, by linarith⟩

/-- In the mixing region the trace is negative and bounded. -/
lemma trace (h : Back b K₀) (e : Exact b C K hK g u) {x : Pt 4} (hx : x ∈ mixR b) :
    0 < -trT std g x ∧ -trT std g x ≤ K₀ + 1 := by
  obtain ⟨B, hF⟩ := e.fill
  have h1 : trT std g x < 0 := hF.trace_mem x hx
  have h2 := abs_le.1 (hF.close x hx).2
  have h3 : -trT std bG x ≤ K₀ := (h.edge K hK x hx).2.2
  exact ⟨by linarith, by linarith⟩

/-- **Einstein's equations at every point that is not on the boundary of the mixing region.** -/
theorem einstein_pt (h : Back b K₀) (e : Exact b C K hK g u) {x : Pt 4} (hx : x ∈ slab b) (hw : x ∈ wedge ∨ x ∉ wedgeC)
    (a c : Fin 4) : einstein std g x a c = 8 * Real.pi * (((fl b K g u).ε x + (fl b K g u).p x) *
      ((fl b K g u).u x a * (fl b K g u).u x c) + (fl b K g u).p x * (g x)⁻¹ a c) := by
  obtain ⟨B, hF⟩ := e.fill
  by_cases hxm : x ∈ mixR b
  · obtain ⟨f1, f2, -, -, f5⟩ := fl_in (K := K) (g := g) (u := u) hxm
    rw [f1, f2, f5]; exact hF.einstein_in x hxm a c
  · obtain ⟨f1, f2, -, -, f5⟩ := fl_out (K := K) (g := g) (u := u) hxm
    have h1 := notMem_wedge hx hxm
    have h2 := h.out x hx h1
    rw [f1, f2, f5, hF.einstein_out x hx hxm, e.off hxm]
    exact einstein_of_energy (energy_out h.dust (hw.resolve_left h1) h2.1 h2.2) a c

lemma current (h : Back b K₀) (e : Exact b C K hK g u) {x : Pt 4} (hx : x ∈ slab b) :
    Flexibility.dens g (fl b K g u).J x = gluedCurrent std (isen K hK.1.le) (mixR b) bj g u x := by
  ext a
  by_cases hxm : x ∈ mixR b
  · obtain ⟨-, -, f3, -, f5⟩ := fl_in (K := K) (g := g) (u := u) hxm
    simp only [Flexibility.dens, Fluid.J, f3, f5, gluedCurrent, ite_eq_left hxm]; rfl
  · obtain ⟨-, -, f3, -, f5⟩ := fl_out (K := K) (g := g) (u := u) hxm
    have h1 := notMem_wedge hx hxm
    have h2 := h.out x hx h1
    simp only [Flexibility.dens, Fluid.J, f3, f5, gluedCurrent, ite_eq_right hxm, e.off hxm]
    exact dens_out h1 h2.1 h2.2 a

/-- All fluid variables are bounded near every point of the slab. -/
lemma bdd (h : Back b K₀) (e : Exact b C K hK g u) {x : Pt 4} (hx : x ∈ slab b) :
    ∃ R : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ slab b → (fl b K g u).Le y R := by
  have h1 : ∃ R : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∉ wedge → |rho y| ≤ R := by
    by_cases hxw : x ∈ wedge
    · obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 isOpen_wedge x hxw
      exact ⟨0, r, hr, fun y hy hyw => absurd (h1 hy) hyw⟩
    · obtain ⟨h2, h3⟩ := h.out x hx hxw
      obtain ⟨r, hr, h4⟩ := rho_bdd h.dust h2 h3
      exact ⟨_, r, hr, fun y hy _ => h4 y hy⟩
  obtain ⟨R, r, hr, hR⟩ := h1
  have hN : 0 ≤ K₀ + 1 := by have := h.K_ge; linarith
  have hN' : 0 ≤ (K₀ + 1) ^ (4 / 3 : ℝ) := Real.rpow_nonneg hN _
  have hR0 := abs_nonneg R
  have hC0 := abs_nonneg C
  refine ⟨(K₀ + 1) + (K₀ + 1) ^ (4 / 3 : ℝ) + |C| + |R| + 2, r, hr, fun y hy hys => ?_⟩
  by_cases hym : y ∈ mixR b
  · obtain ⟨f1, f2, f3, f4, f5⟩ := fl_in (K := K) (g := g) (u := u) hym
    obtain ⟨t1, t2⟩ := e.trace h hym
    have q0 : 0 ≤ (-trT std g y) ^ (4 / 3 : ℝ) := Real.rpow_nonneg t1.le _
    have q1 : (-trT std g y) ^ (4 / 3 : ℝ) ≤ (K₀ + 1) ^ (4 / 3 : ℝ) := Real.rpow_le_rpow t1.le t2 (by norm_num)
    have q2 : 0 ≤ K * (-trT std g y) ^ (4 / 3 : ℝ) := mul_nonneg hK.1.le q0
    have q3 : K * (-trT std g y) ^ (4 / 3 : ℝ) ≤ (K₀ + 1) ^ (4 / 3 : ℝ) := (mul_le_of_le_one_left q0 hK.2).trans q1
    have hK1 := hK.1
    have hK2 := hK.2
    unfold Fluid.Le
    rw [f1, f2, f3, f4, f5]
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩, (pi_norm_le_iff_of_nonneg (by linarith)).2 fun k => ?_⟩
    have := (e.vel_le y hym k).trans (le_abs_self C)
    rw [Real.norm_eq_abs]; linarith
  · obtain ⟨f1, f2, f3, f4, f5⟩ := fl_out (K := K) (g := g) (u := u) hym
    have q1 := (hR y hy (notMem_wedge hys hym)).trans (le_abs_self R)
    have q2 := vel_norm y
    unfold Fluid.Le
    rw [f1, f2, f3, f4, f5, abs_zero]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma law (h : Back b K₀) (e : Exact b C K hK g u) {x : Pt 4} (hx : x ∈ slab b) :
    coldGas.At ((fl b K g u).ε x) ((fl b K g u).p x) ((fl b K g u).n x) ((fl b K g u).s x) := by
  by_cases hxm : x ∈ mixR b
  · obtain ⟨f1, f2, f3, f4, -⟩ := fl_in (K := K) (g := g) (u := u) hxm
    have ht : trT std g x ∈ (isen K hK.1.le).I := by
      have := (e.trace h hxm).1
      show trT std g x < 0
      linarith
    obtain ⟨q1, q2, q3⟩ := isen_isIsentrope hK.1.le _ ht
    rw [f1, f2, f3, f4]
    exact Or.inl ⟨q1, q2.symm, q3.symm⟩
  · obtain ⟨f1, f2, f3, f4, -⟩ := fl_out (K := K) (g := g) (u := u) hxm
    rw [f1, f2, f3, f4]
    rcases le_or_gt (5 * |x 1| + 4 * x 0) 0 with h1 | h1
    · exact Or.inr ⟨rho_flat h1, rfl, rho_flat h1⟩
    · have h2 := h.out x hx (notMem_wedge hx hxm)
      have h3 := rho_pos (h.mas_pos x hx h1) h2.1 h2.2
      refine Or.inl ⟨⟨h3, ?_⟩, ?_, ?_⟩
      · show rho x < 4 * rho x; linarith
      · show 0 = (rho x - rho x) / 3; ring
      · show 0 = (rho x - rho x) * rho x ^ (-(4 / 3) : ℝ); ring

lemma unit (h : Back b K₀) (e : Exact b C K hK g u) {x : Pt 4} (hx : x ∈ slab b) :
    ip (g x) ((fl b K g u).u x) ((fl b K g u).u x) = -1 := by
  obtain ⟨B, hF⟩ := e.fill
  by_cases hxm : x ∈ mixR b
  · rw [(fl_in hxm).2.2.2.2]; exact hF.unit x hxm
  · have h1 := notMem_wedge hx hxm
    have h2 := h.out x hx h1
    rw [(fl_out hxm).2.2.2.2, e.off hxm]; exact vel_unit h.dust h1 h2.1 h2.2

end Exact

/-- A current density only matters on `M`. -/
lemma weakDivFree_congr {M : Set (Pt 4)} (hM : IsOpen M) {j j' : Pt 4 → Vec4} (h : WeakDivFree std M j)
    (e : ∀ x ∈ M, j' x = j x) : WeakDivFree std M j' := by
  refine ⟨fun a x hx => ?_, fun φ hφ => ?_⟩
  · obtain ⟨t, ht, h1⟩ := h.locInt a x hx
    refine ⟨t ∩ M, inter_mem ht self_mem_nhdsWithin, ?_⟩
    refine (h1.mono_set Set.inter_subset_left).congr ?_
    have h2 : ∀ᵐ y ∂volume.restrict M, y ∈ M := ae_restrict_mem hM.measurableSet
    have h3 := h2.filter_mono (ae_mono (Measure.restrict_mono (Set.inter_subset_right : t ∩ M ⊆ M) le_rfl))
    filter_upwards [h3] with y hy
    simp only [e y hy]
  · rw [← h.eq φ hφ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · simp only [e x (hφ.2.2 hx)]
    · simp only [pd_eq_zero_of_notMem std hx, mul_zero]

/-- **The entropy production.** `j` and `j₀` are conserved and equal outside `Ω`; the particles of `j₀` flow into `Ω`. Then the
entropy that is `K` in `Ω` and `0` outside is produced with a nonnegative rate. -/
lemma entropy_sign {M Ω : Set (Pt 4)} (hΩ : IsOpen Ω) {j j₀ : Pt 4 → Vec4} (h : WeakDivFree std M j)
    (h₀ : WeakDivFree std M j₀) (e : ∀ x ∈ M, x ∉ Ω → j x = j₀ x) {φ : Pt 4 → ℝ} (hφ : IsTest M φ)
    (hin : ∫ x in Ω, ∑ a, j₀ x a * pd std a φ x ≤ 0) : ∫ x in Ω, ∑ a, j x a * pd std a φ x ≤ 0 := by
  have hi : ∀ {q : Pt 4 → Vec4}, WeakDivFree std M q → Integrable fun x => ∑ a, q x a * pd std a φ x := fun hq =>
    integrable_finsetSum _ fun a _ =>
      have h := isTest_pd std hφ a
      locInt_mul (hq.locInt a) h.1.continuous h.2.1 h.2.2
  have h1 := integral_add_compl hΩ.measurableSet (hi h)
  have h2 := integral_add_compl hΩ.measurableSet (hi h₀)
  rw [h.eq φ hφ] at h1
  rw [h₀.eq φ hφ] at h2
  have h3 : ∫ x in Ωᶜ, ∑ a, j x a * pd std a φ x = ∫ x in Ωᶜ, ∑ a, j₀ x a * pd std a φ x := by
    refine setIntegral_congr_fun hΩ.measurableSet.compl fun x hx => ?_
    by_cases hxs : x ∈ tsupport φ
    · simp only [e x (hφ.2.2 hxs) hx]
    · simp only [pd_eq_zero_of_notMem std hxs, mul_zero]
  linarith

/-- **The solution with the entropy `K`** on the slab, with conserved particles and entropy production `≥ 0`. -/
theorem Exact.sol {b K₀ C K : ℝ} {hK : K ∈ Set.Ioc (0:ℝ) 1} {g : Pt 4 → Mat4} {u : Pt 4 → Vec4} (h : Back b K₀)
    (e : Exact b C K hK g u) : GasSolution coldGas (slab b) g (fl b K g u) := by
  obtain ⟨B, hF⟩ := e.fill
  have hΩ := isOpen_mixR b
  have hdet : ∀ x ∈ mixR b, (g x).det ≠ 0 := fun x hx => (e.lor hx.1).isUnit_det.ne_zero
  have htc : ContinuousOn (fun x => -trT std g x) (mixR b) := (continuousOn_energy std hΩ hF.metric_C2 hdet).2.neg
  have hpc : ContinuousOn (fun x => (-trT std g x) ^ (4 / 3 : ℝ)) (mixR b) :=
    htc.rpow_const fun x _ => Or.inr (by norm_num)
  have ms : ∀ {q : Pt 4 → ℝ}, ContinuousOn q (mixR b) → AEStronglyMeasurable q (volume.restrict (mixR b)) := fun hq =>
    hq.aestronglyMeasurable hΩ.measurableSet
  have mr : AEStronglyMeasurable rho (volume.restrict (slab b)) := (measurable_rho h.dust).aestronglyMeasurable
  have hpart : WeakDivFree std (slab b) (Flexibility.dens g (fl b K g u).J) :=
    weakDivFree_congr (isOpen_slab b) hF.conserved fun x hx => e.current h hx
  refine ⟨hF.c11, hF.lorentz, fun x hx => e.unit h hx, fun x hx => e.law h hx,
    mix_meas hΩ (ms (htc.add (continuousOn_const.mul hpc))) mr,
    mix_meas hΩ (ms ((continuousOn_const.mul hpc).div_const 3)) aestronglyMeasurable_const, mix_meas hΩ (ms htc) mr,
    mix_meas hΩ aestronglyMeasurable_const aestronglyMeasurable_const,
    mix_meas hΩ (hF.velocity_cont.aestronglyMeasurable hΩ.measurableSet) measurable_vel.aestronglyMeasurable,
    fun x hx => e.bdd h hx, ?_, hpart, fun φ hφ hφ0 => ?_⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h.null] with x hx hxs
    refine e.einstein_pt h hxs ?_
    by_cases hw : x ∈ wedge
    · exact Or.inl hw
    · exact Or.inr fun hc => hx ⟨hc, hw⟩
  · have h1 : ∫ x in mixR b, ∑ a, bj x a * pd std a φ x ≤ 0 := by
      have h2 : ∫ x in wedge, ∑ a, bj x a * pd std a φ x = ∫ x in mixR b, ∑ a, bj x a * pd std a φ x := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_wedge.measurableSet Set.inter_subset_right fun x hx => ?_
        have h3 : x ∉ tsupport φ := fun hxs => hx.2 ⟨hφ.2.2 hxs, hx.1⟩
        simp only [pd_eq_zero_of_notMem std h3, mul_zero, Finset.sum_const_zero]
      rw [← h2]; exact h.inflow φ hφ hφ0
    have h2 := entropy_sign hΩ hpart h.cur (fun x hx hxm => by
      rw [e.current h hx, gluedCurrent, ite_eq_right hxm]) hφ h1
    have h3 : (fun x => (fl b K g u).s x * ∑ a, Flexibility.dens g (fl b K g u).J x a * pd std a φ x)
        = (mixR b).indicator fun x => K * ∑ a, Flexibility.dens g (fl b K g u).J x a * pd std a φ x := by
      ext x
      by_cases hx : x ∈ mixR b
      · rw [Set.indicator_of_mem hx, (fl_in hx).2.2.2.1]
      · rw [Set.indicator_of_notMem hx, (fl_out hx).2.2.2.1, zero_mul]
    rw [h3, integral_indicator hΩ.measurableSet, integral_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hK.1.le h2

end Asm
end Data
end Flexibility
