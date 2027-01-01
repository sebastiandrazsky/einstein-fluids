import Flex.ShockAir
import Flex.BoundaryEnergy

/-!
# Tests of the theorem on shocks: what `Bursts` and `continuum_of_solutions` say

The file was written separately from `Shock*.lean`, in order to test the statements there.

* `trivial_continuum`: the conclusion of `continuum_of_solutions` holds for EVERY solution and EVERY point, without a shock: one
  changes the fluid at a single point. So this cardinality statement alone has no content.
* `continuum_of_metrics`: from `Bursts` one gets a continuum of different METRICS, also for the example in air.
* `bursts_at`: `bursts` with the given number `s₁` of condition (W).
* `matter_conserved`: energy and momentum are conserved for every `GasSolution` (its definition does not say so).
* tests of the definitions: no `ShockPoint` where `s` is continuous; no `Bursts` in vacuum.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace AuditSmooth
open Flexibility Flexibility.Shock

variable {G : Gas} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {f : Fluid} {F : Pt 4 → ℝ} {q : Pt 4} {sₐ s_b : ℝ}

/-! ## 1. The cardinality statement is trivial -/

/-- The fluid, changed at the single point `q` to vacuum with the entropy value `r`. -/
def poke (f : Fluid) (q : Pt 4) (r : ℝ) : Fluid where
  ε := Function.update f.ε q 0
  p := Function.update f.p q 0
  n := Function.update f.n q 0
  s := Function.update f.s q r
  u := f.u

lemma ae_ne (q : Pt 4) : ∀ᵐ x : Pt 4, x ≠ q := by
  have h : (volume : Measure (Pt 4)) {q} = 0 := measure_singleton q
  exact compl_mem_ae_iff.2 h

lemma poke_off (f : Fluid) {q x : Pt 4} (r : ℝ) (h : x ≠ q) : (poke f q r).ε x = f.ε x ∧ (poke f q r).p x = f.p x ∧
    (poke f q r).n x = f.n x ∧ (poke f q r).s x = f.s x ∧ (poke f q r).u x = f.u x := by
  simp [poke, h]

/-- The poked fluid is again a solution in the sense of `GasSolution`. -/
theorem poke_solution (h : GasSolution G M g f) (q : Pt 4) (r : ℝ) : GasSolution G M g (poke f q r) := by
  have hne := ae_ne q
  have hJ : ∀ x, x ≠ q → (poke f q r).J x = f.J x := fun x hx => by
    obtain ⟨-, -, h3, -, h5⟩ := poke_off f r hx
    rw [Fluid.J, Fluid.J, h3, h5]
  refine ⟨h.c11, h.lorentz, h.unit, fun x hx => ?_, h.meas_ε.congr ?_, h.meas_p.congr ?_, h.meas_n.congr ?_, h.meas_s.congr ?_,
    h.meas_u, fun x hx => ?_, ?_, ⟨fun a => ?_, fun φ hφ => ?_⟩, fun φ hφ h0 => ?_⟩
  · by_cases hxq : x = q
    · subst hxq; right; simp [poke]
    · obtain ⟨h1, h2, h3, h4, -⟩ := poke_off f r hxq
      rw [h1, h2, h3, h4]; exact h.law x hx
  · filter_upwards [ae_restrict_of_ae hne] with x hx using (poke_off f r hx).1.symm
  · filter_upwards [ae_restrict_of_ae hne] with x hx using (poke_off f r hx).2.1.symm
  · filter_upwards [ae_restrict_of_ae hne] with x hx using (poke_off f r hx).2.2.1.symm
  · filter_upwards [ae_restrict_of_ae hne] with x hx using (poke_off f r hx).2.2.2.1.symm
  · obtain ⟨K, ρ, hρ, hK⟩ := h.bdd x hx
    refine ⟨max K |r|, ρ, hρ, fun y hy hyM => ?_⟩
    obtain ⟨k1, k2, k3, k4, k5⟩ := hK y hy hyM
    have hm := le_max_left K |r|
    have hK0 : 0 ≤ max K |r| := (abs_nonneg _).trans (k1.trans hm)
    by_cases hyq : y = q
    · subst hyq
      refine ⟨?_, ?_, ?_, ?_, k5.trans hm⟩ <;> simp [poke]
    · obtain ⟨h1, h2, h3, h4, h5⟩ := poke_off f r hyq
      rw [Fluid.Le, h1, h2, h3, h4, h5]
      exact ⟨k1.trans hm, k2.trans hm, k3.trans hm, k4.trans hm, k5.trans hm⟩
  · filter_upwards [hne, h.einstein_eq] with x hx he hxM a b
    obtain ⟨h1, h2, -, -, h5⟩ := poke_off f r hx
    rw [h1, h2, h5]; exact he hxM a b
  · refine (h.particles.locInt a).congr ?_
    filter_upwards [ae_restrict_of_ae hne] with x hx
    simp only [dens, hJ x hx]
  · rw [← h.particles.eq φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [hne] with x hx
    simp only [dens, hJ x hx]
  · refine le_of_eq_of_le (integral_congr_ae ?_) (h.entropy φ hφ h0)
    filter_upwards [hne] with x hx
    simp only [dens, hJ x hx, (poke_off f r hx).2.2.2.1]

/-- **The conclusion of `continuum_of_solutions` holds for every solution at every point**: no shock, no condition (W), no convex
integration; the metric is not changed at all. -/
theorem trivial_continuum (h : GasSolution G M g f) (hq : q ∈ M) {N : Set (Pt 4)} (hN : N ∈ 𝓝 q) :
    ∃ Q ⊆ M ∩ N, IsCompact Q ∧ Cardinal.continuum ≤ Cardinal.mk (SolutionsOutside G M g f Q) := by
  refine ⟨{q}, Set.singleton_subset_iff.2 ⟨hq, mem_of_mem_nhds hN⟩, isCompact_singleton, ?_⟩
  let Φ : ℝ → SolutionsOutside G M g f {q} := fun r => ⟨(g, poke f q r), poke_solution h q r, fun x hx =>
    ⟨rfl, poke_off f r hx⟩⟩
  have hinj : Function.Injective Φ := fun r r' hr => by
    have h1 : poke f q r = poke f q r' := congrArg (fun y : SolutionsOutside G M g f {q} => y.1.2) hr
    have h2 := congrFun (congrArg Fluid.s h1) q
    simpa [poke] using h2
  have h3 := Cardinal.mk_le_of_injective hinj
  rwa [Cardinal.mk_real] at h3

/-! ## 2. A continuum of metrics -/

/-- The metrics of the solutions with the gas `G` on `M` that are equal to `(g, f)` outside `Q`. -/
def MetricsOutside (G : Gas) (M : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid) (Q : Set (Pt 4)) : Set (Pt 4 → Mat4) :=
  {g' | ∃ f', (g', f') ∈ SolutionsOutside G M g f Q}

/-- **A continuum of different metrics.** This is not trivial in the way of `trivial_continuum`. (Different metrics can still be the
same metric in other coordinates; for this see `IsomMain.lean`.) -/
theorem continuum_of_metrics (h : Bursts G M g f F q sₐ s_b) {N : Set (Pt 4)} (hN : N ∈ 𝓝 q) : ∃ Q ⊆ M ∩ N, IsCompact Q ∧
    Cardinal.continuum ≤ Cardinal.mk (MetricsOutside G M g f Q) := by
  obtain ⟨s₁, -, -, h⟩ := h
  obtain ⟨O, Q, κ, hκ, hQ, hQM, hO, -, h⟩ := h N hN
  obtain ⟨gA, fA, h1, h2⟩ := h 1 one_pos
  refine ⟨Q, hQM, hQ, ?_⟩
  let Φ : (ℕ → Bool) → MetricsOutside G M g f Q := fun A => ⟨gA A, fA A, (h1 A).sol, fun x hx =>
    (h1 A).off x fun j _ hj => hx ((hO j).2.2.1 hj)⟩
  have hinj : Function.Injective Φ := fun A A' hAA => by
    by_contra hne
    obtain ⟨j, hj⟩ := h2 A A' hne
    obtain ⟨x, hx⟩ := (hO j).2.1
    have h3 : gA A = gA A' := congrArg (fun y : MetricsOutside G M g f Q => y.1) hAA
    exact (hj x hx).2 (by rw [h3])
  have h5 := Cardinal.mk_le_of_injective hinj
  have h6 : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by simp
  rwa [h6] at h5

/-- The example in air, with metrics counted. -/
theorem air_continuum_of_metrics : ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid), IsOpen M ∧ GasSolution air M g f ∧
    ∀ x : Pt 4, x 1 = 0 → x ∈ M ∧ ∀ N ∈ 𝓝 x, ∃ Q ⊆ M ∩ N, IsCompact Q ∧
      Cardinal.continuum ≤ Cardinal.mk (MetricsOutside air M g f Q) := by
  obtain ⟨M, g, f, hM, hS, h⟩ := air_bursts
  exact ⟨M, g, f, hM, hS, fun x hx => ⟨(h x hx).1, fun N hN => continuum_of_metrics (h x hx).2 hN⟩⟩

/-! ## 3. The entropy value is the given one -/

section
variable {U : Set (Pt 4)} {gb : Pt 4 → Mat4} {zb : Pt 4 → ℝ × ℝ} {ub : Pt 4 → Vec4} {za : Pt 4 → ℝ × ℝ} {ua : Pt 4 → Vec4}

/-- **`bursts` with the given entropy value `s₁`** (Theorem 3.7(ii) of paper 2; the statement `bursts` only says that some
value between `sₐ` and `s_b` occurs). -/
theorem bursts_at (hM : IsOpen M) (hS : GasSolution G M g f) (hq : q ∈ M) (h : ShockPoint G g f F U gb zb ub za ua q)
    {s₁ : ℝ} {z' : ℝ × ℝ} (h1 : G.s (za q) < s₁) (h2 : s₁ < G.s (zb q)) (hW : G.CondW (zb q) s₁ z') {N : Set (Pt 4)}
    (hN : N ∈ 𝓝 q) : ∃ (O : ℕ → Set (Pt 4)) (Q : Set (Pt 4)) (κ : ℝ), 0 < κ ∧ IsCompact Q ∧
    Q ⊆ M ∩ N ∧ (∀ j, IsOpen (O j) ∧ (O j).Nonempty ∧ O j ⊆ Q ∧ ∀ x ∈ O j, 0 < F x) ∧
    (∀ i j, i ≠ j → Disjoint (O i) (O j)) ∧
    ∀ η₀ > 0, ∃ (gA : (ℕ → Bool) → Pt 4 → Mat4) (fA : (ℕ → Bool) → Fluid),
      (∀ A, Member G M g f O s₁ κ η₀ A (gA A) (fA A)) ∧
      ∀ A A', A ≠ A' → ∃ j, ∀ x ∈ O j, κ ≤ |(fA A).ε x - (fA A').ε x| ∧ ¬gA A =ᶠ[𝓝 x] gA A' := by
  obtain ⟨r, hr, hrU, ha⟩ := h.ahead hM hS hq h1
  exact shock_family boundaryStep hM hS hq (h.behind.mono Metric.isOpen_ball (Metric.mem_ball_self hr) hrU) h2 hW ha hN

end

/-! ## 4. Energy and momentum -/

/-- **`∇_a T^{ab} = 0` for every `GasSolution`**, in the sense of distributions on `M`, for `T = (ε + p) u u + p g⁻¹`, shocks included. The
definition of `GasSolution` does not list this; it follows from Einstein's equations. -/
theorem matter_conserved (hM : IsOpen M) (h : GasSolution G M g f) :
    WeakDivT std M g fun x => fluidT (g x) (f.ε x) (f.p x) (f.u x) := by
  have h1 := weakDivT_c11 std hM h.c11 (fun x hx => (h.lorentz x hx).symm) fun x hx => (h.lorentz x hx).isUnit_det.ne_zero
  intro φ hφ e
  obtain ⟨h2, h3⟩ := h1 φ hφ e
  have h4 : divTInt std g (energy std g) φ e =ᵐ[volume] divTInt std g (fun x => fluidT (g x) (f.ε x) (f.p x) (f.u x)) φ e := by
    filter_upwards [h.einstein_eq] with x hx
    by_cases hxM : x ∈ M
    · simp only [divTInt, energy_of_einstein (hx hxM)]
    · have h5 : x ∉ tsupport φ := fun hc => hxM (hφ.2.2 hc)
      have h6 : φ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 h5
      have h7 : ∀ c, pd std c φ x = 0 := fun c => by rw [pd_congr std h6]; simp [pd]
      simp only [divTInt, h7, h6.self_of_nhds, mul_zero, Finset.sum_const_zero, add_zero]
  exact ⟨h2.congr h4, by rw [← integral_congr_ae h4]; exact h3⟩

/-! ## 5. Tests of the definitions -/

/-- `Bursts` is not always true: it is false in vacuum. -/
theorem no_bursts_vacuum (hn : ∀ x, f.n x = 0) : ¬Bursts G M g f F q sₐ s_b := by
  rintro ⟨s₁, -, -, h⟩
  obtain ⟨O, Q, κ, hκ, hQ, hQM, hO, -, h⟩ := h Set.univ univ_mem
  obtain ⟨gA, fA, h1, -⟩ := h 1 one_pos
  obtain ⟨x, hx⟩ := (hO 0).2.1
  have h2 := ((h1 fun _ => true).inside 0 rfl x hx).2.2.2.2.1
  have h3 := (h1 fun _ => true).sol.law x (hQM ((hO 0).2.2.1 hx)).1
  rw [hn x] at h2
  rcases h3 with ⟨h3, -, -⟩ | ⟨-, -, h3⟩
  · have := G.n_pos _ h3
    simp only at this
    linarith
  · linarith

/-- There is no `ShockPoint` at a point near which `ε` and `n` are continuous. -/
theorem no_shockPoint_of_continuous {U : Set (Pt 4)} {gb : Pt 4 → Mat4} {zb : Pt 4 → ℝ × ℝ} {ub : Pt 4 → Vec4}
    {za : Pt 4 → ℝ × ℝ} {ua : Pt 4 → Vec4} (h1 : ContinuousAt f.ε q) (h2 : ContinuousAt f.n q) :
    ¬ShockPoint G g f F U gb zb ub za ua q := by
  intro h
  have hU := h.behind.nhds_U
  have hray : ∀ v : Pt 4, Tendsto (fun t : ℝ => q + t • v) (𝓝[>] 0) (𝓝 q) := fun v => by
    have : Continuous fun t : ℝ => q + t • v := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have cf : ContinuousAt (fun x => (f.ε x, f.n x)) q := h1.prodMk h2
  -- from behind
  have e1 : (f.ε q, f.n q) = zb q := by
    refine tendsto_nhds_unique (cf.tendsto.comp (hray (ub q)))
      (((h.behind.smooth_z.continuousOn.continuousAt hU).tendsto.comp (hray (ub q))).congr' ?_)
    filter_upwards [eventually_pos_ray h.behind.smooth_F h.behind.F_q h.behind.cross, (hray (ub q)).eventually hU] with t t1 t2
    obtain ⟨a1, a2, -⟩ := h.behind.eq_f _ t2 t1
    simp only [Function.comp, a1, a2]
  -- from ahead
  have e2 : (f.ε q, f.n q) = za q := by
    have hneg : ∀ᶠ t in 𝓝[>] (0:ℝ), F (q + t • (-ua q)) < 0 := by
      have h3 : ContDiff ℝ ∞ fun x => -F x := h.behind.smooth_F.neg
      have h4 := eventually_pos_ray (v := -ua q) h3 (by rw [h.behind.F_q, neg_zero]) (by
        rw [fderiv_fun_neg]; simpa using h.cross_a)
      filter_upwards [h4] with t ht using by linarith
    refine tendsto_nhds_unique (cf.tendsto.comp (hray (-ua q)))
      (((h.cont_za.continuousAt hU).tendsto.comp (hray (-ua q))).congr' ?_)
    filter_upwards [hneg, (hray (-ua q)).eventually hU] with t t1 t2
    obtain ⟨a1, a2, -⟩ := h.eq_a _ t2 t1
    simp only [Function.comp, a1, a2]
  have h5 := h.jump
  rw [← e1, ← e2] at h5
  exact lt_irrefl _ h5

end AuditSmooth

#print axioms AuditSmooth.trivial_continuum
#print axioms AuditSmooth.continuum_of_metrics
#print axioms AuditSmooth.air_continuum_of_metrics
#print axioms AuditSmooth.bursts_at
#print axioms AuditSmooth.matter_conserved
#print axioms AuditSmooth.no_bursts_vacuum
#print axioms AuditSmooth.no_shockPoint_of_continuous
