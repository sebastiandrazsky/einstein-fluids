import Flex.ShockLocal

/-!
# Preparations for the theorem on shocks

* `BoundaryStep`: the boundary step as a statement (second derivatives bounded up to the boundary).
* `Conclusion.congr_base`: only the values of `(g₀, J₀)` in `Ω` matter.
* `energy_bound`, `velocity_bound`: a bound of the second derivatives gives a bound of the energy tensor and of the
  velocity.
* `flux_behind`, `flux_ahead`: the signs of the entropy flux on the two sides of the shock.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Shock

/-- **The boundary step**, as a statement. `Ω` is open with closure in a compact set `Q`; near `Q` the smooth fields
`(g₀, J₀)` satisfy the pointwise conditions of a strict subsolution, and in `Ω` the current is conserved. Then the solutions
of Theorem A of paper 1 can be chosen such that the second derivatives of `g - g₀` are bounded in `Ω`. -/
def BoundaryStep : Prop :=
  ∀ (L : Law) (Ω Q V : Set (Pt 4)) (g₀ : Pt 4 → Mat4) (J₀ : Pt 4 → Vec4) (η : Pt 4 → ℝ), IsOpen Ω → IsCompact Q →
    IsOpen V → Ω ⊆ Q → Q ⊆ V → ContDiffOn ℝ ∞ g₀ V → ContDiffOn ℝ ∞ J₀ V → (∀ x ∈ V, IsLorentzian (g₀ x)) →
    (∀ x ∈ V, L.StrictAt (g₀ x) (energy std g₀ x) (J₀ x)) → (∀ x ∈ Ω, divDens std g₀ J₀ x = 0) →
    ContinuousOn η Ω → (∀ x ∈ Ω, 0 < η x) →
    ∃ g u B, ∃ K : ℝ, Conclusion std L Ω g₀ J₀ η g u B ∧ ∀ x ∈ Ω, D2Le std g₀ g x K

lemma pd_eq_of_eqOn {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) {g₀ g₁ : Pt 4 → Mat4} (h : ∀ x ∈ Ω, g₁ x = g₀ x) {x : Pt 4}
    (hx : x ∈ Ω) (c a b : Fin 4) : pd std c (fun y => g₁ y a b) x = pd std c (fun y => g₀ y a b) x :=
  pd_congr std (by filter_upwards [hΩ.mem_nhds hx] with y hy using by rw [h y hy])

lemma pd2_eq_of_eqOn {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) {g₀ g₁ : Pt 4 → Mat4} (h : ∀ x ∈ Ω, g₁ x = g₀ x) {x : Pt 4}
    (hx : x ∈ Ω) (c d a b : Fin 4) :
    pd std c (pd std d fun y => g₁ y a b) x = pd std c (pd std d fun y => g₀ y a b) x :=
  pd_congr std (by filter_upwards [hΩ.mem_nhds hx] with y hy using pd_eq_of_eqOn hΩ h hy d a b)

/-- Only the values of `(g₀, J₀)` in `Ω` matter. -/
theorem _root_.Flexibility.Conclusion.congr_base {L : Law} {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) {g₀ g₁ : Pt 4 → Mat4}
    {J₀ J₁ : Pt 4 → Vec4} (hg : ∀ x ∈ Ω, g₁ x = g₀ x) (hJ : ∀ x ∈ Ω, J₁ x = J₀ x) {η : Pt 4 → ℝ} {g : Pt 4 → Mat4}
    {u : Pt 4 → Vec4} {B : Pt 4 → Mat4} (C : Conclusion std L Ω g₀ J₀ η g u B) : Conclusion std L Ω g₁ J₁ η g u B := by
  refine ⟨C.metric_C2, C.velocity_cont, C.lorentz, C.unit, C.trace_mem, C.einstein_eq, C.conserved, fun x hx a b => ?_,
    fun x hx c a b => ?_, fun x hx => ?_, C.potential_cont, C.potential_antisymm, C.potential_small, fun φ hφ a => ?_⟩
  · rw [hg x hx]; exact C.close_g x hx a b
  · rw [pd_eq_of_eqOn hΩ hg hx]; exact C.close_dg x hx c a b
  · rw [(energy_congr std (show g₁ =ᶠ[𝓝 x] g₀ from by filter_upwards [hΩ.mem_nhds hx] with y hy using hg y hy)).2]
    exact C.close_t x hx
  · rw [← C.potential_eq φ hφ a]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · simp only [dens, hg x (hφ.2.2 hx), hJ x (hφ.2.2 hx)]
    · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- A bound for the energy tensor and the inverse metric near a smooth metric on a compact set, if the second derivatives are
bounded. -/
theorem energy_bound {V Q : Set (Pt 4)} (hV : IsOpen V) (hQ : IsCompact Q) (hQV : Q ⊆ V) {g₀ : Pt 4 → Mat4}
    (hg : ContDiffOn ℝ ∞ g₀ V) (hd : ∀ x ∈ V, (g₀ x).det ≠ 0) : ∃ r > 0, ∀ K : ℝ, ∃ M : ℝ, ∀ x ∈ Q, ∀ g : Pt 4 → Mat4,
      ContDiffAt ℝ 2 g x → C1Le std g₀ g x r → D2Le std g₀ g x K → MLe (energy std g x) M ∧ MLe (g x)⁻¹ M := by
  -- the determinant stays away from zero
  have hc0 : ContinuousOn g₀ Q := hg.continuousOn.mono hQV
  have hdet : ∃ r > 0, ∀ x ∈ Q, ∀ H : Mat4, H ∈ Metric.closedBall 0 r → (g₀ x + H).det ≠ 0 := by
    have h1 : ∀ x ∈ Q, ∀ᶠ y : Mat4 × Pt 4 in 𝓝 ((0 : Mat4), x), (g₀ y.2 + y.1).det ≠ 0 := fun x hx => by
      have h0 : Tendsto g₀ (𝓝 x) (𝓝 (g₀ x)) := hg.continuousOn.continuousAt (hV.mem_nhds (hQV hx))
      have h2 : Tendsto (fun y : Mat4 × Pt 4 => (g₀ y.2 + y.1).det) (𝓝 ((0 : Mat4), x)) (𝓝 (g₀ x + 0).det) :=
        (continuous_id.matrix_det.tendsto (g₀ x + 0)).comp
          ((h0.comp (continuous_snd.tendsto _)).add (continuous_fst.tendsto _))
      exact h2.eventually_ne (by rw [add_zero]; exact hd x (hQV hx))
    have h3 : ∀ᶠ H : Mat4 in 𝓝 0, ∀ x ∈ Q, (g₀ x + H).det ≠ 0 := hQ.eventually_forall_of_forall_eventually h1
    obtain ⟨r, hr, h4⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h3
    exact ⟨r, hr, fun x hx H hH => h4 hH x hx⟩
  obtain ⟨r, hr, hr'⟩ := hdet
  refine ⟨r, hr, fun K => ?_⟩
  have hj1 : ContinuousOn (j1 std g₀) Q := by
    refine continuousOn_pi.2 fun c => continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
    exact ((contDiffOn_pd std hV (contDiffOn_entry hg a b) c).continuousOn).mono hQV
  have hj2 : ContinuousOn (j2 std g₀) Q := by
    refine continuousOn_pi.2 fun c => continuousOn_pi.2 fun d => continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
    exact ((contDiffOn_pd std hV (contDiffOn_pd std hV (contDiffOn_entry hg a b) d) c).continuousOn).mono hQV
  set S : Set (Pt 4 × Mat4 × Jet1 × Jet2) := Q ×ˢ Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r ×ˢ
    Metric.closedBall 0 (max K 0) with hS
  have hSc : IsCompact S := hQ.prod ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)))
  have hm : Set.MapsTo Prod.fst S Q := fun y hy => hy.1
  have c0 : ContinuousOn (fun y : Pt 4 × Mat4 × Jet1 × Jet2 => g₀ y.1 + y.2.1) S :=
    (hc0.comp continuousOn_fst hm).add (by fun_prop)
  have cT : ContinuousOn (fun y : Pt 4 × Mat4 × Jet1 × Jet2 => jetT (g₀ y.1 + y.2.1) (j1 std g₀ y.1 + y.2.2.1)
      (j2 std g₀ y.1 + y.2.2.2)) S := fun y hy => by
    have h1 : ContinuousWithinAt (fun y : Pt 4 × Mat4 × Jet1 × Jet2 => ((g₀ y.1 + y.2.1, j1 std g₀ y.1 + y.2.2.1,
        j2 std g₀ y.1 + y.2.2.2) : Mat4 × Jet1 × Jet2)) S y :=
      (c0 y hy).prodMk ((((hj1.comp continuousOn_fst hm).add (by fun_prop)) y hy).prodMk
        (((hj2.comp continuousOn_fst hm).add (by fun_prop)) y hy))
    exact ContinuousAt.comp_continuousWithinAt (g := fun z : Mat4 × Jet1 × Jet2 => jetT z.1 z.2.1 z.2.2)
      (f := fun y : Pt 4 × Mat4 × Jet1 × Jet2 => ((g₀ y.1 + y.2.1, j1 std g₀ y.1 + y.2.2.1,
        j2 std g₀ y.1 + y.2.2.2) : Mat4 × Jet1 × Jet2)) (jetT_continuousAt (hr' y.1 hy.1 y.2.1 hy.2.1)) h1
  have cI : ContinuousOn (fun y : Pt 4 × Mat4 × Jet1 × Jet2 => (g₀ y.1 + y.2.1)⁻¹) S := fun y hy => by
    have h1 : ContinuousAt (fun A : Mat4 => A⁻¹) (g₀ y.1 + y.2.1) :=
      continuousAt_matrix_inv _ (by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ (hr' y.1 hy.1 y.2.1 hy.2.1))
    exact ContinuousAt.comp_continuousWithinAt (g := fun A : Mat4 => A⁻¹)
      (f := fun y : Pt 4 × Mat4 × Jet1 × Jet2 => g₀ y.1 + y.2.1) h1 (c0 y hy)
  obtain ⟨M₁, h1⟩ := hSc.exists_bound_of_continuousOn cT
  obtain ⟨M₂, h2⟩ := hSc.exists_bound_of_continuousOn cI
  refine ⟨max M₁ M₂, fun x hx g hgx hc hd2 => ?_⟩
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hy : ((x, g x - g₀ x, j1 std g x - j1 std g₀ x, j2 std g x - j2 std g₀ x) : Pt 4 × Mat4 × Jet1 × Jet2) ∈ S := by
    refine ⟨hx, ?_, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]; exact (mLe_iff hr.le).1 hc.1
    · rw [mem_closedBall_zero_iff]
      exact (pi_norm_le_iff_of_nonneg hr.le).2 fun c => (pi_norm_le_iff_of_nonneg hr.le).2 fun a =>
        (pi_norm_le_iff_of_nonneg hr.le).2 fun b => hc.2 c a b
    · rw [mem_closedBall_zero_iff]
      exact (pi_norm_le_iff_of_nonneg hK0).2 fun c => (pi_norm_le_iff_of_nonneg hK0).2 fun d =>
        (pi_norm_le_iff_of_nonneg hK0).2 fun a => (pi_norm_le_iff_of_nonneg hK0).2 fun b =>
          (hd2 c d a b).trans (le_max_left _ _)
  have h3 := h1 _ hy
  have h4 := h2 _ hy
  simp only [add_sub_cancel] at h3 h4
  have hdx : (g x).det ≠ 0 := by simpa using hr' x hx (g x - g₀ x) hy.2.1
  rw [← energy_eq_jet std hgx hdx] at h3
  have hM : 0 ≤ max M₁ M₂ := (norm_nonneg _).trans (h3.trans (le_max_left _ _))
  exact ⟨(mLe_iff hM).2 (h3.trans (le_max_left _ _)), (mLe_iff hM).2 (h4.trans (le_max_right _ _))⟩

/-- A bound for the velocity of a perfect fluid with `ε + p ≥ w₀ > 0`. -/
lemma velocity_bound {g T : Mat4} {ε p w₀ M K : ℝ} {u : Vec4} (h : T = fluidT g ε p u) (hw0 : 0 < w₀) (hw : w₀ ≤ ε + p)
    (hT : MLe T M) (hi : MLe g⁻¹ M) (hp : |p| ≤ K) : ‖u‖ ≤ √((M + K * M) / w₀) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  have h1 := congrFun (congrFun h a) a
  rw [fluidT] at h1
  simp only [Matrix.add_apply, Matrix.smul_apply, dyad_apply, smul_eq_mul] at h1
  have h2 := hT a a
  have h3 : |p * g⁻¹ a a| ≤ K * M := by
    rw [abs_mul]; exact mul_le_mul hp (hi a a) (abs_nonneg _) ((abs_nonneg _).trans hp)
  have h4 : (ε + p) * (u a * u a) ≤ M + K * M := by
    have := abs_le.1 h2; have := abs_le.1 h3; linarith [(abs_le.1 h2).2, (abs_le.1 h3).1]
  rw [le_div_iff₀ hw0]
  have h5 : w₀ * (u a * u a) ≤ (ε + p) * (u a * u a) := mul_le_mul_of_nonneg_right hw (mul_self_nonneg _)
  nlinarith

/-- Behind the shock: `s ≥ s₁`, and the current crosses the surface. -/
lemma flux_behind {A : Pt 4 →L[ℝ] ℝ} {g : Pt 4 → Mat4} {f : Fluid} {s₁ c : ℝ} {x : Pt 4} (hs : s₁ ≤ f.s x)
    (h : c * ‖f.J x‖ ≤ A (f.J x)) : c * ‖excess g f s₁ x‖ ≤ A (excess g f s₁ x) := by
  have h1 : excess g f s₁ x = ((f.s x - s₁) * √|(g x).det|) • f.J x := by
    ext a; simp only [excess, dens, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : 0 ≤ (f.s x - s₁) * √|(g x).det| := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg h2, map_smul, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h h2]

/-- Ahead of the shock: `s ≤ s₁` or vacuum. -/
lemma flux_ahead {A : Pt 4 →L[ℝ] ℝ} {g : Pt 4 → Mat4} {f : Fluid} {s₁ c : ℝ} {x : Pt 4} (hs : f.n x = 0 ∨ f.s x ≤ s₁)
    (h : c * ‖f.J x‖ ≤ A (f.J x)) : A (excess g f s₁ x) ≤ -(c * ‖excess g f s₁ x‖) := by
  have h1 : excess g f s₁ x = -(((s₁ - f.s x) * √|(g x).det|) • f.J x) := by
    ext a; simp only [excess, dens, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
  rcases hs with hs | hs
  · have h2 : f.J x = 0 := by rw [Fluid.J, hs, zero_smul]
    rw [h1, h2]; simp
  · have h2 : 0 ≤ (s₁ - f.s x) * √|(g x).det| := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    rw [h1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg h2, map_neg, map_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left h h2]

/-- Two continuous functions that agree almost everywhere in an open set agree everywhere in it. -/
lemma eq_of_ae {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) {A B : Pt 4 → ℝ} (hA : ContinuousOn A Ω) (hB : ContinuousOn B Ω)
    (h : ∀ᵐ x, x ∈ Ω → A x = B x) : ∀ x ∈ Ω, A x = B x := fun x hx => by
  have h1 := Closure.nonneg_of_ae hΩ (hA.sub hB) (h.mono fun y hy hyΩ => by simp [hy hyΩ]) x hx
  have h2 := Closure.nonneg_of_ae hΩ (hB.sub hA) (h.mono fun y hy hyΩ => by simp [hy hyΩ]) x hx
  simp only [Pi.sub_apply] at h1 h2
  linarith

end Shock
end Flexibility
