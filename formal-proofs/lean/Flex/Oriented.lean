import Flex.Stationary

/-!
# The direction of time, and the energy conditions

`Conclusion` does not say in which time cone the velocity `u` lies. This file adds it, as a corollary of the statement:

* `orientation_of_close`: for every strict subsolution `(g₀, J₀)` and every `η` there is a positive continuous
  `η' ≤ η` such that **every** solution that is `η'`-close to `(g₀, J₀)` in the sense of `Conclusion` has `u` in the
  time cone of `J₀`: `J₀` is timelike for `g` and `g(u, J₀) < 0`; also `g₀(u, J₀) < 0`.
  Proof. `u` and `J₀` are timelike for `g`, so `g(u, J₀)` has no zero, and its sign is constant on each connected
  component of `Ω`. On each component one ball and one test function are fixed; with the wrong sign there, the
  densities of the currents would differ by a fixed amount against this test function, and the potential `B` is too
  small for that. `η'` contains one constant factor for each component, so it is continuous.
* `theoremA_oriented`, `theoremA_stationary_oriented`: Theorem A (parts 1 to 3, and part 4) with this addition.
* `Conclusion.nullEC` (every law), `Conclusion.weakEC` (`ε ≥ 0`), `Conclusion.dominantEC` (`|p| ≤ ε`): the energy
  conditions of the solution, for the tensor `T_ab = G_ab/8π` computed from the metric. `weakEC_iff`, `dominantEC_iff`:
  at a point these conditions on `ε, p` are also necessary.

Not claimed: that `u` is timelike for `g₀`. Closeness of `g` to `g₀` does not give it, since `u` is not bounded in
`Conclusion`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

/-! ## 1. Time cones at one point -/

section cones
variable {g : Mat4}

lemma ip_neg_left (g : Mat4) (v w : Vec4) : ip g (-v) w = -ip g v w := by
  rw [← neg_one_smul ℝ v, ip_smul_left]; ring

lemma ip_neg_right (g : Mat4) (v w : Vec4) : ip g v (-w) = -ip g v w := by
  rw [← neg_one_smul ℝ w, ip_smul_right]; ring

/-- The product of two timelike vectors is not zero. -/
lemma cone_ne (hg : IsLorentzian g) {u v : Vec4} (hu : ip g u u < 0) (hv : ip g v v < 0) : ip g u v ≠ 0 := by
  intro h
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  exact absurd (hg.pos_of_orthogonal hu h hv0) (not_lt.2 hv.le)

/-- "In the same time cone" is transitive. -/
lemma cone_trans (hg : IsLorentzian g) {u v w : Vec4} (hu : ip g u u < 0) (hv : ip g v v < 0) (hw : ip g w w < 0)
    (h1 : ip g u v < 0) (h2 : ip g v w < 0) : ip g u w < 0 := by
  by_contra hcon
  have h3 : 0 < ip g u w := lt_of_le_of_ne (not_lt.1 hcon) (cone_ne hg hu hw).symm
  have hc := ip_comm hg.symm
  have e1 : ip g w ((-(ip g v w)) • u + ip g u w • v) = 0 := by
    rw [ip_add_right, ip_smul_right, ip_smul_right, hc w u, hc w v]; ring
  have e2 : ip g ((-(ip g v w)) • u + ip g u w • v) ((-(ip g v w)) • u + ip g u w • v) < 0 := by
    have e3 : ip g ((-(ip g v w)) • u + ip g u w • v) ((-(ip g v w)) • u + ip g u w • v)
        = (-(ip g v w)) ^ 2 * ip g u u + 2 * ((-(ip g v w)) * ip g u w) * ip g u v + ip g u w ^ 2 * ip g v v := by
      simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, hc v u]; ring
    have h4 : 0 < -(ip g v w) := by linarith
    have a1 := mul_neg_of_pos_of_neg (pow_pos h4 2) hu
    have a2 := mul_neg_of_pos_of_neg (mul_pos two_pos (mul_pos h4 h3)) h1
    have a3 := mul_neg_of_pos_of_neg (pow_pos h3 2) hv
    rw [e3]; linarith
  exact cone_ne hg hw e2 e1

/-- The covector `ξ` is the product with the vector `g⁻¹ ξ`. -/
lemma ip_inv_left (hg : IsLorentzian g) (ξ v : Vec4) : ip g (g⁻¹ *ᵥ ξ) v = ξ ⬝ᵥ v := by
  rw [ip_comm hg.symm, ip, mulVec_inv_mulVec hg.isUnit_det, dotProduct_comm]

/-- A timelike covector that is negative on `J` is negative on the whole time cone of `J`. -/
lemma cone_covector (hg : IsLorentzian g) {ξ J u : Vec4} (hJ : ip g J J < 0) (hu : ip g u u < 0)
    (hξ : ip g⁻¹ ξ ξ < 0) (h1 : ξ ⬝ᵥ J < 0) (h2 : ip g u J < 0) : ξ ⬝ᵥ u < 0 := by
  have hw : ip g (g⁻¹ *ᵥ ξ) (g⁻¹ *ᵥ ξ) < 0 := by rw [ip_inv_left hg]; exact hξ
  rw [← ip_inv_left hg] at h1 ⊢
  exact cone_trans hg hw hJ hu h1 (by rwa [ip_comm hg.symm])

/-- For a unit timelike vector `u`: `v·v + (u·v)² ≥ 0` for every `v`. -/
lemma cs_unit (hg : IsLorentzian g) {u : Vec4} (hu : ip g u u = -1) (v : Vec4) : 0 ≤ ip g v v + ip g u v ^ 2 := by
  have hc := ip_comm hg.symm
  have e1 : ip g u (v + ip g u v • u) = 0 := by rw [ip_add_right, ip_smul_right, hu]; ring
  have e2 : ip g (v + ip g u v • u) (v + ip g u v • u) = ip g v v + ip g u v ^ 2 := by
    simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, hc v u, hu]; ring
  rw [← e2]
  by_cases h : v + ip g u v • u = 0
  · rw [h]; simp
  · exact (hg.pos_of_orthogonal (by rw [hu]; norm_num) e1 h).le

/-- The conditions of `cone_covector` are open: they hold for all metrics, covectors and vectors near
`g₀`, `g₀ J₀`, `J₀`. -/
lemma cone_eventually {g₀ : Mat4} {J₀ : Vec4} (hg : IsLorentzian g₀) (hJ : ip g₀ J₀ J₀ < 0) :
    ∀ᶠ z : Mat4 × (Vec4 × Vec4) in 𝓝 (g₀, (g₀ *ᵥ J₀, J₀)),
      ip z.1 z.2.2 z.2.2 < 0 ∧ ip z.1⁻¹ z.2.1 z.2.1 < 0 ∧ z.2.1 ⬝ᵥ z.2.2 < 0 := by
  have a1 : Tendsto (fun z : Mat4 × (Vec4 × Vec4) => z.1) (𝓝 (g₀, (g₀ *ᵥ J₀, J₀))) (𝓝 g₀) := continuous_fst.tendsto _
  have a2 : Tendsto (fun z : Mat4 × (Vec4 × Vec4) => z.2.1) (𝓝 (g₀, (g₀ *ᵥ J₀, J₀))) (𝓝 (g₀ *ᵥ J₀)) :=
    (continuous_fst.comp continuous_snd).tendsto _
  have a3 : Tendsto (fun z : Mat4 × (Vec4 × Vec4) => z.2.2) (𝓝 (g₀, (g₀ *ᵥ J₀, J₀))) (𝓝 J₀) :=
    (continuous_snd.comp continuous_snd).tendsto _
  have b1 := tendsto_ip a1 a3 a3
  have b2 := tendsto_ip (tendsto_matInv a1 hg.isUnit_det.ne_zero) a2 a2
  have b3 : Tendsto (fun z : Mat4 × (Vec4 × Vec4) => z.2.1 ⬝ᵥ z.2.2) (𝓝 (g₀, (g₀ *ᵥ J₀, J₀)))
      (𝓝 ((g₀ *ᵥ J₀) ⬝ᵥ J₀)) := by
    unfold dotProduct
    exact tendsto_finsetSum _ fun a _ => (tendsto_coord a2 a).mul (tendsto_coord a3 a)
  have c3 : (g₀ *ᵥ J₀) ⬝ᵥ J₀ < 0 := by rw [dotProduct_comm]; exact hJ
  have c2 : ip g₀⁻¹ (g₀ *ᵥ J₀) (g₀ *ᵥ J₀) < 0 := by rw [ip, inv_mulVec_mulVec hg.isUnit_det]; exact c3
  exact (b1.eventually_lt_const hJ).and ((b2.eventually_lt_const c2).and (b3.eventually_lt_const c3))

end cones

/-! ## 2. Radii -/

variable {m : ℕ} (P : Fin 4 → Pt m)

/-- An open condition on the metric and other values, true at `x₀`, holds near `x₀` for all metrics that are
`δ`-close to `g₀`. -/
lemma near_metric {Z : Type*} [PseudoMetricSpace Z] {Ω : Set (Pt m)} {g₀ : Pt m → Mat4} {ζ : Pt m → Z} {x₀ : Pt m}
    {q : Mat4 × Z → Prop} (hq : ∀ᶠ z in 𝓝 (g₀ x₀, ζ x₀), q z) (hg : ContinuousWithinAt g₀ Ω x₀)
    (hζ : ContinuousWithinAt ζ Ω x₀) :
    ∃ δ > 0, ∀ᶠ y in 𝓝[Ω] x₀, ∀ g' : Mat4, MLe (g' - g₀ y) δ → q (g', ζ y) := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hq
  have h1 : Tendsto (fun y => (g₀ y, ζ y)) (𝓝[Ω] x₀) (𝓝 (g₀ x₀, ζ x₀)) := hg.prodMk hζ
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 h1 (ε / 2) (half_pos hε)] with y hy g' hg'
  refine h ?_
  have h2 : dist ((g', ζ y) : Mat4 × Z) (g₀ y, ζ y) ≤ ε / 2 := by
    rw [Prod.dist_eq]
    refine max_le ?_ (by simpa using (half_pos hε).le)
    rw [dist_eq_norm]
    exact (Matrix.norm_le_iff (half_pos hε).le).2 fun a b => by rw [Real.norm_eq_abs]; exact hg' a b
  calc dist ((g', ζ y) : Mat4 × Z) (g₀ x₀, ζ x₀)
      ≤ dist ((g', ζ y) : Mat4 × Z) (g₀ y, ζ y) + dist (g₀ y, ζ y) (g₀ x₀, ζ x₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h2 hy
    _ = ε := add_halves ε

/-- A condition on a radius that is inherited by smaller radii and holds locally with a constant radius holds with a
positive continuous radius. -/
lemma exists_continuous_radius {Ω : Set (Pt m)} {p : Pt m → ℝ → Prop} (hp : ∀ x ∈ Ω, ∀ r s, r ≤ s → p x s → p x r)
    (h : ∀ x₀ ∈ Ω, ∃ δ > 0, ∀ᶠ y in 𝓝[Ω] x₀, p y δ) :
    ∃ r : Pt m → ℝ, ContinuousOn r Ω ∧ ∀ x ∈ Ω, 0 < r x ∧ p x (r x) := by
  obtain ⟨f, hf⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun x : Ω => {r : ℝ | 0 < r ∧ p x r})
    (fun x => by
      have : Set.OrdConnected {r : ℝ | 0 < r ∧ p x r} :=
        ⟨fun a ha b hb c hc => ⟨lt_of_lt_of_le ha.1 hc.1, hp x x.2 _ _ hc.2 hb.2⟩⟩
      exact this.convex)
    (fun x => by
      obtain ⟨δ, hδ, h1⟩ := h x x.2
      refine ⟨δ, ?_⟩
      have h2 := (eventually_nhds_subtype_iff Ω x (fun y => p y δ)).2 h1
      filter_upwards [h2] with y hy
      exact ⟨hδ, hy⟩)
  have e : ∀ x : Ω, Function.extend Subtype.val f 1 (x : Pt m) = f x := fun x => Subtype.val_injective.extend_apply _ _ _
  refine ⟨Function.extend Subtype.val f 1, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact f.continuous.congr fun x => (e x).symm
  · have := hf ⟨x, hx⟩
    rw [← e ⟨x, hx⟩] at this
    exact this

/-- A function that is continuous on `Ω`, times a continuous function with compact support in `Ω`, is continuous. -/
lemma O_cont {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F ψ : Pt m → ℝ} (hF : ContinuousOn F Ω) (hψ : Continuous ψ)
    (hs : tsupport ψ ⊆ Ω) : Continuous fun x => F x * ψ x := by
  refine continuous_of_tsupport fun x hx => ?_
  have hx' : x ∈ Ω := hs (closure_mono (Function.support_mul_subset_right F ψ) hx)
  exact (hF.continuousAt (hΩ.mem_nhds hx')).mul hψ.continuousAt

/-- The derivatives of a test function are continuous with compact support. -/
lemma O_test {φ : Pt m → ℝ} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) (a : Fin 4) :
    Continuous (pd P a φ) ∧ HasCompactSupport (pd P a φ) :=
  ⟨(h1.continuous_fderiv (by simp)).clm_apply continuous_const, h2.fderiv_apply ℝ (P a)⟩

lemma O_ip_cont {Ω : Set (Pt m)} {g : Pt m → Mat4} {u v : Pt m → Vec4} (hg : ContinuousOn g Ω) (hu : ContinuousOn u Ω)
    (hv : ContinuousOn v Ω) : ContinuousOn (fun x => ip (g x) (u x) (v x)) Ω :=
  (contDiffOn_ip (contDiffOn_zero.2 hg) (contDiffOn_zero.2 hu) (contDiffOn_zero.2 hv)).continuousOn

/-! ## 3. The wrong sign is impossible on a whole open set -/

/-- For a nonempty open `U ⊆ Ω` there is `δ > 0` such that every solution that is `δ`-close on `U` has
`g(u, J₀) ≤ 0` at some point of `U`. -/
theorem exists_right_sign {L : Law} {Ω : Set (Pt m)} {g₀ : Pt m → Mat4} {J₀ : Pt m → Vec4} (hΩ : IsOpen Ω)
    (h : StrictSub P L Ω g₀ J₀) {U : Set (Pt m)} (hU : IsOpen U) (hUΩ : U ⊆ Ω) (hne : U.Nonempty) :
    ∃ δ > 0, ∀ (η : Pt m → ℝ) (g : Pt m → Mat4) (u : Pt m → Vec4) (B : Pt m → Mat4),
      Conclusion P L Ω g₀ J₀ η g u B → (∀ x ∈ U, η x ≤ δ) → ∃ x ∈ U, ip (g x) (u x) (J₀ x) ≤ 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀Ω := hUΩ hx₀
  obtain ⟨δ₁, hδ₁, hev⟩ := near_metric (Z := Vec4 × Vec4) (ζ := fun y => (g₀ x₀ *ᵥ J₀ x₀, J₀ y))
    (cone_eventually (h.lorentz x₀ hx₀Ω) (h.strict x₀ hx₀Ω).timelike) (h.smooth_g.continuousOn x₀ hx₀Ω)
    (continuousWithinAt_const.prodMk (h.smooth_J.continuousOn x₀ hx₀Ω))
  rw [hΩ.nhdsWithin_eq hx₀Ω] at hev
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 ((hU.eventually_mem hx₀).and hev)
  generalize g₀ x₀ *ᵥ J₀ x₀ = ξ at hV
  obtain ⟨φ, φ1, φ2, φ3, φ4, W, -, hW, φ5⟩ := exists_cutoff isCompact_singleton hVo (Set.singleton_subset_iff.2 hxV)
  have hφ : IsTest Ω φ := ⟨φ1, φ3, φ4.trans fun y hy => hUΩ (hV y hy).1⟩
  have hdet₀ : ∀ x ∈ Ω, (g₀ x).det ≠ 0 := fun x hx => (h.lorentz x hx).isUnit_det.ne_zero
  have hξ₀ : ∀ x ∈ V, ξ ⬝ᵥ J₀ x < 0 := fun x hx =>
    ((hV x hx).2 (g₀ x) (fun a b => by simpa using hδ₁.le)).2.2
  -- the fixed positive number `D`
  have hF1 : ContinuousOn (fun x => -(√|(g₀ x).det| * (ξ ⬝ᵥ J₀ x))) Ω :=
    ((contDiffOn_sqrtDet h.smooth_g hdet₀).continuousOn.mul
      (contDiffOn_dotProduct contDiffOn_const h.smooth_J).continuousOn).neg
  have hF2 : Continuous fun x => -(√|(g₀ x).det| * (ξ ⬝ᵥ J₀ x)) * φ x := O_cont hΩ hF1 φ1.continuous hφ.2.2
  have hF3 : HasCompactSupport fun x => -(√|(g₀ x).det| * (ξ ⬝ᵥ J₀ x)) * φ x := HasCompactSupport.mul_left hφ.2.1
  have hF4 : ∀ x, 0 ≤ -(√|(g₀ x).det| * (ξ ⬝ᵥ J₀ x)) * φ x := fun x => by
    by_cases hx : x ∈ tsupport φ
    · refine mul_nonneg ?_ (φ2 x).1
      have := mul_nonneg (Real.sqrt_nonneg |(g₀ x).det|) (neg_nonneg.2 (hξ₀ x (φ4 hx)).le)
      linarith
    · rw [image_eq_zero_of_notMem_tsupport hx]; simp
  have hD := hF2.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (x := x₀) hF3 hF4 (by
    rw [φ5 x₀ (hW rfl), mul_one]
    have := mul_pos (Real.sqrt_pos.2 (abs_pos.2 (hdet₀ x₀ hx₀Ω))) (neg_pos.2 (hξ₀ x₀ hxV))
    intro h0; linarith)
  set D := ∫ x, -(√|(g₀ x).det| * (ξ ⬝ᵥ J₀ x)) * φ x with hDdef
  -- the constant `C`
  have hS : Integrable fun x => ∑ b, |pd P b φ x| := integrable_finsetSum _ fun b _ =>
    ((O_test P φ1 φ3 b).1.integrable_of_hasCompactSupport (O_test P φ1 φ3 b).2).abs
  have hS0 : 0 ≤ ∫ x, ∑ b, |pd P b φ x| := integral_nonneg fun x => Finset.sum_nonneg fun b _ => abs_nonneg _
  set S := ∫ x, ∑ b, |pd P b φ x| with hSdef
  have hξ0 : 0 ≤ ∑ a, |ξ a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hC0 : 0 ≤ (∑ a, |ξ a|) * S := mul_nonneg hξ0 hS0
  have hC1 : 0 < (∑ a, |ξ a|) * S + 1 := by linarith
  have hδ : 0 < min δ₁ (D / ((∑ a, |ξ a|) * S + 1)) := lt_min hδ₁ (div_pos hD hC1)
  refine ⟨_, hδ, fun η g u B H hη => ?_⟩
  set δ := min δ₁ (D / ((∑ a, |ξ a|) * S + 1)) with hδdef
  by_contra hcon
  push Not at hcon
  -- with the wrong sign `ξ(u) > 0` on `V`
  have hpos : ∀ x ∈ V, 0 < ξ ⬝ᵥ u x := fun x hx => by
    obtain ⟨hxU, hx2⟩ := hV x hx
    have hxΩ := hUΩ hxU
    obtain ⟨c1, c2, c3⟩ := hx2 (g x) fun a b => (H.close_g x hxΩ a b).trans ((hη x hxU).trans (min_le_left _ _))
    have h1 := cone_covector (H.lorentz x hxΩ) (u := -u x) c1
      (by rw [ip_neg_left, ip_neg_right, H.unit x hxΩ]; norm_num) c2 c3
      (by rw [ip_neg_left]; exact neg_neg_of_pos (hcon x hxU))
    rw [dotProduct_neg] at h1
    linarith
  have hd : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (H.lorentz x hx).isUnit_det.ne_zero
  have hcc : ContinuousOn (current P L g u) Ω :=
    (L.smooth_n.continuousOn.comp (continuousOn_energy P hΩ H.metric_C2 hd).2 H.trace_mem).smul H.velocity_cont
  have hI : ∀ a, Integrable fun x => (dens g (current P L g u) x a - dens g₀ J₀ x a) * φ x := fun a =>
    (O_cont hΩ ((continuousOn_dens H.metric_C2.continuousOn hcc a).sub
      (continuousOn_dens h.smooth_g.continuousOn h.smooth_J.continuousOn a)) φ1.continuous
      hφ.2.2).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hφ.2.1)
  -- lower bound
  have LB : D ≤ ∑ a, ξ a * ∫ x, (dens g (current P L g u) x a - dens g₀ J₀ x a) * φ x := by
    have e1 : ∑ a, ξ a * ∫ x, (dens g (current P L g u) x a - dens g₀ J₀ x a) * φ x
        = ∫ x, ∑ a, ξ a * ((dens g (current P L g u) x a - dens g₀ J₀ x a) * φ x) := by
      rw [integral_finsetSum _ fun a _ => (hI a).const_mul _]
      exact Finset.sum_congr rfl fun a _ => (integral_const_mul _ _).symm
    rw [e1]
    refine integral_mono (hF2.integrable_of_hasCompactSupport hF3)
      (integrable_finsetSum _ fun a _ => (hI a).const_mul _) fun x => ?_
    have e2 : ∑ a, ξ a * ((dens g (current P L g u) x a - dens g₀ J₀ x a) * φ x)
        = -(√|(g₀ x).det| * (ξ ⬝ᵥ J₀ x)) * φ x + √|(g x).det| * (L.n (trT P g x) * (ξ ⬝ᵥ u x)) * φ x := by
      simp only [dens, current, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]; ring
    show -(√|(g₀ x).det| * (ξ ⬝ᵥ J₀ x)) * φ x ≤ ∑ a, ξ a * ((dens g (current P L g u) x a - dens g₀ J₀ x a) * φ x)
    rw [e2]
    refine le_add_of_nonneg_right ?_
    by_cases hx : x ∈ tsupport φ
    · have hxV := φ4 hx
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (L.n_pos _ (H.trace_mem x (hUΩ (hV x hxV).1))).le (hpos x hxV).le)) (φ2 x).1
    · rw [image_eq_zero_of_notMem_tsupport hx]; simp
  -- upper bound
  have UB1 : ∀ a, |∫ x, (dens g (current P L g u) x a - dens g₀ J₀ x a) * φ x| ≤ δ * S := fun a => by
    rw [H.potential_eq φ hφ a, abs_neg, ← Real.norm_eq_abs, hSdef, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hS.const_mul δ) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    by_cases hx : x ∈ tsupport φ
    · have hxU := (hV x (φ4 hx)).1
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((H.potential_small x (hUΩ hxU) a b).trans (hη x hxU)) (abs_nonneg _)
    · rw [pd_eq_zero_of_notMem P hx]; simp
  have UB : ∑ a, ξ a * ∫ x, (dens g (current P L g u) x a - dens g₀ J₀ x a) * φ x ≤ (∑ a, |ξ a|) * (δ * S) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (UB1 a) (abs_nonneg _)
  have hlast : δ * ((∑ a, |ξ a|) * S) < D := by
    have h1 : δ * ((∑ a, |ξ a|) * S) ≤ D / ((∑ a, |ξ a|) * S + 1) * ((∑ a, |ξ a|) * S) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hC0
    have h2 : D / ((∑ a, |ξ a|) * S + 1) * ((∑ a, |ξ a|) * S + 1) = D := div_mul_cancel₀ _ hC1.ne'
    have h3 := div_pos hD hC1
    linarith
  linarith

/-! ## 4. The orientation -/

/-- A solution that is `η'`-close is `η`-close for `η ≥ η'`. -/
theorem Conclusion.mono {P : Fin 4 → Pt m} {L : Law} {Ω : Set (Pt m)} {g₀ : Pt m → Mat4} {J₀ : Pt m → Vec4}
    {η η' : Pt m → ℝ} {g : Pt m → Mat4} {u : Pt m → Vec4} {B : Pt m → Mat4} (H : Conclusion P L Ω g₀ J₀ η' g u B)
    (h : ∀ x ∈ Ω, η' x ≤ η x) : Conclusion P L Ω g₀ J₀ η g u B :=
  { H with
    close_g := fun x hx a b => (H.close_g x hx a b).trans (h x hx)
    close_dg := fun x hx c a b => (H.close_dg x hx c a b).trans (h x hx)
    close_t := fun x hx => (H.close_t x hx).trans (h x hx)
    potential_small := fun x hx a b => (H.potential_small x hx a b).trans (h x hx) }

/-- **Close solutions have the right direction of time.** `(g₀, J₀)` is a strict subsolution on the open set `Ω`, `η` a
positive continuous function on `Ω`. There is a positive continuous `η' ≤ η` on `Ω` such that every solution `(g, u)`
that is `η'`-close to `(g₀, J₀)` (in the sense of `Conclusion`) satisfies at every point of `Ω`: `J₀` is timelike for
`g`, and `u` is in the same time cone of `g` as `J₀`, `g(u, J₀) < 0`; also `g₀(u, J₀) < 0`. -/
theorem orientation_of_close {L : Law} {Ω : Set (Pt m)} {g₀ : Pt m → Mat4} {J₀ : Pt m → Vec4} {η : Pt m → ℝ}
    (hΩ : IsOpen Ω) (h : StrictSub P L Ω g₀ J₀) (hη : ContinuousOn η Ω) (hη0 : ∀ x ∈ Ω, 0 < η x) :
    ∃ η' : Pt m → ℝ, ContinuousOn η' Ω ∧ (∀ x ∈ Ω, 0 < η' x ∧ η' x ≤ η x) ∧
      ∀ (g : Pt m → Mat4) (u : Pt m → Vec4) (B : Pt m → Mat4), Conclusion P L Ω g₀ J₀ η' g u B →
        ∀ x ∈ Ω, ip (g x) (J₀ x) (J₀ x) < 0 ∧ ip (g x) (u x) (J₀ x) < 0 ∧ ip (g₀ x) (u x) (J₀ x) < 0 := by
  -- the radius for the conditions at one point
  obtain ⟨r, hrc, hr⟩ := exists_continuous_radius (Ω := Ω)
    (p := fun x r => ∀ g' : Mat4, MLe (g' - g₀ x) r →
      ip g' (J₀ x) (J₀ x) < 0 ∧ ip g'⁻¹ (g₀ x *ᵥ J₀ x) (g₀ x *ᵥ J₀ x) < 0)
    (fun x _ r s hrs h1 g' hg' => h1 g' fun a b => (hg' a b).trans hrs)
    (fun x₀ hx₀ => by
      have hg := h.smooth_g.continuousOn x₀ hx₀
      have hJ := h.smooth_J.continuousOn x₀ hx₀
      obtain ⟨δ, hδ, h1⟩ := near_metric (Z := Vec4 × Vec4) (ζ := fun y => (g₀ y *ᵥ J₀ y, J₀ y))
        (cone_eventually (h.lorentz x₀ hx₀) (h.strict x₀ hx₀).timelike) hg
        (((contDiffOn_mulVec h.smooth_g h.smooth_J).continuousOn x₀ hx₀).prodMk hJ)
      exact ⟨δ, hδ, h1.mono fun y hy g' hg' => ⟨(hy g' hg').1, (hy g' hg').2.1⟩⟩)
  -- the constants for the components
  have hU : ∀ U : Set (Pt m), ∃ δ > 0, IsOpen U → U ⊆ Ω → U.Nonempty →
      ∀ (η : Pt m → ℝ) (g : Pt m → Mat4) (u : Pt m → Vec4) (B : Pt m → Mat4),
        Conclusion P L Ω g₀ J₀ η g u B → (∀ x ∈ U, η x ≤ δ) → ∃ x ∈ U, ip (g x) (u x) (J₀ x) ≤ 0 := fun U => by
    by_cases hc : IsOpen U ∧ U ⊆ Ω ∧ U.Nonempty
    · obtain ⟨δ, h1, h2⟩ := exists_right_sign P hΩ h hc.1 hc.2.1 hc.2.2
      exact ⟨δ, h1, fun _ _ _ => h2⟩
    · exact ⟨1, one_pos, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩
  choose d hd0 hd using hU
  have hdc : ContinuousOn (fun x => d (connectedComponentIn Ω x)) Ω := fun x hx => by
    refine ContinuousAt.continuousWithinAt (continuousAt_const.congr (f := fun _ => d (connectedComponentIn Ω x)) ?_)
    filter_upwards [hΩ.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx)] with y hy
    rw [connectedComponentIn_eq hy]
  refine ⟨fun x => min (η x) (min (r x) (d (connectedComponentIn Ω x))), hη.inf (hrc.inf hdc),
    fun x hx => ⟨lt_min (hη0 x hx) (lt_min (hr x hx).1 (hd0 _)), min_le_left _ _⟩, fun g u B H x hx => ?_⟩
  have hp : ∀ y ∈ Ω, ip (g y) (J₀ y) (J₀ y) < 0 ∧ ip (g y)⁻¹ (g₀ y *ᵥ J₀ y) (g₀ y *ᵥ J₀ y) < 0 := fun y hy =>
    (hr y hy).2 (g y) fun a b => (H.close_g y hy a b).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu : ∀ y ∈ Ω, ip (g y) (u y) (u y) < 0 := fun y hy => by rw [H.unit y hy]; norm_num
  have hs : ip (g x) (u x) (J₀ x) < 0 := by
    have hCΩ := connectedComponentIn_subset Ω x
    obtain ⟨y, hy, hy0⟩ := hd (connectedComponentIn Ω x) hΩ.connectedComponentIn hCΩ ⟨x, mem_connectedComponentIn hx⟩
      _ g u B H fun y hy => by
        rw [connectedComponentIn_eq hy]; exact (min_le_right _ _).trans (min_le_right _ _)
    by_contra hcon
    have hsc : ContinuousOn (fun z => ip (g z) (u z) (J₀ z)) (connectedComponentIn Ω x) :=
      (O_ip_cont H.metric_C2.continuousOn H.velocity_cont h.smooth_J.continuousOn).mono hCΩ
    obtain ⟨z, hz, hz0⟩ := isPreconnected_connectedComponentIn.intermediate_value hy (mem_connectedComponentIn hx) hsc
      (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hy0, not_lt.1 hcon⟩)
    exact cone_ne (H.lorentz z (hCΩ hz)) (hu z (hCΩ hz)) (hp z (hCΩ hz)).1 hz0
  refine ⟨(hp x hx).1, hs, ?_⟩
  have h1 : (g₀ x *ᵥ J₀ x) ⬝ᵥ J₀ x < 0 := by rw [dotProduct_comm]; exact (h.strict x hx).timelike
  have h2 := cone_covector (H.lorentz x hx) (hp x hx).1 (hu x hx) (hp x hx).2 h1 hs
  rw [dotProduct_comm] at h2
  exact h2

/-- **Theorem A for general directions `P`, with the direction of time.** -/
theorem flexibility_oriented (hP : Dirs P) (L : Law) {Ω : Set (Pt m)} {g₀ : Pt m → Mat4} {J₀ : Pt m → Vec4}
    {η : Pt m → ℝ} (hΩ : IsOpen Ω) (h : StrictSub P L Ω g₀ J₀) (hη : ContinuousOn η Ω) (hη0 : ∀ x ∈ Ω, 0 < η x) :
    ∃ g u B, Conclusion P L Ω g₀ J₀ η g u B ∧
      ∀ x ∈ Ω, ip (g x) (J₀ x) (J₀ x) < 0 ∧ ip (g x) (u x) (J₀ x) < 0 ∧ ip (g₀ x) (u x) (J₀ x) < 0 := by
  obtain ⟨η', h1, h2, h3⟩ := orientation_of_close P hΩ h hη hη0
  obtain ⟨g, u, B, H⟩ := flexibility P hP L hΩ h h1 fun x hx => (h2 x hx).1
  exact ⟨g, u, B, H.mono fun x hx => (h2 x hx).2, h3 g u B H⟩

/-- **Theorem A, parts 1 to 3, with the direction of time.** For every law `L`, open `Ω ⊆ ℝ⁴`, strict subsolution
`(g₀, J₀)` on `Ω` and positive continuous `η` on `Ω` there are `g, u, B` as in `TheoremA`, and at every point of `Ω`
`J₀` is timelike for `g` and `u` is in the same time cone of `g` as `J₀`: `g(u, J₀) < 0`. Also `g₀(u, J₀) < 0`. -/
theorem theoremA_oriented (L : Law) (Ω : Set (Pt 4)) (g₀ : Pt 4 → Mat4) (J₀ : Pt 4 → Vec4) (η : Pt 4 → ℝ)
    (hΩ : IsOpen Ω) (h : StrictSub std L Ω g₀ J₀) (hη : ContinuousOn η Ω) (hη0 : ∀ x ∈ Ω, 0 < η x) :
    ∃ (g : Pt 4 → Mat4) (u : Pt 4 → Vec4) (B : Pt 4 → Mat4), Conclusion std L Ω g₀ J₀ η g u B ∧
      ∀ x ∈ Ω, ip (g x) (J₀ x) (J₀ x) < 0 ∧ ip (g x) (u x) (J₀ x) < 0 ∧ ip (g₀ x) (u x) (J₀ x) < 0 :=
  flexibility_oriented std dirs_std L hΩ h hη hη0

/-! ## 5. The stationary case -/

/-- A solution on `Ω ⊆ ℝ³` for the directions `statP` gives a solution on `ℝ × Ω` that does not depend on `x⁰`.
(This is the last part of the proof of `theoremA_stationary`, as a lemma.) -/
theorem conclusion_lift {L : Law} {Ω : Set (Pt 3)} {g₀ : Pt 3 → Mat4} {J₀ : Pt 3 → Vec4} {η : Pt 3 → ℝ}
    (hΩ : IsOpen Ω) (hs : StrictSub statP L Ω g₀ J₀) {g : Pt 3 → Mat4} {u : Pt 3 → Vec4} {B : Pt 3 → Mat4}
    (H : Conclusion statP L Ω g₀ J₀ η g u B) :
    Conclusion std L (proj ⁻¹' Ω) (fun x => g₀ (proj x)) (fun x => J₀ (proj x)) (fun x => η (proj x))
      (fun x => g (proj x)) (fun x => u (proj x)) (fun x => B (proj x)) := by
  have hm : Set.MapsTo projL (proj ⁻¹' Ω) Ω := fun x hx => hx
  have hpc : ContinuousOn projL (proj ⁻¹' Ω) := projL.continuous.continuousOn
  have hcur : ∀ x, current std L (fun x => g (proj x)) (fun x => u (proj x)) x = current statP L g u (proj x) :=
    fun x => by simp only [current, trT_lift]
  have hdens : ∀ x a, dens (fun x => g (proj x)) (current std L (fun x => g (proj x)) (fun x => u (proj x))) x a
      = dens g (current statP L g u) (proj x) a := fun x a => by simp only [dens, hcur]
  have hcc : ContinuousOn (current statP L g u) Ω := by
    have hd : ∀ y ∈ Ω, (g y).det ≠ 0 := fun y hy => (H.lorentz y hy).isUnit_det.ne_zero
    exact (L.smooth_n.continuousOn.comp (continuousOn_energy statP hΩ H.metric_C2 hd).2 H.trace_mem).smul
      H.velocity_cont
  have hdc := fun a => continuousOn_dens H.metric_C2.continuousOn hcc a
  have hdc₀ := fun a => continuousOn_dens hs.smooth_g.continuousOn hs.smooth_J.continuousOn a
  refine ⟨H.metric_C2.comp projL.contDiff.contDiffOn hm, H.velocity_cont.comp hpc hm,
    fun x hx => H.lorentz _ hx, fun x hx => H.unit _ hx, fun x hx => by rw [trT_lift]; exact H.trace_mem _ hx,
    fun x hx a b => by rw [trT_lift, einstein_lift]; exact H.einstein_eq _ hx a b, fun φ hφ => ?_,
    fun x hx => H.close_g _ hx, fun x hx c a b => ?_, fun x hx => by rw [trT_lift, trT_lift]; exact H.close_t _ hx,
    H.potential_cont.comp hpc hm, fun x => H.potential_antisymm _, fun x hx => H.potential_small _ hx,
    fun φ hφ a => ?_⟩
  · obtain ⟨ψ, h1, -, h3⟩ := exists_average hΩ hφ
    simp only [hdens]
    rw [h3 (fun a y => dens g (current statP L g u) y a) hdc]
    exact H.conserved ψ h1
  · rw [pd_lift c (fun z => g z a b), pd_lift c (fun z => g₀ z a b)]; exact H.close_dg _ hx c a b
  · obtain ⟨ψ, h1, h2, h3⟩ := exists_average hΩ hφ
    simp only [hdens]
    have h4 := h2 (fun y => dens g (current statP L g u) y a - dens g₀ J₀ y a) ((hdc a).sub (hdc₀ a))
    have h5 := h3 (fun b y => B y a b) fun b => (continuous_id.matrix_elem a b).comp_continuousOn H.potential_cont
    calc _ = _ := h4
      _ = _ := H.potential_eq ψ h1 a
      _ = _ := by rw [← h5]

/-- **Theorem A, part 4 (the stationary case), with the direction of time.** The data `(g₀, J₀)`, `η` depend on
`y = (x¹,x²,x³) ∈ Ω` only; there are `g, u, B` that depend on `y` only, as in `TheoremAStationary`, and at every point
`J₀` is timelike for `g`, `g(u, J₀) < 0` and `g₀(u, J₀) < 0`. -/
theorem theoremA_stationary_oriented (L : Law) (Ω : Set (Pt 3)) (g₀ : Pt 3 → Mat4) (J₀ : Pt 3 → Vec4) (η : Pt 3 → ℝ)
    (hΩ : IsOpen Ω) (h : StrictSub std L (proj ⁻¹' Ω) (fun x => g₀ (proj x)) (fun x => J₀ (proj x)))
    (hη : ContinuousOn η Ω) (hη0 : ∀ y ∈ Ω, 0 < η y) :
    ∃ (g : Pt 3 → Mat4) (u : Pt 3 → Vec4) (B : Pt 3 → Mat4),
      Conclusion std L (proj ⁻¹' Ω) (fun x => g₀ (proj x)) (fun x => J₀ (proj x)) (fun x => η (proj x))
        (fun x => g (proj x)) (fun x => u (proj x)) (fun x => B (proj x)) ∧
      ∀ y ∈ Ω, ip (g y) (J₀ y) (J₀ y) < 0 ∧ ip (g y) (u y) (J₀ y) < 0 ∧ ip (g₀ y) (u y) (J₀ y) < 0 := by
  have hs := strictSub_of_lift h
  obtain ⟨g, u, B, H, H'⟩ := flexibility_oriented statP dirs_statP L hΩ hs hη hη0
  exact ⟨g, u, B, conclusion_lift hΩ hs H, H'⟩

/-! ## 6. Energy conditions

`T_ab = G_ab/8π` is computed from the metric (`einsteinLow`). The definitions are the usual ones, at one point. -/

/-- `T_ab v^a w^b` with `T_ab = G_ab/8π`. -/
def emT (g : Pt m → Mat4) (x : Pt m) (v w : Vec4) : ℝ :=
  ip ((8 * Real.pi)⁻¹ • Matrix.of (einsteinLow P g x)) v w

/-- The vector `T^{ab} v_b`. For an observer with velocity `v` the flux of energy and momentum is `-T^{ab} v_b`. -/
def emFlux (g : Pt m → Mat4) (x : Pt m) (v : Vec4) : Vec4 := energy P g x *ᵥ (g x *ᵥ v)

/-- **Null energy condition** at `x`: `T_ab k^a k^b ≥ 0` for all null vectors `k`. -/
def NullEC (g : Pt m → Mat4) (x : Pt m) : Prop := ∀ k, ip (g x) k k = 0 → 0 ≤ emT P g x k k

/-- **Weak energy condition** at `x`: `T_ab v^a v^b ≥ 0` for all timelike vectors `v`. -/
def WeakEC (g : Pt m → Mat4) (x : Pt m) : Prop := ∀ v, ip (g x) v v < 0 → 0 ≤ emT P g x v v

/-- **Dominant energy condition** at `x`: for all timelike vectors `v`, `T_ab v^a v^b ≥ 0` and the vector `T^{ab} v_b` is
not spacelike. (As `T_ab v^a v^b = g(v, T v)`, see `emT_eq_flux`, the flux `-T^{ab} v_b` is then in the closed time cone
of `v`.) -/
def DominantEC (g : Pt m → Mat4) (x : Pt m) : Prop :=
  ∀ v, ip (g x) v v < 0 → 0 ≤ emT P g x v v ∧ ip (g x) (emFlux P g x v) (emFlux P g x v) ≤ 0

/-- `T_ab = g_ac T^{cd} g_db`: lowering the indices of `energy` gives `G_ab/8π`. -/
lemma lower_energy {g : Pt m → Mat4} {x : Pt m} (hg : IsLorentzian (g x)) :
    (8 * Real.pi)⁻¹ • Matrix.of (einsteinLow P g x) = g x * energy P g x * g x := by
  have hu := hg.isUnit_det
  have h1 : einstein P g x = (g x)⁻¹ * Matrix.of (einsteinLow P g x) * (g x)⁻¹ := by
    ext a b
    simp only [einstein, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
    rw [(inv_isSymm hg.symm).apply d b]; ring
  rw [energy, h1, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]

/-- `T_ab v^a w^b = g(v, T w)`. -/
lemma emT_eq_flux {g : Pt m → Mat4} {x : Pt m} (hg : IsLorentzian (g x)) (v w : Vec4) :
    emT P g x v w = ip (g x) v (emFlux P g x w) := by
  rw [emT, lower_energy P hg, emFlux, ip, ip, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

lemma dyad_mulVec (u ζ : Vec4) : dyad u *ᵥ ζ = (u ⬝ᵥ ζ) • u := by
  funext a
  simp only [mulVec, dotProduct, dyad_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- There is a nonzero vector orthogonal to `u`. -/
lemma exists_orthogonal (g : Mat4) (u : Vec4) : ∃ e : Vec4, e ≠ 0 ∧ ip g u e = 0 := by
  have h : ∀ e, ip g u e = (u ᵥ* g) ⬝ᵥ e := fun e => by rw [ip, dotProduct_mulVec]
  simp only [h]
  generalize u ᵥ* g = ζ
  by_cases h0 : ζ 0 = 0
  · exact ⟨Pi.single 0 1, fun h1 => by simpa using congrFun h1 0, by simp [h0]⟩
  · refine ⟨![ζ 1, -ζ 0, 0, 0], fun h1 => h0 ?_, ?_⟩
    · have := congrFun h1 1
      simpa using this
    · simp [dotProduct, Fin.sum_univ_four]; ring

namespace Conclusion
variable {P} {L : Law} {Ω : Set (Pt m)} {g₀ : Pt m → Mat4} {J₀ : Pt m → Vec4} {η : Pt m → ℝ} {g : Pt m → Mat4}
  {u : Pt m → Vec4} {B : Pt m → Mat4} {x : Pt m}

/-- The flux of the perfect fluid: `T^{ab} v_b = (ε+p) g(u,v) u^a + p v^a`. -/
theorem emFlux_eq (H : Conclusion P L Ω g₀ J₀ η g u B) (hx : x ∈ Ω) (v : Vec4) :
    emFlux P g x v = ((L.ε (trT P g x) + L.p (trT P g x)) * ip (g x) (u x) v) • u x + L.p (trT P g x) • v := by
  have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : energy P g x = (L.ε (trT P g x) + L.p (trT P g x)) • dyad (u x) + L.p (trT P g x) • (g x)⁻¹ := by
    ext a b
    rw [energy, Matrix.smul_apply, H.einstein_eq x hx a b, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h8, one_mul]
    rfl
  rw [emFlux, h1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    inv_mulVec_mulVec (H.lorentz x hx).isUnit_det, dyad_mulVec, smul_smul]
  rfl

/-- The energy tensor of the perfect fluid with lower indices: `T_ab v^a w^b = (ε+p) g(u,v) g(u,w) + p g(v,w)`. -/
theorem emT_eq (H : Conclusion P L Ω g₀ J₀ η g u B) (hx : x ∈ Ω) (v w : Vec4) :
    emT P g x v w = (L.ε (trT P g x) + L.p (trT P g x)) * (ip (g x) (u x) v * ip (g x) (u x) w)
      + L.p (trT P g x) * ip (g x) v w := by
  rw [emT_eq_flux P (H.lorentz x hx), H.emFlux_eq hx, ip_add_right, ip_smul_right, ip_smul_right,
    ip_comm (H.lorentz x hx).symm v (u x)]
  ring

/-- **The null energy condition** holds for every solution, for every law (`ε + p > 0` is part of Definition 2.1). -/
theorem nullEC (H : Conclusion P L Ω g₀ J₀ η g u B) : ∀ x ∈ Ω, NullEC P g x := fun x hx k hk => by
  rw [H.emT_eq hx, hk, mul_zero, add_zero]
  exact mul_nonneg (L.w_pos' _ (H.trace_mem x hx)).le (mul_self_nonneg _)

/-- `T_ab u^a u^b = ε`: the energy density in the rest frame of the fluid. -/
theorem emT_velocity (H : Conclusion P L Ω g₀ J₀ η g u B) (hx : x ∈ Ω) : emT P g x (u x) (u x) = L.ε (trT P g x) := by
  rw [H.emT_eq hx, H.unit x hx]; ring

/-- **The weak energy condition at a point** holds if and only if `ε ≥ 0` there, `ε = ε(t)` with `t = trT P g x`. So
`ε + p > 0` alone is not sufficient. -/
theorem weakEC_iff (H : Conclusion P L Ω g₀ J₀ η g u B) (hx : x ∈ Ω) : WeakEC P g x ↔ 0 ≤ L.ε (trT P g x) := by
  refine ⟨fun h => ?_, fun he v hv => ?_⟩
  · rw [← H.emT_velocity hx]
    exact h (u x) (by rw [H.unit x hx]; norm_num)
  · have hw := L.w_pos' _ (H.trace_mem x hx)
    have hc := cs_unit (H.lorentz x hx) (H.unit x hx) v
    rw [H.emT_eq hx]
    nlinarith [mul_nonneg hw.le hc, mul_nonneg he (neg_nonneg.2 hv.le)]

/-- **The weak energy condition** holds for every solution if `ε ≥ 0` on the trace interval of the law. -/
theorem weakEC (H : Conclusion P L Ω g₀ J₀ η g u B) (hε : ∀ t ∈ L.I, 0 ≤ L.ε t) : ∀ x ∈ Ω, WeakEC P g x :=
  fun x hx => (H.weakEC_iff hx).2 (hε _ (H.trace_mem x hx))

/-- The square of the flux: `g(Tv, Tv) = -(ε+p)(ε-p) g(u,v)² + p² g(v,v)`. -/
theorem flux_sq (H : Conclusion P L Ω g₀ J₀ η g u B) (hx : x ∈ Ω) (v : Vec4) :
    ip (g x) (emFlux P g x v) (emFlux P g x v)
      = -((L.ε (trT P g x) + L.p (trT P g x)) * (L.ε (trT P g x) - L.p (trT P g x)) * ip (g x) (u x) v ^ 2)
        + L.p (trT P g x) ^ 2 * ip (g x) v v := by
  rw [H.emFlux_eq hx]
  simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, H.unit x hx,
    ip_comm (H.lorentz x hx).symm v (u x)]
  ring

/-- **The dominant energy condition at a point** holds if `|p| ≤ ε` there. -/
theorem dominantEC_at (H : Conclusion P L Ω g₀ J₀ η g u B) (hx : x ∈ Ω)
    (hp : |L.p (trT P g x)| ≤ L.ε (trT P g x)) : DominantEC P g x := fun v hv => by
  refine ⟨(H.weakEC_iff hx).2 ((abs_nonneg _).trans hp) v hv, ?_⟩
  have h2 : 0 ≤ (L.ε (trT P g x) + L.p (trT P g x)) * (L.ε (trT P g x) - L.p (trT P g x)) := by
    have := abs_le.1 hp
    exact mul_nonneg (by linarith) (by linarith)
  rw [H.flux_sq hx]
  have h3 := mul_nonneg h2 (sq_nonneg (ip (g x) (u x) v))
  have h4 := mul_nonneg (sq_nonneg (L.p (trT P g x))) (neg_nonneg.2 hv.le)
  linarith

/-- **The dominant energy condition at a point** holds if and only if `|p| ≤ ε` there. -/
theorem dominantEC_iff (H : Conclusion P L Ω g₀ J₀ η g u B) (hx : x ∈ Ω) :
    DominantEC P g x ↔ |L.p (trT P g x)| ≤ L.ε (trT P g x) := by
  refine ⟨fun h => ?_, H.dominantEC_at hx⟩
  have hε : 0 ≤ L.ε (trT P g x) := (H.weakEC_iff hx).1 fun v hv => (h v hv).1
  have hu := H.unit x hx
  have hc := ip_comm (H.lorentz x hx).symm
  -- a spacelike vector orthogonal to `u`
  obtain ⟨e, he0, he⟩ := exists_orthogonal (g x) (u x)
  have hq := (H.lorentz x hx).pos_of_orthogonal (by rw [hu]; norm_num) he he0
  refine abs_le_of_sq_le_sq ?_ hε
  suffices H1 : ∀ s < 1, s * L.p (trT P g x) ^ 2 ≤ L.ε (trT P g x) ^ 2 by
    by_contra hlt
    rw [not_le] at hlt
    have hp0 : 0 < L.p (trT P g x) ^ 2 := (sq_nonneg _).trans_lt hlt
    have h2 := H1 ((L.ε (trT P g x) ^ 2 + L.p (trT P g x) ^ 2) / 2 / L.p (trT P g x) ^ 2)
      (by rw [div_lt_one hp0]; linarith)
    rw [div_mul_cancel₀ _ hp0.ne'] at h2
    linarith
  intro s hs
  rcases le_or_gt s 0 with h0 | h0
  · exact (mul_nonpos_of_nonpos_of_nonneg h0 (sq_nonneg _)).trans (sq_nonneg _)
  · have hcs : √(s / ip (g x) e e) ^ 2 * ip (g x) e e = s := by
      rw [Real.sq_sqrt (div_pos h0 hq).le, div_mul_cancel₀ _ hq.ne']
    have h1 : ip (g x) (u x + √(s / ip (g x) e e) • e) (u x + √(s / ip (g x) e e) • e) = -1 + s := by
      simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, hu, he, hc e (u x)]
      linear_combination hcs
    have h2 : ip (g x) (u x) (u x + √(s / ip (g x) e e) • e) = -1 := by
      rw [ip_add_right, ip_smul_right, hu, he]; ring
    have h3 := (h _ (by rw [h1]; linarith)).2
    rw [H.flux_sq hx, h1, h2] at h3
    linarith

/-- **The dominant energy condition** holds for every solution if `|p| ≤ ε` on the trace interval of the law. -/
theorem dominantEC (H : Conclusion P L Ω g₀ J₀ η g u B) (hp : ∀ t ∈ L.I, |L.p t| ≤ L.ε t) :
    ∀ x ∈ Ω, DominantEC P g x := fun x hx => H.dominantEC_at hx (hp _ (H.trace_mem x hx))

end Conclusion

/-- **Theorem A with the direction of time and the dominant energy condition**, for laws with `|p| ≤ ε` on the trace
interval. (The null energy condition holds for all laws, `Conclusion.nullEC`; the weak one is part of the dominant
one.) -/
theorem theoremA_oriented_dominant (L : Law) (hp : ∀ t ∈ L.I, |L.p t| ≤ L.ε t) (Ω : Set (Pt 4)) (g₀ : Pt 4 → Mat4)
    (J₀ : Pt 4 → Vec4) (η : Pt 4 → ℝ) (hΩ : IsOpen Ω) (h : StrictSub std L Ω g₀ J₀) (hη : ContinuousOn η Ω)
    (hη0 : ∀ x ∈ Ω, 0 < η x) :
    ∃ (g : Pt 4 → Mat4) (u : Pt 4 → Vec4) (B : Pt 4 → Mat4), Conclusion std L Ω g₀ J₀ η g u B ∧
      (∀ x ∈ Ω, ip (g x) (J₀ x) (J₀ x) < 0 ∧ ip (g x) (u x) (J₀ x) < 0 ∧ ip (g₀ x) (u x) (J₀ x) < 0) ∧
      ∀ x ∈ Ω, DominantEC std g x := by
  obtain ⟨g, u, B, H, H'⟩ := theoremA_oriented L Ω g₀ J₀ η hΩ h hη hη0
  exact ⟨g, u, B, H, H', H.dominantEC hp⟩

/-- Dust satisfies the condition of `theoremA_oriented_dominant`. -/
lemma dust_dominant : ∀ t ∈ Law.dust.I, |Law.dust.p t| ≤ Law.dust.ε t := fun t ht => by
  have h : t < 0 := ht
  show |(0:ℝ)| ≤ -t
  rw [abs_zero]; linarith

end Flexibility
