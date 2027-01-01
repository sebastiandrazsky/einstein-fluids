import Flex.Sanity
import Flex.LocalUnique

/-!
# Loss of determinism

`loss_of_determinism`: `(g₀, J₀)` is a strict subsolution on a connected open `Ω ⊆ ℝ⁴` for which `x⁰` is a time
coordinate, and `q ∈ Ω`. Arbitrarily near `q` there is a compact set `K` in the future `x⁰ > q⁰`, and there is a family of
exact solutions for the same law, with the cardinality of the continuum, that coincide on `Ω \ K`, in particular for
`x⁰ ≤ q⁰`. `K` lies in the future domain of dependence of the hypersurface `x⁰ = q⁰` for every one of these solutions.
No `C²` isometry between two of them has the 1-jet of the identity at a point with `x⁰ ≤ q⁰`.

So the solution of Einstein's equations in `K` is not determined by the solution for `x⁰ ≤ q⁰`, in the class of metrics
`g ∈ C²` with a continuous velocity. What this does not show: nothing is said about more regular solutions (for smooth
data and smooth velocities the Cauchy problem has the classical uniqueness theorems, which are not formalised here),
and the solutions are only compared as solutions on the same set `Ω`. The isometries that are excluded are those of
`Ω` onto itself; if `Ω` has infinite volume, isometries that move the past `x⁰ ≤ q⁰` are not excluded.

`dust_indeterminism`: an example without hypotheses, for dust.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Loc

/-! ## Time coordinate and domain of dependence -/

/-- `x⁰` is a **time coordinate** of `(Ω, g)`: the hypersurfaces `x⁰ = const` are spacelike, `g(v, v) > 0` for `v ≠ 0`
with `v⁰ = 0`. Then `v⁰ ≠ 0` for every causal vector `v ≠ 0`; the vectors with `v⁰ > 0` are the future directed ones. -/
def IsTimeCoord (Ω : Set (Pt 4)) (g : Pt 4 → Mat4) : Prop := ∀ x ∈ Ω, ∀ v : Vec4, v 0 = 0 → v ≠ 0 → 0 < ip (g x) v v

/-- `p` lies in the **future domain of dependence** of `S` in `(Ω, g)`, where `x⁰` is a time coordinate: every
differentiable curve `γ : (a, b] → Ω` with `γ(b) = p` whose tangent vectors `v` are causal and future directed
(`g(v, v) ≤ 0`, `v⁰ > 0`) and that has no limit in `Ω` for `s → a` (it is past inextendible) meets `S`. (The usual definition
admits all continuous causal curves, so this condition is a little weaker than the usual one.) -/
def InDomainOfDependence (Ω : Set (Pt 4)) (g : Pt 4 → Mat4) (S : Set (Pt 4)) (p : Pt 4) : Prop :=
  ∀ (a b : ℝ) (γ : ℝ → Pt 4), a < b → γ b = p →
    (∀ s ∈ Set.Ioc a b, γ s ∈ Ω ∧ ∃ v, HasDerivWithinAt γ v (Set.Ioc a b) s ∧ ip (g (γ s)) v v ≤ 0 ∧ 0 < v 0) →
    (¬∃ y ∈ Ω, Tendsto γ (𝓝[>] a) (𝓝 y)) → ∃ s ∈ Set.Ioc a b, γ s ∈ S

lemma continuous_ip_self : Continuous fun z : Mat4 × Vec4 => ip z.1 z.2 z.2 :=
  continuous_iff_continuousAt.2 fun z =>
    tendsto_ip (continuous_fst.tendsto z) (continuous_snd.tendsto z) (continuous_snd.tendsto z)

/-- **The light cones near a metric with spacelike `x⁰ = 0` are uniformly bounded**: `|v^k| ≤ C |v⁰|` for causal `v`. -/
lemma exists_cone {A : Mat4} (h : ∀ v : Vec4, v 0 = 0 → v ≠ 0 → 0 < ip A v v) :
    ∃ C > 0, ∀ᶠ A' in 𝓝 A, ∀ v : Vec4, ip A' v v ≤ 0 → ∀ k, |v k| ≤ C * |v 0| := by
  set S : Set Vec4 := Metric.sphere 0 1 ∩ {v | v 0 = 0} with hS
  have hSc : IsCompact S := (isCompact_sphere _ _).inter_right (isClosed_eq (continuous_apply 0) continuous_const)
  have hn : IsOpen {z : Mat4 × Vec4 | 0 < ip z.1 z.2 z.2} := isOpen_lt continuous_const continuous_ip_self
  obtain ⟨U, V, hU, hV, hAU, hSV, hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := A)) hSc hn (by
    rintro ⟨B, v⟩ ⟨hB, hv⟩
    rw [Set.mem_singleton_iff] at hB
    subst hB
    refine h v hv.2 ?_
    rintro rfl
    simpa using hv.1)
  have hK : IsCompact (Metric.sphere (0 : Vec4) 1 \ V) := (isCompact_sphere _ _).diff hV
  obtain ⟨c, hc, hcv⟩ := exists_pos_lower hK (F := fun v : Vec4 => |v 0|) (continuous_apply 0).abs.continuousOn
    fun v hv => abs_pos.2 fun h0 => hv.2 (hSV ⟨hv.1, h0⟩)
  refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
  filter_upwards [hU.mem_nhds (hAU rfl)] with A' hA' v hv k
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have h1 : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Vec4) 1 \ V := by
    refine ⟨by simp [norm_smul, hvn.ne'], fun hin => ?_⟩
    have h2 : 0 < ip A' (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hUV (show (A', ‖v‖⁻¹ • v) ∈ U ×ˢ V from ⟨hA', hin⟩)
    rw [ip_smul_left, ip_smul_right] at h2
    have h3 : 0 < ‖v‖⁻¹ := inv_pos.2 hvn
    have h4 := mul_nonpos_of_nonneg_of_nonpos h3.le (mul_nonpos_of_nonneg_of_nonpos h3.le hv)
    linarith
  have h2 : c ≤ |‖v‖⁻¹ * v 0| := hcv _ h1
  rw [abs_mul, abs_of_pos (inv_pos.2 hvn), ← div_eq_inv_mul, le_div_iff₀ hvn] at h2
  calc |v k| ≤ ‖v‖ := norm_le_pi_norm v k
    _ ≤ c⁻¹ * |v 0| := by rw [← div_eq_inv_mul, le_div_iff₀ hc]; linarith

lemma exists_const_radius {Ω : Set (Pt 4)} {g₀ : Pt 4 → Mat4} (hg : ContinuousOn g₀ Ω) {x₀ : Pt 4} (hx₀ : x₀ ∈ Ω)
    {q : Mat4 → Prop} (hq : ∀ᶠ A in 𝓝 (g₀ x₀), q A) :
    ∃ δ > 0, ∀ᶠ y in 𝓝[Ω] x₀, ∀ A : Mat4, MLe (A - g₀ y) δ → q A :=
  near_metric (Z := Unit) (ζ := fun _ => ()) (q := fun z => q z.1) ((continuous_fst.tendsto _).eventually hq) (hg x₀ hx₀)
    continuousWithinAt_const

/-- Metrics that are close enough to `g₀` have the same time coordinate. -/
lemma exists_time_radius {Ω : Set (Pt 4)} {g₀ : Pt 4 → Mat4} (hg : ContinuousOn g₀ Ω) (h : IsTimeCoord Ω g₀) :
    ∃ r : Pt 4 → ℝ, ContinuousOn r Ω ∧ ∀ x ∈ Ω, 0 < r x ∧
      ∀ A : Mat4, MLe (A - g₀ x) (r x) → ∀ v : Vec4, v 0 = 0 → v ≠ 0 → 0 < ip A v v := by
  refine exists_continuous_radius (p := fun x r => ∀ A : Mat4, MLe (A - g₀ x) r → ∀ v : Vec4, v 0 = 0 → v ≠ 0 → 0 < ip A v v)
    (fun x _ r s hrs h A hA => h A (hA.mono hrs)) fun x₀ hx₀ => exists_const_radius hg hx₀ ?_
  obtain ⟨C, -, hC⟩ := exists_cone (h x₀ hx₀)
  filter_upwards [hC] with A hA v hv0 hv
  by_contra hcon
  refine hv (funext fun k => ?_)
  have := hA v (not_lt.1 hcon) k
  rw [hv0, abs_zero, mul_zero] at this
  exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))

/-- **A criterion for the domain of dependence.** In the ball `|x - q| < ρ` contained in `Ω` the light cones satisfy
`|v^k| ≤ C |v⁰|`. Then every point `p` with `q⁰ < p⁰ ≤ q⁰ + h`, `|p - q| ≤ h`, `(C + 1) h < ρ` lies in the future domain
of dependence of the hypersurface `x⁰ = q⁰` of `Ω`. -/
theorem mem_domain {Ω : Set (Pt 4)} {g : Pt 4 → Mat4} {q : Pt 4} {ρ C h : ℝ} (hρ : Metric.ball q ρ ⊆ Ω) (hC : 0 ≤ C)
    (hcone : ∀ x ∈ Metric.ball q ρ, ∀ v : Vec4, ip (g x) v v ≤ 0 → ∀ k, |v k| ≤ C * |v 0|) (hh : (C + 1) * h < ρ)
    {p : Pt 4} (h1 : q 0 < p 0) (h2 : p 0 - q 0 ≤ h) (h3 : ∀ k, |p k - q k| ≤ h) :
    InDomainOfDependence Ω g {x | x ∈ Ω ∧ x 0 = q 0} p := by
  intro a b γ hab hb hγ hend
  by_contra hno
  push Not at hno
  have hh0 : 0 < h := (sub_pos.2 h1).trans_le h2
  have hρ0 : 0 < ρ := lt_of_le_of_lt (by positivity) hh
  have hcont : ContinuousOn γ (Set.Ioc a b) := fun s hs => by
    obtain ⟨-, v, hv, -⟩ := hγ s hs
    exact hv.continuousWithinAt
  have hcoord : ∀ k, ContinuousOn (fun s => γ s k) (Set.Ioc a b) := fun k => (continuous_apply k).comp_continuousOn hcont
  have hbI : b ∈ Set.Ioc a b := ⟨hab, le_rfl⟩
  have hIcc : ∀ {s}, s ∈ Set.Ioc a b → Set.Icc s b ⊆ Set.Ioc a b := fun {s} hs t ht => ⟨hs.1.trans_le ht.1, ht.2⟩
  -- the curve stays above `x⁰ = q⁰`
  have hT : ∀ s ∈ Set.Ioc a b, q 0 < γ s 0 := fun s hs => by
    by_contra hcon
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc hs.2 ((hcoord 0).mono (hIcc hs))
      (show q 0 ∈ Set.Icc (γ s 0) (γ b 0) from ⟨not_lt.1 hcon, by rw [hb]; exact h1.le⟩)
    exact hno t (hIcc hs ht) ⟨(hγ t (hIcc hs ht)).1, ht'⟩
  -- monotone combinations, as long as the curve is in the ball
  have hmono : ∀ s ∈ Set.Ioc a b, (∀ t ∈ Set.Ioo s b, γ t ∈ Metric.ball q ρ) → ∀ e : ℝ, |e| = 1 → ∀ k,
      MonotoneOn (fun t => C * γ t 0 + e * γ t k) (Set.Icc s b) := fun s hs hin e he k => by
    have hd : ∀ t ∈ Set.Ioo s b, ∃ v : Vec4, HasDerivAt (fun t => C * γ t 0 + e * γ t k) (C * v 0 + e * v k) t ∧
        0 ≤ C * v 0 + e * v k := fun t ht => by
      have htI : t ∈ Set.Ioc a b := hIcc hs ⟨ht.1.le, ht.2.le⟩
      obtain ⟨-, v, hv, hv1, hv2⟩ := hγ t htI
      have hv' := hasDerivAt_pi.1 (hv.hasDerivAt (Ioc_mem_nhds htI.1 ht.2))
      refine ⟨v, ((hv' 0).const_mul C).add ((hv' k).const_mul e), ?_⟩
      have h4 := hcone _ (hin t ht) v hv1 k
      rw [abs_of_pos hv2] at h4
      have h5 : |e * v k| = |v k| := by rw [abs_mul, he, one_mul]
      have := neg_abs_le (e * v k)
      linarith
    refine monotoneOn_of_deriv_nonneg (convex_Icc s b) ?_ ?_ ?_
    · exact (continuousOn_const.mul ((hcoord 0).mono (hIcc hs))).add
        (continuousOn_const.mul ((hcoord k).mono (hIcc hs)))
    · rw [interior_Icc]
      intro t ht
      obtain ⟨v, hv, -⟩ := hd t ht
      exact hv.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨v, hv, hv0⟩ := hd t ht
      rw [hv.deriv]; exact hv0
  have hest : ∀ s ∈ Set.Ioc a b, (∀ t ∈ Set.Ioo s b, γ t ∈ Metric.ball q ρ) →
      γ s ∈ Metric.closedBall q ((C + 1) * h) := fun s hs hin => by
    refine (dist_pi_le_iff (by positivity)).2 fun k => ?_
    have k1 := hmono s hs hin 1 (by simp) k ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩ hs.2
    have k2 := hmono s hs hin (-1) (by simp) k ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩ hs.2
    simp only [hb] at k1 k2
    have k3 : C * (p 0 - γ s 0) ≤ C * h := mul_le_mul_of_nonneg_left (by linarith [hT s hs]) hC
    have k4 : |γ s k - p k| ≤ C * h := abs_le.2 ⟨by linarith, by linarith⟩
    rw [Real.dist_eq]
    have := abs_sub_le (γ s k) (p k) (q k)
    have := h3 k
    linarith
  have hball : ∀ s ∈ Set.Ioc a b, γ s ∈ Metric.ball q ρ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s₁, hs₁, hs₁'⟩ := hcon
    have hE : IsCompact (Set.Icc s₁ b ∩ γ ⁻¹' (Metric.ball q ρ)ᶜ) := isCompact_Icc.of_isClosed_subset
      ((hcont.mono (hIcc hs₁)).preimage_isClosed_of_isClosed isClosed_Icc Metric.isOpen_ball.isClosed_compl)
      Set.inter_subset_left
    obtain ⟨t, ht, hmax⟩ := hE.exists_isGreatest ⟨s₁, ⟨le_rfl, hs₁.2⟩, hs₁'⟩
    have htI := hIcc hs₁ ht.1
    refine ht.2 (Metric.closedBall_subset_ball hh (hest t htI fun τ hτ => ?_))
    by_contra hτ'
    have := hmax ⟨⟨ht.1.1.trans hτ.1.le, hτ.2.le⟩, hτ'⟩
    exact absurd this (not_le.2 hτ.1)
  -- the limit at `a`
  have hlim : ∀ e : ℝ, |e| = 1 → ∀ k, ∃ l, Tendsto (fun t => C * γ t 0 + e * γ t k) (𝓝[>] a) (𝓝 l) := fun e he k => by
    have hm : MonotoneOn (fun t => C * γ t 0 + e * γ t k) (Set.Ioo a b) := fun x hx y hy hxy =>
      hmono x ⟨hx.1, hx.2.le⟩ (fun t ht => hball t ⟨hx.1.trans ht.1, ht.2.le⟩) e he k ⟨le_rfl, hx.2.le⟩ ⟨hxy, hy.2.le⟩ hxy
    refine ⟨_, hm.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hab) ⟨C * q 0 - (|q k| + ρ), ?_⟩⟩
    rintro _ ⟨t, ht, rfl⟩
    have htI : t ∈ Set.Ioc a b := ⟨ht.1, ht.2.le⟩
    have k1 : C * q 0 ≤ C * γ t 0 := mul_le_mul_of_nonneg_left (hT t htI).le hC
    have k2 : |γ t k - q k| ≤ ρ := by
      have := (dist_le_pi_dist (γ t) q k).trans (Metric.mem_ball.1 (hball t htI)).le
      rwa [Real.dist_eq] at this
    have k3 : |e * γ t k| ≤ |q k| + ρ := by
      rw [abs_mul, he, one_mul]
      have := abs_sub_abs_le_abs_sub (γ t k) (q k); linarith
    have := neg_abs_le (e * γ t k)
    show C * q 0 - (|q k| + ρ) ≤ C * γ t 0 + e * γ t k
    linarith
  choose l₁ hl₁ using hlim 1 (by simp)
  choose l₂ hl₂ using hlim (-1) (by simp)
  have hl : Tendsto γ (𝓝[>] a) (𝓝 fun k => (l₁ k - l₂ k) / 2) := tendsto_pi_nhds.2 fun k =>
    (((hl₁ k).sub (hl₂ k)).div_const 2).congr fun t => by ring
  refine hend ⟨_, hρ (Metric.closedBall_subset_ball hh (Metric.isClosed_closedBall.mem_of_tendsto hl ?_)), hl⟩
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  exact hest t ⟨ht.1, ht.2.le⟩ fun τ hτ => hball τ ⟨ht.1.trans hτ.1, hτ.2.le⟩

/-! ## Loss of determinism -/

/-- **Loss of determinism.** Let `Ω ⊆ ℝ⁴` be open and connected, `(g₀, J₀)` a strict subsolution on `Ω` for the law `L`
such that `x⁰` is a time coordinate for `g₀`, `η` a positive continuous function on `Ω`, `q ∈ Ω`, and `O` a neighbourhood
of `q`. There are exact solutions `(g σ, u σ)`, `σ : ℕ → Bool`, as in Theorem A, all for the law `L` and `η`-near
`(g₀, J₀)`, and a compact set `K ⊆ O ∩ Ω` in the future `x⁰ > q⁰`, such that ("future" is the direction of increasing `x⁰`; it is
the future of the matter if `J₀⁰ > 0`)

* for each solution `x⁰` is a time coordinate, `J₀` is timelike, the velocity lies in the time cone of `J₀`, and `K` lies
  in the future domain of dependence of the hypersurface `x⁰ = q⁰` of `Ω`;
* all solutions coincide on `Ω \ K`, metric and velocity, in particular at all points with `x⁰ ≤ q⁰`;
* for `σ ≠ σ'` the metrics differ at a point of `K`; no `C²` isometry `ψ` of `(Ω, g σ)` onto `(Ω, g σ')` has the 1-jet of
  the identity, `ψ(p) = p` and `Dψ(p) = 1`, at any point `p ∈ Ω` with `p⁰ ≤ q⁰`; and if `Ω` has finite volume in `g₀`,
  there is no isometry of `(Ω, g σ)` onto `(Ω, g σ')` at all. -/
theorem loss_of_determinism (L : Law) {Ω : Set (Pt 4)} {g₀ : Pt 4 → Mat4} {J₀ : Pt 4 → Vec4} {η : Pt 4 → ℝ}
    (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (h : StrictSub std L Ω g₀ J₀) (htime : IsTimeCoord Ω g₀)
    (hη : ContinuousOn η Ω) (hη0 : ∀ x ∈ Ω, 0 < η x) {q : Pt 4} (hq : q ∈ Ω) {O : Set (Pt 4)} (hO : O ∈ 𝓝 q) :
    ∃ (g : (ℕ → Bool) → Pt 4 → Mat4) (u : (ℕ → Bool) → Pt 4 → Vec4) (B : (ℕ → Bool) → Pt 4 → Mat4) (K : Set (Pt 4)),
      IsCompact K ∧ K ⊆ O ∩ Ω ∧ (∀ x ∈ K, q 0 < x 0) ∧
      (∀ σ, Conclusion std L Ω g₀ J₀ η (g σ) (u σ) (B σ) ∧ IsTimeCoord Ω (g σ) ∧
        (∀ x ∈ Ω, ip (g σ x) (J₀ x) (J₀ x) < 0 ∧ ip (g σ x) (u σ x) (J₀ x) < 0) ∧
        ∀ p ∈ K, InDomainOfDependence Ω (g σ) {x | x ∈ Ω ∧ x 0 = q 0} p) ∧
      (∀ σ σ', ∀ x ∈ Ω \ K, g σ x = g σ' x ∧ u σ x = u σ' x) ∧
      ∀ σ σ', σ ≠ σ' → (∃ x ∈ K, g σ x ≠ g σ' x) ∧
        (¬∃ ψ, IsometryOn Ω (g σ) (g σ') ψ ∧ ContDiffOn ℝ 2 ψ Ω ∧ ∃ p ∈ Ω, p 0 ≤ q 0 ∧
          ψ p = p ∧ fderiv ℝ ψ p = ContinuousLinearMap.id ℝ (Pt 4)) ∧
        (IntegrableOn (fun x => √|(g₀ x).det|) Ω → ¬∃ ψ, IsometryOn Ω (g σ) (g σ') ψ) := by
  have hg₀c := h.smooth_g.continuousOn
  obtain ⟨r₁, hr₁c, hr₁⟩ := exists_time_radius hg₀c htime
  obtain ⟨C, hC, hcone⟩ := exists_cone (htime q hq)
  obtain ⟨δ, hδ, hδ'⟩ := exists_const_radius hg₀c hq hcone
  rw [hΩ.nhdsWithin_eq hq] at hδ'
  obtain ⟨ρ, hρ, hρB⟩ := Metric.eventually_nhds_iff_ball.1 (hδ'.and (inter_mem hO (hΩ.mem_nhds hq)))
  -- the ball for the change
  set t : ℝ := ρ / (2 * (C + 1)) with ht
  have ht0 : 0 < t := by positivity
  have htC : (C + 1) * t = ρ / 2 := by rw [ht]; field_simp
  have htρ : t ≤ ρ / 2 := by rw [← htC]; nlinarith
  set x₀ : Pt 4 := q + (t / 2) • std 0 with hx₀
  have hx₀0 : x₀ 0 = q 0 + t / 2 := by simp [hx₀, std]
  have hx₀k : ∀ k, |x₀ k - q k| ≤ t / 2 := fun k => by
    have : x₀ k - q k = if k = 0 then t / 2 else 0 := by simp [hx₀, std, Pi.single_apply]
    rw [this]
    split
    · rw [abs_of_pos (half_pos ht0)]
    · rw [abs_zero]; exact (half_pos ht0).le
  have hnear : ∀ p, p ∈ Metric.closedBall x₀ (t / 3) → q 0 < p 0 ∧ p 0 - q 0 ≤ t ∧ ∀ k, |p k - q k| ≤ t := fun p hp => by
    have k1 : ∀ k, |p k - x₀ k| ≤ t / 3 := fun k => by
      have := (dist_le_pi_dist p x₀ k).trans (Metric.mem_closedBall.1 hp)
      rwa [Real.dist_eq] at this
    have k2 := abs_le.1 (k1 0)
    rw [hx₀0] at k2
    refine ⟨by linarith, by linarith, fun k => ?_⟩
    have := abs_sub_le (p k) (x₀ k) (q k)
    have := k1 k
    have := hx₀k k
    linarith
  have hballρ : Metric.ball x₀ (t / 3) ⊆ Metric.ball q ρ := fun p hp => by
    refine Metric.closedBall_subset_ball (show t < ρ by linarith) ((dist_pi_le_iff ht0.le).2 fun k => ?_)
    rw [Real.dist_eq]
    exact (hnear p (Metric.ball_subset_closedBall hp)).2.2 k
  have hρO : Metric.ball q ρ ⊆ O ∩ Ω := fun y hy => (hρB y hy).2
  obtain ⟨g, u, B, K, hK, hKs, h1, h2, h3⟩ := family_ball L hΩ hc h (η := fun x => min (η x) (min (r₁ x) δ))
    (hη.inf (hr₁c.inf continuousOn_const)) (fun x hx => lt_min (hη0 x hx) (lt_min (hr₁ x hx).1 hδ))
    (x₀ := x₀) (s := t / 4) (r := t / 3) (by linarith) (by linarith) ((hballρ.trans hρO).trans Set.inter_subset_right)
  have hKB : K ⊆ Metric.closedBall x₀ (t / 3) := (hKs.trans (Metric.ball_subset_ball (by linarith))).trans
    Metric.ball_subset_closedBall
  have hKq : ∀ x ∈ K, q 0 < x 0 := fun x hx => (hnear x (hKB hx)).1
  have hKO : K ⊆ O ∩ Ω := (hKs.trans (Metric.ball_subset_ball (by linarith))).trans (hballρ.trans hρO)
  refine ⟨g, u, B, K, hK, hKO, hKq, fun σ => ⟨(h1 σ).1.mono fun x _ => min_le_left _ _, fun x hx => ?_, (h1 σ).2,
    fun p hp => ?_⟩, h2, fun σ σ' hσ => ⟨(h3 σ σ' hσ).1, ?_, (h3 σ σ' hσ).2.2.2⟩⟩
  · exact (hr₁ x hx).2 _ fun a b => ((h1 σ).1.close_g x hx a b).trans ((min_le_right _ _).trans (min_le_left _ _))
  · obtain ⟨k1, k2, k3⟩ := hnear p (hKB hp)
    refine mem_domain (hρO.trans Set.inter_subset_right) hC.le (fun x hx => ?_) (by rw [htC]; linarith) k1 k2 k3
    have hxΩ := (hρO hx).2
    exact (hρB x hx).1 _ fun a b => ((h1 σ).1.close_g x hxΩ a b).trans ((min_le_right _ _).trans (min_le_right _ _))
  · rintro ⟨ψ, a1, a2, p, hp, hpq, a3⟩
    refine (h3 σ σ' hσ).2.2.1 ⟨ψ, a1, a2, p, ⟨hp, fun h' => ?_⟩, a3⟩
    exact absurd (hnear p (Metric.closedBall_subset_closedBall (by linarith) h')).1 (not_lt.2 hpq)

/-! ## An example without hypotheses: dust -/

/-- A strict subsolution on `Ω` is one on every smaller set. -/
lemma StrictSub.mono_set {m : ℕ} {P : Fin 4 → Pt m} {L : Law} {Ω Ω' : Set (Pt m)} {g : Pt m → Mat4} {J : Pt m → Vec4}
    (h : StrictSub P L Ω g J) (hs : Ω' ⊆ Ω) : StrictSub P L Ω' g J :=
  ⟨h.smooth_g.mono hs, h.smooth_J.mono hs, fun x hx => h.lorentz x (hs hx), fun x hx => h.conserved x (hs hx),
    fun x hx => h.strict x (hs hx)⟩

/-- A unit timelike vector `u` in the time cone of `J`, `J⁰ > 0`, is future directed for a time coordinate `x⁰`. -/
lemma future_directed {A : Mat4} (hA : IsLorentzian A) (ht : ∀ v : Vec4, v 0 = 0 → v ≠ 0 → 0 < ip A v v) {u J : Vec4}
    (hu : ip A u u < 0) (hJ : ip A J J < 0) (huJ : ip A u J < 0) (hJ0 : 0 < J 0) : 0 < u 0 := by
  by_contra hcon
  have hu0 : u 0 ≤ 0 := not_lt.1 hcon
  have hsymm : ip A J u = ip A u J := by
    simp only [ip_eq_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hA.symm.apply a b]; ring
  set v : Vec4 := J 0 • u + (-u 0) • J with hv
  have h1 : v 0 = 0 := by simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : ip A v v = J 0 ^ 2 * ip A u u + 2 * (J 0 * (-u 0)) * ip A u J + (-u 0) ^ 2 * ip A J J := by
    have e1 : ∀ x y z : Vec4, ip A (x + y) z = ip A x z + ip A y z := fun x y z => by
      simp only [ip_eq_sum, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have e2 : ∀ x y z : Vec4, ip A z (x + y) = ip A z x + ip A z y := fun x y z => by
      simp only [ip_eq_sum, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp only [hv, e1, e2, ip_smul_left, ip_smul_right, hsymm]
    ring
  have h3 : ip A v v < 0 := by
    rw [h2]
    have k1 : J 0 ^ 2 * ip A u u < 0 := mul_neg_of_pos_of_neg (pow_pos hJ0 2) hu
    have k2 : 2 * (J 0 * (-u 0)) * ip A u J ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by have := mul_nonneg hJ0.le (neg_nonneg.2 hu0); linarith) huJ.le
    have k3 : (-u 0) ^ 2 * ip A J J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hJ.le
    linarith
  have h4 : v ≠ 0 := by
    intro h0
    rw [h0] at h3
    simp at h3
  exact absurd (ht v h1 h4) (not_lt.2 h3.le)

lemma exg_time : IsTimeCoord Set.univ exg := fun x _ v hv0 hv => by
  have h1 : ip (exg x) v v = Real.exp (exH (x 0)) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    simp [ip_eq_sum, Fin.sum_univ_four, exg, frw, frwE, hv0]; ring
  rw [h1]
  refine mul_pos (Real.exp_pos _) ?_
  by_contra hcon
  have h2 := sq_nonneg (v 1)
  have h3 := sq_nonneg (v 2)
  have h4 := sq_nonneg (v 3)
  refine hv (funext fun k => ?_)
  fin_cases k
  · exact hv0
  · exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith : v 1 ^ 2 = 0)
  · exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith : v 2 ^ 2 = 0)
  · exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith : v 3 ^ 2 = 0)

/-- **Loss of determinism for dust, without hypotheses.** There is a cube `Q = {x : |x^a| < R}`, `R > 0`, in `ℝ⁴`, a
compact set `K ⊆ Q` in the future `x⁰ > 0`, and a family of solutions of Einstein's equations with dust on `Q`, indexed
by `σ : ℕ → Bool`: metrics `g σ ∈ C²` with signature `(-,+,+,+)`, continuous future directed velocities `u σ` with
`g(u, u) = -1` and continuous densities `ε σ > 0` with `G^{ab} = 8π ε u^a u^b` at every point and
`∇_a (ε u^a) = 0` in the sense of distributions. For each of them `x⁰` is a time coordinate, and `K` lies in the future
domain of dependence of the hypersurface `x⁰ = 0` of `Q`. All these solutions coincide on `Q \ K` (metric, velocity and
density), in particular for `x⁰ ≤ 0`, and for `σ ≠ σ'` there is no isometry of `(Q, g σ)` onto `(Q, g σ')`. -/
theorem dust_indeterminism :
    ∃ (R : ℝ) (K : Set (Pt 4)) (g : (ℕ → Bool) → Pt 4 → Mat4) (u : (ℕ → Bool) → Pt 4 → Vec4) (ε : (ℕ → Bool) → Pt 4 → ℝ),
      0 < R ∧ IsCompact K ∧ K ⊆ Metric.ball 0 R ∧ (∀ x ∈ K, 0 < x 0) ∧
      (∀ σ, ContDiffOn ℝ 2 (g σ) (Metric.ball 0 R) ∧ ContinuousOn (u σ) (Metric.ball 0 R) ∧
        ContinuousOn (ε σ) (Metric.ball 0 R) ∧
        (∀ x ∈ Metric.ball (0 : Pt 4) R, IsLorentzian (g σ x) ∧ ip (g σ x) (u σ x) (u σ x) = -1 ∧ 0 < u σ x 0 ∧
          0 < ε σ x ∧ ∀ a b, einstein std (g σ) x a b = 8 * Real.pi * (ε σ x * (u σ x a * u σ x b))) ∧
        (∀ φ, IsTest (Metric.ball 0 R) φ →
          ∫ x, ∑ a, √|(g σ x).det| * (ε σ x * u σ x a) * fderiv ℝ φ x (Pi.single a 1) = 0) ∧
        IsTimeCoord (Metric.ball 0 R) (g σ) ∧
        ∀ p ∈ K, InDomainOfDependence (Metric.ball 0 R) (g σ) {x | x ∈ Metric.ball 0 R ∧ x 0 = 0} p) ∧
      (∀ σ σ', ∀ x ∈ Metric.ball 0 R \ K, g σ x = g σ' x ∧ u σ x = u σ' x ∧ ε σ x = ε σ' x) ∧
      ∀ σ σ', σ ≠ σ' → ¬∃ ψ, IsometryOn (Metric.ball 0 R) (g σ) (g σ') ψ := by
  obtain ⟨hex, -, hsub⟩ := strictSub_frw
  obtain ⟨R, hR, hRB⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hex.mem_nhds exΩ_nonempty)
  have hBΩ : Metric.ball (0 : Pt 4) R ⊆ exΩ := Metric.ball_subset_closedBall.trans hRB
  have hsub' := StrictSub.mono_set hsub hBΩ
  have hOp : IsOpen (Metric.ball (0 : Pt 4) R) := Metric.isOpen_ball
  obtain ⟨g, u, B, K, hK, hKO, hK0, h1, h2, h3⟩ := loss_of_determinism Law.dust hOp
    (convex_ball (0 : Pt 4) R).isPreconnected hsub' (fun x _ => exg_time x trivial) (η := fun _ => 1) continuousOn_const
    (fun _ _ => one_pos) (Metric.mem_ball_self hR) (Metric.ball_mem_nhds (0 : Pt 4) hR)
  have hfin : IntegrableOn (fun x => √|(exg x).det|) (Metric.ball (0 : Pt 4) R) :=
    ((dV_cont.comp_continuousOn (hsub.smooth_g.continuousOn.mono hRB)).integrableOn_compact
      (isCompact_closedBall (0 : Pt 4) R)).mono_set Metric.ball_subset_closedBall
  have hd : ∀ σ, ∀ x ∈ Metric.ball (0 : Pt 4) R, (g σ x).det ≠ 0 := fun σ x hx =>
    ((h1 σ).1.lorentz x hx).isUnit_det.ne_zero
  have hJ0 : ∀ x ∈ Metric.ball (0 : Pt 4) R, 0 < exJ x 0 := fun x _ => by
    simp only [exJ, Pi.single_eq_same, exN]
    have := Real.pi_pos
    positivity
  refine ⟨R, K, g, u, fun σ x => -trT std (g σ) x, hR, hK, hKO.trans Set.inter_subset_left, fun x hx => hK0 x hx,
    fun σ => ⟨(h1 σ).1.metric_C2, (h1 σ).1.velocity_cont, ?_, fun x hx => ⟨(h1 σ).1.lorentz x hx, (h1 σ).1.unit x hx, ?_,
      ?_, fun a b => ?_⟩, fun φ hφ => ?_, (h1 σ).2.1, (h1 σ).2.2.2⟩, fun σ σ' x hx => ?_, fun σ σ' hσ => (h3 σ σ' hσ).2.2 hfin⟩
  · exact (continuousOn_energy std hOp (h1 σ).1.metric_C2 (hd σ)).2.neg
  · exact future_directed ((h1 σ).1.lorentz x hx) ((h1 σ).2.1 x hx) (by rw [(h1 σ).1.unit x hx]; norm_num)
      ((h1 σ).2.2.1 x hx).1 ((h1 σ).2.2.1 x hx).2 (hJ0 x hx)
  · have : trT std (g σ) x < 0 := (h1 σ).1.trace_mem x hx
    linarith
  · have := (h1 σ).1.einstein_eq x hx a b
    rw [this]
    simp only [Law.dust]
    ring
  · have := (h1 σ).1.conserved φ hφ
    exact this
  · have hO : IsOpen (Metric.ball (0 : Pt 4) R \ K) := hOp.sdiff hK.isClosed
    refine ⟨(h2 σ σ' x hx).1, (h2 σ σ' x hx).2, ?_⟩
    have := (energy_congr std (g := g σ) (g' := g σ') (x := x) (by
      filter_upwards [hO.mem_nhds hx] with y hy using (h2 σ σ' y hy).1)).2
    simp only [this]

end Loc
end Flexibility
