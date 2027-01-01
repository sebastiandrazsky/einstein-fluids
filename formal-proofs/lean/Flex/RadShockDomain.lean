import Flex.RadShockMain
import Flex.LocalDeterminism

/-!
# The domain of dependence of the common past

`Loss` says that there are many solutions with the same values for `t ≤ 0`. Here it is proved that they differ where these values
should determine the solution: in the domain of dependence of the hypersurface `t = 0`, for the given metric and for every new one.

* `InDomain M g t x`: every past inextendible causal curve in `M` that starts at `x` meets `t = 0`.
* `exists_cones`: near a point the light cones of all metrics near `g` are uniformly inside the cone of `t`.
* `mem_domain`: a criterion.

The final form of the statement, from `Loss`, is in `RadShockTheorem.lean`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
open Exact Shock Loc

/-- The gradient of `t` as a covector. -/
def grad (t : Pt 4 → ℝ) (x : Pt 4) : Vec4 := fun a => pd std a t x

/-- `x` lies in the **future domain of dependence of the hypersurface `t = 0`** in `(M, g)`, where `t` is a time function: every curve
`γ : [0,b) → M` that starts at `x`, is continuous, has at each point a right derivative which is causal and past directed
(`g(v,v) ≤ 0`, `dt(v) ≤ 0`; so piecewise `C¹` curves are included), and has no limit in `M` for `s → b` (it is inextendible), meets the
hypersurface `t = 0`. -/
def InDomain (M : Set (Pt 4)) (g : Pt 4 → Mat4) (t : Pt 4 → ℝ) (x : Pt 4) : Prop :=
  ∀ (b : ℝ) (γ : ℝ → Pt 4), 0 < b → γ 0 = x → ContinuousOn γ (Set.Ico 0 b) →
    (∀ s ∈ Set.Ico 0 b, γ s ∈ M ∧ ∃ v : Vec4, HasDerivWithinAt γ v (Set.Ici s) s ∧ ip (g (γ s)) v v ≤ 0 ∧ fderiv ℝ t (γ s) v ≤ 0) →
    (¬∃ y ∈ M, Tendsto γ (𝓝[<] b) (𝓝 y)) → ∃ s ∈ Set.Ico 0 b, t (γ s) = 0

/-! ## 1. Light cones -/

lemma fderiv_grad (t : Pt 4 → ℝ) (x : Pt 4) (v : Vec4) : fderiv ℝ t x v = grad t x ⬝ᵥ v := by
  rw [Loc.fderiv_eq_sum]
  simp only [dotProduct, grad]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- A timelike covector does not vanish on a causal vector. -/
lemma causal_ne {A : Mat4} (hA : IsLorentzian A) {ξ v : Vec4} (hξ : ip A⁻¹ ξ ξ < 0) (hv : ip A v v ≤ 0) (hv0 : v ≠ 0) : ξ ⬝ᵥ v ≠ 0 := by
  intro h
  have h1 : ip A (A⁻¹ *ᵥ ξ) (A⁻¹ *ᵥ ξ) < 0 := by rw [ip_inv_left hA]; exact hξ
  exact absurd (hA.pos_of_orthogonal h1 (by rw [ip_inv_left hA]; exact h) hv0) (not_lt.2 hv)

/-- **Uniform cones**: near `(A, ξ)` with a timelike covector `ξ` causal vectors satisfy `|v| ≤ C |ξ(v)|`, with one constant. -/
lemma exists_cone_cov {A : Mat4} (hA : IsLorentzian A) {ξ : Vec4} (hξ : ip A⁻¹ ξ ξ < 0) :
    ∃ C > 0, ∀ᶠ z : Mat4 × Vec4 in 𝓝 (A, ξ), ip z.1⁻¹ z.2 z.2 < 0 ∧ ∀ v : Vec4, ip z.1 v v ≤ 0 → ‖v‖ ≤ C * |z.2 ⬝ᵥ v| := by
  set f : (Mat4 × Vec4) × Vec4 → ℝ := fun w => max (ip w.1.1 w.2 w.2) |w.1.2 ⬝ᵥ w.2| with hf
  have hfc : Continuous f := by
    refine Continuous.max (continuous_iff_continuousAt.2 fun w => ?_) (Continuous.abs ?_)
    · exact tendsto_ip (continuous_fst.fst.tendsto w) (continuous_snd.tendsto w) (continuous_snd.tendsto w)
    · exact Continuous.dotProduct continuous_fst.snd continuous_snd
  have hS : IsCompact (Metric.sphere (0 : Vec4) 1) := isCompact_sphere _ _
  obtain ⟨c, hc, hcv⟩ := exists_pos_lower hS (F := fun v => f ((A, ξ), v)) (hfc.comp (by fun_prop)).continuousOn fun v hv => by
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    by_cases h : ip A v v ≤ 0
    · exact lt_max_of_lt_right (abs_pos.2 (causal_ne hA hξ h hv0))
    · exact lt_max_of_lt_left (not_le.1 h)
  have hn : IsOpen {w : (Mat4 × Vec4) × Vec4 | c / 2 < f w} := isOpen_lt continuous_const hfc
  obtain ⟨U, V, hU, hV, hAU, hSV, hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := (A, ξ))) hS hn (by
    rintro ⟨B, v⟩ ⟨hB, hv⟩
    rw [Set.mem_singleton_iff] at hB
    subst hB
    exact (half_lt_self hc).trans_le (hcv v hv))
  refine ⟨(c / 2)⁻¹, by positivity, ?_⟩
  have e1 : Tendsto (fun z : Mat4 × Vec4 => ip z.1⁻¹ z.2 z.2) (𝓝 (A, ξ)) (𝓝 (ip A⁻¹ ξ ξ)) :=
    tendsto_ip (tendsto_matInv (continuous_fst.tendsto _) hA.isUnit_det.ne_zero) (continuous_snd.tendsto _) (continuous_snd.tendsto _)
  filter_upwards [hU.mem_nhds (hAU rfl), e1.eventually (gt_mem_nhds hξ)] with z hz hz1
  refine ⟨hz1, fun v hv => ?_⟩
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have h1 : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Vec4) 1 := by simp [norm_smul, hvn.ne']
  have h2 : c / 2 < f (z, ‖v‖⁻¹ • v) := hUV (show (z, ‖v‖⁻¹ • v) ∈ U ×ˢ V from ⟨hz, hSV h1⟩)
  have h3 : 0 < ‖v‖⁻¹ := inv_pos.2 hvn
  have h4 : ip z.1 (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) ≤ 0 := by
    rw [ip_smul_left, ip_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos h3.le (mul_nonpos_of_nonneg_of_nonpos h3.le hv)
  have h5 : c / 2 < |z.2 ⬝ᵥ (‖v‖⁻¹ • v)| := by
    rcases lt_max_iff.1 h2 with h | h
    · exact absurd (h.trans_le h4) (not_lt.2 (half_pos hc).le)
    · exact h
  rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos h3, ← div_eq_inv_mul, lt_div_iff₀ hvn] at h5
  rw [← div_eq_inv_mul, le_div_iff₀ (half_pos hc)]
  linarith

/-- **Uniform cones near a point**, for all metrics near `g`. -/
theorem exists_cones {M : Set (Pt 4)} {g : Pt 4 → Mat4} {t : Pt 4 → ℝ} {q : Pt 4} (hM : IsOpen M) (hq : q ∈ M)
    (hg : ContinuousOn g M) (hl : IsLorentzian (g q)) (ht : TimeFun g M t) :
    ∃ ρ > 0, ∃ C > 0, ∃ δ > 0, Metric.ball q ρ ⊆ M ∧ ∀ y ∈ Metric.ball q ρ, ∀ A : Mat4, MLe (A - g y) δ →
      ip A⁻¹ (grad t y) (grad t y) < 0 ∧ ∀ v : Vec4, ip A v v ≤ 0 → ‖v‖ ≤ C * |fderiv ℝ t y v| := by
  obtain ⟨C, hC, h1⟩ := exists_cone_cov hl (ξ := grad t q) (ht.2 q hq)
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have c1 : ContinuousAt g q := hg.continuousAt (hM.mem_nhds hq)
  have c2 : ContinuousAt (grad t) q := continuousAt_pi.2 fun a =>
    (contDiffOn_pd std hM ht.1 a).continuousOn.continuousAt (hM.mem_nhds hq)
  have e1 : ∀ᶠ y in 𝓝 q, dist (g y) (g q) < r / 2 := c1.eventually (Metric.ball_mem_nhds _ (half_pos hr))
  have e2 : ∀ᶠ y in 𝓝 q, dist (grad t y) (grad t q) < r := c2.eventually (Metric.ball_mem_nhds _ hr)
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.1 ((e1.and e2).and (hM.mem_nhds hq))
  refine ⟨ρ, hρ, C, hC, r / 4, by positivity, fun y hy => (h3 y hy).2, fun y hy A hA => ?_⟩
  obtain ⟨⟨k1, k2⟩, -⟩ := h3 y hy
  have k3 : dist A (g y) ≤ r / 4 := by
    rw [dist_eq_norm]
    exact (Matrix.norm_le_iff (by positivity)).2 fun a b => hA a b
  have k4 : (A, grad t y) ∈ Metric.ball (g q, grad t q) r := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt ((dist_triangle _ _ _).trans_lt (by linarith)) k2
  obtain ⟨k5, k6⟩ := h2 _ k4
  exact ⟨k5, fun v hv => by rw [fderiv_grad]; exact k6 v hv⟩

/-! ## 2. A criterion for the domain of dependence -/

/-- **A criterion.** In the ball `|y - q| < ρ` contained in `M` causal vectors satisfy `|v| ≤ C |dt(v)|`. Then every `x` with
`t(x) > 0` and `|x - q| + C t(x) < ρ` lies in the domain of dependence of `t = 0`. -/
theorem mem_domain {M : Set (Pt 4)} {g : Pt 4 → Mat4} {t : Pt 4 → ℝ} {q : Pt 4} {ρ C : ℝ} (hM : IsOpen M)
    (ht : ContDiffOn ℝ 1 t M) (hρ : Metric.ball q ρ ⊆ M) (hC : 0 ≤ C)
    (hcone : ∀ y ∈ Metric.ball q ρ, ∀ v : Vec4, ip (g y) v v ≤ 0 → ‖v‖ ≤ C * |fderiv ℝ t y v|)
    {x : Pt 4} (hx0 : 0 < t x) (hx : dist x q + C * t x < ρ) : InDomain M g t x := by
  intro b γ hb hγ0 hcont hγ hend
  by_contra hno
  push Not at hno
  have h0I : (0:ℝ) ∈ Set.Ico 0 b := ⟨le_rfl, hb⟩
  have hIcc : ∀ {s₁ s₂}, s₁ ∈ Set.Ico 0 b → s₂ ∈ Set.Ico 0 b → Set.Icc s₁ s₂ ⊆ Set.Ico 0 b := fun h1 h2 τ hτ =>
    ⟨h1.1.trans hτ.1, hτ.2.trans_lt h2.2⟩
  have hmem : ∀ s ∈ Set.Ico 0 b, γ s ∈ M := fun s hs => (hγ s hs).1
  have htγ : ContinuousOn (fun s => t (γ s)) (Set.Ico 0 b) := ht.continuousOn.comp hcont hmem
  -- the curve stays in `t > 0`
  have hpos : ∀ s ∈ Set.Ico 0 b, 0 < t (γ s) := fun s hs => by
    by_contra hcon
    obtain ⟨τ, hτ, hτ'⟩ := intermediate_value_Icc' hs.1 (htγ.mono (hIcc h0I hs))
      (show (0:ℝ) ∈ Set.Icc (t (γ s)) (t (γ 0)) from ⟨not_lt.1 hcon, by rw [hγ0]; exact hx0.le⟩)
    exact hno τ (hIcc h0I hs hτ) hτ'
  -- the distance is bounded by the loss of `t`, as long as the curve is in the ball
  have hest : ∀ s₁ ∈ Set.Ico 0 b, ∀ s₂ ∈ Set.Ico 0 b, s₁ ≤ s₂ → (∀ τ ∈ Set.Ico s₁ s₂, γ τ ∈ Metric.ball q ρ) →
      ‖γ s₂ - γ s₁‖ ≤ C * (t (γ s₁) - t (γ s₂)) := fun s₁ h1 s₂ h2 h12 hin => by
    choose! v hv using fun s hs => (hγ s hs).2
    have hsub : Set.Ico s₁ s₂ ⊆ Set.Ico 0 b := fun τ hτ => hIcc h1 h2 ⟨hτ.1, hτ.2.le⟩
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun s => γ s - γ s₁) (f' := v)
      (B := fun s => C * (t (γ s₁) - t (γ s))) (B' := fun s => C * -(fderiv ℝ t (γ s) (v s)))
      ((hcont.mono (hIcc h1 h2)).sub continuousOn_const) (fun s hs => ?_) (by simp)
      (continuousOn_const.mul (continuousOn_const.sub (htγ.mono (hIcc h1 h2)))) (fun s hs => ?_) (fun s hs => ?_) ⟨h12, le_rfl⟩
    · exact (hv s (hsub hs)).1.sub_const _
    · have d1 : HasFDerivAt t (fderiv ℝ t (γ s)) (γ s) :=
        ((ht.contDiffAt (hM.mem_nhds (hmem s (hsub hs)))).differentiableAt one_ne_zero).hasFDerivAt
      exact ((d1.comp_hasDerivWithinAt s (hv s (hsub hs)).1).const_sub _).const_mul C
    · obtain ⟨-, k1, k2⟩ := hv s (hsub hs)
      have k3 := hcone _ (hin s hs) _ k1
      rwa [abs_of_nonpos k2] at k3
  have hfar : ∀ s ∈ Set.Ico 0 b, (∀ τ ∈ Set.Ico 0 s, γ τ ∈ Metric.ball q ρ) → γ s ∈ Metric.closedBall q (dist x q + C * t x) :=
    fun s hs hin => by
    have k1 := hest 0 h0I s hs hs.1 hin
    rw [hγ0] at k1
    have k2 : C * (t x - t (γ s)) ≤ C * t x := mul_le_mul_of_nonneg_left (by linarith [hpos s hs]) hC
    have k3 := dist_triangle (γ s) x q
    rw [dist_eq_norm (γ s) x] at k3
    rw [Metric.mem_closedBall]; linarith
  have hball : ∀ s ∈ Set.Ico 0 b, γ s ∈ Metric.ball q ρ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s₁, hs₁, hs₁'⟩ := hcon
    have hE : IsCompact (Set.Icc 0 s₁ ∩ γ ⁻¹' (Metric.ball q ρ)ᶜ) := isCompact_Icc.of_isClosed_subset
      ((hcont.mono (hIcc h0I hs₁)).preimage_isClosed_of_isClosed isClosed_Icc Metric.isOpen_ball.isClosed_compl)
      Set.inter_subset_left
    obtain ⟨τ, hτ, hmin⟩ := hE.exists_isLeast ⟨s₁, ⟨hs₁.1, le_rfl⟩, hs₁'⟩
    refine hτ.2 (Metric.closedBall_subset_ball hx (hfar τ (hIcc h0I hs₁ hτ.1) fun σ hσ => ?_))
    by_contra hσ'
    exact absurd (hmin ⟨⟨hσ.1, hσ.2.le.trans hτ.1.2⟩, hσ'⟩) (not_le.2 hσ.2)
  -- the limit at `b`
  have hsub : Set.Ioo 0 b ⊆ Set.Ico 0 b := Set.Ioo_subset_Ico_self
  have hlim : ∀ e : ℝ, |e| = 1 → ∀ k, ∃ l, Tendsto (fun s => -(C * t (γ s)) + e * γ s k) (𝓝[<] b) (𝓝 l) := fun e he k => by
    have hm : MonotoneOn (fun s => -(C * t (γ s)) + e * γ s k) (Set.Ioo 0 b) := fun s₁ h1 s₂ h2 h12 => by
      have k1 := hest s₁ (hsub h1) s₂ (hsub h2) h12 fun τ hτ => hball τ (hIcc (hsub h1) (hsub h2) ⟨hτ.1, hτ.2.le⟩)
      have k2 : |e * (γ s₂ k - γ s₁ k)| ≤ ‖γ s₂ - γ s₁‖ := by
        rw [abs_mul, he, one_mul]; exact norm_le_pi_norm (γ s₂ - γ s₁) k
      have k3 := neg_abs_le (e * (γ s₂ k - γ s₁ k))
      show -(C * t (γ s₁)) + e * γ s₁ k ≤ -(C * t (γ s₂)) + e * γ s₂ k
      linarith
    refine ⟨_, hm.tendsto_nhdsWithin_Ioo_left (Set.nonempty_Ioo.2 hb) ⟨|q k| + ρ, ?_⟩⟩
    rintro _ ⟨s, hs, rfl⟩
    have k1 : 0 ≤ C * t (γ s) := mul_nonneg hC (hpos s (hsub hs)).le
    have k2 : |γ s k - q k| ≤ ρ := by
      have := (dist_le_pi_dist (γ s) q k).trans (Metric.mem_ball.1 (hball s (hsub hs))).le
      rwa [Real.dist_eq] at this
    have k3 : |e * γ s k| ≤ |q k| + ρ := by
      rw [abs_mul, he, one_mul]
      have := abs_sub_abs_le_abs_sub (γ s k) (q k); linarith
    have := le_abs_self (e * γ s k)
    show -(C * t (γ s)) + e * γ s k ≤ |q k| + ρ
    linarith
  choose l₁ hl₁ using hlim 1 (by simp)
  choose l₂ hl₂ using hlim (-1) (by simp)
  have hl : Tendsto γ (𝓝[<] b) (𝓝 fun k => (l₁ k - l₂ k) / 2) := tendsto_pi_nhds.2 fun k =>
    (((hl₁ k).sub (hl₂ k)).div_const 2).congr fun s => by ring
  refine hend ⟨_, hρ (Metric.closedBall_subset_ball hx (Metric.isClosed_closedBall.mem_of_tendsto hl ?_)), hl⟩
  filter_upwards [Ioo_mem_nhdsLT hb] with s hs
  exact hfar s (hsub hs) fun τ hτ => hball τ ⟨hτ.1, hτ.2.trans hs.2⟩

end RadShock
end Flexibility
