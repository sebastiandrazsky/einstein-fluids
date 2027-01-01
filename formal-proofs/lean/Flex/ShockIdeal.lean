import Flex.ShockMain

/-!
# Shock points with smooth sides, and the ideal gas

* `ShockPoint`: a point of a shock with smooth fields on both sides.
* `BurstsAt`: the conclusion of the theorem on shocks, as a statement, with the entropy value `s₁` of condition (W) and with one
  changed solution for all members. `Bursts`: a weaker form, in which `s₁` is some value between `sₐ` and `s_b`.
* `burstsAt_of_boundary`, `bursts_of_boundary`: a shock point with (W) has them, if the boundary step holds.
* `bursts_of_boundary'`: the same for every shock, however weak, whose state behind the shock satisfies the condition of
  Lemma 3.6 of paper 2: `∂p/∂ε|_n` lies strictly between `1/3` and `2/3 - c_s²`.
* `idealGas Γ`: the ideal gas `p = (Γ-1)(ε-n)`. There the condition is `4/3 < Γ < 5/3`, `c_s² < 5/3 - Γ`, and for `Γ = 7/5` it
  is `p < (4/7) n`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Shock

/-! ## Shock points -/

/-- **A shock point** `q` of a solution `(g, f)` with the gas `G`. The surface is `F = 0`. Behind it (`F > 0`) metric and fluid
are smooth up to the surface (`Behind`); ahead of it (`F < 0`) the fluid is continuous up to the surface, with values
`za = (ε, n)`, `ua`; the fluid crosses the surface on both sides in the same direction; and the entropy per particle is larger
behind the surface than ahead of it. The surface may be timelike or not. -/
structure ShockPoint (G : Gas) (g : Pt 4 → Mat4) (f : Fluid) (F : Pt 4 → ℝ) (U : Set (Pt 4)) (gb : Pt 4 → Mat4)
    (zb : Pt 4 → ℝ × ℝ) (ub : Pt 4 → Vec4) (za : Pt 4 → ℝ × ℝ) (ua : Pt 4 → Vec4) (q : Pt 4) : Prop where
  behind : Behind G g f F U gb zb ub q
  cont_za : ContinuousOn za U
  cont_ua : ContinuousOn ua U
  eq_a : ∀ x ∈ U, F x < 0 → f.ε x = (za x).1 ∧ f.n x = (za x).2 ∧ f.u x = ua x
  state_a : za q ∈ G.D
  cross_a : 0 < fderiv ℝ F q (ua q)
  jump : G.s (za q) < G.s (zb q)

lemma Behind.mono {G : Gas} {g : Pt 4 → Mat4} {f : Fluid} {F : Pt 4 → ℝ} {U U' : Set (Pt 4)} {gb : Pt 4 → Mat4}
    {z : Pt 4 → ℝ × ℝ} {ub : Pt 4 → Vec4} {q : Pt 4} (h : Behind G g f F U gb z ub q) (hU : IsOpen U') (hq : q ∈ U')
    (hs : U' ⊆ U) : Behind G g f F U' gb z ub q :=
  ⟨hU, hq, h.smooth_F, h.F_q, h.smooth_g.mono hs, fun x hx => h.symm_g x (hs hx), h.smooth_z.mono hs, h.smooth_u.mono hs,
    fun x hx => h.eq_g x (hs hx), fun x hx => h.eq_f x (hs hx), h.state, h.cross⟩

/-- Ahead of a shock point the hypothesis `Ahead` holds in a small ball, for every entropy value above the one ahead. -/
theorem ShockPoint.ahead {G : Gas} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {f : Fluid} {F : Pt 4 → ℝ} {U : Set (Pt 4)}
    {gb : Pt 4 → Mat4} {zb : Pt 4 → ℝ × ℝ} {ub : Pt 4 → Vec4} {za : Pt 4 → ℝ × ℝ} {ua : Pt 4 → Vec4} {q : Pt 4}
    (h : ShockPoint G g f F U gb zb ub za ua q) (hM : IsOpen M) (hS : GasSolution G M g f) (hq : q ∈ M) {s₁ : ℝ}
    (hs : G.s (za q) < s₁) : ∃ r > 0, Metric.ball q r ⊆ U ∧ Ahead f F (Metric.ball q r) s₁ := by
  have hU := h.behind.nhds_U
  have cz : ContinuousAt za q := h.cont_za.continuousAt hU
  have cu : ContinuousAt ua q := h.cont_ua.continuousAt hU
  have cs : Tendsto (fun x => G.s (za x)) (𝓝 q) (𝓝 (G.s (za q))) :=
    ((G.smooth_s.continuousOn.continuousAt (G.isOpen_D.mem_nhds h.state_a)).tendsto).comp cz.tendsto
  set A := fderiv ℝ F q (ua q) with hA
  have hA0 : 0 < A := h.cross_a
  have cd : Tendsto (fun x => fderiv ℝ F x (ua x)) (𝓝 q) (𝓝 A) :=
    ((h.behind.smooth_F.continuous_fderiv (by simp)).continuousAt.clm_apply cu).tendsto
  have hu0 : 0 < ‖ua q‖ + 1 := by positivity
  have ev : ∀ᶠ x in 𝓝 q, x ∈ U ∧ x ∈ M ∧ za x ∈ G.D ∧ G.s (za x) < s₁ ∧ A / 2 < fderiv ℝ F x (ua x) ∧ ‖ua x‖ < ‖ua q‖ + 1 := by
    filter_upwards [hU, hM.mem_nhds hq, cz.eventually (G.isOpen_D.mem_nhds h.state_a), cs.eventually (gt_mem_nhds hs),
      cd.eventually (lt_mem_nhds (half_lt_self hA0)), cu.tendsto.norm.eventually (gt_mem_nhds (by linarith : ‖ua q‖ < ‖ua q‖ + 1))]
      with x h1 h2 h3 h4 h5 h6 using ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 ev
  refine ⟨r, hr, fun x hx => (hr' x hx).1, A / 2 / (‖ua q‖ + 1), by positivity, Eventually.of_forall fun x hx hF => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr' x hx
  obtain ⟨e1, e2, e3⟩ := h.eq_a x h1 hF
  have hn := G.n_pos _ h3
  have h7 := hS.law x h2
  rw [e1, e2] at h7
  refine ⟨Or.inr ?_, ?_⟩
  · rcases h7 with ⟨-, -, h7⟩ | ⟨-, -, h7⟩
    · rw [h7]; exact h4.le
    · exact absurd h7 hn.ne'
  · rw [Fluid.J, e2, e3, norm_smul, map_smul, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hn]
    have h8 : A / 2 / (‖ua q‖ + 1) * ‖ua x‖ ≤ A / 2 := by
      calc A / 2 / (‖ua q‖ + 1) * ‖ua x‖ ≤ A / 2 / (‖ua q‖ + 1) * (‖ua q‖ + 1) :=
            mul_le_mul_of_nonneg_left h6.le (by positivity)
        _ = A / 2 := div_mul_cancel₀ _ hu0.ne'
    nlinarith [mul_le_mul_of_nonneg_left (h8.trans h5.le) hn.le]

/-- **A continuum of continuations behind the surface `F = 0` at `q`, with the entropy value `s₁`.** In every neighbourhood `N` of
`q` there are disjoint nonempty open sets `O_0, O_1, …` in `F > 0`, contained in a compact subset `Q` of `M ∩ N`, and `κ > 0`, such
that for every `η₀ > 0` there is one pair `(g', f')` with: for every sequence `A` of zeros and ones the pair that is `(g', f')` in the
`O_j` with `A_j = 1` and `(g, f)` elsewhere is a solution with the properties in `Member`: the same gas on `M`,
`|g_A - g|, |∂(g_A - g)| ≤ η₀`, entropy `s₁` per particle and `ε_A, p_A, n_A` lower than before by at least `κ` in the `O_j` with
`A_j = 1`. For `A ≠ A'` there is a set `O_j` in which the energy densities differ by at least `κ` at every point and the metrics are
different near every point. -/
def BurstsAt (G : Gas) (M : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid) (F : Pt 4 → ℝ) (q : Pt 4) (s₁ : ℝ) : Prop :=
  ∀ N ∈ 𝓝 q, ∃ (O : ℕ → Set (Pt 4)) (Q : Set (Pt 4)) (κ : ℝ), 0 < κ ∧ IsCompact Q ∧
    Q ⊆ M ∩ N ∧ (∀ j, IsOpen (O j) ∧ (O j).Nonempty ∧ O j ⊆ Q ∧ ∀ x ∈ O j, 0 < F x) ∧
    (∀ i j, i ≠ j → Disjoint (O i) (O j)) ∧
    ∀ η₀ > 0, ∃ (g' : Pt 4 → Mat4) (f' : Fluid),
      (∀ A, Member G M g f O s₁ κ η₀ A (mix (on O A) g' g) (f'.mix (on O A) f)) ∧
      ∀ A A', A ≠ A' → ∃ j, ∀ x ∈ O j, κ ≤ |(f'.mix (on O A) f).ε x - (f'.mix (on O A') f).ε x| ∧
        ¬mix (on O A) g' g =ᶠ[𝓝 x] mix (on O A') g' g

/-- **A continuum of continuations behind the surface `F = 0` at `q`**, with an entropy value `s₁ ∈ (sₐ, s_b)`. This follows from
`BurstsAt` (`BurstsAt.bursts`) and says less: `s₁` is not named, and the change in `O_j` may depend on all of `A`. In every
neighbourhood `N` of `q` there are disjoint nonempty open sets `O_0, O_1, …` in `F > 0`, contained in a compact subset `Q` of
`M ∩ N`, and `κ > 0`, such that for every `η₀ > 0` there is a family of solutions `(g_A, f_A)`, one for each sequence `A` of zeros
and ones, with the properties in `Member`: the same gas, equal to `(g, f)` outside the `O_j` with `A_j = 1`,
`|g_A - g|, |∂(g_A - g)| ≤ η₀`, and `ε_A, p_A, n_A` lower than before by at least `κ` in the `O_j` with `A_j = 1`. For `A ≠ A'` there is
a set `O_j` in which the energy densities differ by at least `κ` at every point and the metrics are different near every
point. -/
def Bursts (G : Gas) (M : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid) (F : Pt 4 → ℝ) (q : Pt 4) (sₐ s_b : ℝ) : Prop :=
  ∃ s₁, sₐ < s₁ ∧ s₁ < s_b ∧ ∀ N ∈ 𝓝 q, ∃ (O : ℕ → Set (Pt 4)) (Q : Set (Pt 4)) (κ : ℝ), 0 < κ ∧ IsCompact Q ∧
    Q ⊆ M ∩ N ∧ (∀ j, IsOpen (O j) ∧ (O j).Nonempty ∧ O j ⊆ Q ∧ ∀ x ∈ O j, 0 < F x) ∧
    (∀ i j, i ≠ j → Disjoint (O i) (O j)) ∧
    ∀ η₀ > 0, ∃ (gA : (ℕ → Bool) → Pt 4 → Mat4) (fA : (ℕ → Bool) → Fluid),
      (∀ A, Member G M g f O s₁ κ η₀ A (gA A) (fA A)) ∧
      ∀ A A', A ≠ A' → ∃ j, ∀ x ∈ O j, κ ≤ |(fA A).ε x - (fA A').ε x| ∧ ¬gA A =ᶠ[𝓝 x] gA A'

section
variable {G : Gas} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {f : Fluid} {F : Pt 4 → ℝ} {U : Set (Pt 4)}
    {gb : Pt 4 → Mat4} {zb : Pt 4 → ℝ × ℝ} {ub : Pt 4 → Vec4} {za : Pt 4 → ℝ × ℝ} {ua : Pt 4 → Vec4} {q : Pt 4}

/-- The strong form implies the weak one. -/
theorem BurstsAt.bursts {sₐ s_b s₁ : ℝ} (h : BurstsAt G M g f F q s₁) (h1 : sₐ < s₁) (h2 : s₁ < s_b) :
    Bursts G M g f F q sₐ s_b := by
  refine ⟨s₁, h1, h2, fun N hN => ?_⟩
  obtain ⟨O, Q, κ, hκ, hQ, hQM, hO, hd, H⟩ := h N hN
  refine ⟨O, Q, κ, hκ, hQ, hQM, hO, hd, fun η₀ hη₀ => ?_⟩
  obtain ⟨g', f', k1, k2⟩ := H η₀ hη₀
  exact ⟨fun A => mix (on O A) g' g, fun A => f'.mix (on O A) f, k1, k2⟩

theorem burstsAt_of_boundary (BS : BoundaryStep) (hM : IsOpen M) (hS : GasSolution G M g f) (hq : q ∈ M)
    (h : ShockPoint G g f F U gb zb ub za ua q) {s₁ : ℝ} {z' : ℝ × ℝ} (h1 : G.s (za q) < s₁) (h2 : s₁ < G.s (zb q))
    (hW : G.CondW (zb q) s₁ z') : BurstsAt G M g f F q s₁ := by
  obtain ⟨r, hr, hrU, ha⟩ := h.ahead hM hS hq h1
  exact fun N hN => shock_family_local BS hM hS hq
    (h.behind.mono Metric.isOpen_ball (Metric.mem_ball_self hr) hrU) h2 hW ha hN

theorem bursts_of_boundary (BS : BoundaryStep) (hM : IsOpen M) (hS : GasSolution G M g f) (hq : q ∈ M)
    (h : ShockPoint G g f F U gb zb ub za ua q) {s₁ : ℝ} {z' : ℝ × ℝ} (h1 : G.s (za q) < s₁) (h2 : s₁ < G.s (zb q))
    (hW : G.CondW (zb q) s₁ z') : Bursts G M g f F q (G.s (za q)) (G.s (zb q)) :=
  (burstsAt_of_boundary BS hM hS hq h h1 h2 hW).bursts h1 h2

theorem bursts_of_boundary' (BS : BoundaryStep) (hM : IsOpen M) (hS : GasSolution G M g f) (hq : q ∈ M)
    (h : ShockPoint G g f F U gb zb ub za ua q)
    (hW : (1 / 3 < G.pε (zb q) ∧ G.pε (zb q) < 2 / 3 - G.cs2 (zb q)) ∨
      (2 / 3 - G.cs2 (zb q) < G.pε (zb q) ∧ G.pε (zb q) < 1 / 3)) :
    Bursts G M g f F q (G.s (za q)) (G.s (zb q)) := by
  obtain ⟨s₁, z', h1, h2, h3⟩ := G.exists_condW h.behind.state hW h.jump
  exact bursts_of_boundary BS hM hS hq h h1 h2 h3
end

/-! ## The ideal gas -/

section ideal
variable {Γ : ℝ}

lemma hasFDerivAt_idealS {z : ℝ × ℝ} (h1 : 0 < z.2) (h2 : z.2 < z.1) :
    HasFDerivAt (fun z : ℝ × ℝ => (Real.log (z.1 - z.2) - Γ * Real.log z.2) / (Γ - 1))
      ((Γ - 1)⁻¹ • ((z.1 - z.2)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
        - Γ • (z.2⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ))) z := by
  have e1 : HasFDerivAt (fun z : ℝ × ℝ => z.1 - z.2) (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_fst.sub hasFDerivAt_snd
  have e2 := ((e1.log (by linarith)).sub ((hasFDerivAt_snd.log h1.ne').const_mul Γ)).const_mul (Γ - 1)⁻¹
  refine e2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply, div_eq_inv_mul]

lemma hasFDerivAt_idealP (z : ℝ × ℝ) : HasFDerivAt (fun z : ℝ × ℝ => (Γ - 1) * (z.1 - z.2))
    ((Γ - 1) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
  (hasFDerivAt_fst.sub hasFDerivAt_snd).const_mul (Γ - 1)

/-- **The ideal gas** `p = (Γ-1)(ε-n)` with constant `Γ > 1` (rest energy 1 per particle), for `ε > n > 0`. The entropy per
particle is `s = (log(ε-n) - Γ log n)/(Γ-1)`, up to a constant `log(p/n^Γ)/(Γ-1)`. -/
def idealGas (Γ : ℝ) (hΓ : 1 < Γ) : Gas where
  D := {z | 0 < z.2 ∧ z.2 < z.1}
  isOpen_D := (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_fst)
  p z := (Γ - 1) * (z.1 - z.2)
  s z := (Real.log (z.1 - z.2) - Γ * Real.log z.2) / (Γ - 1)
  smooth_p := ContDiff.contDiffOn (by fun_prop)
  smooth_s := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => Real.log (z.1 - z.2)) {z | 0 < z.2 ∧ z.2 < z.1} :=
      ContDiffOn.log (contDiff_fst.sub contDiff_snd).contDiffOn fun z hz => by have := hz.2; exact (sub_pos.2 this).ne'
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => Real.log z.2) {z | 0 < z.2 ∧ z.2 < z.1} :=
      ContDiffOn.log contDiff_snd.contDiffOn fun z hz => hz.1.ne'
    exact (h1.sub (contDiffOn_const.mul h2)).div_const _
  n_pos z hz := hz.1
  w_pos z hz := by
    have h1 := hz.1; have h2 := hz.2
    have : 0 < (Γ - 1) * (z.1 - z.2) := mul_pos (by linarith) (by linarith)
    linarith
  temp_pos z hz := by
    rw [(hasFDerivAt_idealS hz.1 hz.2).fderiv]
    have h1 : 0 < z.1 - z.2 := by linarith [hz.2]
    have h2 : 0 < Γ - 1 := by linarith
    simp only [_root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    have : 0 < (Γ - 1)⁻¹ * (z.1 - z.2)⁻¹ := by positivity
    linarith
  first_law z hz := by
    rw [(hasFDerivAt_idealS hz.1 hz.2).fderiv]
    have h1 : z.1 - z.2 ≠ 0 := by have := hz.2; exact (sub_pos.2 this).ne'
    have h2 : Γ - 1 ≠ 0 := by linarith
    have h3 : z.2 ≠ 0 := hz.1.ne'
    simp only [_root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp
    ring

variable (hΓ : 1 < Γ)

lemma ideal_pε (z : ℝ × ℝ) : (idealGas Γ hΓ).pε z = Γ - 1 := by
  show fderiv ℝ (fun z : ℝ × ℝ => (Γ - 1) * (z.1 - z.2)) z (1, 0) = Γ - 1
  rw [(hasFDerivAt_idealP z).fderiv]
  simp

/-- The sound speed of the ideal gas: `c_s² = Γ p/(ε+p)`. -/
lemma ideal_cs2 {z : ℝ × ℝ} (hz : z ∈ (idealGas Γ hΓ).D) :
    (idealGas Γ hΓ).cs2 z = Γ * (idealGas Γ hΓ).p z / (z.1 + (idealGas Γ hΓ).p z) := by
  have hw := (idealGas Γ hΓ).w_pos z hz
  have h1 : fderiv ℝ (idealGas Γ hΓ).p z (0, 1) = -(Γ - 1) := by
    show fderiv ℝ (fun z : ℝ × ℝ => (Γ - 1) * (z.1 - z.2)) z (0, 1) = -(Γ - 1)
    rw [(hasFDerivAt_idealP z).fderiv]
    simp
  rw [Gas.cs2, h1, ideal_pε, eq_div_iff hw.ne', add_mul, mul_right_comm, div_mul_cancel₀ _ hw.ne']
  show (Γ - 1) * (z.1 + (Γ - 1) * (z.1 - z.2)) + z.2 * -(Γ - 1) = Γ * ((Γ - 1) * (z.1 - z.2))
  ring

/-- **The condition of Lemma 3.6 of paper 2 for the ideal gas**: `4/3 < Γ < 5/3` and `c_s² < 5/3 - Γ`. -/
lemma ideal_cond (h1 : 4 / 3 < Γ) {z : ℝ × ℝ} (h2 : (idealGas Γ hΓ).cs2 z < 5 / 3 - Γ) :
    1 / 3 < (idealGas Γ hΓ).pε z ∧ (idealGas Γ hΓ).pε z < 2 / 3 - (idealGas Γ hΓ).cs2 z := by
  rw [ideal_pε]; constructor <;> linarith

/-- For `Γ = 7/5` the condition is `p < (4/7) n`. -/
lemma ideal_cond_air {z : ℝ × ℝ} (hz : z ∈ (idealGas (7 / 5) (by norm_num)).D) :
    (idealGas (7 / 5) (by norm_num)).cs2 z < 5 / 3 - 7 / 5 ↔ (idealGas (7 / 5) (by norm_num)).p z < 4 / 7 * z.2 := by
  have hw := (idealGas (7 / 5) (by norm_num)).w_pos z hz
  rw [ideal_cs2 _ hz, div_lt_iff₀ hw]
  show (7 / 5 : ℝ) * ((7 / 5 - 1) * (z.1 - z.2)) < (5 / 3 - 7 / 5) * (z.1 + (7 / 5 - 1) * (z.1 - z.2)) ↔
    (7 / 5 - 1 : ℝ) * (z.1 - z.2) < 4 / 7 * z.2
  constructor <;> intro h <;> linarith

end ideal

end Shock
end Flexibility
