import Flex.ExactStatement

/-!
# Package 2a: the linear ordinary differential equation along `∂_0` (`LinOde`)

`(∂_0 + μ)² u = ρ u + S`, solved by the Neumann series `u = ∑ (Wρ)ⁿ W S`. The operator `W` commutes with derivatives,
so every derivative of the `n`-th term is at most `A (3/4)ⁿ`, and `u` is smooth. No contraction theorem and no
difference quotients are needed.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Exact

/-! ## The kernel `t e^{-μt}` -/

/-- `t e^{-μt}`. -/
def oK (μ t : ℝ) : ℝ := t * Real.exp (-(μ * t))

lemma oK_continuous (μ : ℝ) : Continuous (oK μ) := by unfold oK; fun_prop

lemma oK_nonneg {μ t : ℝ} (ht : 0 ≤ t) : 0 ≤ oK μ t := mul_nonneg ht (Real.exp_pos _).le

lemma oK_integral {μ : ℝ} (hμ : 0 < μ) : ∫ t in Set.Ioi (0:ℝ), oK μ t = 1 / μ ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := μ) (by norm_num) hμ
  rw [Real.Gamma_two, mul_one] at h
  have h1 : (1 / μ) ^ (2:ℝ) = 1 / μ ^ 2 := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; simp
  rw [h1] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [oK]
  rw [show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one]

lemma oK_integrable {μ : ℝ} (hμ : 0 < μ) : IntegrableOn (oK μ) (Set.Ioi 0) := by
  by_contra h
  have h1 : ∫ t in Set.Ioi (0:ℝ), oK μ t = 0 := integral_undef h
  rw [oK_integral hμ] at h1
  have : 0 < 1 / μ ^ 2 := by positivity
  linarith

/-! ## The operator `W` for functions with values in a normed space -/

section W
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : ℝ}

/-- `(W h)(x) = ∫_0^∞ t e^{-μt} h(x - t ∂_0) dt`. -/
def oW (μ : ℝ) (h : Pt 4 → G) (x : Pt 4) : G := ∫ t in Set.Ioi (0:ℝ), oK μ t • h (x - t • std 0)

lemma ode_W_eq (μ : ℝ) (h : Pt 4 → ℝ) (x : Pt 4) : ode_W μ h x = oW μ h x := rfl

lemma oW_integrand (hμ : 0 < μ) {h : Pt 4 → G} (hc : Continuous h) {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (x : Pt 4) :
    IntegrableOn (fun t => oK μ t • h (x - t • std 0)) (Set.Ioi 0) := by
  refine Integrable.mono' ((oK_integrable hμ).mul_const B) ?_ ?_
  · exact ((oK_continuous μ).smul (hc.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (oK_nonneg (le_of_lt ht))]
    exact mul_le_mul_of_nonneg_left (hB _) (oK_nonneg (le_of_lt ht))

lemma oW_bound (hμ : 0 < μ) {h : Pt 4 → G} {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (x : Pt 4) :
    ‖oW μ h x‖ ≤ B / μ ^ 2 := by
  have h1 : ‖oW μ h x‖ ≤ ∫ t in Set.Ioi (0:ℝ), oK μ t * B := by
    refine norm_integral_le_of_norm_le ((oK_integrable hμ).mul_const B) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (oK_nonneg (le_of_lt ht))]
    exact mul_le_mul_of_nonneg_left (hB _) (oK_nonneg (le_of_lt ht))
  rw [integral_mul_const, oK_integral hμ] at h1
  exact h1.trans (by rw [div_mul_eq_mul_div, one_mul])

/-- `W` commutes with the derivative. -/
lemma oW_hasFDerivAt (hμ : 0 < μ) {h : Pt 4 → G} (hh : ContDiff ℝ 1 h) {B B' : ℝ} (hB : ∀ x, ‖h x‖ ≤ B)
    (hB' : ∀ x, ‖fderiv ℝ h x‖ ≤ B') (x : Pt 4) : HasFDerivAt (oW μ h) (oW μ (fderiv ℝ h) x) x := by
  have hd : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := Set.univ)
    (F := fun x t => oK μ t • h (x - t • std 0)) (F' := fun x t => oK μ t • fderiv ℝ h (x - t • std 0))
    (bound := fun t => oK μ t * B') univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun y => (oW_integrand hμ hh.continuous hB y).aestronglyMeasurable
  · exact oW_integrand hμ hh.continuous hB x
  · exact (oW_integrand hμ hd hB' x).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (oK_nonneg (le_of_lt ht))]
    exact mul_le_mul_of_nonneg_left (hB' _) (oK_nonneg (le_of_lt ht))
  · exact (oK_integrable hμ).mul_const B'
  · refine Eventually.of_forall fun t y _ => ?_
    have h1 : HasFDerivAt (fun y : Pt 4 => h (y - t • std 0)) (fderiv ℝ h (y - t • std 0)) y :=
      (((hh.differentiable one_ne_zero (y - t • std 0)).hasFDerivAt).comp y
        ((hasFDerivAt_id y).sub_const (t • std 0))).congr_fderiv (by ext v; simp)
    exact h1.const_smul _

end W

/-- `W h` is smooth if `h` is smooth with bounded derivatives, and the bound of each derivative is divided by `μ²`. -/
theorem oW_smooth {μ : ℝ} (hμ : 0 < μ) (n : ℕ) : ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : Pt 4 → G), ContDiff ℝ ∞ h → (∀ k, ∃ B, ∀ x, ‖iteratedFDeriv ℝ k h x‖ ≤ B) →
    ContDiff ℝ n (oW μ h) ∧
      ∀ C, (∀ x, ‖iteratedFDeriv ℝ n h x‖ ≤ C) → ∀ x, ‖iteratedFDeriv ℝ n (oW μ h) x‖ ≤ C / μ ^ 2 := by
  induction n with
  | zero =>
    intro G _ _ h hh hb
    obtain ⟨B, hB⟩ := hb 0
    obtain ⟨B', hB'⟩ := hb 1
    have h0 : ∀ x, ‖h x‖ ≤ B := fun x => by simpa using hB x
    have h1 : ∀ x, ‖fderiv ℝ h x‖ ≤ B' := fun x => by
      have := hB' x
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
    have h2 : ∀ x, HasFDerivAt (oW μ h) (oW μ (fderiv ℝ h) x) x := fun x =>
      oW_hasFDerivAt hμ (hh.of_le (by simp)) h0 h1 x
    refine ⟨?_, fun C hC x => ?_⟩
    · have h3 : Continuous (oW μ h) := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
      simpa using (contDiff_zero (𝕜 := ℝ)).2 h3
    · rw [norm_iteratedFDeriv_zero]
      exact oW_bound hμ (fun y => by simpa using hC y) x
  | succ n ih =>
    intro G _ _ h hh hb
    obtain ⟨B, hB⟩ := hb 0
    obtain ⟨B', hB'⟩ := hb 1
    have h0 : ∀ x, ‖h x‖ ≤ B := fun x => by simpa using hB x
    have h1 : ∀ x, ‖fderiv ℝ h x‖ ≤ B' := fun x => by
      have := hB' x
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
    have h2 : ∀ x, HasFDerivAt (oW μ h) (oW μ (fderiv ℝ h) x) x := fun x =>
      oW_hasFDerivAt hμ (hh.of_le (by simp)) h0 h1 x
    have h3 : fderiv ℝ (oW μ h) = oW μ (fderiv ℝ h) := funext fun x => (h2 x).fderiv
    have h4 := ih (Pt 4 →L[ℝ] G) (fderiv ℝ h) (hh.fderiv_right (by exact le_rfl)) fun k => by
      obtain ⟨B, hB⟩ := hb (k + 1)
      exact ⟨B, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact hB x⟩
    refine ⟨?_, fun C hC x => ?_⟩
    · have h5 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (oW μ h) := by
        rw [contDiff_succ_iff_fderiv]
        exact ⟨fun x => (h2 x).differentiableAt, fun h => absurd h (by simp), by rw [h3]; exact h4.1⟩
      exact_mod_cast h5
    · rw [← norm_iteratedFDeriv_fderiv, h3]
      exact h4.2 C (fun y => by rw [norm_iteratedFDeriv_fderiv]; exact hC y) x

/-- All derivatives of a smooth function with compact support are bounded. -/
lemma cs_bounds {h : Pt 4 → ℝ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (k : ℕ) :
    ∃ B, ∀ x, ‖iteratedFDeriv ℝ k h x‖ ≤ B :=
  (hc.iteratedFDeriv k).exists_bound_of_continuous (hh.continuous_iteratedFDeriv (by exact_mod_cast le_top))

/-! ## The equation for `W h` -/

/-- `(∂_0 + μ)² W h = h`. -/
theorem oW_ode {μ : ℝ} (hμ : 0 < μ) {h : Pt 4 → ℝ} (hh : ContDiff ℝ ∞ h)
    (hb : ∀ k, ∃ B, ∀ x, ‖iteratedFDeriv ℝ k h x‖ ≤ B) (x : Pt 4) :
    pd std 0 (pd std 0 (oW μ h)) x + 2 * μ * pd std 0 (oW μ h) x + μ ^ 2 * oW μ h x = h x := by
  have hE : ∀ φ : Pt 4 → ℝ, (∀ k, ∃ B, ∀ x, ‖iteratedFDeriv ℝ k φ x‖ ≤ B) →
      (∃ B, ∀ x, ‖φ x‖ ≤ B) ∧ ∃ B, ∀ x, ‖fderiv ℝ φ x‖ ≤ B := fun φ hφ => by
    obtain ⟨B, hB⟩ := hφ 0
    obtain ⟨B', hB'⟩ := hφ 1
    refine ⟨⟨B, fun x => by simpa using hB x⟩, B', fun x => ?_⟩
    have := hB' x
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
  -- `∂_0 W φ = W ∂_0 φ`
  have hW : ∀ φ : Pt 4 → ℝ, ContDiff ℝ ∞ φ → (∀ k, ∃ B, ∀ x, ‖iteratedFDeriv ℝ k φ x‖ ≤ B) →
      pd std 0 (oW μ φ) = oW μ (pd std 0 φ) := fun φ hφ hφb => by
    obtain ⟨⟨B, hB⟩, B', hB'⟩ := hE φ hφb
    funext y
    unfold pd
    rw [(oW_hasFDerivAt hμ (hφ.of_le (by simp)) hB hB' y).fderiv]
    unfold oW
    rw [ContinuousLinearMap.integral_apply
      (oW_integrand hμ (hφ.continuous_fderiv (by simp)) hB' y)]
    rfl
  have hs1 : ContDiff ℝ ∞ (pd std 0 h) :=
    contDiffOn_univ.1 (contDiffOn_pd std isOpen_univ hh.contDiffOn 0)
  have hs2 : ContDiff ℝ ∞ (pd std 0 (pd std 0 h)) :=
    contDiffOn_univ.1 (contDiffOn_pd std isOpen_univ hs1.contDiffOn 0)
  have hbd : ∀ φ : Pt 4 → ℝ, ContDiff ℝ ∞ φ → (∀ k, ∃ B, ∀ x, ‖iteratedFDeriv ℝ k φ x‖ ≤ B) →
      ∀ k, ∃ B, ∀ x, ‖iteratedFDeriv ℝ k (pd std 0 φ) x‖ ≤ B := fun φ hφ hφb k => by
    obtain ⟨B, hB⟩ := hφb (k + 1)
    refine ⟨‖(std 0 : Pt 4)‖ * B, fun y => ?_⟩
    have h1 : ContDiffAt ℝ k (fderiv ℝ φ) y :=
      (hφ.fderiv_right (m := k) (by exact_mod_cast le_top)).contDiffAt
    refine (norm_iteratedFDeriv_clm_apply_const h1 le_rfl).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _)
  have hb1 := hbd h hh hb
  have hb2 := hbd _ hs1 hb1
  rw [hW h hh hb, hW _ hs1 hb1]
  obtain ⟨⟨B0, hB0⟩, -⟩ := hE h hb
  obtain ⟨⟨B1, hB1⟩, -⟩ := hE _ hb1
  obtain ⟨⟨B2, hB2⟩, -⟩ := hE _ hb2
  have i0 := oW_integrand hμ hh.continuous hB0 x
  have i1 := oW_integrand hμ hs1.continuous hB1 x
  have i2 := oW_integrand hμ hs2.continuous hB2 x
  have hsum : oW μ (pd std 0 (pd std 0 h)) x + 2 * μ * oW μ (pd std 0 h) x + μ ^ 2 * oW μ h x
      = ∫ t in Set.Ioi (0:ℝ), (oK μ t • pd std 0 (pd std 0 h) (x - t • std 0)
        + 2 * μ * (oK μ t • pd std 0 h (x - t • std 0)) + μ ^ 2 * (oK μ t • h (x - t • std 0))) := by
    have k1 := integral_add (i2.add (i1.const_mul (2 * μ))) (i0.const_mul (μ ^ 2))
    have k2 := integral_add i2 (i1.const_mul (2 * μ))
    simp only [Pi.add_apply] at k1 k2
    rw [k1, k2, integral_const_mul, integral_const_mul]
    rfl
  rw [hsum]
  -- derivative along the line
  have hl : ∀ φ : Pt 4 → ℝ, ContDiff ℝ ∞ φ → ∀ t : ℝ,
      HasDerivAt (fun t : ℝ => φ (x - t • std 0)) (-pd std 0 φ (x - t • std 0)) t := fun φ hφ t => by
    have h1 : HasDerivAt (fun t : ℝ => x - t • (std 0 : Pt 4)) (-(std 0 : Pt 4)) t := by
      simpa using ((hasDerivAt_id t).smul_const (std 0 : Pt 4)).const_sub x
    have h2 := ((hφ.differentiable (by simp) (x - t • std 0)).hasFDerivAt).comp_hasDerivAt t h1
    exact h2.congr_deriv (by simp [pd])
  have hexp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-(μ * t))) (-μ * Real.exp (-(μ * t))) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => -(μ * t)) (-μ) t :=
      (((hasDerivAt_id t).const_mul μ).neg).congr_deriv (by simp)
    exact h1.exp.congr_deriv (by ring)
  -- the primitive
  let Φ : ℝ → ℝ := fun t => -(t * Real.exp (-(μ * t))) * pd std 0 h (x - t • std 0)
    - (1 + μ * t) * Real.exp (-(μ * t)) * h (x - t • std 0)
  have hΦ : ∀ t : ℝ, HasDerivAt Φ (oK μ t • pd std 0 (pd std 0 h) (x - t • std 0)
        + 2 * μ * (oK μ t • pd std 0 h (x - t • std 0)) + μ ^ 2 * (oK μ t • h (x - t • std 0))) t := fun t => by
    have a1 := (((hasDerivAt_id t).mul (hexp t)).neg).mul (hl _ hs1 t)
    have a2 := ((((hasDerivAt_id t).const_mul μ).const_add 1).mul (hexp t)).mul (hl _ hh t)
    refine (a1.sub a2).congr_deriv ?_
    simp only [oK, smul_eq_mul, id_eq, Pi.mul_apply, Pi.neg_apply, mul_one]
    ring
  have hint := ((i2.add (i1.const_mul (2 * μ))).add (i0.const_mul (μ ^ 2)))
  have e0 : Tendsto (fun t : ℝ => Real.exp (-(μ * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)
  have e1 : Tendsto (fun t : ℝ => t * Real.exp (-(μ * t))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hμ)
    have h2 := h1.const_mul μ⁻¹
    rw [mul_zero] at h2
    refine h2.congr fun t => ?_
    simp only [Function.comp, id, pow_one]
    field_simp
  have hlim : Tendsto Φ atTop (𝓝 0) := by
    have b1 : Tendsto (fun t : ℝ => -(t * Real.exp (-(μ * t))) * pd std 0 h (x - t • std 0)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -(t * Real.exp (-(μ * t)))) atTop (𝓝 0) := by simpa using e1.neg
      exact h1.zero_mul_isBoundedUnder_le ⟨B1, by
        simp only [eventually_map]; exact Eventually.of_forall fun t => hB1 _⟩
    have b2 : Tendsto (fun t : ℝ => (1 + μ * t) * Real.exp (-(μ * t)) * h (x - t • std 0)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (1 + μ * t) * Real.exp (-(μ * t))) atTop (𝓝 0) := by
        have h2 := e0.add (e1.const_mul μ)
        rw [mul_zero, add_zero] at h2
        exact h2.congr fun t => by ring
      exact h1.zero_mul_isBoundedUnder_le ⟨B0, by
        simp only [eventually_map]; exact Eventually.of_forall fun t => hB0 _⟩
    have b3 := b1.sub b2
    rwa [sub_zero] at b3
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hΦ 0).continuousAt.continuousWithinAt (fun t _ => hΦ t) hint hlim]
  simp [Φ]

/-! ## The Neumann series -/

/-- The terms `(Wρ)ⁿ W S`. -/
def oSer (μ : ℝ) (ρ S : Pt 4 → ℝ) : ℕ → Pt 4 → ℝ
  | 0 => oW μ S
  | n + 1 => oW μ (fun y => ρ y * oSer μ ρ S n y)

section series
variable {μ : ℝ} {ρ S : Pt 4 → ℝ}

lemma oSer_smooth (hμ : 0 < μ) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hS : ContDiff ℝ ∞ S)
    (hSc : HasCompactSupport S) (n : ℕ) : ContDiff ℝ ∞ (oSer μ ρ S n) := by
  induction n with
  | zero => exact contDiff_infty.2 fun k => (oW_smooth hμ k ℝ S hS (cs_bounds hS hSc)).1
  | succ n ih =>
    have h1 : ContDiff ℝ ∞ (fun y => ρ y * oSer μ ρ S n y) := hρ.mul ih
    have h2 : HasCompactSupport (fun y => ρ y * oSer μ ρ S n y) := hρc.mul_right
    exact contDiff_infty.2 fun k => (oW_smooth hμ k ℝ _ h1 (cs_bounds h1 h2)).1

/-- Every derivative of the terms decreases geometrically. -/
theorem oSer_decay (hμ : 0 < μ) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hS : ContDiff ℝ ∞ S)
    (hSc : HasCompactSupport S) (hle : ∀ x, 2 * |ρ x| ≤ μ ^ 2) (k : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ n x, ‖iteratedFDeriv ℝ k (oSer μ ρ S n) x‖ ≤ A * (3 / 4) ^ n := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    choose! A hA0 hA using ih
    choose R hR using cs_bounds hρ hρc
    obtain ⟨A₀, hA₀⟩ := cs_bounds hS hSc k
    have hμ2 : 0 < μ ^ 2 := by positivity
    set D : ℝ := ∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ) * R (i + 1) * A (k - (i + 1)) with hD
    have hR0 : ∀ i, 0 ≤ R i := fun i => (norm_nonneg _).trans (hR i 0)
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun i hi =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hR0 _)) (hA0 _ (by have := Finset.mem_range.1 hi; omega))
    have hA₀0 : 0 ≤ A₀ := (norm_nonneg _).trans (hA₀ 0)
    refine ⟨4 * D / μ ^ 2 + A₀ / μ ^ 2, by positivity, fun n => ?_⟩
    set A' : ℝ := 4 * D / μ ^ 2 + A₀ / μ ^ 2 with hA'
    have hA'0 : 0 ≤ A' := by positivity
    have hDA : 4 * D ≤ A' * μ ^ 2 := by
      have : A' * μ ^ 2 = 4 * D + A₀ := by rw [hA']; field_simp
      linarith
    induction n with
    | zero =>
      intro x
      have h1 := (oW_smooth hμ k ℝ S hS (cs_bounds hS hSc)).2 A₀ hA₀ x
      rw [pow_zero, mul_one]
      exact h1.trans (by rw [hA']; have : 0 ≤ 4 * D / μ ^ 2 := by positivity
                         linarith)
    | succ n ihn =>
      have hv := oSer_smooth hμ hρ hρc hS hSc n
      have h1 : ContDiff ℝ ∞ (fun y => ρ y * oSer μ ρ S n y) := hρ.mul hv
      have h2 : HasCompactSupport (fun y => ρ y * oSer μ ρ S n y) := hρc.mul_right
      have hq : (0:ℝ) ≤ (3 / 4) ^ n := by positivity
      have h3 : ∀ x, ‖iteratedFDeriv ℝ k (fun y => ρ y * oSer μ ρ S n y) x‖
          ≤ (D + μ ^ 2 / 2 * A') * (3 / 4) ^ n := fun x => by
        refine (norm_iteratedFDeriv_mul_le hρ hv x (n := k) (by exact_mod_cast le_top)).trans ?_
        rw [Finset.sum_range_succ', add_mul]
        refine add_le_add ?_ ?_
        · rw [hD, Finset.sum_mul]
          refine Finset.sum_le_sum fun i hi => ?_
          have hik : k - (i + 1) < k := by have := Finset.mem_range.1 hi; omega
          rw [mul_assoc, mul_assoc, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact mul_le_mul (hR _ x) (hA _ hik n x) (norm_nonneg _) (hR0 _)
        · have h4 : ‖iteratedFDeriv ℝ 0 ρ x‖ ≤ μ ^ 2 / 2 := by
            rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; linarith [hle x]
          simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
          rw [mul_assoc]
          exact mul_le_mul h4 (ihn x) (norm_nonneg _) (by positivity)
      intro x
      refine ((oW_smooth hμ k ℝ _ h1 (cs_bounds h1 h2)).2 _ h3 x).trans ?_
      rw [div_le_iff₀ hμ2, pow_succ]
      have h5 : D + μ ^ 2 / 2 * A' ≤ A' * (3 / 4) * μ ^ 2 := by nlinarith
      calc (D + μ ^ 2 / 2 * A') * (3 / 4) ^ n ≤ A' * (3 / 4) * μ ^ 2 * (3 / 4) ^ n :=
            mul_le_mul_of_nonneg_right h5 hq
        _ = A' * ((3 / 4) ^ n * (3 / 4)) * μ ^ 2 := by ring

end series

/-- **P2a.** -/
theorem linOde : LinOde := by
  intro ρ S μ hρ hρc hS hSc hμ hle
  have hμ2 : 0 < μ ^ 2 := by positivity
  choose A hA0 hA using oSer_decay hμ hρ hρc hS hSc hle
  have hgeo : Summable fun n : ℕ => ((3:ℝ) / 4) ^ n := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hv := oSer_smooth hμ hρ hρc hS hSc
  have hu : ContDiff ℝ ∞ fun x => ∑' n, oSer μ ρ S n x :=
    contDiff_tsum (N := (⊤ : ℕ∞)) (v := fun k n => A k * (3 / 4) ^ n) hv (fun k _ => hgeo.mul_left _)
      fun k n x _ => hA k n x
  have hA' : ∀ n x, ‖oSer μ ρ S n x‖ ≤ A 0 * (3 / 4) ^ n := fun n x => by simpa using hA 0 n x
  have hsum : ∀ x, Summable fun n => oSer μ ρ S n x := fun x =>
    Summable.of_norm_bounded (hgeo.mul_left (A 0)) fun n => hA' n x
  have hρb : ∀ x, ‖ρ x‖ ≤ μ ^ 2 / 2 := fun x => by rw [Real.norm_eq_abs]; linarith [hle x]
  have hSb : ∃ B, ∀ x, ‖S x‖ ≤ B := hSc.exists_bound_of_continuous hS.continuous
  obtain ⟨B, hB⟩ := hSb
  -- the integral equation
  have hfix : ∀ x, ∑' n, oSer μ ρ S n x = ode_W μ (fun y => ρ y * (∑' n, oSer μ ρ S n y) + S y) x := fun x => by
    have hb : ∀ n y, ‖ρ y * oSer μ ρ S n y‖ ≤ μ ^ 2 / 2 * (A 0 * (3 / 4) ^ n) := fun n y => by
      rw [norm_mul]
      exact mul_le_mul (hρb y) (hA' n y) (norm_nonneg _) (by positivity)
    have hi : ∀ n, IntegrableOn (fun t => oK μ t • (ρ (x - t • std 0) * oSer μ ρ S n (x - t • std 0)))
        (Set.Ioi 0) := fun n =>
      oW_integrand (h := fun y => ρ y * oSer μ ρ S n y) hμ (hρ.continuous.mul (hv n).continuous) (hb n) x
    have hn : Summable fun n => ∫ t in Set.Ioi (0:ℝ),
        ‖oK μ t • (ρ (x - t • std 0) * oSer μ ρ S n (x - t • std 0))‖ := by
      refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) (fun n => ?_)
        ((hgeo.mul_left (A 0)).mul_left (1 / μ ^ 2 * (μ ^ 2 / 2)))
      have h1 : ∫ t in Set.Ioi (0:ℝ), ‖oK μ t • (ρ (x - t • std 0) * oSer μ ρ S n (x - t • std 0))‖
          ≤ ∫ t in Set.Ioi (0:ℝ), oK μ t * (μ ^ 2 / 2 * (A 0 * (3 / 4) ^ n)) := by
        refine setIntegral_mono_on (hi n).norm ((oK_integrable hμ).mul_const _) measurableSet_Ioi fun t ht => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (oK_nonneg (le_of_lt ht))]
        exact mul_le_mul_of_nonneg_left (hb n _) (oK_nonneg (le_of_lt ht))
      rw [integral_mul_const, oK_integral hμ] at h1
      exact h1.trans (le_of_eq (by ring))
    have h2 := (hasSum_integral_of_summable_integral_norm hi hn).tsum_eq
    have h3 : ∀ t : ℝ, ∑' n, oK μ t • (ρ (x - t • std 0) * oSer μ ρ S n (x - t • std 0))
        = oK μ t • (ρ (x - t • std 0) * ∑' n, oSer μ ρ S n (x - t • std 0)) := fun t => by
      simp only [smul_eq_mul]
      rw [tsum_mul_left, tsum_mul_left]
    simp only [h3] at h2
    rw [(hsum x).tsum_eq_zero_add]
    have h4 : ∑' n, oSer μ ρ S (n + 1) x
        = ∫ t in Set.Ioi (0:ℝ), oK μ t • (ρ (x - t • std 0) * ∑' n, oSer μ ρ S n (x - t • std 0)) := h2
    have h5 : IntegrableOn (fun t => oK μ t • (ρ (x - t • std 0) * ∑' n, oSer μ ρ S n (x - t • std 0)))
        (Set.Ioi 0) := by
      have hc : HasCompactSupport (fun y => ρ y * ∑' n, oSer μ ρ S n y) := hρc.mul_right
      obtain ⟨B', hB'⟩ := hc.exists_bound_of_continuous (hρ.continuous.mul hu.continuous)
      exact oW_integrand (h := fun y => ρ y * ∑' n, oSer μ ρ S n y) hμ (hρ.continuous.mul hu.continuous) hB' x
    have h6 := oW_integrand hμ hS.continuous hB x
    have h7 := integral_add h5 h6
    rw [h4, add_comm]
    refine h7.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_)
    simp only [oK, smul_eq_mul]; ring
  refine ⟨fun x => ∑' n, oSer μ ρ S n x, hu, hfix, fun x => ?_, fun x hx => ?_, fun e he x => ?_⟩
  · -- the differential equation
    have h1 : ContDiff ℝ ∞ (fun y => ρ y * (∑' n, oSer μ ρ S n y) + S y) := (hρ.mul hu).add hS
    have h2 : HasCompactSupport (fun y => ρ y * (∑' n, oSer μ ρ S n y) + S y) :=
      HasCompactSupport.add (f := fun y => ρ y * (∑' n, oSer μ ρ S n y)) hρc.mul_right hSc
    have h3 := oW_ode hμ h1 (cs_bounds h1 h2) x
    have h4 : (fun x => ∑' n, oSer μ ρ S n x) = oW μ (fun y => ρ y * (∑' n, oSer μ ρ S n y) + S y) :=
      funext hfix
    rw [← h4] at h3
    exact h3
  · -- no source in the past
    have h1 : ∀ n x, (∀ t : ℝ, 0 ≤ t → S (x - t • std 0) = 0) → oSer μ ρ S n x = 0 := fun n => by
      induction n with
      | zero =>
        intro x hx
        show ∫ t in Set.Ioi (0:ℝ), oK μ t • S (x - t • std 0) = 0
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        rw [hx t (le_of_lt ht), smul_zero]
      | succ n ih =>
        intro x hx
        show ∫ t in Set.Ioi (0:ℝ), oK μ t • (ρ (x - t • std 0) * oSer μ ρ S n (x - t • std 0)) = 0
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        rw [ih (x - t • std 0) fun r hr => ?_, mul_zero, smul_zero]
        rw [sub_sub, ← add_smul]
        exact hx _ (add_nonneg (le_of_lt ht) hr)
    simp [h1 _ x hx]
  · -- the bound
    have h1 : ∀ n x, ‖oSer μ ρ S n x‖ ≤ e * (1 / 2) ^ n := fun n => by
      induction n with
      | zero =>
        intro x
        rw [pow_zero, mul_one]
        exact he x
      | succ n ih =>
        intro x
        have h2 : ∀ y, ‖ρ y * oSer μ ρ S n y‖ ≤ μ ^ 2 / 2 * (e * (1 / 2) ^ n) := fun y => by
          rw [norm_mul]
          exact mul_le_mul (hρb y) (ih y) (norm_nonneg _) (by positivity)
        refine (oW_bound (h := fun y => ρ y * oSer μ ρ S n y) hμ h2 x).trans (le_of_eq ?_)
        field_simp
        ring
    have h2 := tsum_of_norm_bounded (hasSum_geometric_two.mul_left e) fun n => h1 n x
    rw [Real.norm_eq_abs] at h2
    linarith

/-- The equation `∂_0² F = ρ F + σ` with compactly supported `ρ, σ`: a smooth solution that vanishes where the past has
no source. (`F = e^{μ x⁰} u`.) -/
theorem linOde_plain {ρ σ : Pt 4 → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hσ : ContDiff ℝ ∞ σ)
    (hσc : HasCompactSupport σ) : ∃ F : Pt 4 → ℝ, ContDiff ℝ ∞ F ∧
      (∀ x, pd std 0 (pd std 0 F) x = ρ x * F x + σ x) ∧
      ∀ x, (∀ t : ℝ, 0 ≤ t → σ (x - t • std 0) = 0) → F x = 0 := by
  obtain ⟨R, hR⟩ := hρc.exists_bound_of_continuous hρ.continuous
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  set μ : ℝ := 2 * R + 1 with hμd
  have hμ : 0 < μ := by positivity
  have hexp : ∀ c : ℝ, ContDiff ℝ ∞ fun x : Pt 4 => Real.exp (c * x 0) := fun c => by
    have : ContDiff ℝ ∞ fun x : Pt 4 => x 0 := by fun_prop
    exact (contDiff_const.mul this).exp
  obtain ⟨u, hu, -, hode, hzero, -⟩ := linOde ρ (fun x => Real.exp (-μ * x 0) * σ x) μ hρ hρc
    ((hexp _).mul hσ) hσc.mul_left hμ (fun x => by
      have := hR x
      rw [Real.norm_eq_abs] at this
      nlinarith)
  have hcd : ∀ x, HasFDerivAt (fun x : Pt 4 => Real.exp (μ * x 0))
      (Real.exp (μ * x 0) • (μ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0)) x := fun x => by
    have h1 : HasFDerivAt (fun x : Pt 4 => x 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x := hasFDerivAt_apply 0 x
    exact (h1.const_mul μ).exp
  have hpe : ∀ x, pd std 0 (fun x : Pt 4 => Real.exp (μ * x 0)) x = μ * Real.exp (μ * x 0) := fun x => by
    unfold pd; rw [(hcd x).fderiv]; simp [mul_comm]
  have hrule : ∀ φ : Pt 4 → ℝ, ContDiff ℝ ∞ φ → pd std 0 (fun x => Real.exp (μ * x 0) * φ x)
      = fun x => Real.exp (μ * x 0) * (pd std 0 φ x + μ * φ x) := fun φ hφ => funext fun x => by
    rw [pd_mul std (hcd x).differentiableAt (hφ.differentiable (by simp) x), hpe]; ring
  have hs1 : ContDiff ℝ ∞ (pd std 0 u) :=
    contDiffOn_univ.1 (contDiffOn_pd std isOpen_univ hu.contDiffOn 0)
  refine ⟨fun x => Real.exp (μ * x 0) * u x, (hexp μ).mul hu, fun x => ?_, fun x hx => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun x => pd std 0 u x + μ * u x := hs1.add (contDiff_const.mul hu)
    rw [hrule u hu, hrule _ h1]
    beta_reduce
    rw [pd_add std (hs1.differentiable (by simp) x)
      ((hu.differentiable (by simp) x).const_mul μ), pd_const_mul std μ (hu.differentiable (by simp) x)]
    have h2 := hode x
    have h3 : Real.exp (μ * x 0) * Real.exp (-μ * x 0) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (μ * x 0) * (pd std 0 (pd std 0 u) x + μ * pd std 0 u x + μ * (pd std 0 u x + μ * u x))
        = Real.exp (μ * x 0) * (pd std 0 (pd std 0 u) x + 2 * μ * pd std 0 u x + μ ^ 2 * u x) := by ring
      _ = ρ x * (Real.exp (μ * x 0) * u x) + Real.exp (μ * x 0) * Real.exp (-μ * x 0) * σ x := by rw [h2]; ring
      _ = ρ x * (Real.exp (μ * x 0) * u x) + σ x := by rw [h3, one_mul]
  · show Real.exp (μ * x 0) * u x = 0
    rw [hzero x fun t ht => by rw [hx t ht, mul_zero], mul_zero]

end Exact
end Flexibility
