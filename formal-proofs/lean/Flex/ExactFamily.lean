import Flex.ExactSanity

/-!
# The same pressure, energy density and particle density: a continuum of radiation solutions

`radiation_same_values`: fix `0 < y < 1`, `T' > 0` and `η`. There is a number `c₁ > y³` (in the proof `c₁ = (y/2)√(3 + y⁴)`), and
for every `c` in the interval `y³ < c < c₁` there is an exact radiation solution on `0 < x⁰ < T'` within `η` of the radiation universe in `C¹`, with pressure `y⁴ p₀`, energy
density `3y⁴ p₀` and particle density `(y⁴ p₀)^{3/4}`, the same for all `c`. For different `c` the metrics are different.

Proof of the difference. The particle current of the solution is, in the sense of distributions, `c p₀^{3/4} u₀ + ∂B` with
bounded `B`. If two of the metrics were equal, the velocities would be equal (same time cone), and so the currents. Then
the constant `(c - c') κ` would be the divergence of a bounded field in the three directions `x¹, x², x³`. A test function
that is stretched by `1/r` in these directions shows that such a constant is zero (`strip_const`).
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Exact

/-- The strip `0 < x⁰ < T'`. -/
def strip (T' : ℝ) : Set (Pt 4) := {x | 0 < x 0 ∧ x 0 < T'}

lemma strip_open (T' : ℝ) : IsOpen (strip T') :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter (isOpen_lt (continuous_apply 0) continuous_const)

/-! ## 1. Stretched test functions -/

/-- The factors `(1, r, r, r)`. -/
def fac (r : ℝ) (i : Fin 4) : ℝ := if i = 0 then 1 else r

lemma fac_ne {r : ℝ} (hr : 0 < r) (i : Fin 4) : fac r i ≠ 0 := by
  unfold fac; split_ifs <;> simp [hr.ne']

/-- `x ↦ (x⁰, r x¹, r x², r x³)`. -/
def stretch (r : ℝ) : Pt 4 →L[ℝ] Pt 4 := ContinuousLinearMap.pi fun i => fac r i • ContinuousLinearMap.proj i

lemma stretch_apply (r : ℝ) (x : Pt 4) (i : Fin 4) : stretch r x i = fac r i * x i := rfl

lemma stretch_std (r : ℝ) (b : Fin 4) : stretch r (std b) = fac r b • std b := by
  ext i
  rw [stretch_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = b
  · rw [h]
  · simp [std, h]

lemma stretch_homeo {r : ℝ} (hr : 0 < r) : ∃ e : Pt 4 ≃ₜ Pt 4, ⇑e = stretch r :=
  ⟨Homeomorph.piCongrRight fun i => Homeomorph.mulLeft₀ (fac r i) (fac_ne hr i), rfl⟩

/-- The integral of a stretched function: one factor for all functions. -/
lemma stretch_integral {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧ ∀ f : Pt 4 → ℝ, Continuous f →
    ∫ x, f (stretch r x) = K * ∫ x, f x := by
  have hdet : (Matrix.diagonal (fac r)).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => fac_ne hr i
  refine ⟨|(Matrix.diagonal (fac r)).det⁻¹|, abs_pos.2 (inv_ne_zero hdet), fun f hf => ?_⟩
  have h1 := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
  have h2 : ⇑(Matrix.toLin' (Matrix.diagonal (fac r))) = stretch r := by
    funext x i
    rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal, stretch_apply]
  rw [h2] at h1
  rw [← integral_map (φ := stretch r) (stretch r).continuous.aemeasurable hf.aestronglyMeasurable, h1,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

lemma stretch_test {T' r : ℝ} (hr : 0 < r) {φ : Pt 4 → ℝ} (hφ : IsTest (strip T') φ) :
    IsTest (strip T') fun x => φ (stretch r x) := by
  obtain ⟨h1, h2, h3⟩ := hφ
  obtain ⟨e, he⟩ := stretch_homeo hr
  refine ⟨h1.comp (stretch r).contDiff, ?_, ?_⟩
  · have := h2.comp_homeomorph e
    rwa [he] at this
  · refine (tsupport_comp_subset_preimage φ (stretch r).continuous).trans fun x hx => ?_
    have h4 := h3 hx
    simpa [strip, stretch_apply, fac] using h4

lemma stretch_pd {φ : Pt 4 → ℝ} (h1 : ContDiff ℝ ∞ φ) (r : ℝ) (b : Fin 4) (x : Pt 4) :
    pd std b (fun x => φ (stretch r x)) x = fac r b * pd std b φ (stretch r x) := by
  have h2 : HasFDerivAt (fun x => φ (stretch r x)) ((fderiv ℝ φ (stretch r x)).comp (stretch r)) x :=
    ((h1.differentiable (by simp)) _).hasFDerivAt.comp x (stretch r).hasFDerivAt
  rw [pd, h2.fderiv, ContinuousLinearMap.comp_apply, stretch_std, map_smul, smul_eq_mul]; rfl

/-- **A constant is not the divergence of a bounded field in the directions `x¹, x², x³`.** -/
theorem strip_const {T' : ℝ} (hT : 0 < T') {D C : ℝ} {E : Fin 4 → Pt 4 → ℝ} (hE0 : ∀ x, E 0 x = 0)
    (hE : ∀ b, ∀ x ∈ strip T', |E b x| ≤ C)
    (h : ∀ φ, IsTest (strip T') φ → D * ∫ x, φ x = -∫ x, ∑ b, E b x * pd std b φ x) : D = 0 := by
  set x₀ : Pt 4 := fun _ => T' / 2 with hx₀
  have hx₀s : x₀ ∈ strip T' := ⟨half_pos hT, half_lt_self hT⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (hE 0 x₀ hx₀s)
  obtain ⟨φ, φ1, φ2, φ3, φ4, W, -, hW, φ5⟩ := exists_cutoff isCompact_singleton (strip_open T')
    (Set.singleton_subset_iff.2 hx₀s)
  have hφ : IsTest (strip T') φ := ⟨φ1, φ3, φ4⟩
  have hI : 0 < ∫ x, φ x := φ1.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x₀) φ3
    (fun x => (φ2 x).1) (by rw [φ5 x₀ (hW rfl)]; norm_num)
  have hSc : Continuous fun x => ∑ b, |pd std b φ x| := continuous_finsetSum _ fun b _ => (O_test std φ1 φ3 b).1.abs
  set S := ∫ x, ∑ b, |pd std b φ x| with hS
  have hS0 : 0 ≤ S := integral_nonneg fun x => Finset.sum_nonneg fun b _ => abs_nonneg _
  -- the estimate for every `r`
  have key : ∀ r : ℝ, 0 < r → |D| * ∫ x, φ x ≤ r * (C * S) := fun r hr => by
    obtain ⟨K, hK, hKf⟩ := stretch_integral hr
    have ht := stretch_test hr hφ
    have h1 := h _ ht
    have h2 : Integrable fun x => r * C * ∑ b, |pd std b φ (stretch r x)| := by
      obtain ⟨e, he⟩ := stretch_homeo hr
      have h3 : HasCompactSupport fun x => ∑ b, |pd std b φ x| :=
        HasCompactSupport.intro φ3 fun x hx => Finset.sum_eq_zero fun b _ => by
          rw [pd_eq_zero_of_notMem std hx, abs_zero]
      have h4 := h3.comp_homeomorph e
      rw [he] at h4
      exact ((hSc.comp (stretch r).continuous).integrable_of_hasCompactSupport h4).const_mul _
    have h5 : |∫ x, ∑ b, E b x * pd std b (fun y => φ (stretch r y)) x|
        ≤ ∫ x, r * C * ∑ b, |pd std b φ (stretch r x)| := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le h2 (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      by_cases hb : b = 0
      · rw [hb, hE0, zero_mul, abs_zero]; positivity
      · by_cases hx : x ∈ tsupport fun y => φ (stretch r y)
        · rw [stretch_pd φ1, abs_mul, abs_mul]
          have h6 : |fac r b| = r := by rw [fac, ite_eq_right hb, abs_of_pos hr]
          rw [h6]
          calc |E b x| * (r * |pd std b φ (stretch r x)|) ≤ C * (r * |pd std b φ (stretch r x)|) :=
                mul_le_mul_of_nonneg_right (hE b x (ht.2.2 hx)) (by positivity)
            _ = _ := by ring
        · rw [pd_eq_zero_of_notMem std hx, mul_zero, abs_zero]; positivity
    rw [hKf φ φ1.continuous] at h1
    rw [integral_const_mul, hKf _ hSc, ← hS] at h5
    have h7 : |D| * (K * ∫ x, φ x) ≤ r * C * (K * S) := by
      rw [← abs_of_pos (mul_pos hK hI), ← abs_mul, h1, abs_neg]; exact h5
    have h8 : K * (|D| * ∫ x, φ x) ≤ K * (r * (C * S)) := by linarith
    exact le_of_mul_le_mul_left h8 hK
  by_contra hD
  have h1 : 0 < |D| * ∫ x, φ x := mul_pos (abs_pos.2 hD) hI
  have h2 : 0 ≤ C * S := mul_nonneg hC hS0
  have h3 := key ((|D| * ∫ x, φ x) / (C * S + 1) / 2) (by positivity)
  have h4 : (|D| * ∫ x, φ x) / (C * S + 1) / 2 * (C * S) ≤ (|D| * ∫ x, φ x) / 2 := by
    rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-! ## 2. Equal metrics have equal currents -/

/-- The velocity is determined by the fluid tensor and the direction of time. -/
theorem velocity_unique {g : Mat4} {u u' J : Vec4} (h : dyad u = dyad u') (h1 : ip g u J < 0) (h2 : ip g u' J < 0) :
    u = u' := by
  have h3 : (ip g u J) • u = (ip g u' J) • u' := by
    have := congrArg (fun A : Mat4 => A *ᵥ (g *ᵥ J)) h
    rw [dyad_mulVec, dyad_mulVec] at this
    exact this
  have h4 : ip g u J * ip g u J = ip g u' J * ip g u' J := by
    have := congrArg (fun v => ip g v J) h3
    simpa only [ip_smul_left] using this
  have h5 : ip g u J = ip g u' J := by
    rcases mul_self_eq_mul_self_iff.1 h4 with h6 | h6
    · exact h6
    · linarith
  rw [h5] at h3
  exact smul_right_injective _ h2.ne h3

/-- **The family.** The interval `y³ < c < c₁` is not empty; in the proof `c₁ = (y/2)√(3 + y⁴)`, which is larger than `y³` for
`0 < y < 1`. -/
theorem radiation_same_values {y T' : ℝ} (hy : 0 < y) (hy1 : y < 1) (hT : 0 < T') (η : Pt 4 → ℝ)
    (hη : ContinuousOn η {x | 0 < x 0}) (hη0 : ∀ x : Pt 4, 0 < x 0 → 0 < η x) :
    ∃ (c₁ : ℝ) (g : ℝ → Pt 4 → Mat4) (u : ℝ → Pt 4 → Vec4) (B : ℝ → Pt 4 → Mat4), y ^ 3 < c₁ ∧
      (∀ c, y ^ 3 < c → c < c₁ → ExactConclusion (strip T') (fun x => y ^ 4 * radP x)
        (fun x => 4 * (y ^ 4 * radP x)) (fun x => y ^ 3 * radP x ^ (3 / 4 : ℝ)) radG
        (fun x => (c * radP x ^ (3 / 4 : ℝ)) • radU x) η (g c) (u c) (B c)) ∧
      ∀ c c', y ^ 3 < c → c < c₁ → y ^ 3 < c' → c' < c₁ → c ≠ c' → ∃ x ∈ strip T', g c x ≠ g c' x := by
  have hy4 : y ^ 4 < 1 := pow_lt_one₀ hy.le hy1 (by norm_num)
  have hsq : 4 * (y / 2 * √(3 + y ^ 4)) ^ 2 = y ^ 2 * (3 + y ^ 4) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hc₁ : 0 < y / 2 * √(3 + y ^ 4) := by positivity
  have hS : ∀ c, y ^ 3 < c → c < y / 2 * √(3 + y ^ 4) → 4 * c ^ 2 < y ^ 2 * (3 + y ^ 4) := fun c h1 h2 => by
    have h3 : c ^ 2 < (y / 2 * √(3 + y ^ 4)) ^ 2 := pow_lt_pow_left₀ h2 ((pow_pos hy 3).trans h1).le (by norm_num)
    linarith
  set η₁ : Pt 4 → ℝ := fun x => min (η x) 1 with hη₁
  have hη₁c : ContinuousOn η₁ {x | 0 < x 0} := hη.inf continuousOn_const
  have hη₁0 : ∀ x : Pt 4, 0 < x 0 → 0 < η₁ x := fun x hx => lt_min (hη0 x hx) one_pos
  have h : ∀ c : ℝ, ∃ (g : Pt 4 → Mat4) (u : Pt 4 → Vec4) (B : Pt 4 → Mat4), y ^ 3 < c → c < y / 2 * √(3 + y ^ 4) →
      ExactConclusion (strip T') (fun x => y ^ 4 * radP x) (fun x => 4 * (y ^ 4 * radP x))
        (fun x => y ^ 3 * radP x ^ (3 / 4 : ℝ)) radG (fun x => (c * radP x ^ (3 / 4 : ℝ)) • radU x) η₁ g u B ∧
      SameCone (strip T') radG (fun x => (c * radP x ^ (3 / 4 : ℝ)) • radU x) g u := fun c => by
    by_cases hc : y ^ 3 < c ∧ c < y / 2 * √(3 + y ^ 4)
    · obtain ⟨g, u, B, H, Hc⟩ := exactSolutions_oriented (Ω := {x : Pt 4 | 0 < x 0}) (T := T' + 1) (T' := T')
        P1.rΩ_open (fun x hx s hs' _ => by
          show 0 < (x + s • std 0) 0
          rw [flow_zero]; exact add_pos_of_pos_of_nonneg hx hs') (by linarith)
        (radiationStart y c hy hy1 hc.1 (hS c hc.1 hc.2)) hη₁c hη₁0
      exact ⟨g, u, B, fun _ _ => ⟨H, Hc⟩⟩
    · exact ⟨0, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose g u B H using h
  refine ⟨y / 2 * √(3 + y ^ 4), g, u, B, ?_, fun c h1 h2 => (H c h1 h2).1.mono fun x _ => min_le_left _ _,
    fun c c' h1 h2 h1' h2' hne => ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 2 hc₁.le ?_
    nlinarith [pow_pos hy 2]
  by_contra hcon
  push Not at hcon
  obtain ⟨H1, C1⟩ := H c h1 h2
  obtain ⟨H2, C2⟩ := H c' h1' h2'
  have hO := strip_open T'
  have hρ : ∀ x ∈ strip T', 0 < radP x ^ (3 / 4 : ℝ) := fun x hx => Real.rpow_pos_of_pos (P1.radP_pos hx.1) _
  have hc0 : 0 < c := (pow_pos hy 3).trans h1
  have hc0' : 0 < c' := (pow_pos hy 3).trans h1'
  -- equal velocities
  have hu : ∀ x ∈ strip T', u c x = u c' x := fun x hx => by
    have e1 := H1.energy_eq hx
    rw [Audit2.energy_congr' std (eventually_of_mem (hO.mem_nhds hx) hcon), H2.energy_eq hx, fluid, fluid, ← hcon x hx,
      add_left_inj] at e1
    have hw : (4 * (y ^ 4 * radP x) : ℝ) ≠ 0 := by have := P1.radP_pos hx.1; positivity
    have e2 : dyad (u c x) = dyad (u c' x) := (smul_right_injective _ hw e1).symm
    have e3 := (C1 x hx).2.1
    have e4 := (C2 x hx).2.1
    rw [ip_smul_right] at e3 e4
    have e5 : ip (g c x) (u c x) (radU x) < 0 := (pos_iff_neg_of_mul_neg e3).1 (mul_pos hc0 (hρ x hx))
    have e6 : ip (g c' x) (u c' x) (radU x) < 0 := (pos_iff_neg_of_mul_neg e4).1 (mul_pos hc0' (hρ x hx))
    exact velocity_unique e2 e5 (by rw [hcon x hx]; exact e6)
  set κ : ℝ := ((72 * Real.pi)⁻¹) ^ (3 / 4 : ℝ) with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos (by have := Real.pi_pos; positivity) _
  have hΩsub : ∀ c, y ^ 3 < c → c < y / 2 * √(3 + y ^ 4) → ExactSub (strip T') (fun x => y ^ 4 * radP x)
      (fun x => 4 * (y ^ 4 * radP x)) (fun x => y ^ 3 * radP x ^ (3 / 4 : ℝ)) radG
      (fun x => (c * radP x ^ (3 / 4 : ℝ)) • radU x) := fun c h1 h2 =>
    (radiationStart y c hy hy1 h1 (hS c h1 h2)).mono fun x hx => hx.1
  have hD : (c' - c) * κ = 0 := by
    refine strip_const hT (C := 2) (E := fun b x => B c x 0 b - B c' x 0 b) (fun x => ?_) (fun b x hx => ?_)
      fun φ hφ => ?_
    · have e1 := H1.potential_antisymm x 0 0
      have e2 := H2.potential_antisymm x 0 0
      show B c x 0 0 - B c' x 0 0 = 0
      linarith
    · have e1 := (H1.potential_small x hx 0 b).trans (min_le_right _ _)
      have e2 := (H2.potential_small x hx 0 b).trans (min_le_right _ _)
      exact (abs_sub _ _).trans (by linarith)
    · obtain ⟨-, i1, i2⟩ := H1.integrable hO (hΩsub c h1 h2) hφ
      obtain ⟨-, i3, i4⟩ := H2.integrable hO (hΩsub c' h1' h2') hφ
      have p1 := H1.potential_eq φ hφ 0
      have p2 := H2.potential_eq φ hφ 0
      have p3 : ∫ x, (c' - c) * κ * φ x = -(∫ x, ∑ b, B c x 0 b * pd std b φ x) - -∫ x, ∑ b, B c' x 0 b * pd std b φ x := by
        rw [← p1, ← p2, ← integral_sub (i1 0) (i3 0)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        beta_reduce
        by_cases hx : x ∈ tsupport φ
        · have hxs := hφ.2.2 hx
          have e1 : dens (g c) (fun y' => (y ^ 3 * radP y' ^ (3 / 4 : ℝ)) • u c y') x 0
              = dens (g c') (fun y' => (y ^ 3 * radP y' ^ (3 / 4 : ℝ)) • u c' y') x 0 := by
            simp only [dens, hcon x hxs, hu x hxs]
          have e2 := P1.rad_dens hxs.1 c 0
          have e3 := P1.rad_dens hxs.1 c' 0
          simp only [Matrix.cons_val_zero, ← hκ] at e2 e3
          rw [e1, e2, e3]; ring
        · rw [image_eq_zero_of_notMem_tsupport hx]; simp
      rw [integral_const_mul] at p3
      rw [p3, neg_sub_neg, ← neg_sub, ← integral_sub (i2 0) (i4 0)]
      congr 2
      funext x
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
  rcases mul_eq_zero.1 hD with h3 | h3
  · exact hne (sub_eq_zero.1 h3).symm
  · exact hκ0.ne' h3

end Exact
end Flexibility
