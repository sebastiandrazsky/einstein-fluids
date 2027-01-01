import Flex.Point

/-!
# Gases: the algebra at one shock

A gas is given by its pressure `p` and its entropy per particle `s` as functions of `(ε, n)`, energy density and particle
density, with the first law `n θ ds = dε - (w/n) dn`, `w = ε + p`, temperature `θ > 0`.

1. `exists_isentrope`: near a state with `c_s² ≠ 1/3` the states with the same entropy form a law in the sense of
   `Law`: the trace `t = 3p - ε` is a variable on the isentrope.
2. `CondW`: condition (W) for a state `z` behind a shock and a state `z'` with the entropy `s_*`.
3. `strictAt_of_condW`: the energy tensor and the current of the state `z` are those of a strict subsolution for the
   isentrope through `z'`.
4. `exists_condW`: **Lemma 3.6 of paper 2**. If `∂p/∂ε|_n` lies strictly between `1/3` and `2/3 - c_s²`, (W) holds however weak
   the shock is. `Ideal`: for the ideal gas this means `4/3 < Γ < 5/3`, `c_s² < 5/3 - Γ`.
-/

open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Shock

/-- **A gas**: an open set `D` of states `(ε, n)`, the pressure `p` and the entropy per particle `s`, smooth on `D`,
with `n > 0`, `ε + p > 0`, positive temperature `1/θ = n ∂s/∂ε`, and the first law `∂s/∂n = -(ε+p)/n ∂s/∂ε`. -/
structure Gas where
  D : Set (ℝ × ℝ)
  isOpen_D : IsOpen D
  p : ℝ × ℝ → ℝ
  s : ℝ × ℝ → ℝ
  smooth_p : ContDiffOn ℝ ∞ p D
  smooth_s : ContDiffOn ℝ ∞ s D
  n_pos : ∀ z ∈ D, 0 < z.2
  w_pos : ∀ z ∈ D, 0 < z.1 + p z
  temp_pos : ∀ z ∈ D, 0 < fderiv ℝ s z (1, 0)
  first_law : ∀ z ∈ D, fderiv ℝ s z (0, 1) = -((z.1 + p z) / z.2) * fderiv ℝ s z (1, 0)

namespace Gas
variable (G : Gas)

/-- `∂p/∂ε` at constant `n`. -/
def pε (z : ℝ × ℝ) : ℝ := fderiv ℝ G.p z (1, 0)

/-- The square of the sound speed, `∂p/∂ε` at constant entropy: `∂p/∂ε|_n + (n/w) ∂p/∂n|_ε`. -/
def cs2 (z : ℝ × ℝ) : ℝ := G.pε z + z.2 / (z.1 + G.p z) * fderiv ℝ G.p z (0, 1)

/-- The law `L` is the isentrope `s = s₁` of the gas. -/
def IsIsentrope (s₁ : ℝ) (L : Law) : Prop :=
  ∀ t ∈ L.I, (L.ε t, L.n t) ∈ G.D ∧ G.p (L.ε t, L.n t) = L.p t ∧ G.s (L.ε t, L.n t) = s₁

/-- Trace and entropy as functions of the state. -/
def Φ (z : ℝ × ℝ) : ℝ × ℝ := (3 * G.p z - z.1, G.s z)

variable {G}

lemma smoothAt_p {z : ℝ × ℝ} (hz : z ∈ G.D) : ContDiffAt ℝ ∞ G.p z := G.smooth_p.contDiffAt (G.isOpen_D.mem_nhds hz)
lemma smoothAt_s {z : ℝ × ℝ} (hz : z ∈ G.D) : ContDiffAt ℝ ∞ G.s z := G.smooth_s.contDiffAt (G.isOpen_D.mem_nhds hz)

lemma fderiv_pair (A : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) : A v = v.1 * A (1, 0) + v.2 * A (0, 1) := by
  have h : v = v.1 • ((1:ℝ), (0:ℝ)) + v.2 • ((0:ℝ), (1:ℝ)) := by ext <;> simp
  conv_lhs => rw [h]
  rw [map_add, map_smul, map_smul]; rfl

/-- `∂p/∂n = (w/n)(c_s² - ∂p/∂ε)`. -/
lemma p_n {z : ℝ × ℝ} (hz : z ∈ G.D) :
    fderiv ℝ G.p z (0, 1) = (z.1 + G.p z) / z.2 * (G.cs2 z - G.pε z) := by
  have h1 := (G.w_pos z hz).ne'
  have h2 := (G.n_pos z hz).ne'
  unfold cs2; field_simp; ring

lemma ds {z : ℝ × ℝ} (hz : z ∈ G.D) (v : ℝ × ℝ) :
    fderiv ℝ G.s z v = (v.1 - (z.1 + G.p z) / z.2 * v.2) * fderiv ℝ G.s z (1, 0) := by
  rw [fderiv_pair, G.first_law z hz]; ring

lemma dp {z : ℝ × ℝ} (hz : z ∈ G.D) (v : ℝ × ℝ) :
    fderiv ℝ G.p z v = v.1 * G.pε z + v.2 * ((z.1 + G.p z) / z.2 * (G.cs2 z - G.pε z)) := by
  rw [fderiv_pair, p_n hz]; rfl

lemma continuousOn_cs2 : ContinuousOn G.cs2 G.D := by
  have h1 : ContinuousOn (fderiv ℝ G.p) G.D := G.smooth_p.continuousOn_fderiv_of_isOpen G.isOpen_D (by simp)
  have h2 : ∀ v, ContinuousOn (fun z => fderiv ℝ G.p z v) G.D := fun v => h1.clm_apply continuousOn_const
  refine (h2 _).add (ContinuousOn.mul (ContinuousOn.div continuousOn_snd
    (continuousOn_fst.add G.smooth_p.continuousOn) fun z hz => (G.w_pos z hz).ne') (h2 _))

lemma Φ_contDiffAt {z : ℝ × ℝ} (hz : z ∈ G.D) : ContDiffAt ℝ ∞ G.Φ z :=
  ((contDiffAt_const.mul (smoothAt_p hz)).sub contDiffAt_fst).prodMk (smoothAt_s hz)

/-- `d(trace), ds` in the direction `v`. -/
lemma Φ_hasFDerivAt {z : ℝ × ℝ} (hz : z ∈ G.D) :
    ∃ A : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt G.Φ A z ∧
      ∀ v, A v = (3 * fderiv ℝ G.p z v - v.1, fderiv ℝ G.s z v) := by
  have h1 := ((smoothAt_p hz).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((smoothAt_s hz).differentiableAt (by simp)).hasFDerivAt
  exact ⟨_, ((h1.const_mul 3).sub hasFDerivAt_fst).prodMk h2, fun v => by simp⟩

/-- The derivative of `Φ` is invertible where `c_s² ≠ 1/3`: compare formula (3.11) of paper 2. -/
lemma Φ_equiv {z : ℝ × ℝ} (hz : z ∈ G.D) (hc : G.cs2 z ≠ 1 / 3) :
    ∃ E : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), HasFDerivAt G.Φ (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) z := by
  obtain ⟨A, hA, hAv⟩ := Φ_hasFDerivAt hz
  have hw := G.w_pos z hz
  have hn := G.n_pos z hz
  have hT := G.temp_pos z hz
  have hinj : Function.Injective A.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : A v = 0 := hv
    rw [hAv, Prod.mk_eq_zero, ds hz, dp hz] at h1
    obtain ⟨h1, h2⟩ := h1
    have h3 : v.1 = (z.1 + G.p z) / z.2 * v.2 := by
      have := (mul_eq_zero.1 h2).resolve_right hT.ne'; linarith
    have h4 : (z.1 + G.p z) / z.2 * (3 * G.cs2 z - 1) * v.2 = 0 := by
      rw [h3] at h1; linear_combination h1
    have h5 : (z.1 + G.p z) / z.2 ≠ 0 := (div_pos hw hn).ne'
    have h6 : 3 * G.cs2 z - 1 ≠ 0 := fun h => hc (by linarith)
    have h7 : v.2 = 0 := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero h5 h6)
    ext
    · rw [h3, h7]; simp
    · exact h7
  refine ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv, ?_⟩
  have : ((LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv : ℝ × ℝ →L[ℝ] ℝ × ℝ) = A := by
    ext <;> rfl
  rw [this]; exact hA

/-- Trace and entropy are coordinates on the states near `z`. -/
theorem exists_chart {z : ℝ × ℝ} (hz : z ∈ G.D) (hc : G.cs2 z ≠ 1 / 3) :
    ∃ (Ψ : ℝ × ℝ → ℝ × ℝ) (V : Set (ℝ × ℝ)), IsOpen V ∧ G.Φ z ∈ V ∧ Ψ (G.Φ z) = z ∧ ContDiffOn ℝ ∞ Ψ V ∧
      ∀ y ∈ V, Ψ y ∈ G.D ∧ G.cs2 (Ψ y) ≠ 1 / 3 ∧ G.Φ (Ψ y) = y := by
  obtain ⟨E, hE⟩ := Φ_equiv hz hc
  let e := (Φ_contDiffAt hz).toOpenPartialHomeomorph G.Φ hE (by simp)
  have he : ∀ y, e y = G.Φ y := fun y => rfl
  have hzs : z ∈ e.source := (Φ_contDiffAt hz).mem_toOpenPartialHomeomorph_source hE (by simp)
  have hD' : IsOpen {z | z ∈ G.D ∧ G.cs2 z ≠ 1 / 3} :=
    G.continuousOn_cs2.isOpen_inter_preimage G.isOpen_D isOpen_ne
  refine ⟨e.symm, e.target ∩ e.symm ⁻¹' {z | z ∈ G.D ∧ G.cs2 z ≠ 1 / 3}, e.isOpen_inter_preimage_symm hD',
    ⟨e.map_source hzs, ?_⟩, e.left_inv hzs, fun y hy => ?_, fun y hy => ⟨hy.2.1, hy.2.2, e.right_inv hy.1⟩⟩
  · have h1 : e.symm (e z) = z := e.left_inv hzs
    show e.symm (e z) ∈ {z | z ∈ G.D ∧ G.cs2 z ≠ 1 / 3}
    rw [h1]; exact ⟨hz, hc⟩
  · obtain ⟨E', hE'⟩ := Φ_equiv hy.2.1 hy.2.2
    exact (e.contDiffAt_symm hy.1 hE' (Φ_contDiffAt hy.2.1)).contDiffWithinAt

/-- **The isentrope through a state with `c_s² ≠ 1/3` is a law**, in the variable `t = 3p - ε`. -/
theorem exists_isentrope {z : ℝ × ℝ} (hz : z ∈ G.D) (hc : G.cs2 z ≠ 1 / 3) :
    ∃ L : Law, G.IsIsentrope (G.s z) L ∧ 3 * G.p z - z.1 ∈ L.I ∧ L.ε (3 * G.p z - z.1) = z.1 ∧
      L.p (3 * G.p z - z.1) = G.p z ∧ L.n (3 * G.p z - z.1) = z.2 := by
  obtain ⟨Ψ, V, hV, hzV, hΨz, hΨ, h⟩ := exists_chart hz hc
  set t₀ := 3 * G.p z - z.1 with ht₀
  have hcu : Continuous fun t : ℝ => (t, G.s z) := by fun_prop
  have h1 : (fun t : ℝ => (t, G.s z)) ⁻¹' V ∈ 𝓝 t₀ := (hV.preimage hcu).mem_nhds hzV
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 h1
  have hm : ∀ t ∈ Metric.ball t₀ r, (t, G.s z) ∈ V := fun t ht => hrV ht
  have hc1 : ContDiffOn ℝ ∞ (fun t : ℝ => Ψ (t, G.s z)) (Metric.ball t₀ r) :=
    hΨ.comp (contDiff_id.prodMk contDiff_const).contDiffOn hm
  have hΦ : ∀ t ∈ Metric.ball t₀ r, 3 * G.p (Ψ (t, G.s z)) - (Ψ (t, G.s z)).1 = t ∧ G.s (Ψ (t, G.s z)) = G.s z :=
    fun t ht => by
      have := (h _ (hm t ht)).2.2
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  refine ⟨{ I := Metric.ball t₀ r, isOpen_I := Metric.isOpen_ball
            interval_I := by rw [Real.ball_eq_Ioo]; exact Set.ordConnected_Ioo
            ε := fun t => (Ψ (t, G.s z)).1, p := fun t => G.p (Ψ (t, G.s z)), n := fun t => (Ψ (t, G.s z)).2
            smooth_ε := contDiff_fst.comp_contDiffOn hc1
            smooth_p := G.smooth_p.comp hc1 fun t ht => (h _ (hm t ht)).1
            smooth_n := contDiff_snd.comp_contDiffOn hc1
            trace_eq := fun t ht => (hΦ t ht).1
            w_pos' := fun t ht => G.w_pos _ (h _ (hm t ht)).1
            n_pos := fun t ht => G.n_pos _ (h _ (hm t ht)).1 }, ?_, Metric.mem_ball_self hr, ?_, ?_, ?_⟩
  · exact fun t ht => ⟨(h _ (hm t ht)).1, rfl, (hΦ t ht).2⟩
  · exact congrArg Prod.fst hΨz
  · exact congrArg G.p hΨz
  · exact congrArg Prod.snd hΨz

/-! ## Condition (W) -/

/-- **Condition (W)** (Definition 3.5 of paper 2) for the state `z = (ε, n)` behind a shock and the state `z' = (ε', n')` of the entropy `s₁`:
`c_s'² ≠ 1/3`, `ε' - 3p' = ε - 3p`, `p' < p`, `n' < n`, `(ε + p') n'² > (ε' + p') n²`. -/
structure CondW (G : Gas) (z : ℝ × ℝ) (s₁ : ℝ) (z' : ℝ × ℝ) : Prop where
  mem : z' ∈ G.D
  entropy : G.s z' = s₁
  sound : G.cs2 z' ≠ 1 / 3
  trace : z'.1 - 3 * G.p z' = z.1 - 3 * G.p z
  p_lt : G.p z' < G.p z
  n_lt : z'.2 < z.2
  ineq : (z'.1 + G.p z') * z.2 ^ 2 < (z.1 + G.p z') * z'.2 ^ 2

lemma CondW.ε_lt {z z' : ℝ × ℝ} {s₁ : ℝ} (h : CondW G z s₁ z') : z'.1 < z.1 := by
  have := h.trace; have := h.p_lt; linarith

/-- A function with a positive derivative at `0` is larger than its value at `0` for small positive arguments. -/
lemma eventually_gt_of_deriv_pos {f : ℝ → ℝ} {f' : ℝ} (h : HasDerivAt f f' 0) (hf : 0 < f') :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), f 0 < f τ := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).eventually (lt_mem_nhds hf)
  have h2 : ∀ᶠ τ in 𝓝[>] (0:ℝ), 0 < slope f 0 τ :=
    h1.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  filter_upwards [h2, self_mem_nhdsWithin] with τ h3 h4
  have h5 : (0:ℝ) < τ := h4
  rw [slope_def_field, sub_zero] at h3
  have := (div_pos_iff_of_pos_right h5).1 h3
  linarith

/-- **Lemma 3.6 of paper 2.** If at the state `z` behind the shock `∂p/∂ε|_n` lies strictly between `1/3` and `2/3 - c_s²`, then
for every `s_a < s(z)` there are an entropy `s_*` with `s_a < s_* < s(z)` and a state `z'` with (W). -/
theorem exists_condW {z : ℝ × ℝ} (hz : z ∈ G.D)
    (h : (1 / 3 < G.pε z ∧ G.pε z < 2 / 3 - G.cs2 z) ∨ (2 / 3 - G.cs2 z < G.pε z ∧ G.pε z < 1 / 3)) {sₐ : ℝ}
    (hs : sₐ < G.s z) : ∃ s₁ z', sₐ < s₁ ∧ s₁ < G.s z ∧ CondW G z s₁ z' := by
  have hc : G.cs2 z ≠ 1 / 3 := fun h' => by rw [h'] at h; rcases h with h | h <;> linarith [h.1, h.2]
  obtain ⟨Ψ, V, hV, hzV, hΨz, hΨ, hV'⟩ := exists_chart hz hc
  have hw := G.w_pos z hz
  have hn := G.n_pos z hz
  have hT := G.temp_pos z hz
  set t₀ := 3 * G.p z - z.1 with ht₀
  -- the curve of states with the same trace and the entropy `s(z) - τ`
  set γ : ℝ → ℝ × ℝ := fun τ => Ψ (t₀, G.s z - τ) with hγ
  have hγ0 : γ 0 = z := by simp only [hγ, sub_zero]; exact hΨz
  have hcu : HasDerivAt (fun τ : ℝ => (t₀, G.s z - τ)) ((0:ℝ), (-1:ℝ)) 0 := by
    have h1 := (hasDerivAt_id (0:ℝ)).const_sub (G.s z)
    exact (hasDerivAt_const (0:ℝ) t₀).prodMk h1
  have hzV' : (t₀, G.s z - 0) ∈ V := by rw [sub_zero]; exact hzV
  have hγd : ∃ v : ℝ × ℝ, HasDerivAt γ v 0 := by
    have h1 : DifferentiableAt ℝ Ψ (t₀, G.s z - 0) :=
      (hΨ.contDiffAt (hV.mem_nhds hzV')).differentiableAt (by simp)
    exact ⟨_, h1.hasFDerivAt.comp_hasDerivAt (0:ℝ) hcu⟩
  obtain ⟨v, hv⟩ := hγd
  have hVev : ∀ᶠ τ in 𝓝 (0:ℝ), (t₀, G.s z - τ) ∈ V :=
    hcu.continuousAt.preimage_mem_nhds (hV.mem_nhds hzV')
  obtain ⟨A, hA, hAv⟩ := Φ_hasFDerivAt hz
  have hAv' : A v = (0, -1) := by
    have h1 : HasDerivAt (fun τ => G.Φ (γ τ)) (A v) 0 := by
      have hA' : HasFDerivAt G.Φ A (γ 0) := by rw [hγ0]; exact hA
      exact hA'.comp_hasDerivAt (0:ℝ) hv
    have h2 : (fun τ => G.Φ (γ τ)) =ᶠ[𝓝 0] fun τ => (t₀, G.s z - τ) := by
      filter_upwards [hVev] with τ hτ using (hV' _ hτ).2.2
    exact (h1.congr_of_eventuallyEq h2.symm).unique hcu
  rw [hAv, Prod.mk.injEq] at hAv'
  obtain ⟨e1, e2⟩ := hAv'
  have hdp := dp hz v
  rw [ds hz] at e2
  set P := G.pε z with hP
  set C := G.cs2 z with hC
  set W := (z.1 + G.p z) / z.2 with hW
  have hW0 : 0 < W := div_pos hw hn
  have hWn : W * z.2 = z.1 + G.p z := div_mul_cancel₀ _ hn.ne'
  set S := fderiv ℝ G.s z (1, 0) with hS
  -- `v.1 < 0`, `v.2 < 0` and the third sign
  have hsign : v.1 < 0 ∧ v.2 < 0 ∧ v.1 < 2 * W * v.2 := by
    have a1 : v.1 * (1 - 3 * P) = 3 * W * (C - P) * v.2 := by rw [hdp] at e1; linear_combination -e1
    have a2 : v.1 - W * v.2 < 0 := by
      by_contra h'
      have := mul_nonneg (not_lt.1 h') hT.le
      linarith
    rcases h with h | h
    · have b1 : 0 < P - C := by linarith
      have b2 : 0 < 3 * P - 1 := by linarith
      have a3 : (3 * P - 1) * v.1 = 3 * (P - C) * (W * v.2) := by linear_combination -a1
      have a4 : W * v.2 * (1 - 3 * C) < 0 := by
        have h5 : (3 * P - 1) * (v.1 - W * v.2) < 0 := mul_neg_of_pos_of_neg b2 a2
        nlinarith
      have a5 : W * v.2 < 0 := by
        by_contra h'
        have := mul_nonneg (not_lt.1 h') (by linarith : 0 ≤ 1 - 3 * C); linarith
      have a6 : v.2 < 0 := by
        by_contra h'
        have := mul_nonneg hW0.le (not_lt.1 h'); linarith
      refine ⟨by linarith, a6, ?_⟩
      by_contra h'
      have h7 := mul_nonneg b2.le (sub_nonneg.2 (not_lt.1 h'))
      nlinarith
    · have b1 : 0 < C - P := by linarith
      have b2 : 0 < 1 - 3 * P := by linarith
      have a3 : (1 - 3 * P) * v.1 = 3 * (C - P) * (W * v.2) := by linear_combination a1
      have a4 : W * v.2 * (3 * C - 1) < 0 := by
        have h5 : (1 - 3 * P) * (v.1 - W * v.2) < 0 := mul_neg_of_pos_of_neg b2 a2
        nlinarith
      have a5 : W * v.2 < 0 := by
        by_contra h'
        have := mul_nonneg (not_lt.1 h') (by linarith : 0 ≤ 3 * C - 1); linarith
      have a6 : v.2 < 0 := by
        by_contra h'
        have := mul_nonneg hW0.le (not_lt.1 h'); linarith
      refine ⟨by linarith, a6, ?_⟩
      by_contra h'
      have h7 := mul_nonneg b2.le (sub_nonneg.2 (not_lt.1 h'))
      nlinarith
  obtain ⟨s1, s2, s3⟩ := hsign
  have hdp3 : fderiv ℝ G.p z v = v.1 / 3 := by linarith
  -- the derivatives of the quantities in (W)
  have d1 : HasDerivAt (fun τ => (γ τ).1) v.1 0 := (hasFDerivAt_fst (p := γ 0)).comp_hasDerivAt (0:ℝ) hv
  have d2 : HasDerivAt (fun τ => (γ τ).2) v.2 0 := (hasFDerivAt_snd (p := γ 0)).comp_hasDerivAt (0:ℝ) hv
  have d3 : HasDerivAt (fun τ => G.p (γ τ)) (v.1 / 3) 0 := by
    rw [← hdp3]
    have hp' : HasFDerivAt G.p (fderiv ℝ G.p z) (γ 0) := by
      rw [hγ0]; exact ((smoothAt_p hz).differentiableAt (by simp)).hasFDerivAt
    exact hp'.comp_hasDerivAt (0:ℝ) hv
  have q1 := eventually_gt_of_deriv_pos d3.neg (by linarith)
  have q2 := eventually_gt_of_deriv_pos d2.neg (by linarith)
  have d4 := (((d3.const_add z.1).mul (d2.pow 2)).sub ((d1.add d3).mul_const (z.2 ^ 2)))
  have q3 := eventually_gt_of_deriv_pos d4 (by
    simp only [Pi.pow_apply, hγ0]
    have h5 : z.2 * (z.2 * (2 * W * v.2 - v.1)) > 0 := mul_pos hn (mul_pos hn (by linarith))
    have h6 : (z.1 + G.p z) = W * z.2 := hWn.symm
    norm_num
    rw [h6]
    nlinarith)
  have q4 : ∀ᶠ τ in 𝓝[>] (0:ℝ), (t₀, G.s z - τ) ∈ V := hVev.filter_mono nhdsWithin_le_nhds
  have q5 : ∀ᶠ τ in 𝓝[>] (0:ℝ), τ < G.s z - sₐ := (gt_mem_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
  obtain ⟨τ, ⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩ :=
    ((((q1.and q2).and q3).and q4).and q5).and (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))) |>.exists
  have hτ : (0:ℝ) < τ := r6
  obtain ⟨c1, c2, c3⟩ := hV' _ r4
  have c4 : 3 * G.p (γ τ) - (γ τ).1 = t₀ := congrArg Prod.fst c3
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, hγ0] at r1 r2 r3
  refine ⟨G.s z - τ, γ τ, by linarith, by linarith, c1, congrArg Prod.snd c3, c2, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith

end Gas

/-! ## The strict subsolution -/

/-- `α (g⁻¹ + u u) + β u u` is positive definite for `α, β > 0` and a unit timelike vector `u`. -/
theorem fluid_posDef {g : Mat4} (hg : IsLorentzian g) {u : Vec4} (hu : ip g u u = -1) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) : (α • (g⁻¹ + dyad u) + β • dyad u).PosDef := by
  have hsy : (α • (g⁻¹ + dyad u) + β • dyad u).IsSymm :=
    (((inv_isSymm hg.symm).add (dyad_isSymm u)).smul α).add ((dyad_isSymm u).smul β)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hsy)
    fun v hv => ?_
  have hd : ∀ v : Vec4, v ⬝ᵥ (dyad u *ᵥ v) = (v ⬝ᵥ u) ^ 2 := fun v => by
    have h1 : dyad u *ᵥ v = (u ⬝ᵥ v) • u := by
      ext a; simp only [mulVec, dotProduct, dyad_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [h1, dotProduct_smul, smul_eq_mul, dotProduct_comm u v]; ring
  have h2 : star v ⬝ᵥ ((α • (g⁻¹ + dyad u) + β • dyad u) *ᵥ v)
      = α * (ip g⁻¹ v v + (v ⬝ᵥ u) ^ 2) + β * (v ⬝ᵥ u) ^ 2 := by
    rw [star_trivial, add_mulVec, smul_mulVec, smul_mulVec, add_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, dotProduct_add, hd]
    rfl
  rw [h2]
  have hJ : 0 < -ip g u u := by rw [hu]; norm_num
  have h3 := D3b_nonneg_inv hg hJ v
  rw [hu, neg_neg, div_one] at h3
  by_cases h0 : v ⬝ᵥ u = 0
  · have h4 := covector_sq_pos hg (J := u) (k := v) (by rw [hu]; norm_num) h0 hv
    rw [h0] at h3 ⊢
    have := mul_pos hα h4
    linarith [mul_zero β]
  · have h4 : 0 < (v ⬝ᵥ u) ^ 2 := by positivity
    have := mul_pos hβ h4
    have := mul_nonneg hα.le h3
    linarith

/-- The energy tensor `w u u + p g⁻¹` of a perfect fluid. -/
def fluidT (g : Mat4) (ε p : ℝ) (u : Vec4) : Mat4 := (ε + p) • dyad u + p • g⁻¹

lemma gtr_fluidT {g : Mat4} (hg : IsLorentzian g) {u : Vec4} (hu : ip g u u = -1) (ε p : ℝ) :
    gtr g (fluidT g ε p u) = 3 * p - ε := by
  rw [fluidT, gtr_add, gtr_smul, gtr_smul, gtr_dyad, gtr_inv hg, hu]; simp; ring

/-- **The strict subsolution at one point.** The state `z = (ε, n)` with (W) for `z'`, and the law `L` with the values of
`z'` at the trace `t = 3p - ε`. Then the energy tensor of the state `z` and its current `n u` satisfy
condition (3.2) of paper 2, pointwise. -/
theorem strictAt_of_condW {G : Gas} {z z' : ℝ × ℝ} {s₁ : ℝ} (hz : z ∈ G.D) (h : G.CondW z s₁ z') {L : Law}
    (h1 : 3 * G.p z - z.1 ∈ L.I) (h2 : L.ε (3 * G.p z - z.1) = z'.1) (h3 : L.p (3 * G.p z - z.1) = G.p z')
    (h4 : L.n (3 * G.p z - z.1) = z'.2) {g : Mat4} (hg : IsLorentzian g) {u : Vec4} (hu : ip g u u = -1) :
    L.StrictAt g (fluidT g z.1 (G.p z) u) (z.2 • u) := by
  have hn := G.n_pos z hz
  have hn' := G.n_pos z' h.mem
  have hJ : ip g (z.2 • u) (z.2 • u) = -z.2 ^ 2 := by rw [ip_smul_left, ip_smul_right, hu]; ring
  have ht := gtr_fluidT hg hu z.1 (G.p z)
  have hκ : L.κ (3 * G.p z - z.1) = (z'.1 + G.p z') / z'.2 ^ 2 := by rw [Law.κ, Law.w, h2, h3, h4]
  refine ⟨by rw [hJ]; have := pow_pos hn 2; linarith, by rw [ht]; exact h1, ?_, ?_⟩
  · have h5 : L.A g (fluidT g z.1 (G.p z) u) (z.2 • u) = (G.p z - G.p z') • (g⁻¹ + dyad u)
        + (z.1 + G.p z' - (z'.1 + G.p z') / z'.2 ^ 2 * z.2 ^ 2) • dyad u := by
      rw [Law.A, ht, h3, hκ, fluidT, dyad_smul]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h5]
    refine fluid_posDef hg hu (by have := h.p_lt; linarith) ?_
    have h6 : (z'.1 + G.p z') / z'.2 ^ 2 * z.2 ^ 2 < z.1 + G.p z' := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (pow_pos hn' 2)]; exact h.ineq
    linarith
  · rw [ht, h4, tlen, hJ, neg_neg, Real.sqrt_sq hn.le]; exact h.n_lt

/-- **A perfect fluid tensor determines its density and pressure.** -/
theorem fluidT_inj {g : Mat4} (hg : IsLorentzian g) {u u' : Vec4} (hu : ip g u u = -1) (hu' : ip g u' u' = -1)
    {ε p ε' p' : ℝ} (h : fluidT g ε p u = fluidT g ε' p' u') :
    ε = ε' ∧ p = p' := by
  have ht : 3 * p - ε = 3 * p' - ε' := by rw [← gtr_fluidT hg hu, ← gtr_fluidT hg hu', h]
  -- `T(u♭, u♭) = ε` and `T(u'♭, u'♭) = ε'`
  have hd : ∀ (u x : Vec4), ip (dyad u) (g *ᵥ x) (g *ᵥ x) = (ip g x u) ^ 2 := fun u x => by
    have h1 : dyad u *ᵥ (g *ᵥ x) = (u ⬝ᵥ (g *ᵥ x)) • u := by
      ext a; simp only [mulVec, dotProduct, dyad_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [ip, h1, dotProduct_smul, smul_eq_mul, dotProduct_comm (g *ᵥ x) u]
    have h2 : u ⬝ᵥ (g *ᵥ x) = ip g u x := rfl
    rw [h2, ip_comm hg.symm u x]; ring
  have hi : ∀ x : Vec4, ip g⁻¹ (g *ᵥ x) (g *ᵥ x) = ip g x x := fun x => by
    rw [ip, inv_mulVec_mulVec hg.isUnit_det, dotProduct_comm]; rfl
  have hq : ∀ (ε p : ℝ) (u x : Vec4), ip (fluidT g ε p u) (g *ᵥ x) (g *ᵥ x) = (ε + p) * (ip g x u) ^ 2 + p * ip g x x :=
    fun ε p u x => by
      have h1 : ip (fluidT g ε p u) (g *ᵥ x) (g *ᵥ x) = (ε + p) * ip (dyad u) (g *ᵥ x) (g *ᵥ x)
          + p * ip g⁻¹ (g *ᵥ x) (g *ᵥ x) := by
        rw [fluidT, ip, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]; rfl
      rw [h1, hd, hi]
  have hc := ip_comm hg.symm u u'
  have e1 := hq ε p u u
  have e2 := hq ε' p' u' u
  have e3 := hq ε p u u'
  have e4 := hq ε' p' u' u'
  rw [← h] at e2 e4
  rw [hu] at e1 e2
  rw [hu'] at e3 e4
  set c := ip g u u' with hcdef
  rw [← hc] at e3
  have hc1 : 1 ≤ c ^ 2 := by
    have h5 := D3b_nonneg hg (J := u) (by rw [hu]; norm_num) u'
    rw [hu, hu', neg_neg, div_one] at h5
    linarith
  have f1 : ε = (ε' + p') * c ^ 2 - p' := by linarith
  have f2 : ε' = (ε + p) * c ^ 2 - p := by linarith
  have f3 : ε' ≤ ε := by nlinarith
  have f4 : ε ≤ ε' := by nlinarith
  exact ⟨by linarith, by linarith⟩

end Shock
end Flexibility
