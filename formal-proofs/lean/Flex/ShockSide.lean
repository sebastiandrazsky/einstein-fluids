import Flex.ShockOde

/-!
# One side of a shock with symmetry: the solution

`Side`: the functions of `ξ` that give a solution of Einstein's equations with a gas in the metric
`-e^{α(ξ)} dτ² + dξ² + e^{β(ξ) + 2τ} (dy² + dz²)`. `exists_side`: for given values at `ξ = 0` that satisfy the two constraints there
is such a solution near `ξ = 0`, on both sides, if the velocity through `ξ = 0` is not the sound velocity.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Flexibility
namespace Shock

/-- The equations. `z = (ε, n)` is the state, `q` the component `u^ξ` of the velocity, `a = α'/2`, `b = β'/2`. -/
structure Side (G : Gas) (s₀ r : ℝ) (α β a b : ℝ → ℝ) (z : ℝ → ℝ × ℝ) (q : ℝ → ℝ) : Prop where
  sα : ContDiffOn ℝ ∞ α (Ioo (-r) r)
  sβ : ContDiffOn ℝ ∞ β (Ioo (-r) r)
  sz : ContDiffOn ℝ ∞ z (Ioo (-r) r)
  sq : ContDiffOn ℝ ∞ q (Ioo (-r) r)
  state : ∀ t ∈ Ioo (-r) r, z t ∈ G.D
  entropy : ∀ t ∈ Ioo (-r) r, G.s (z t) = s₀
  q_pos : ∀ t ∈ Ioo (-r) r, 0 < q t
  dα : ∀ t ∈ Ioo (-r) r, HasDerivAt α (2 * a t) t
  dβ : ∀ t ∈ Ioo (-r) r, HasDerivAt β (2 * b t) t
  eq11 : ∀ t ∈ Ioo (-r) r, b t ^ 2 + 2 * a t * b t - 3 * Real.exp (-α t)
    = 8 * Real.pi * (((z t).1 + G.p (z t)) * q t ^ 2 + G.p (z t))
  eq01 : ∀ t ∈ Ioo (-r) r, 2 * (b t - a t) * Real.exp (-(α t) / 2)
    = 8 * Real.pi * (((z t).1 + G.p (z t)) * q t * √(1 + q t ^ 2))
  eq00 : ∀ t ∈ Ioo (-r) r, ∃ a₁ b₁, HasDerivAt a a₁ t ∧ HasDerivAt b b₁ t ∧
    Real.exp (-α t) - 2 * b₁ - 3 * b t ^ 2 = 8 * Real.pi * (((z t).1 + G.p (z t)) * (1 + q t ^ 2) - G.p (z t)) ∧
    a₁ + a t ^ 2 + b₁ + b t ^ 2 + a t * b t - Real.exp (-α t) = 8 * Real.pi * G.p (z t)
  particles : ∀ t ∈ Ioo (-r) r, HasDerivAt (fun t => Real.exp (α t / 2 + β t) * ((z t).2 * q t))
    (-(2 * Real.exp (β t) * ((z t).2 * √(1 + q t ^ 2)))) t

/-- The two constraints can be solved for the initial values, for every flux of energy and momentum. -/
lemma exists_initial (K J : ℝ) : ∃ α a b : ℝ, b ^ 2 + 2 * a * b - 3 * Real.exp (-α) = K ∧
    2 * (b - a) * Real.exp (-α / 2) = J := by
  set τ := 1 + |K| with hτ
  have hK := abs_nonneg K
  have h0 : 0 < τ := by positivity
  have e1 : Real.exp (-(-(2 * Real.log τ)) / 2) = τ := by
    rw [show -(-(2 * Real.log τ)) / 2 = Real.log τ by ring, Real.exp_log h0]
  have e2 : Real.exp (-(-(2 * Real.log τ))) = τ ^ 2 := by
    rw [show -(-(2 * Real.log τ)) = Real.log τ + Real.log τ by ring, Real.exp_add, Real.exp_log h0]; ring
  set j := J / τ with hj
  have hd : 0 ≤ j ^ 2 + 12 * (3 * τ ^ 2 + K) := by nlinarith [neg_abs_le K, sq_nonneg j]
  set R := √(j ^ 2 + 12 * (3 * τ ^ 2 + K)) with hR
  have hR2 : R ^ 2 = j ^ 2 + 12 * (3 * τ ^ 2 + K) := Real.sq_sqrt hd
  refine ⟨-(2 * Real.log τ), (j + R) / 6 - j / 2, (j + R) / 6, ?_, ?_⟩
  · rw [e2]; linear_combination hR2 / 12
  · rw [e1, hj]; field_simp; ring

section
variable {G : Gas} {s₀ : ℝ} {I : Set ℝ} {e : ℝ → ℝ}

/-- Conservation of the particle number follows from the other equations. -/
lemma particles_of (h : Iso G s₀ I e) {α β a b n q : ℝ → ℝ} {t a₁ b₁ n₁ q₁ : ℝ} (hn : n t ∈ I)
    (h1 : HasDerivAt α (2 * a t) t) (h2 : HasDerivAt β (2 * b t) t) (h3 : HasDerivAt a a₁ t) (h4 : HasDerivAt b b₁ t)
    (h5 : HasDerivAt n n₁ t) (h6 : HasDerivAt q q₁ t)
    (e11 : ∀ᶠ t in 𝓝 t, b t ^ 2 + 2 * a t * b t - 3 * Real.exp (-α t)
      = 8 * Real.pi * ((e (n t) + G.p (e (n t), n t)) * q t ^ 2 + G.p (e (n t), n t)))
    (e01 : ∀ᶠ t in 𝓝 t, 2 * (b t - a t) * Real.exp (-(α t) / 2)
      = 8 * Real.pi * ((e (n t) + G.p (e (n t), n t)) * q t * √(1 + q t ^ 2)))
    (e00 : Real.exp (-α t) - 2 * b₁ - 3 * b t ^ 2
      = 8 * Real.pi * ((e (n t) + G.p (e (n t), n t)) * (1 + q t ^ 2) - G.p (e (n t), n t)))
    (e22 : a₁ + a t ^ 2 + b₁ + b t ^ 2 + a t * b t - Real.exp (-α t) = 8 * Real.pi * G.p (e (n t), n t)) :
    HasDerivAt (fun t => Real.exp (α t / 2 + β t) * (n t * q t)) (-(2 * Real.exp (β t) * (n t * √(1 + q t ^ 2)))) t := by
  have hz := h.mem _ hn
  have hn0 : 0 < n t := G.n_pos _ hz
  have hw : 0 < e (n t) + G.p (e (n t), n t) := G.w_pos _ hz
  have d1 := HasDerivAt.comp (h₂ := e) t (h.deriv _ hn) h5
  have d2 := HasDerivAt.comp (h₂ := fun n => G.p (e n, n)) t (h.deriv_p hn) h5
  have dq : HasDerivAt (fun t => q t ^ 2) (2 * q t * q₁) t := (h6.fun_pow 2).congr_deriv (by simp)
  have hu : 0 < √(1 + q t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hu2 : √(1 + q t ^ 2) ^ 2 = 1 + q t ^ 2 := Real.sq_sqrt (by positivity)
  have d3 := (dq.const_add 1).sqrt (by positivity)
  have dE : HasDerivAt (fun t => Real.exp (-α t)) (Real.exp (-α t) * -(2 * a t)) t := h1.fun_neg.exp
  have dT : HasDerivAt (fun t => Real.exp (-(α t) / 2)) (Real.exp (-(α t) / 2) * (-(2 * a t) / 2)) t :=
    (h1.fun_neg.div_const 2).exp
  have hT : Real.exp (-α t) = Real.exp (-(α t) / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have L1 := (((h4.fun_pow 2).fun_add ((h3.const_mul 2).fun_mul h4)).fun_sub (dE.const_mul 3)).unique
    ((((((d1.fun_add d2).fun_mul dq).fun_add d2).const_mul (8 * Real.pi))).congr_of_eventuallyEq e11)
  have L2 := (((h4.fun_sub h3).const_mul 2).fun_mul dT).unique
    ((((((d1.fun_add d2).fun_mul h6).fun_mul d3).const_mul (8 * Real.pi))).congr_of_eventuallyEq e01)
  have E1 := e11.self_of_nhds
  have E2 := e01.self_of_nhds
  simp only [Function.comp_apply] at L1 L2
  rw [hT] at L1 E1 e00 e22
  set u := √(1 + q t ^ 2)
  set τ := Real.exp (-(α t) / 2) with hτ
  set w := e (n t) + G.p (e (n t), n t) with hwd
  set P := G.p (e (n t), n t)
  set c := G.cs2 (e (n t), n t)
  set x := w / n t * n₁ with hx
  have hxn : x * n t = w * n₁ := by rw [hx]; field_simp
  have key : x * q t + w * q₁ + (a t + 2 * b t) * w * q t + 2 * w * u * τ = 0 := by
    have hpi : 8 * Real.pi ≠ 0 := by positivity
    have L3 : (2 * (b₁ - a₁)) * τ - 2 * (b t - a t) * a t * τ
        = 8 * Real.pi * ((x + c * x) * q t * u + w * q₁ * u + w * q t * (q t * q₁ / u)) := by
      have h7 : 2 * q t * q₁ / (2 * u) = q t * q₁ / u := by field_simp
      rw [h7] at L2
      rw [hx]
      linear_combination L2
    have L4 : u * ((2 * (b₁ - a₁)) * τ - 2 * (b t - a t) * a t * τ)
        = 8 * Real.pi * ((x + c * x) * q t * u ^ 2 + w * q₁ * u ^ 2 + w * q t ^ 2 * q₁) := by
      rw [L3]; field_simp
    have L5 : 2 * b t * b₁ + 2 * a₁ * b t + 2 * a t * b₁ + 6 * a t * τ ^ 2
        = 8 * Real.pi * ((x + c * x) * q t ^ 2 + w * (2 * q t * q₁) + c * x) := by
      rw [hx]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at L1
      linear_combination L1
    refine (mul_eq_zero.1 (?_ : 8 * Real.pi * _ = 0)).resolve_left hpi
    have hb₁ : b₁ = (τ ^ 2 - b t ^ 2 - 8 * Real.pi * (w * (1 + q t ^ 2) - P)) / 2 - b t ^ 2 := by
      linear_combination -e00 / 2
    have ha₁ : a₁ = 8 * Real.pi * P - (τ ^ 2 - b t ^ 2 - 8 * Real.pi * (w * (1 + q t ^ 2) - P)) / 2 - a t * b t + τ ^ 2
        - a t ^ 2 := by linear_combination e22 + e00 / 2
    have I1 : 8 * Real.pi * (x * q t + w * q₁) = u * ((2 * (b₁ - a₁)) * τ - 2 * (b t - a t) * a t * τ)
        - q t * (2 * b t * b₁ + 2 * a₁ * b t + 2 * a t * b₁ + 6 * a t * τ ^ 2) := by
      rw [L4, L5]; linear_combination (-(8 * Real.pi) * ((x + c * x) * q t + w * q₁)) * hu2
    have I2 : u * ((2 * (b₁ - a₁)) * τ - 2 * (b t - a t) * a t * τ)
        - q t * (2 * b t * b₁ + 2 * a₁ * b t + 2 * a t * b₁ + 6 * a t * τ ^ 2)
        + (a t + 2 * b t) * (8 * Real.pi * w) * q t + 2 * (8 * Real.pi * w) * u * τ = 0 := by
      rw [ha₁, hb₁]
      linear_combination (q t * (a t + 2 * b t)) * E1 + 2 * (q t * τ - a t * u - b t * u) * E2
        - (8 * Real.pi * w) * (2 * a t * q t + 2 * b t * q t) * hu2
    linear_combination I1 + I2
  have dF : HasDerivAt (fun t => Real.exp (α t / 2 + β t)) (Real.exp (α t / 2 + β t) * (2 * a t / 2 + 2 * b t)) t :=
    ((h1.div_const 2).fun_add h2).exp
  refine (dF.fun_mul (h5.fun_mul h6)).congr_deriv ?_
  have key2 : n₁ * q t + n t * q₁ + (a t + 2 * b t) * (n t * q t) = -(2 * n t * u * τ) := by
    have h8 : w * (n₁ * q t + n t * q₁ + (a t + 2 * b t) * (n t * q t) + 2 * n t * u * τ) = 0 := by
      linear_combination n t * key - q t * hxn
    have := (mul_eq_zero.1 h8).resolve_left hw.ne'
    linarith
  have hF : Real.exp (α t / 2 + β t) * τ = Real.exp (β t) := by
    rw [hτ, ← Real.exp_add]; ring_nf
  linear_combination Real.exp (α t / 2 + β t) * key2 - 2 * n t * u * hF

/-- **Existence of one side.** -/
theorem exists_side (G : Gas) {z₀ : ℝ × ℝ} (hz : z₀ ∈ G.D) {q₀ : ℝ} (hq : 0 < q₀)
    (hc : G.cs2 z₀ * (1 + q₀ ^ 2) ≠ q₀ ^ 2) {α₀ β₀ a₀ b₀ : ℝ}
    (h11 : b₀ ^ 2 + 2 * a₀ * b₀ - 3 * Real.exp (-α₀) = 8 * Real.pi * ((z₀.1 + G.p z₀) * q₀ ^ 2 + G.p z₀))
    (h01 : 2 * (b₀ - a₀) * Real.exp (-α₀ / 2) = 8 * Real.pi * ((z₀.1 + G.p z₀) * q₀ * √(1 + q₀ ^ 2))) :
    ∃ r > 0, ∃ α β a b z q, Side G (G.s z₀) r α β a b z q ∧ α 0 = α₀ ∧ β 0 = β₀ ∧ a 0 = a₀ ∧ b 0 = b₀ ∧ z 0 = z₀ ∧ q 0 = q₀ := by
  have hpi : 8 * Real.pi ≠ 0 := by positivity
  obtain ⟨I, e, hI, hI0, he0⟩ := exists_iso G hz
  have hz0 : (e z₀.2, z₀.2) = z₀ := by rw [he0]
  obtain ⟨Ψ, V, hV, hV0, hΨ0, hΨs, hΨ⟩ := hI.flux_chart (y := (z₀.2, q₀)) hI0 hq (by simp only [hz0]; exact hc)
  let k : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ := fun v => ((v.2.2.2 ^ 2 + 2 * v.2.2.1 * v.2.2.2 - 3 * Real.exp (-v.1)) / (8 * Real.pi),
    2 * (v.2.2.2 - v.2.2.1) * Real.exp (-v.1 / 2) / (8 * Real.pi))
  have hks : ContDiff ℝ ∞ k := by
    have p1 : ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ × ℝ => v.1 := contDiff_fst
    have p3 : ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ × ℝ => v.2.2.1 := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have p4 : ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ × ℝ => v.2.2.2 := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
    exact ((((p4.pow 2).add ((contDiff_const.mul p3).mul p4)).sub (contDiff_const.mul p1.neg.exp)).div_const _).prodMk
      (((contDiff_const.mul (p4.sub p3)).mul (p1.neg.div_const 2).exp).div_const _)
  let D := k ⁻¹' V
  have hD : IsOpen D := hV.preimage hks.continuous
  let y : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ := fun v => Ψ (k v)
  have hy : ContDiffOn ℝ ∞ y D := hΨs.comp hks.contDiffOn fun v hv => hv
  let Z : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ := fun v => (e (y v).1, (y v).1)
  have hZD : ∀ v ∈ D, Z v ∈ G.D := fun v hv => hI.mem _ (hΨ _ hv).1
  have hZ : ContDiffOn ℝ ∞ Z D :=
    (hI.smooth.comp (contDiff_fst.comp_contDiffOn hy) fun v hv => (hΨ _ hv).1).prodMk (contDiff_fst.comp_contDiffOn hy)
  have hP : ContDiffOn ℝ ∞ (fun v => G.p (Z v)) D := G.smooth_p.comp hZ hZD
  let B : ℝ × ℝ × ℝ × ℝ → ℝ := fun v => (Real.exp (-v.1) - v.2.2.2 ^ 2
    - 8 * Real.pi * (((Z v).1 + G.p (Z v)) * (1 + (y v).2 ^ 2) - G.p (Z v))) / 2
  let A : ℝ × ℝ × ℝ × ℝ → ℝ := fun v => 8 * Real.pi * G.p (Z v) - B v - v.2.2.1 * v.2.2.2 + Real.exp (-v.1)
  let f : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun v => (2 * v.2.2.1, 2 * v.2.2.2, A v - v.2.2.1 ^ 2, B v - v.2.2.2 ^ 2)
  have p1 : ContDiffOn ℝ ∞ (fun v : ℝ × ℝ × ℝ × ℝ => v.1) D := contDiff_fst.contDiffOn
  have p3 : ContDiffOn ℝ ∞ (fun v : ℝ × ℝ × ℝ × ℝ => v.2.2.1) D :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have p4 : ContDiffOn ℝ ∞ (fun v : ℝ × ℝ × ℝ × ℝ => v.2.2.2) D :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hB : ContDiffOn ℝ ∞ B D := ((p1.neg.exp.sub (p4.pow 2)).sub (contDiffOn_const.mul
    ((((contDiff_fst.comp_contDiffOn hZ).add hP).mul (contDiffOn_const.add ((contDiff_snd.comp_contDiffOn hy).pow 2))).sub
      hP))).div_const 2
  have hA : ContDiffOn ℝ ∞ A D := (((contDiffOn_const.mul hP).sub hB).sub (p3.mul p4)).add p1.neg.exp
  have hf : ContDiffOn ℝ ∞ f D := (contDiffOn_const.mul p3).prodMk ((contDiffOn_const.mul p4).prodMk
    ((hA.sub (p3.pow 2)).prodMk (hB.sub (p4.pow 2))))
  have hk0 : k (α₀, β₀, a₀, b₀) = Iso.flux G e (z₀.2, q₀) := by
    simp only [k, Iso.flux, h11, h01, he0]
    ext <;> field_simp
  have h0D : (α₀, β₀, a₀, b₀) ∈ D := by show k _ ∈ V; rw [hk0]; exact hV0
  obtain ⟨r, hr, φ, hφ0, hφ, hφs⟩ := exists_ode hD hf h0D
  have hy0 : y (φ 0) = (z₀.2, q₀) := by simp only [y, hφ0, hk0, hΨ0]
  have m : ∀ t ∈ Ioo (-r) r, φ t ∈ D := fun t ht => (hφ t ht).1
  have hd1 : ∀ t ∈ Ioo (-r) r, HasDerivAt (fun t => (φ t).1) (f (φ t)).1 t := fun t ht =>
    (hasFDerivAt_fst (𝕜 := ℝ) (p := φ t)).comp_hasDerivAt t (hφ t ht).2
  have hd2' : ∀ t ∈ Ioo (-r) r, HasDerivAt (fun t => (φ t).2) (f (φ t)).2 t := fun t ht =>
    (hasFDerivAt_snd (𝕜 := ℝ) (p := φ t)).comp_hasDerivAt t (hφ t ht).2
  have hd2 : ∀ t ∈ Ioo (-r) r, HasDerivAt (fun t => (φ t).2.1) (f (φ t)).2.1 t := fun t ht =>
    HasFDerivAt.comp_hasDerivAt (f := fun t => (φ t).2) t hasFDerivAt_fst (hd2' t ht)
  have hd3' : ∀ t ∈ Ioo (-r) r, HasDerivAt (fun t => (φ t).2.2) (f (φ t)).2.2 t := fun t ht =>
    HasFDerivAt.comp_hasDerivAt (f := fun t => (φ t).2) t hasFDerivAt_snd (hd2' t ht)
  have hd3 : ∀ t ∈ Ioo (-r) r, HasDerivAt (fun t => (φ t).2.2.1) (f (φ t)).2.2.1 t := fun t ht =>
    HasFDerivAt.comp_hasDerivAt (f := fun t => (φ t).2.2) t hasFDerivAt_fst (hd3' t ht)
  have hd4 : ∀ t ∈ Ioo (-r) r, HasDerivAt (fun t => (φ t).2.2.2) (f (φ t)).2.2.2 t := fun t ht =>
    HasFDerivAt.comp_hasDerivAt (f := fun t => (φ t).2.2) t hasFDerivAt_snd (hd3' t ht)
  have hyt : ContDiffOn ℝ ∞ (fun t => y (φ t)) (Ioo (-r) r) := hy.comp hφs m
  have hfl : ∀ t ∈ Ioo (-r) r, Iso.flux G e (y (φ t)) = k (φ t) := fun t ht => (hΨ _ (m t ht)).2.2
  have e11 : ∀ t ∈ Ioo (-r) r, (φ t).2.2.2 ^ 2 + 2 * (φ t).2.2.1 * (φ t).2.2.2 - 3 * Real.exp (-(φ t).1)
      = 8 * Real.pi * (((Z (φ t)).1 + G.p (Z (φ t))) * (y (φ t)).2 ^ 2 + G.p (Z (φ t))) := fun t ht => by
    have := congrArg Prod.fst (hfl t ht)
    simp only [Iso.flux, k] at this
    rw [eq_div_iff hpi] at this
    rw [← this]; ring
  have e01 : ∀ t ∈ Ioo (-r) r, 2 * ((φ t).2.2.2 - (φ t).2.2.1) * Real.exp (-(φ t).1 / 2)
      = 8 * Real.pi * (((Z (φ t)).1 + G.p (Z (φ t))) * (y (φ t)).2 * √(1 + (y (φ t)).2 ^ 2)) := fun t ht => by
    have := congrArg Prod.snd (hfl t ht)
    simp only [Iso.flux, k] at this
    rw [eq_div_iff hpi] at this
    rw [← this]; ring
  have e00 : ∀ t, Real.exp (-(φ t).1) - 2 * (f (φ t)).2.2.2 - 3 * (φ t).2.2.2 ^ 2
      = 8 * Real.pi * (((Z (φ t)).1 + G.p (Z (φ t))) * (1 + (y (φ t)).2 ^ 2) - G.p (Z (φ t))) := fun t => by
    simp only [f, B]; ring
  have e22 : ∀ t, (f (φ t)).2.2.1 + (φ t).2.2.1 ^ 2 + (f (φ t)).2.2.2 + (φ t).2.2.2 ^ 2 + (φ t).2.2.1 * (φ t).2.2.2
      - Real.exp (-(φ t).1) = 8 * Real.pi * G.p (Z (φ t)) := fun t => by
    simp only [f, A]; ring
  refine ⟨r, hr, fun t => (φ t).1, fun t => (φ t).2.1, fun t => (φ t).2.2.1, fun t => (φ t).2.2.2, fun t => Z (φ t),
    fun t => (y (φ t)).2, ⟨contDiff_fst.comp_contDiffOn hφs, contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn hφs),
      hZ.comp hφs m, contDiff_snd.comp_contDiffOn hyt, fun t ht => hZD _ (m t ht),
      fun t ht => hI.entropy _ (hΨ _ (m t ht)).1, fun t ht => (hΨ _ (m t ht)).2.1, hd1, hd2, e11, e01,
      fun t ht => ⟨_, _, hd3 t ht, hd4 t ht, e00 t, e22 t⟩, fun t ht => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hn : Ioo (-r) r ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hdy := ((hyt.contDiffAt hn).differentiableAt (by simp)).hasDerivAt
    exact particles_of hI (n := fun t => (y (φ t)).1) (q := fun t => (y (φ t)).2) (hΨ _ (m t ht)).1 (hd1 t ht) (hd2 t ht)
      (hd3 t ht) (hd4 t ht) ((hasFDerivAt_fst (𝕜 := ℝ) (p := y (φ t))).comp_hasDerivAt t hdy)
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := y (φ t))).comp_hasDerivAt t hdy)
      (eventually_of_mem hn e11) (eventually_of_mem hn e01) (e00 t) (e22 t)
  · simp only [hφ0]
  · simp only [hφ0]
  · simp only [hφ0]
  · simp only [hφ0]
  · simp only [Z, hy0]; exact hz0
  · simp only [hy0]
end

end Shock
end Flexibility
