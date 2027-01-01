import Flex.Calc

/-!
# Group C: loops (Lemma 3.1), written with four scalars

The loop is `Γ(θ) = α(θ) J + γ(θ) f`. With `j = |J|² = -g(J,J)`, `h = g(J,f)`, `φ = g(f,f)` and the amplitude `c`,
the coefficients `α, γ` are functions of `(j, h, φ, c, θ)` only. Everything here is one-variable calculus.

Instead of `e^{q}` with a step function `q` between the angles `β₋` and `β₊` we use a smooth function `Q > 0`
between `X₋ = e^{β₋}` and `X₊ = e^{β₊}`; `X_±` are algebraic. With `R = (∫Q⁻¹/∫Q)^{1/2}`,
`m = √j/(∫Q ∫Q⁻¹)^{1/2}`,
`cosh = ½(RQ + (RQ)⁻¹)`, `sinh = ½(RQ - (RQ)⁻¹)`, `û = J/√j`, `ê = (f + (h/j) J)/N`, `N = (φ + h²/j)^{1/2}`,
`Γ = m (cosh û + sinh ê)`.
-/

open Matrix MeasureTheory
open scoped ContDiff
noncomputable section
namespace Flexibility

/-- The parameters `(j, h, φ, c)`. -/
abbrev LPar := ℝ × ℝ × ℝ × ℝ

/-- The set of parameters, with bound `M`: `1/M ≤ j, φ ≤ M`, `|h| ≤ M`, `c ≥ 0`, `j - cφ ≥ 1/M`. -/
def LoopDom (M : ℝ) (q : LPar) : Prop :=
  M⁻¹ ≤ q.1 ∧ q.1 ≤ M ∧ |q.2.1| ≤ M ∧ M⁻¹ ≤ q.2.2.1 ∧ q.2.2.1 ≤ M ∧ 0 ≤ q.2.2.2 ∧
    M⁻¹ ≤ q.1 - q.2.2.2 * q.2.2.1

/-- The open set of parameters on which the coefficients are smooth. -/
def LoopOpen : Set LPar := {q | 0 < q.1 ∧ 0 < q.2.2.1 ∧ 0 < q.1 - q.2.2.2 * q.2.2.1}

lemma isOpen_loopOpen : IsOpen LoopOpen := by
  have h1 : Continuous fun q : LPar => q.1 := continuous_fst
  have h2 : Continuous fun q : LPar => q.2.2.1 := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have h3 : Continuous fun q : LPar => q.2.2.2 := continuous_snd.comp (continuous_snd.comp continuous_snd)
  exact (isOpen_lt continuous_const h1).inter
    ((isOpen_lt continuous_const h2).inter (isOpen_lt continuous_const (h1.sub (h3.mul h2))))

lemma LoopDom.mem_open {M : ℝ} {q : LPar} (h : LoopDom M q) (hM : 1 ≤ M) : q ∈ LoopOpen := by
  have h0 : 0 < M⁻¹ := inv_pos.2 (by linarith)
  exact ⟨h0.trans_le h.1, h0.trans_le h.2.2.2.1, h0.trans_le h.2.2.2.2.2.2⟩

/-- `s_± = -a ± (a² + c)^{1/2}`, `a = h/φ`. -/
def sPl (h φ c : ℝ) : ℝ := -(h / φ) + √((h / φ) ^ 2 + c)
def sMi (h φ c : ℝ) : ℝ := -(h / φ) - √((h / φ) ^ 2 + c)
/-- The weight `λ₊ = -s₋ / (s₊ - s₋)` of `P₊`. -/
def lamPl (h φ c : ℝ) : ℝ := -sMi h φ c / (sPl h φ c - sMi h φ c)
/-- `X = e^β = cosh β + sinh β` for the point `J + s f`: `cosh β = (√j - s h/√j)/m_*`, `sinh β = s N/m_*`. -/
def expAngle (j h φ c s : ℝ) : ℝ := (√j - s * h / √j + s * √(φ + h ^ 2 / j)) / √(j - c * φ)

/-- `R` and `m` of a function `Q`. -/
def loopR (Q : ℝ → ℝ) : ℝ := √((∫ θ in (0:ℝ)..1, (Q θ)⁻¹) / ∫ θ in (0:ℝ)..1, Q θ)
def loopm (j : ℝ) (Q : ℝ → ℝ) : ℝ := √j / √((∫ θ in (0:ℝ)..1, Q θ) * ∫ θ in (0:ℝ)..1, (Q θ)⁻¹)
/-- The coefficients of `Γ = α J + γ f`. -/
def loopAl (j h φ : ℝ) (Q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  loopm j Q * ((loopR Q * Q θ + (loopR Q * Q θ)⁻¹) / 2) / √j
    + loopm j Q * ((loopR Q * Q θ - (loopR Q * Q θ)⁻¹) / 2) * h / (j * √(φ + h ^ 2 / j))
def loopGa (j h φ : ℝ) (Q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  loopm j Q * ((loopR Q * Q θ - (loopR Q * Q θ)⁻¹) / 2) / √(φ + h ^ 2 / j)

/-- A smooth function of `(θ, l)`, periodic in `θ`, that is close to the indicator function of an interval of
length `l`, in the sense of its distribution. -/
def StepApprox (lmin δ : ℝ) (Φ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ Φ ∧ (∀ θ l, Φ (θ + 1, l) = Φ (θ, l)) ∧ (∀ z, 0 ≤ Φ z ∧ Φ z ≤ 1) ∧
  ∀ l, lmin ≤ l → l ≤ 1 - lmin → ∀ G : ℝ → ℝ, Continuous G → ∀ K, (∀ s ∈ Set.Icc (0:ℝ) 1, |G s| ≤ K) →
    |(∫ θ in (0:ℝ)..1, G (Φ (θ, l))) - (l * G 1 + (1 - l) * G 0)| ≤ K * δ

/-! Helper lemmas for C1. -/

/-- The smoothed step. -/
def C1_step (n : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (n * (Real.cos (2 * Real.pi * z.1 - Real.pi * z.2) - Real.cos (Real.pi * z.2)))

lemma C1_step_contDiff (n : ℝ) : ContDiff ℝ ∞ (C1_step n) := by
  unfold C1_step
  refine Real.smoothTransition.contDiff.comp (contDiff_const.mul (ContDiff.sub ?_ ?_))
  · exact Real.contDiff_cos.comp ((contDiff_const.mul contDiff_fst).sub (contDiff_const.mul contDiff_snd))
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)

lemma C1_step_periodic (n θ l : ℝ) : C1_step n (θ + 1, l) = C1_step n (θ, l) := by
  unfold C1_step
  have h : 2 * Real.pi * (θ + 1) - Real.pi * l = (2 * Real.pi * θ - Real.pi * l) + 2 * Real.pi := by ring
  simp only [h, Real.cos_add_two_pi]

lemma C1_cos_eq (θ l : ℝ) : Real.cos (2 * Real.pi * θ - Real.pi * l) - Real.cos (Real.pi * l)
    = 2 * (Real.sin (Real.pi * θ) * Real.sin (Real.pi * (l - θ))) := by
  have h1 : 2 * Real.pi * θ - Real.pi * l = Real.pi * θ - Real.pi * (l - θ) := by ring
  have h2 : Real.pi * l = Real.pi * θ + Real.pi * (l - θ) := by ring
  rw [h1, h2, Real.cos_sub, Real.cos_add]
  have h3 : Real.pi * (θ + (l - θ)) = Real.pi * θ + Real.pi * (l - θ) := by ring
  ring_nf

/-- `sin (π x) ≥ sin (π d)` for `x ∈ [d, 1-d]`. -/
lemma C1_sin_lower {d x : ℝ} (hd : 0 ≤ d) (h1 : d ≤ x) (h2 : x ≤ 1 - d) :
    Real.sin (Real.pi * d) ≤ Real.sin (Real.pi * x) := by
  have hp := Real.pi_pos
  rcases le_total x (1 / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)
  · rw [← Real.sin_pi_sub (Real.pi * x)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)

/-- On `[l, 1]` the step is `0`. -/
lemma C1_step_zero {n l θ : ℝ} (hn : 0 ≤ n) (hl : 0 ≤ l) (h1 : l ≤ θ) (h2 : θ ≤ 1) : C1_step n (θ, l) = 0 := by
  have hp := Real.pi_pos
  unfold C1_step
  apply Real.smoothTransition.zero_of_nonpos
  simp only
  rw [C1_cos_eq]
  have h3 : 0 ≤ Real.sin (Real.pi * θ) := Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
  have h4 : Real.sin (Real.pi * (l - θ)) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)
  have h5 := mul_nonpos_of_nonneg_of_nonpos h3 h4
  exact mul_nonpos_of_nonneg_of_nonpos hn (by linarith)

/-- On `[d, l-d]` the step is `1`, if `n` is large. -/
lemma C1_step_one {n l θ d : ℝ} (hd : 0 < d) (hd1 : d < 1) (hn : n = 1 / (2 * Real.sin (Real.pi * d) ^ 2))
    (hl : l ≤ 1) (h1 : d ≤ θ) (h2 : θ ≤ l - d) : C1_step n (θ, l) = 1 := by
  have hp := Real.pi_pos
  have h0 : 0 < Real.sin (Real.pi * d) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  unfold C1_step
  apply Real.smoothTransition.one_of_one_le
  simp only
  rw [C1_cos_eq]
  have h3 := C1_sin_lower hd.le h1 (by linarith)
  have h4 := C1_sin_lower (x := l - θ) hd.le (by linarith) (by linarith)
  have h5 := mul_le_mul h3 h4 h0.le (h0.le.trans h3)
  have h6 : n * (2 * (Real.sin (Real.pi * d) * Real.sin (Real.pi * d))) = 1 := by
    rw [hn]; field_simp
  have h7 : 0 ≤ n := by rw [hn]; positivity
  calc (1:ℝ) = n * (2 * (Real.sin (Real.pi * d) * Real.sin (Real.pi * d))) := h6.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h7

/-- **C1.** Such functions exist: `Φ(θ,l) = S(n (cos(2πθ - πl) - cos(πl)))`, `S` the smooth transition, `n`
large. On `[0,1]` it is `1` on `(δ', l-δ')` and `0` on `(l, 1)`:
`cos(2πθ-πl) - cos(πl) = 2 sin(πθ) sin(π(l-θ))`. -/
theorem exists_stepApprox {lmin δ : ℝ} (h0 : 0 < lmin) (h1 : lmin < 1 / 2) (hδ : 0 < δ) :
    ∃ Φ, StepApprox lmin δ Φ := by
  obtain ⟨d, hd, hd1, hd2⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ lmin / 4 ∧ d ≤ δ / 4 :=
    ⟨min (lmin / 4) (δ / 4), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hn0 : 0 ≤ 1 / (2 * Real.sin (Real.pi * d) ^ 2) := by positivity
  refine ⟨C1_step (1 / (2 * Real.sin (Real.pi * d) ^ 2)), C1_step_contDiff _, C1_step_periodic _,
    fun z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_⟩
  intro l hl1 hl2 G hG K hK
  set n := 1 / (2 * Real.sin (Real.pi * d) ^ 2) with hn
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 (by simp))
  have hGΦ : Continuous fun θ : ℝ => G (C1_step n (θ, l)) :=
    hG.comp ((C1_step_contDiff n).continuous.comp (continuous_id.prodMk continuous_const))
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun θ : ℝ => G (C1_step n (θ, l))) volume a b :=
    fun a b => hGΦ.intervalIntegrable a b
  have hb : ∀ θ : ℝ, ‖G (C1_step n (θ, l))‖ ≤ K := fun θ =>
    hK _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have e1 : |∫ θ in (0:ℝ)..d, G (C1_step n (θ, l))| ≤ K * d := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := d)
      (f := fun θ : ℝ => G (C1_step n (θ, l))) (C := K) (fun θ _ => hb θ)
    rwa [sub_zero, abs_of_pos hd] at this
  have e3 : |∫ θ in (l - d)..l, G (C1_step n (θ, l))| ≤ K * d := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := l - d) (b := l)
      (f := fun θ : ℝ => G (C1_step n (θ, l))) (C := K) (fun θ _ => hb θ)
    rwa [sub_sub_cancel, abs_of_pos hd] at this
  have e2 : ∫ θ in d..(l - d), G (C1_step n (θ, l)) = (l - 2 * d) * G 1 := by
    have : ∫ θ in d..(l - d), G (C1_step n (θ, l)) = ∫ _θ in d..(l - d), G 1 := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by linarith)] at hθ
      rw [C1_step_one hd (by linarith) hn (by linarith) hθ.1 hθ.2]
    rw [this, intervalIntegral.integral_const, smul_eq_mul]; ring
  have e4 : ∫ θ in l..1, G (C1_step n (θ, l)) = (1 - l) * G 0 := by
    have : ∫ θ in l..1, G (C1_step n (θ, l)) = ∫ _θ in l..1, G 0 := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by linarith)] at hθ
      rw [C1_step_zero hn0 (by linarith) hθ.1 hθ.2]
    rw [this, intervalIntegral.integral_const, smul_eq_mul]
  have hsum : ∫ θ in (0:ℝ)..1, G (C1_step n (θ, l))
      = (∫ θ in (0:ℝ)..d, G (C1_step n (θ, l))) + (l - 2 * d) * G 1
        + (∫ θ in (l - d)..l, G (C1_step n (θ, l))) + (1 - l) * G 0 := by
    rw [← e2, ← e4, intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _),
      intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _),
      intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)]
  have hG1 : |G 1| ≤ K := hK 1 (by simp)
  have hKd : K * (4 * d) ≤ K * δ := mul_le_mul_of_nonneg_left (by linarith) hK0
  have g1 := mul_le_mul_of_nonneg_left (abs_le.1 hG1).1 hd.le
  have g2 := mul_le_mul_of_nonneg_left (abs_le.1 hG1).2 hd.le
  have a1 := abs_le.1 e1
  have a3 := abs_le.1 e3
  rw [hsum, abs_le]
  constructor <;> nlinarith [a1.1, a1.2, a3.1, a3.2]

/-- The function `Q`: `1` for `c ≤ c₁`, and the smoothed step between `X₋` and `X₊` for `c ≥ 2c₁`. -/
def loopQ (Φ : ℝ × ℝ → ℝ) (c₁ : ℝ) (q : LPar) (θ : ℝ) : ℝ :=
  1 + Real.smoothTransition ((q.2.2.2 - c₁) / c₁) *
    (expAngle q.1 q.2.1 q.2.2.1 q.2.2.2 (sMi q.2.1 q.2.2.1 q.2.2.2)
      + (expAngle q.1 q.2.1 q.2.2.1 q.2.2.2 (sPl q.2.1 q.2.2.1 q.2.2.2)
        - expAngle q.1 q.2.1 q.2.2.1 q.2.2.2 (sMi q.2.1 q.2.2.1 q.2.2.2))
        * Φ (θ, lamPl q.2.1 q.2.2.1 q.2.2.2) - 1)

/-! Helper lemmas for C2. -/

/-- `s_±` are the roots of `φ s² + 2 h s = c φ`; signs, sum and product. -/
lemma C2_roots {h φ c : ℝ} (hφ : 0 < φ) (hc : 0 < c) :
    0 < sPl h φ c ∧ sMi h φ c < 0 ∧ sPl h φ c * sMi h φ c = -c ∧
    φ * sPl h φ c ^ 2 + 2 * h * sPl h φ c = c * φ ∧ φ * sMi h φ c ^ 2 + 2 * h * sMi h φ c = c * φ := by
  have hr0 : 0 < (h / φ) ^ 2 + c := by positivity
  have hr : √((h / φ) ^ 2 + c) ^ 2 = (h / φ) ^ 2 + c := Real.sq_sqrt hr0.le
  have hrp : 0 < √((h / φ) ^ 2 + c) := Real.sqrt_pos.2 hr0
  have ha : φ * (h / φ) = h := by field_simp
  unfold sPl sMi
  generalize √((h / φ) ^ 2 + c) = r at *
  generalize h / φ = a at *
  subst ha
  have h1 : a < r := by nlinarith
  have h2 : -r < a := by nlinarith
  refine ⟨by linarith, by linarith, by nlinarith, ?_, ?_⟩
  · linear_combination φ * hr
  · linear_combination φ * hr

/-- The point `J + s f` in polar form, for a root `s`. -/
lemma C2_point {j h φ c s : ℝ} (hj : 0 < j) (hφ : 0 < φ) (hm : 0 < j - c * φ)
    (hs : φ * s ^ 2 + 2 * h * s = c * φ) :
    expAngle j h φ c s = (√j - s * h / √j) / √(j - c * φ) + s * √(φ + h ^ 2 / j) / √(j - c * φ) ∧
    (expAngle j h φ c s)⁻¹ = (√j - s * h / √j) / √(j - c * φ) - s * √(φ + h ^ 2 / j) / √(j - c * φ) ∧
    0 < expAngle j h φ c s := by
  have hw : 0 < √j := Real.sqrt_pos.2 hj
  have hw2 : √j ^ 2 = j := Real.sq_sqrt hj.le
  have hmm : 0 < √(j - c * φ) := Real.sqrt_pos.2 hm
  have hm2 : √(j - c * φ) ^ 2 = j - c * φ := Real.sq_sqrt hm.le
  have hN0 : 0 < φ + h ^ 2 / j := by positivity
  have hN2 : √(φ + h ^ 2 / j) ^ 2 = φ + h ^ 2 / j := Real.sq_sqrt hN0.le
  have hC : 0 < (√j - s * h / √j) / √(j - c * φ) := by
    refine div_pos ?_ hmm
    have : √j - s * h / √j = (j - s * h) / √j := by
      field_simp; rw [hw2]
    rw [this]
    refine div_pos ?_ hw
    nlinarith [mul_nonneg hφ.le (sq_nonneg s)]
  have hE : expAngle j h φ c s = (√j - s * h / √j) / √(j - c * φ) + s * √(φ + h ^ 2 / j) / √(j - c * φ) := by
    unfold expAngle; ring
  have hone : ((√j - s * h / √j) / √(j - c * φ) + s * √(φ + h ^ 2 / j) / √(j - c * φ)) *
      ((√j - s * h / √j) / √(j - c * φ) - s * √(φ + h ^ 2 / j) / √(j - c * φ)) = 1 := by
    have e1 : ((√j - s * h / √j) / √(j - c * φ) + s * √(φ + h ^ 2 / j) / √(j - c * φ)) *
      ((√j - s * h / √j) / √(j - c * φ) - s * √(φ + h ^ 2 / j) / √(j - c * φ)) =
      ((√j - s * h / √j) ^ 2 - s ^ 2 * √(φ + h ^ 2 / j) ^ 2) / √(j - c * φ) ^ 2 := by
      field_simp; ring
    have e2 : (√j - s * h / √j) ^ 2 = √j ^ 2 - 2 * s * h + s ^ 2 * h ^ 2 / √j ^ 2 := by
      field_simp; ring
    rw [e1, e2, hN2, hm2, hw2, div_eq_one_iff_eq hm.ne']
    linear_combination -hs
  have hpos : 0 < (√j - s * h / √j) / √(j - c * φ) + s * √(φ + h ^ 2 / j) / √(j - c * φ) := by
    generalize (√j - s * h / √j) / √(j - c * φ) = C at *
    generalize s * √(φ + h ^ 2 / j) / √(j - c * φ) = S at *
    by_contra hcon
    push Not at hcon
    nlinarith
  refine ⟨hE, ?_, hE ▸ hpos⟩
  rw [hE]
  exact inv_eq_of_mul_eq_one_right hone

/-- **C2. The two points.** Weights in `(0,1)`; `0 < X₋ ≤ 1 ≤ X₊`; both means `∫Q`, `∫Q⁻¹` of the step function
are `√j/m_*`; and the first and second moments of `s_±` are `0` and `c`. -/
theorem two_points {j h φ c : ℝ} (hj : 0 < j) (hφ : 0 < φ) (hc : 0 < c) (hm : 0 < j - c * φ) :
    let l := lamPl h φ c; let Xp := expAngle j h φ c (sPl h φ c); let Xm := expAngle j h φ c (sMi h φ c)
    0 < l ∧ l < 1 ∧ 0 < Xm ∧ Xm ≤ 1 ∧ 1 ≤ Xp ∧
    l * Xp + (1 - l) * Xm = √j / √(j - c * φ) ∧ l * Xp⁻¹ + (1 - l) * Xm⁻¹ = √j / √(j - c * φ) ∧
    l * sPl h φ c + (1 - l) * sMi h φ c = 0 ∧ l * sPl h φ c ^ 2 + (1 - l) * sMi h φ c ^ 2 = c ∧
    (∀ s ∈ ({sPl h φ c, sMi h φ c} : Set ℝ),
      (expAngle j h φ c s + (expAngle j h φ c s)⁻¹) / 2 = (√j - s * h / √j) / √(j - c * φ) ∧
      (expAngle j h φ c s - (expAngle j h φ c s)⁻¹) / 2 = s * √(φ + h ^ 2 / j) / √(j - c * φ)) := by
  intro l Xp Xm
  obtain ⟨hp, hn, hprod, rp, rm⟩ := C2_roots (h := h) hφ hc
  obtain ⟨p1, p2, p3⟩ := C2_point hj hφ hm rp
  obtain ⟨m1, m2, m3⟩ := C2_point hj hφ hm rm
  have hd : 0 < sPl h φ c - sMi h φ c := by linarith
  have hl : l * (sPl h φ c - sMi h φ c) = -sMi h φ c := by
    simp only [l, lamPl]; field_simp
  have hl0 : 0 < l := div_pos (by linarith) hd
  have hl1 : l < 1 := (div_lt_one hd).2 (by linarith)
  have hmean : l * sPl h φ c + (1 - l) * sMi h φ c = 0 := by linear_combination hl
  have hsq : l * sPl h φ c ^ 2 + (1 - l) * sMi h φ c ^ 2 = c := by
    linear_combination (sPl h φ c + sMi h φ c) * hl - hprod
  have hN : 0 < √(φ + h ^ 2 / j) := Real.sqrt_pos.2 (by positivity)
  have hmm : 0 < √(j - c * φ) := Real.sqrt_pos.2 hm
  have hSp : 0 ≤ sPl h φ c * √(φ + h ^ 2 / j) / √(j - c * φ) := by positivity
  have hSm : sMi h φ c * √(φ + h ^ 2 / j) / √(j - c * φ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn.le hN.le) hmm.le
  refine ⟨hl0, hl1, m3, ?_, ?_, ?_, ?_, hmean, hsq, ?_⟩
  · have h1 : Xm ≤ Xm⁻¹ := by simp only [Xm]; rw [m2]; linarith [m1]
    have h2 : Xm * Xm⁻¹ = 1 := mul_inv_cancel₀ m3.ne'
    have h3 : 0 < Xm := m3
    nlinarith
  · have h1 : Xp⁻¹ ≤ Xp := by simp only [Xp]; rw [p2]; linarith [p1]
    have h2 : Xp * Xp⁻¹ = 1 := mul_inv_cancel₀ p3.ne'
    have h3 : 0 < Xp := p3
    nlinarith
  · simp only [Xp, Xm]; rw [p1, m1]
    linear_combination (-(h / √j / √(j - c * φ)) + √(φ + h ^ 2 / j) / √(j - c * φ)) * hmean
  · simp only [Xp, Xm]; rw [p2, m2]
    linear_combination (-(h / √j / √(j - c * φ)) - √(φ + h ^ 2 / j) / √(j - c * φ)) * hmean
  · intro s hs
    rcases hs with rfl | hs
    · rw [p2, p1]; constructor <;> ring
    · rw [Set.mem_singleton_iff] at hs; subst hs
      rw [m2, m1]; constructor <;> ring

/-- **C3. Means and norm** for every continuous `Q > 0`: `∫Γ = J` and `g(Γ,Γ)` is constant. -/
theorem loop_means {j h φ : ℝ} (hj : 0 < j) (hφ : 0 < φ) {Q : ℝ → ℝ} (hQ : Continuous Q) (hpos : ∀ θ, 0 < Q θ) :
    ∫ θ in (0:ℝ)..1, loopAl j h φ Q θ = 1 ∧ ∫ θ in (0:ℝ)..1, loopGa j h φ Q θ = 0 ∧
    ∀ θ, -j * loopAl j h φ Q θ ^ 2 + 2 * h * (loopAl j h φ Q θ * loopGa j h φ Q θ) + φ * loopGa j h φ Q θ ^ 2
      = -loopm j Q ^ 2 := by
  have hQi : Continuous fun θ => (Q θ)⁻¹ := hQ.inv₀ fun θ => (hpos θ).ne'
  have hp : 0 < ∫ θ in (0:ℝ)..1, Q θ :=
    intervalIntegral.intervalIntegral_pos_of_pos (hQ.intervalIntegrable _ _) hpos one_pos
  have hq : 0 < ∫ θ in (0:ℝ)..1, (Q θ)⁻¹ :=
    intervalIntegral.intervalIntegral_pos_of_pos (hQi.intervalIntegrable _ _) (fun θ => inv_pos.2 (hpos θ)) one_pos
  have hw : 0 < √j := Real.sqrt_pos.2 hj
  have hw2 : √j ^ 2 = j := Real.sq_sqrt hj.le
  have hN0 : 0 < φ + h ^ 2 / j := by positivity
  have hN : 0 < √(φ + h ^ 2 / j) := Real.sqrt_pos.2 hN0
  have hN2 : √(φ + h ^ 2 / j) ^ 2 = φ + h ^ 2 / j := Real.sq_sqrt hN0.le
  have hR : 0 < loopR Q := Real.sqrt_pos.2 (div_pos hq hp)
  have hR2 : loopR Q ^ 2 * (∫ θ in (0:ℝ)..1, Q θ) = ∫ θ in (0:ℝ)..1, (Q θ)⁻¹ := by
    unfold loopR; rw [Real.sq_sqrt (div_pos hq hp).le]; field_simp
  have hm1 : loopm j Q * (loopR Q * ∫ θ in (0:ℝ)..1, Q θ) = √j := by
    have h1 : loopR Q * (∫ θ in (0:ℝ)..1, Q θ) = √((∫ θ in (0:ℝ)..1, Q θ) * ∫ θ in (0:ℝ)..1, (Q θ)⁻¹) := by
      rw [← hR2]
      rw [show (∫ θ in (0:ℝ)..1, Q θ) * (loopR Q ^ 2 * ∫ θ in (0:ℝ)..1, Q θ) = (loopR Q * ∫ θ in (0:ℝ)..1, Q θ) ^ 2 by ring]
      exact (Real.sqrt_sq (by positivity)).symm
    rw [h1]; unfold loopm
    exact div_mul_cancel₀ _ (Real.sqrt_pos.2 (mul_pos hp hq)).ne'
  have hm2 : loopm j Q * ((loopR Q)⁻¹ * ∫ θ in (0:ℝ)..1, (Q θ)⁻¹) = √j := by
    rw [← hR2, ← hm1]; field_simp
  have key : ∀ A B : ℝ, ∫ θ in (0:ℝ)..1, (A * Q θ + B * (Q θ)⁻¹) =
      A * (∫ θ in (0:ℝ)..1, Q θ) + B * ∫ θ in (0:ℝ)..1, (Q θ)⁻¹ := by
    intro A B
    have i1 : IntervalIntegrable (fun θ => A * Q θ) volume 0 1 := (continuous_const.mul hQ).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ => B * (Q θ)⁻¹) volume 0 1 := (continuous_const.mul hQi).intervalIntegrable _ _
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  refine ⟨?_, ?_, fun θ => ?_⟩
  · have e : (fun θ => loopAl j h φ Q θ) = fun θ =>
        (loopm j Q * loopR Q / (2 * √j) + loopm j Q * loopR Q * h / (2 * (j * √(φ + h ^ 2 / j)))) * Q θ
        + (loopm j Q * (loopR Q)⁻¹ / (2 * √j) - loopm j Q * (loopR Q)⁻¹ * h / (2 * (j * √(φ + h ^ 2 / j)))) * (Q θ)⁻¹ := by
      funext θ; unfold loopAl; rw [mul_inv]; field_simp; ring
    rw [e, key]
    have e2 : √j / (2 * √j) + √j / (2 * √j) = 1 := by field_simp; norm_num
    linear_combination (1 / (2 * √j) + h / (2 * (j * √(φ + h ^ 2 / j)))) * hm1
      + (1 / (2 * √j) - h / (2 * (j * √(φ + h ^ 2 / j)))) * hm2 + e2
  · have e : (fun θ => loopGa j h φ Q θ) = fun θ =>
        (loopm j Q * loopR Q / (2 * √(φ + h ^ 2 / j))) * Q θ
        + (-(loopm j Q * (loopR Q)⁻¹ / (2 * √(φ + h ^ 2 / j)))) * (Q θ)⁻¹ := by
      funext θ; unfold loopGa; rw [mul_inv]; field_simp; ring
    rw [e, key]
    linear_combination (1 / (2 * √(φ + h ^ 2 / j))) * hm1 - (1 / (2 * √(φ + h ^ 2 / j))) * hm2
  · have hy : 0 < loopR Q * Q θ := mul_pos hR (hpos θ)
    unfold loopAl loopGa
    generalize loopR Q * Q θ = y at *
    generalize loopm j Q = m at *
    have hCS : ((y + y⁻¹) / 2) ^ 2 - ((y - y⁻¹) / 2) ^ 2 = 1 := by field_simp; ring
    generalize (y + y⁻¹) / 2 = C at *
    generalize (y - y⁻¹) / 2 = S at *
    have hN3 : j * √(φ + h ^ 2 / j) ^ 2 = j * φ + h ^ 2 := by rw [hN2]; field_simp
    generalize √(φ + h ^ 2 / j) = N at *
    generalize √j = w at *
    subst hw2
    have e : -w ^ 2 * (m * C / w + m * S * h / (w ^ 2 * N)) ^ 2
        + 2 * h * ((m * C / w + m * S * h / (w ^ 2 * N)) * (m * S / N)) + φ * (m * S / N) ^ 2
        = -m ^ 2 * C ^ 2 + m ^ 2 * S ^ 2 * (w ^ 2 * φ + h ^ 2) / (w ^ 2 * N ^ 2) := by
      field_simp; ring
    rw [e, ← hN3, mul_div_assoc, div_self (by positivity)]
    linear_combination -m ^ 2 * hCS

/-! Helper lemmas for C4. -/

/-- Coefficients: `y = RQ` and `μ = m/√j` between `1/ρ` and `ρ`. -/
lemma C4_coef {ρ y μ : ℝ} (h1 : 1 ≤ ρ) (hy : 0 < y) (y1 : ρ⁻¹ ≤ y) (y2 : y ≤ ρ) (m1 : ρ⁻¹ ≤ μ) (m2 : μ ≤ ρ) :
    |μ * ((y + y⁻¹) / 2) - 1| ≤ (ρ - 1) * (ρ + 1) ∧ |μ * ((y - y⁻¹) / 2)| ≤ ρ * (ρ - 1) := by
  have h0 : 0 < ρ := by linarith
  have hi0 : 0 < ρ⁻¹ := inv_pos.2 h0
  have hi : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  have hs : 2 ≤ ρ + ρ⁻¹ := by nlinarith [sq_nonneg (ρ - 1)]
  have y3 : ρ⁻¹ ≤ y⁻¹ := inv_anti₀ hy y2
  have y4 : y⁻¹ ≤ ρ := by rw [inv_le_comm₀ hy h0]; exact y1
  have yi : y * y⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
  have yi0 : 0 < y⁻¹ := inv_pos.2 hy
  have hC : 1 ≤ (y + y⁻¹) / 2 := by nlinarith [sq_nonneg (y - y⁻¹), sq_nonneg (y - 1)]
  have hC2 : (y + y⁻¹) / 2 ≤ ρ := by linarith
  have hS : |(y - y⁻¹) / 2| ≤ ρ - 1 := by rw [abs_le]; constructor <;> linarith
  have hm0 : 0 < μ := hi0.trans_le m1
  generalize (y + y⁻¹) / 2 = C at *
  generalize (y - y⁻¹) / 2 = S at *
  constructor
  · rw [abs_le]; constructor
    · nlinarith
    · nlinarith
  · rw [abs_mul, abs_of_pos hm0]
    exact mul_le_mul m2 hS (abs_nonneg _) h0.le

lemma C4_sqrt {M t : ℝ} (hM : 1 ≤ M) (h1 : M⁻¹ ≤ t) (h2 : t ≤ M) : 0 < √t ∧ (√t)⁻¹ ≤ M ∧ √t ≤ M := by
  have h0 : 0 < M := by linarith
  have hi : 0 < M⁻¹ := inv_pos.2 h0
  have hi1 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  have ht : 0 < √t := Real.sqrt_pos.2 (hi.trans_le h1)
  refine ⟨ht, ?_, ?_⟩
  · rw [inv_le_comm₀ ht h0]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  · exact Real.sqrt_le_iff.2 ⟨h0.le, by nlinarith⟩

/-- `R` and `1/√(∫Q ∫Q⁻¹)` of a function between `A` and `B`. -/
lemma C4_mean {A B : ℝ} (hA : 0 < A) (hA1 : A ≤ 1) (hB1 : 1 ≤ B) {Q : ℝ → ℝ} (hQ : Continuous Q)
    (h1 : ∀ θ, A ≤ Q θ) (h2 : ∀ θ, Q θ ≤ B) (θ : ℝ) :
    0 < loopR Q * Q θ ∧ (B / A)⁻¹ ≤ loopR Q * Q θ ∧ loopR Q * Q θ ≤ B / A ∧
    (B / A)⁻¹ ≤ (√((∫ θ in (0:ℝ)..1, Q θ) * ∫ θ in (0:ℝ)..1, (Q θ)⁻¹))⁻¹ ∧
    (√((∫ θ in (0:ℝ)..1, Q θ) * ∫ θ in (0:ℝ)..1, (Q θ)⁻¹))⁻¹ ≤ B / A := by
  have hB : 0 < B := by linarith
  have hpos : ∀ θ, 0 < Q θ := fun θ => hA.trans_le (h1 θ)
  have hQi : Continuous fun θ => (Q θ)⁻¹ := hQ.inv₀ fun θ => (hpos θ).ne'
  have bd : ∀ (f : ℝ → ℝ) (a b : ℝ), Continuous f → (∀ x, a ≤ f x) → (∀ x, f x ≤ b) →
      a ≤ (∫ θ in (0:ℝ)..1, f θ) ∧ (∫ θ in (0:ℝ)..1, f θ) ≤ b := by
    intro f a b hf ha hb
    have i1 := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one' ℝ)
      ((continuous_const (y := a)).intervalIntegrable 0 1) (hf.intervalIntegrable 0 1) (fun x _ => ha x)
    have i2 := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one' ℝ)
      (hf.intervalIntegrable 0 1) ((continuous_const (y := b)).intervalIntegrable 0 1) (fun x _ => hb x)
    simp at i1 i2
    exact ⟨i1, i2⟩
  obtain ⟨p1, p2⟩ := bd Q A B hQ h1 h2
  obtain ⟨q1, q2⟩ := bd (fun θ => (Q θ)⁻¹) B⁻¹ A⁻¹ hQi (fun x => inv_anti₀ (hpos x) (h2 x))
    (fun x => inv_anti₀ hA (h1 x))
  have a1 := h1 θ
  have a2 := h2 θ
  unfold loopR
  generalize (∫ θ in (0:ℝ)..1, (Q θ)⁻¹) = q at *
  generalize (∫ θ in (0:ℝ)..1, Q θ) = p at *
  generalize Q θ = y at *
  have hp : 0 < p := hA.trans_le p1
  have hq : 0 < q := (inv_pos.2 hB).trans_le q1
  have hy : 0 < y := hA.trans_le a1
  have hAi : A * A⁻¹ = 1 := mul_inv_cancel₀ hA.ne'
  have hBi : B * B⁻¹ = 1 := mul_inv_cancel₀ hB.ne'
  have hAi0 : 0 < A⁻¹ := inv_pos.2 hA
  have hBi0 : 0 < B⁻¹ := inv_pos.2 hB
  have r1 : B⁻¹ ≤ √(q / p) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hp]
    calc B⁻¹ ^ 2 * p ≤ B⁻¹ ^ 2 * B := by gcongr
      _ = B⁻¹ := by linear_combination B⁻¹ * hBi
      _ ≤ q := q1
  have r2 : √(q / p) ≤ A⁻¹ := by
    refine Real.sqrt_le_iff.2 ⟨hAi0.le, ?_⟩
    rw [div_le_iff₀ hp]
    calc q ≤ A⁻¹ := q2
      _ = A⁻¹ ^ 2 * A := by linear_combination -A⁻¹ * hAi
      _ ≤ A⁻¹ ^ 2 * p := by gcongr
  have r0 : 0 < √(q / p) := hBi0.trans_le r1
  have hρ : 1 ≤ B / A := by rw [le_div_iff₀ hA]; linarith
  have hρ0 : 0 < B / A := by positivity
  have hρi1 : (B / A)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ
  have hρi0 : 0 < (B / A)⁻¹ := inv_pos.2 hρ0
  have t1 : (B / A)⁻¹ ≤ p * q := by
    rw [inv_div, div_eq_mul_inv]; exact mul_le_mul p1 q1 hBi0.le hp.le
  have t2 : p * q ≤ B / A := by
    rw [div_eq_mul_inv]; exact mul_le_mul p2 q2 hq.le hB.le
  have hs : 0 < √(p * q) := Real.sqrt_pos.2 (mul_pos hp hq)
  refine ⟨mul_pos r0 hy, ?_, ?_, ?_, ?_⟩
  · rw [inv_div, div_eq_mul_inv, mul_comm A]; exact mul_le_mul r1 a1 hA.le r0.le
  · rw [div_eq_mul_inv B A, mul_comm B]; exact mul_le_mul r2 a2 hy.le hAi0.le
  · refine inv_anti₀ hs (Real.sqrt_le_iff.2 ⟨hρ0.le, ?_⟩)
    nlinarith
  · rw [inv_le_comm₀ hs hρ0]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith

/-- `X₋ ≤ Q ≤ X₊`. -/
lemma C4_between {t A B f : ℝ} (hA1 : A ≤ 1) (hB1 : 1 ≤ B) (t0 : 0 ≤ t) (t1 : t ≤ 1) (f0 : 0 ≤ f) (f1 : f ≤ 1) :
    A ≤ 1 + t * (A + (B - A) * f - 1) ∧ 1 + t * (A + (B - A) * f - 1) ≤ B := by
  have h1 : A ≤ A + (B - A) * f := by nlinarith
  have h2 : A + (B - A) * f ≤ B := by nlinarith
  generalize A + (B - A) * f = z at *
  constructor <;> nlinarith

set_option maxHeartbeats 1000000 in
/-- `X₊/X₋ - 1 ≤ 78 M⁹ (|h| + √c)`. -/
lemma C4_ratio {M j h φ c : ℝ} (hM : 1 ≤ M) (hq : LoopDom M (j, h, φ, c)) (hc : 0 < c) :
    expAngle j h φ c (sPl h φ c) / expAngle j h φ c (sMi h φ c) - 1 ≤ 78 * M ^ 9 * (|h| + √c) ∧
    |h| + √c ≤ 2 * M := by
  obtain ⟨j1, j2, hh, f1, f2, -, hm⟩ := hq
  simp only at j1 j2 hh f1 f2 hm
  have hM0 : 0 < M := by linarith
  have hMi : 0 < M⁻¹ := inv_pos.2 hM0
  have hj : 0 < j := hMi.trans_le j1
  have hφ : 0 < φ := hMi.trans_le f1
  have hm0 : 0 < j - c * φ := hMi.trans_le hm
  have hj' : j⁻¹ ≤ M := by rw [inv_le_comm₀ hj hM0]; exact j1
  have hφ' : φ⁻¹ ≤ M := by rw [inv_le_comm₀ hφ hM0]; exact f1
  obtain ⟨-, -, X1, -, -, -, -, -, -, hs⟩ := two_points (h := h) hj hφ hc hm0
  obtain ⟨e1, e2⟩ := hs (sMi h φ c) (by simp)
  have hMM : M * M⁻¹ = 1 := mul_inv_cancel₀ hM0.ne'
  -- bound of `c`
  have hc2 : √c ≤ M := by
    refine Real.sqrt_le_iff.2 ⟨hM0.le, ?_⟩
    have h1 : c * M⁻¹ ≤ M := (mul_le_mul_of_nonneg_left f1 hc.le).trans (by linarith)
    calc c = M * (c * M⁻¹) := by linear_combination -c * hMM
      _ ≤ M * M := by gcongr
      _ = M ^ 2 := by ring
  have hc0 : 0 ≤ √c := Real.sqrt_nonneg c
  have hD : |h| + √c ≤ 2 * M := by linarith
  refine ⟨?_, hD⟩
  -- roots
  have ha : |h / φ| ≤ M * |h| := by
    rw [abs_div, abs_of_pos hφ, div_eq_mul_inv, mul_comm M]; gcongr
  have hr : √((h / φ) ^ 2 + c) ≤ |h / φ| + √c := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := Real.sq_sqrt hc.le
    nlinarith [sq_abs (h / φ), mul_nonneg (abs_nonneg (h / φ)) hc0]
  have hr0 : 0 ≤ √((h / φ) ^ 2 + c) := Real.sqrt_nonneg _
  have hMc : √c ≤ M * √c := by nlinarith
  have s1 : sPl h φ c - sMi h φ c ≤ 2 * M * (|h| + √c) := by
    unfold sPl sMi; nlinarith
  have s1' : 0 ≤ sPl h φ c - sMi h φ c := by unfold sPl sMi; linarith
  have s2 : |sMi h φ c| ≤ 4 * M ^ 2 := by
    have : |sMi h φ c| ≤ |h / φ| + √((h / φ) ^ 2 + c) := by
      unfold sMi
      rw [abs_le]; constructor <;> linarith [le_abs_self (h / φ), neg_abs_le (h / φ)]
    nlinarith
  -- square roots
  obtain ⟨w0, w1, w2⟩ := C4_sqrt hM j1 j2
  obtain ⟨m0, m1, -⟩ := C4_sqrt hM hm (by nlinarith [mul_pos hc hφ])
  have hN : √(φ + h ^ 2 / j) ≤ 2 * M ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : h ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; gcongr
    have h2 : h ^ 2 / j ≤ M ^ 2 * M := by rw [div_eq_mul_inv]; gcongr
    have h3 : M ≤ M ^ 4 := le_self_pow₀ hM (by norm_num)
    have h4 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
    nlinarith
  have hN0 : 0 ≤ √(φ + h ^ 2 / j) := Real.sqrt_nonneg _
  have hdiff : expAngle j h φ c (sPl h φ c) - expAngle j h φ c (sMi h φ c)
      = (sPl h φ c - sMi h φ c) * (√(φ + h ^ 2 / j) - h * (√j)⁻¹) * (√(j - c * φ))⁻¹ := by
    unfold expAngle; ring
  have hinv : (expAngle j h φ c (sMi h φ c))⁻¹
      = (√j - sMi h φ c * h * (√j)⁻¹) * (√(j - c * φ))⁻¹
        - sMi h φ c * √(φ + h ^ 2 / j) * (√(j - c * φ))⁻¹ := by
    have : (expAngle j h φ c (sMi h φ c))⁻¹ = (√j - sMi h φ c * h / √j) / √(j - c * φ)
        - sMi h φ c * √(φ + h ^ 2 / j) / √(j - c * φ) := by linarith
    rw [this]; ring
  have hX : 0 < expAngle j h φ c (sMi h φ c) := X1
  have hdiv : expAngle j h φ c (sPl h φ c) / expAngle j h φ c (sMi h φ c) - 1
      = (expAngle j h φ c (sPl h φ c) - expAngle j h φ c (sMi h φ c)) * (expAngle j h φ c (sMi h φ c))⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hX.ne']; rfl
  have w0i : 0 ≤ (√j)⁻¹ := (inv_pos.2 w0).le
  have m0i : 0 ≤ (√(j - c * φ))⁻¹ := (inv_pos.2 m0).le
  have hXi0 : 0 ≤ (expAngle j h φ c (sMi h φ c))⁻¹ := (inv_pos.2 hX).le
  have hD0 : 0 ≤ |h| + √c := by positivity
  rw [hdiv]
  have b1 : expAngle j h φ c (sPl h φ c) - expAngle j h φ c (sMi h φ c) ≤ 6 * M ^ 4 * (|h| + √c) := by
    rw [hdiff]
    have k1 : |h * (√j)⁻¹| ≤ M * M := by rw [abs_mul, abs_of_nonneg w0i]; gcongr
    have k2 : √(φ + h ^ 2 / j) - h * (√j)⁻¹ ≤ 3 * M ^ 2 := by linarith [neg_abs_le (h * (√j)⁻¹)]
    calc (sPl h φ c - sMi h φ c) * (√(φ + h ^ 2 / j) - h * (√j)⁻¹) * (√(j - c * φ))⁻¹
        ≤ (sPl h φ c - sMi h φ c) * (3 * M ^ 2) * (√(j - c * φ))⁻¹ := by gcongr
      _ ≤ (2 * M * (|h| + √c)) * (3 * M ^ 2) * M := by gcongr
      _ = 6 * M ^ 4 * (|h| + √c) := by ring
  have b2 : (expAngle j h φ c (sMi h φ c))⁻¹ ≤ 13 * M ^ 5 := by
    rw [hinv]
    have k1 : |sMi h φ c * h * (√j)⁻¹| ≤ 4 * M ^ 2 * M * M := by
      rw [abs_mul, abs_mul, abs_of_nonneg w0i]; gcongr
    have k2 : |sMi h φ c * √(φ + h ^ 2 / j) * (√(j - c * φ))⁻¹| ≤ 4 * M ^ 2 * (2 * M ^ 2) * M := by
      rw [abs_mul, abs_mul, abs_of_nonneg hN0, abs_of_nonneg m0i]; gcongr
    have k3 : (√j - sMi h φ c * h * (√j)⁻¹) * (√(j - c * φ))⁻¹ ≤ (M + 4 * M ^ 2 * M * M) * M := by
      calc _ ≤ (M + 4 * M ^ 2 * M * M) * (√(j - c * φ))⁻¹ := by
            gcongr; linarith [neg_abs_le (sMi h φ c * h * (√j)⁻¹)]
        _ ≤ _ := by gcongr
    have k4 : M ^ 2 ≤ M ^ 5 := pow_le_pow_right₀ hM (by norm_num)
    linarith [neg_abs_le (sMi h φ c * √(φ + h ^ 2 / j) * (√(j - c * φ))⁻¹)]
  calc (expAngle j h φ c (sPl h φ c) - expAngle j h φ c (sMi h φ c)) * (expAngle j h φ c (sMi h φ c))⁻¹
      ≤ (6 * M ^ 4 * (|h| + √c)) * (13 * M ^ 5) := mul_le_mul b1 b2 hXi0 (by positivity)
    _ = 78 * M ^ 9 * (|h| + √c) := by ring

lemma C4_core {M : ℝ} {q : LPar} {Φ : ℝ × ℝ → ℝ} {c₁ : ℝ} (hM : 1 ≤ M) (hq : LoopDom M q) (hc : 0 < q.2.2.2)
    (hΦ : Continuous Φ) (hb : ∀ z, 0 ≤ Φ z ∧ Φ z ≤ 1) (θ : ℝ) :
      0 < loopQ Φ c₁ q θ ∧
      |loopAl q.1 q.2.1 q.2.2.1 (loopQ Φ c₁ q) θ - 1| ≤ 24570 * M ^ 22 * (|q.2.1| + √q.2.2.2) ∧
      |loopGa q.1 q.2.1 q.2.2.1 (loopQ Φ c₁ q) θ| ≤ 24570 * M ^ 22 * (|q.2.1| + √q.2.2.2) := by
  obtain ⟨j, h, φ, c⟩ := q
  simp only at hc ⊢
  obtain ⟨r1, r2⟩ := C4_ratio hM hq hc
  obtain ⟨j1, j2, hh, f1, f2, -, hm⟩ := hq
  simp only at j1 j2 hh f1 f2 hm
  have hM0 : 0 < M := by linarith
  have hMi : 0 < M⁻¹ := inv_pos.2 hM0
  have hj : 0 < j := hMi.trans_le j1
  have hφ : 0 < φ := hMi.trans_le f1
  have hm0 : 0 < j - c * φ := hMi.trans_le hm
  obtain ⟨-, -, X1, X2, X3, -⟩ := two_points (h := h) hj hφ hc hm0
  have hQb : ∀ θ, expAngle j h φ c (sMi h φ c) ≤ loopQ Φ c₁ (j, h, φ, c) θ ∧
      loopQ Φ c₁ (j, h, φ, c) θ ≤ expAngle j h φ c (sPl h φ c) := fun θ =>
    C4_between X2 X3 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) (hb _).1 (hb _).2
  have hQc : Continuous (loopQ Φ c₁ (j, h, φ, c)) := by
    unfold loopQ
    have : Continuous fun θ : ℝ => Φ (θ, lamPl h φ c) := hΦ.comp (by fun_prop)
    simp only
    fun_prop
  generalize expAngle j h φ c (sMi h φ c) = A at *
  generalize expAngle j h φ c (sPl h φ c) = B at *
  generalize loopQ Φ c₁ (j, h, φ, c) = Q at *
  obtain ⟨y0, y1, y2, u1, u2⟩ := C4_mean X1 X2 X3 hQc (fun θ => (hQb θ).1) (fun θ => (hQb θ).2) θ
  have hρ : 1 ≤ B / A := by rw [le_div_iff₀ X1]; linarith
  obtain ⟨w0, w1, w2⟩ := C4_sqrt hM j1 j2
  have hw2 : √j ^ 2 = j := Real.sq_sqrt hj.le
  have hN0 : 0 < φ + h ^ 2 / j := by positivity
  have hN : 0 < √(φ + h ^ 2 / j) := Real.sqrt_pos.2 hN0
  have hN1 : (√(φ + h ^ 2 / j))⁻¹ ≤ M := by
    obtain ⟨n0, n1, -⟩ := C4_sqrt hM f1 f2
    exact (inv_anti₀ n0 (Real.sqrt_le_sqrt (by have : 0 ≤ h ^ 2 / j := by positivity
                                               linarith))).trans n1
  refine ⟨X1.trans_le (hQb θ).1, ?_⟩
  obtain ⟨c1, c2⟩ := C4_coef hρ y0 y1 y2 u1 u2
  have hal : loopAl j h φ Q θ = (√((∫ θ in (0:ℝ)..1, Q θ) * ∫ θ in (0:ℝ)..1, (Q θ)⁻¹))⁻¹
        * ((loopR Q * Q θ + (loopR Q * Q θ)⁻¹) / 2)
      + (√((∫ θ in (0:ℝ)..1, Q θ) * ∫ θ in (0:ℝ)..1, (Q θ)⁻¹))⁻¹
        * ((loopR Q * Q θ - (loopR Q * Q θ)⁻¹) / 2) * (h * (√j)⁻¹ * (√(φ + h ^ 2 / j))⁻¹) := by
    unfold loopAl loopm
    generalize √(φ + h ^ 2 / j) = N at *
    generalize √j = w at *
    subst hw2
    generalize √((∫ θ in (0:ℝ)..1, Q θ) * ∫ θ in (0:ℝ)..1, (Q θ)⁻¹) = s
    generalize (loopR Q * Q θ + (loopR Q * Q θ)⁻¹) / 2 = C
    generalize (loopR Q * Q θ - (loopR Q * Q θ)⁻¹) / 2 = S
    field_simp
  have hga : loopGa j h φ Q θ = (√((∫ θ in (0:ℝ)..1, Q θ) * ∫ θ in (0:ℝ)..1, (Q θ)⁻¹))⁻¹
        * ((loopR Q * Q θ - (loopR Q * Q θ)⁻¹) / 2) * (√j * (√(φ + h ^ 2 / j))⁻¹) := by
    unfold loopGa loopm; ring
  rw [hal, hga]
  generalize (√((∫ θ in (0:ℝ)..1, Q θ) * ∫ θ in (0:ℝ)..1, (Q θ)⁻¹))⁻¹
        * ((loopR Q * Q θ + (loopR Q * Q θ)⁻¹) / 2) = U at *
  generalize (√((∫ θ in (0:ℝ)..1, Q θ) * ∫ θ in (0:ℝ)..1, (Q θ)⁻¹))⁻¹
        * ((loopR Q * Q θ - (loopR Q * Q θ)⁻¹) / 2) = V at *
  have k1 : |h * (√j)⁻¹ * (√(φ + h ^ 2 / j))⁻¹| ≤ M * M * M := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 w0), abs_of_pos (inv_pos.2 hN)]; gcongr
  have k2 : |√j * (√(φ + h ^ 2 / j))⁻¹| ≤ M * M := by
    rw [abs_mul, abs_of_pos w0, abs_of_pos (inv_pos.2 hN)]; gcongr
  generalize h * (√j)⁻¹ * (√(φ + h ^ 2 / j))⁻¹ = x at *
  generalize √j * (√(φ + h ^ 2 / j))⁻¹ = y at *
  have hD0 : 0 ≤ |h| + √c := by positivity
  generalize |h| + √c = D at *
  generalize B / A = ρ at *
  have hM10 : 1 ≤ M ^ 10 := one_le_pow₀ hM
  have g1 : ρ ≤ 157 * M ^ 10 := by
    have : 78 * M ^ 9 * D ≤ 78 * M ^ 9 * (2 * M) := by gcongr
    nlinarith
  have g2 : (ρ - 1) * (ρ + 1) ≤ 78 * M ^ 9 * D * (158 * M ^ 10) :=
    mul_le_mul r1 (by linarith) (by linarith) (by positivity)
  have g3 : ρ * (ρ - 1) ≤ 157 * M ^ 10 * (78 * M ^ 9 * D) :=
    mul_le_mul g1 r1 (by linarith) (by positivity)
  have p1 : M ^ 19 ≤ M ^ 22 := pow_le_pow_right₀ hM (by norm_num)
  have p2 : M ^ 21 ≤ M ^ 22 := pow_le_pow_right₀ hM (by norm_num)
  have p1D : M ^ 19 * D ≤ M ^ 22 * D := by gcongr
  have p2D : M ^ 21 * D ≤ M ^ 22 * D := by gcongr
  have p3D : 0 ≤ M ^ 22 * D := by positivity
  constructor
  · have e1 : |V * x| ≤ 157 * M ^ 10 * (78 * M ^ 9 * D) * (M * M * M) := by
      rw [abs_mul]; exact mul_le_mul (c2.trans g3) k1 (abs_nonneg _) (by positivity)
    calc |U + V * x - 1| = |(U - 1) + V * x| := by ring_nf
      _ ≤ |U - 1| + |V * x| := abs_add_le _ _
      _ ≤ 78 * M ^ 9 * D * (158 * M ^ 10) + 157 * M ^ 10 * (78 * M ^ 9 * D) * (M * M * M) :=
        add_le_add (c1.trans g2) e1
      _ = 12324 * (M ^ 19 * D) + 12246 * (M ^ 22 * D) := by ring
      _ ≤ 24570 * M ^ 22 * D := by linarith
  · have e1 : |V * y| ≤ 157 * M ^ 10 * (78 * M ^ 9 * D) * (M * M) := by
      rw [abs_mul]; exact mul_le_mul (c2.trans g3) k2 (abs_nonneg _) (by positivity)
    calc |V * y| ≤ _ := e1
      _ = 12246 * (M ^ 21 * D) := by ring
      _ ≤ 24570 * M ^ 22 * D := by linarith

/-- **C4. Size of the loop** ((e) of Lemma 3.1 and Lemma 4.3). `Q` lies between `X₋` and `X₊`, `RQ` between
`X₋/X₊` and `X₊/X₋`, and `|X_± - 1| ≤ K(M)(|h| + √c)`. The bound does not depend on `c₁` and `Φ`. -/
theorem loop_size : ∃ Kf : ℝ → ℝ, Monotone Kf ∧ (∀ M, 1 ≤ Kf M) ∧ ∀ (M : ℝ) (q : LPar) (Φ : ℝ × ℝ → ℝ) (c₁ : ℝ),
    1 ≤ M → LoopDom M q → 0 < c₁ → c₁ < q.2.2.2 → Continuous Φ → (∀ z, 0 ≤ Φ z ∧ Φ z ≤ 1) → ∀ θ,
      0 < loopQ Φ c₁ q θ ∧
      |loopAl q.1 q.2.1 q.2.2.1 (loopQ Φ c₁ q) θ - 1| ≤ Kf M * (|q.2.1| + √q.2.2.2) ∧
      |loopGa q.1 q.2.1 q.2.2.1 (loopQ Φ c₁ q) θ| ≤ Kf M * (|q.2.1| + √q.2.2.2) := by
  refine ⟨fun M => 24570 * max M 1 ^ 22, fun a b hab => ?_, fun M => ?_, ?_⟩
  · have h0 : (0:ℝ) ≤ max a 1 := zero_le_one.trans (le_max_right _ _)
    have h1 : max a 1 ≤ max b 1 := max_le_max hab le_rfl
    show 24570 * max a 1 ^ 22 ≤ 24570 * max b 1 ^ 22
    gcongr
  · have h1 : (1:ℝ) ≤ max M 1 ^ 22 := one_le_pow₀ (le_max_right _ _)
    show 1 ≤ 24570 * max M 1 ^ 22
    linarith
  · intro M q Φ c₁ hM hq h0 h1 hΦ hb θ
    show _ ∧ _ ≤ 24570 * max M 1 ^ 22 * _ ∧ _ ≤ 24570 * max M 1 ^ 22 * _
    rw [max_eq_left hM]
    exact C4_core hM hq (h0.trans h1) hΦ hb θ

/-! Helper lemmas for C5a. -/

/-- `m²R² = j/p²`, `m²R⁻² = j/q²`, `m² = j/(pq)` with `p = ∫Q`, `q = ∫Q⁻¹`. -/
lemma C5a_mR {j : ℝ} (hj : 0 < j) {Q : ℝ → ℝ} (hp : 0 < ∫ θ in (0:ℝ)..1, Q θ)
    (hq : 0 < ∫ θ in (0:ℝ)..1, (Q θ)⁻¹) :
    0 < loopR Q ∧ loopm j Q ^ 2 * loopR Q ^ 2 = j / (∫ θ in (0:ℝ)..1, Q θ) ^ 2 ∧
    loopm j Q ^ 2 = j / ((∫ θ in (0:ℝ)..1, Q θ) * ∫ θ in (0:ℝ)..1, (Q θ)⁻¹) ∧
    loopm j Q ^ 2 * (loopR Q)⁻¹ ^ 2 = j / (∫ θ in (0:ℝ)..1, (Q θ)⁻¹) ^ 2 := by
  have hR : 0 < loopR Q := Real.sqrt_pos.2 (div_pos hq hp)
  have hR2 : loopR Q ^ 2 = (∫ θ in (0:ℝ)..1, (Q θ)⁻¹) / ∫ θ in (0:ℝ)..1, Q θ := by
    unfold loopR; rw [Real.sq_sqrt (div_pos hq hp).le]
  have hm2 : loopm j Q ^ 2 = j / ((∫ θ in (0:ℝ)..1, Q θ) * ∫ θ in (0:ℝ)..1, (Q θ)⁻¹) := by
    unfold loopm; rw [div_pow, Real.sq_sqrt hj.le, Real.sq_sqrt (mul_pos hp hq).le]
  refine ⟨hR, ?_, hm2, ?_⟩
  · rw [hm2, hR2]
    generalize ∫ θ in (0:ℝ)..1, Q θ = p at *
    generalize ∫ θ in (0:ℝ)..1, (Q θ)⁻¹ = q at *
    field_simp
  · rw [hm2, inv_pow, hR2]
    generalize ∫ θ in (0:ℝ)..1, Q θ = p at *
    generalize ∫ θ in (0:ℝ)..1, (Q θ)⁻¹ = q at *
    field_simp

/-- Integral of a combination of `Q²`, `1`, `Q⁻²`. -/
lemma C5a_int {Q : ℝ → ℝ} (hQ : Continuous Q) (hpos : ∀ θ, 0 < Q θ) (A B C : ℝ) :
    ∫ θ in (0:ℝ)..1, (A * Q θ ^ 2 + B + C * (Q θ)⁻¹ ^ 2) =
      A * (∫ θ in (0:ℝ)..1, Q θ ^ 2) + B + C * ∫ θ in (0:ℝ)..1, (Q θ)⁻¹ ^ 2 := by
  have hQi : Continuous fun θ => (Q θ)⁻¹ := hQ.inv₀ fun θ => (hpos θ).ne'
  have i1 : IntervalIntegrable (fun θ => A * Q θ ^ 2) volume 0 1 :=
    (continuous_const.mul (hQ.pow 2)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => C * (Q θ)⁻¹ ^ 2) volume 0 1 :=
    (continuous_const.mul (hQi.pow 2)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun _ : ℝ => B) volume 0 1 := continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (i1.add i3) i2, intervalIntegral.integral_add i1 i3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp

/-- **C5a.** The second moments are explicit functions of `∫Q`, `∫Q⁻¹`, `∫Q²`, `∫Q⁻²` (tested numerically):
`m²R² = j/(∫Q)²`, `m²R⁻² = j/(∫Q⁻¹)²`, `m² = j/(∫Q ∫Q⁻¹)`. -/
theorem loop_moments_eq {j h φ : ℝ} (hj : 0 < j) (hφ : 0 < φ) {Q : ℝ → ℝ} (hQ : Continuous Q) (hpos : ∀ θ, 0 < Q θ) :
    let p₁ := ∫ θ in (0:ℝ)..1, Q θ; let p₂ := ∫ θ in (0:ℝ)..1, Q θ ^ 2
    let q₁ := ∫ θ in (0:ℝ)..1, (Q θ)⁻¹; let q₂ := ∫ θ in (0:ℝ)..1, (Q θ)⁻¹ ^ 2
    let N := √(φ + h ^ 2 / j)
    let CC := (p₂ / p₁ ^ 2 + 2 / (p₁ * q₁) + q₂ / q₁ ^ 2) / 4
    let CS := (p₂ / p₁ ^ 2 - q₂ / q₁ ^ 2) / 4
    let SS := (p₂ / p₁ ^ 2 - 2 / (p₁ * q₁) + q₂ / q₁ ^ 2) / 4
    ∫ θ in (0:ℝ)..1, loopAl j h φ Q θ ^ 2 = CC + 2 * CS * h / (√j * N) + SS * h ^ 2 / (j * N ^ 2) ∧
    ∫ θ in (0:ℝ)..1, loopAl j h φ Q θ * loopGa j h φ Q θ = CS * √j / N + SS * h / N ^ 2 ∧
    ∫ θ in (0:ℝ)..1, loopGa j h φ Q θ ^ 2 = j * SS / N ^ 2 := by
  intro p₁ p₂ q₁ q₂ N CC CS SS
  have hQi : Continuous fun θ => (Q θ)⁻¹ := hQ.inv₀ fun θ => (hpos θ).ne'
  have hp : 0 < p₁ := intervalIntegral.intervalIntegral_pos_of_pos (hQ.intervalIntegrable _ _) hpos one_pos
  have hq : 0 < q₁ :=
    intervalIntegral.intervalIntegral_pos_of_pos (hQi.intervalIntegrable _ _) (fun θ => inv_pos.2 (hpos θ)) one_pos
  obtain ⟨hR, e1, e2, e3⟩ := C5a_mR hj (Q := Q) hp hq
  change _ = j / p₁ ^ 2 at e1
  change _ = j / (p₁ * q₁) at e2
  change _ = j / q₁ ^ 2 at e3
  have hw : 0 < √j := Real.sqrt_pos.2 hj
  have hw2 : √j ^ 2 = j := Real.sq_sqrt hj.le
  have hN : 0 < N := Real.sqrt_pos.2 (by positivity)
  -- the three products of `m cosh` and `m sinh`
  have pCC : ∀ θ, (loopm j Q * ((loopR Q * Q θ + (loopR Q * Q θ)⁻¹) / 2)) ^ 2 =
      j / p₁ ^ 2 / 4 * Q θ ^ 2 + j / (p₁ * q₁) / 2 + j / q₁ ^ 2 / 4 * (Q θ)⁻¹ ^ 2 := fun θ => by
    rw [← e1, ← e2, ← e3, mul_inv]
    have := hpos θ
    field_simp; ring
  have pCS : ∀ θ, (loopm j Q * ((loopR Q * Q θ + (loopR Q * Q θ)⁻¹) / 2)) *
      (loopm j Q * ((loopR Q * Q θ - (loopR Q * Q θ)⁻¹) / 2)) =
      j / p₁ ^ 2 / 4 * Q θ ^ 2 - j / q₁ ^ 2 / 4 * (Q θ)⁻¹ ^ 2 := fun θ => by
    rw [← e1, ← e3, mul_inv]
    have := hpos θ
    field_simp; ring
  have pSS : ∀ θ, (loopm j Q * ((loopR Q * Q θ - (loopR Q * Q θ)⁻¹) / 2)) ^ 2 =
      j / p₁ ^ 2 / 4 * Q θ ^ 2 - j / (p₁ * q₁) / 2 + j / q₁ ^ 2 / 4 * (Q θ)⁻¹ ^ 2 := fun θ => by
    rw [← e1, ← e2, ← e3, mul_inv]
    have := hpos θ
    field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have e : (fun θ => loopAl j h φ Q θ ^ 2) = fun θ =>
        (j / p₁ ^ 2 / 4 * (1 / j + 2 * h / (√j * j * N) + h ^ 2 / (j ^ 2 * N ^ 2))) * Q θ ^ 2
        + j / (p₁ * q₁) / 2 * (1 / j - h ^ 2 / (j ^ 2 * N ^ 2))
        + (j / q₁ ^ 2 / 4 * (1 / j - 2 * h / (√j * j * N) + h ^ 2 / (j ^ 2 * N ^ 2))) * (Q θ)⁻¹ ^ 2 := by
      funext θ
      have h1 : loopAl j h φ Q θ ^ 2 =
          (loopm j Q * ((loopR Q * Q θ + (loopR Q * Q θ)⁻¹) / 2)) ^ 2 * (1 / √j ^ 2)
          + ((loopm j Q * ((loopR Q * Q θ + (loopR Q * Q θ)⁻¹) / 2)) *
            (loopm j Q * ((loopR Q * Q θ - (loopR Q * Q θ)⁻¹) / 2))) * (2 * h / (√j * j * N))
          + (loopm j Q * ((loopR Q * Q θ - (loopR Q * Q θ)⁻¹) / 2)) ^ 2 * (h ^ 2 / (j ^ 2 * N ^ 2)) := by
        change (loopm j Q * ((loopR Q * Q θ + (loopR Q * Q θ)⁻¹) / 2) / √j
          + loopm j Q * ((loopR Q * Q θ - (loopR Q * Q θ)⁻¹) / 2) * h / (j * N)) ^ 2 = _
        generalize loopm j Q * ((loopR Q * Q θ + (loopR Q * Q θ)⁻¹) / 2) = C
        generalize loopm j Q * ((loopR Q * Q θ - (loopR Q * Q θ)⁻¹) / 2) = S
        field_simp; ring
      rw [h1, pCC, pCS, pSS, hw2]; ring
    rw [e, C5a_int hQ hpos]
    change _ * p₂ + _ + _ * q₂ = _
    simp only [CC, CS, SS]
    field_simp; ring
  · have e : (fun θ => loopAl j h φ Q θ * loopGa j h φ Q θ) = fun θ =>
        (j / p₁ ^ 2 / 4 * (1 / (√j * N) + h / (j * N ^ 2))) * Q θ ^ 2
        + -(j / (p₁ * q₁) / 2 * (h / (j * N ^ 2)))
        + (j / q₁ ^ 2 / 4 * (-(1 / (√j * N)) + h / (j * N ^ 2))) * (Q θ)⁻¹ ^ 2 := by
      funext θ
      have h1 : loopAl j h φ Q θ * loopGa j h φ Q θ =
          ((loopm j Q * ((loopR Q * Q θ + (loopR Q * Q θ)⁻¹) / 2)) *
            (loopm j Q * ((loopR Q * Q θ - (loopR Q * Q θ)⁻¹) / 2))) * (1 / (√j * N))
          + (loopm j Q * ((loopR Q * Q θ - (loopR Q * Q θ)⁻¹) / 2)) ^ 2 * (h / (j * N ^ 2)) := by
        change (loopm j Q * ((loopR Q * Q θ + (loopR Q * Q θ)⁻¹) / 2) / √j
          + loopm j Q * ((loopR Q * Q θ - (loopR Q * Q θ)⁻¹) / 2) * h / (j * N)) *
          (loopm j Q * ((loopR Q * Q θ - (loopR Q * Q θ)⁻¹) / 2) / N) = _
        generalize loopm j Q * ((loopR Q * Q θ + (loopR Q * Q θ)⁻¹) / 2) = C
        generalize loopm j Q * ((loopR Q * Q θ - (loopR Q * Q θ)⁻¹) / 2) = S
        field_simp
      rw [h1, pCS, pSS]; ring
    rw [e, C5a_int hQ hpos]
    change _ * p₂ + _ + _ * q₂ = _
    have h3 : j / (√j * N) = √j / N := by
      rw [div_eq_div_iff (by positivity) hN.ne']; linear_combination -N * hw2
    have h4 : j * (h / (j * N ^ 2)) = h / N ^ 2 := by field_simp
    simp only [CS, SS]
    linear_combination (p₂ / p₁ ^ 2 / 4 - q₂ / q₁ ^ 2 / 4) * h3
      + (p₂ / p₁ ^ 2 / 4 - 1 / (p₁ * q₁) / 2 + q₂ / q₁ ^ 2 / 4) * h4
  · have e : (fun θ => loopGa j h φ Q θ ^ 2) = fun θ =>
        (j / p₁ ^ 2 / 4 * (1 / N ^ 2)) * Q θ ^ 2 + -(j / (p₁ * q₁) / 2 * (1 / N ^ 2))
        + (j / q₁ ^ 2 / 4 * (1 / N ^ 2)) * (Q θ)⁻¹ ^ 2 := by
      funext θ
      have h1 : loopGa j h φ Q θ ^ 2 =
          (loopm j Q * ((loopR Q * Q θ - (loopR Q * Q θ)⁻¹) / 2)) ^ 2 * (1 / N ^ 2) := by
        change (loopm j Q * ((loopR Q * Q θ - (loopR Q * Q θ)⁻¹) / 2) / N) ^ 2 = _
        rw [div_pow]; ring
      rw [h1, pSS]; ring
    rw [e, C5a_int hQ hpos]
    change _ * p₂ + _ + _ * q₂ = _
    simp only [SS]
    ring

/-- The three second moments of the loop differ from `1, 0, c` by at most `e`. -/
def MomErr (Φ : ℝ × ℝ → ℝ) (c₁ : ℝ) (q : LPar) (e : ℝ) : Prop :=
  |(∫ θ in (0:ℝ)..1, loopAl q.1 q.2.1 q.2.2.1 (loopQ Φ c₁ q) θ ^ 2) - 1| ≤ e ∧
  |∫ θ in (0:ℝ)..1, loopAl q.1 q.2.1 q.2.2.1 (loopQ Φ c₁ q) θ * loopGa q.1 q.2.1 q.2.2.1 (loopQ Φ c₁ q) θ| ≤ e ∧
  |(∫ θ in (0:ℝ)..1, loopGa q.1 q.2.1 q.2.2.1 (loopQ Φ c₁ q) θ ^ 2) - q.2.2.2| ≤ e

/-! Helper lemmas for C5b. -/

/-- The weight for `r = √(a² + c)`: `(a + r)/(2r) ≥ c/(4r²)`, for both signs of `a`. -/
lemma C5b_weight {a c r : ℝ} (hc : 0 < c) (hr : 0 < r) (h : r ^ 2 = a ^ 2 + c) :
    c / (4 * r ^ 2) ≤ (a + r) / (2 * r) := by
  have h1 : |a| ≤ r := abs_le_of_sq_le_sq (by linarith) hr.le
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : c = (r - a) * (r + a) := by linear_combination -h
  have h5 : (r - a) * (r + a) ≤ (2 * r) * (r + a) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right h5 hr.le]

/-- **C5b. Lower bound of the weights** for `c ≥ c₁`: `-s₋ = c/(√(a²+c) - a) ≥ c/(2|a| + √c)`, the same for `s₊`. -/
theorem lam_lower {M c₁ : ℝ} (hM : 1 ≤ M) (hc₁ : 0 < c₁) : ∃ lmin : ℝ, 0 < lmin ∧ lmin < 1 / 2 ∧
    ∀ q, LoopDom M q → c₁ ≤ q.2.2.2 →
      lmin ≤ lamPl q.2.1 q.2.2.1 q.2.2.2 ∧ lamPl q.2.1 q.2.2.1 q.2.2.2 ≤ 1 - lmin := by
  have hM0 : 0 < M := by linarith
  refine ⟨min (c₁ / (4 * (M ^ 4 + M ^ 2))) (1 / 4), lt_min (by positivity) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  rintro ⟨j, h, φ, c⟩ ⟨d1, d2, d3, d4, d5, d6, d7⟩ hc
  simp only at d1 d2 d3 d4 d5 d6 d7 hc ⊢
  have hMi : 0 < M⁻¹ := inv_pos.2 hM0
  have hφ : 0 < φ := hMi.trans_le d4
  have hc0 : 0 < c := hc₁.trans_le hc
  have hφi : φ⁻¹ ≤ M := by rw [inv_le_comm₀ hφ hM0]; exact d4
  have ha : (h / φ) ^ 2 ≤ M ^ 4 := by
    have h1 : |h / φ| ≤ M ^ 2 := by
      rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.2 hφ), sq]
      exact mul_le_mul d3 hφi (inv_pos.2 hφ).le hM0.le
    calc (h / φ) ^ 2 = |h / φ| ^ 2 := (sq_abs _).symm
      _ ≤ (M ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = M ^ 4 := by ring
  have hcM : c ≤ M ^ 2 := by
    have h1 : c * φ ≤ M := by linarith
    calc c = c * φ * φ⁻¹ := by field_simp
      _ ≤ M * M := mul_le_mul h1 hφi (inv_pos.2 hφ).le hM0.le
      _ = M ^ 2 := by ring
  have hr0 : 0 < (h / φ) ^ 2 + c := by positivity
  have hr2 : √((h / φ) ^ 2 + c) ^ 2 = (h / φ) ^ 2 + c := Real.sq_sqrt hr0.le
  have hr : 0 < √((h / φ) ^ 2 + c) := Real.sqrt_pos.2 hr0
  have hlow : c₁ / (4 * (M ^ 4 + M ^ 2)) ≤ c / (4 * √((h / φ) ^ 2 + c) ^ 2) := by
    rw [hr2]
    exact div_le_div₀ hc0.le hc (by positivity) (by linarith)
  have hl : lamPl h φ c = (h / φ + √((h / φ) ^ 2 + c)) / (2 * √((h / φ) ^ 2 + c)) := by
    unfold lamPl sPl sMi; congr 1 <;> ring
  have hl' : 1 - lamPl h φ c = (-(h / φ) + √((h / φ) ^ 2 + c)) / (2 * √((h / φ) ^ 2 + c)) := by
    rw [hl]; field_simp; ring
  have w1 := C5b_weight hc0 hr hr2
  have w2 := C5b_weight (a := -(h / φ)) hc0 hr (by rw [neg_sq]; exact hr2)
  rw [← hl] at w1
  rw [← hl'] at w2
  have hmin := min_le_left (c₁ / (4 * (M ^ 4 + M ^ 2))) (1 / 4)
  exact ⟨by linarith, by linarith⟩

/-! Helper lemmas for C5c. -/

/-- Distance of `X_±` and `1/X_±` from `1`: `e = ±N`. -/
lemma C5c_X {M j h φ c s e : ℝ} (hM : 1 ≤ M) (hj : M⁻¹ ≤ j) (hh : |h| ≤ M) (hφ : 0 < φ) (hφM : φ ≤ M)
    (hc : 0 ≤ c) (hm : M⁻¹ ≤ j - c * φ) (he : e ^ 2 = φ + h ^ 2 / j) :
    ((√j - s * h / √j + s * e) / √(j - c * φ) - 1) ^ 2 ≤ 2 * M ^ 2 * c + 12 * M ^ 4 * s ^ 2 := by
  have hM0 : 0 < M := by linarith
  have hMi : 0 < M⁻¹ := inv_pos.2 hM0
  have hj0 : 0 < j := hMi.trans_le hj
  have hm0 : 0 < j - c * φ := hMi.trans_le hm
  have hw : 0 < √j := Real.sqrt_pos.2 hj0
  have hw2 : √j ^ 2 = j := Real.sq_sqrt hj0.le
  have hn : 0 < √(j - c * φ) := Real.sqrt_pos.2 hm0
  have hn2 : √(j - c * φ) ^ 2 = j - c * φ := Real.sq_sqrt hm0.le
  have hnw : √(j - c * φ) ≤ √j := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hc hφ.le])
  have hh2 : h ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hh).1]) (abs_le.1 hh).2
  have hji : j⁻¹ ≤ M := by
    have := inv_anti₀ hMi hj
    rwa [inv_inv] at this
  have hhj : h ^ 2 / j ≤ M ^ 3 := by
    rw [div_eq_mul_inv]
    calc h ^ 2 * j⁻¹ ≤ M ^ 2 * M := mul_le_mul hh2 hji (inv_pos.2 hj0).le (by positivity)
      _ = M ^ 3 := by ring
  set w := √j
  set n := √(j - c * φ)
  have hMM : M ≤ M ^ 3 := by nlinarith [mul_nonneg hM0.le (sub_nonneg.2 hM), sq_nonneg (M - 1)]
  -- `t = e - h/w`
  have ht : (e - h / w) ^ 2 ≤ 6 * M ^ 3 := by
    have h1 : (h / w) ^ 2 = h ^ 2 / j := by rw [div_pow, hw2]
    nlinarith [sq_nonneg (e + h / w)]
  have h1 : (w - n) ^ 2 ≤ c * M := by
    have : (w - n) ^ 2 ≤ c * φ := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left hφM hc)
  have h2 : (n ^ 2)⁻¹ ≤ M := by
    rw [hn2]
    have := inv_anti₀ hMi hm
    rwa [inv_inv] at this
  have e1 : ((w - s * h / w + s * e) / n - 1) ^ 2 = ((w - n) + s * (e - h / w)) ^ 2 * (n ^ 2)⁻¹ := by
    field_simp; ring
  rw [e1]
  have h3 : ((w - n) + s * (e - h / w)) ^ 2 ≤ 2 * (c * M) + 12 * M ^ 3 * s ^ 2 := by
    have : s ^ 2 * (e - h / w) ^ 2 ≤ s ^ 2 * (6 * M ^ 3) := mul_le_mul_of_nonneg_left ht (sq_nonneg s)
    nlinarith [sq_nonneg ((w - n) - s * (e - h / w))]
  calc _ ≤ (2 * (c * M) + 12 * M ^ 3 * s ^ 2) * M :=
        mul_le_mul h3 h2 (inv_nonneg.2 (sq_nonneg n)) (by positivity)
    _ = _ := by ring

/-- Bound of `s_±²`. -/
lemma C5c_s {M h φ c : ℝ} (hM : 1 ≤ M) (hh : |h| ≤ M) (hφ : M⁻¹ ≤ φ) (hc : 0 ≤ c) (hcM : c ≤ M ^ 2) :
    sPl h φ c ^ 2 ≤ 6 * M ^ 4 ∧ sMi h φ c ^ 2 ≤ 6 * M ^ 4 := by
  have hM0 : 0 < M := by linarith
  have hMi : 0 < M⁻¹ := inv_pos.2 hM0
  have hφ0 : 0 < φ := hMi.trans_le hφ
  have hφi : φ⁻¹ ≤ M := by
    have := inv_anti₀ hMi hφ
    rwa [inv_inv] at this
  have ha : |h / φ| ≤ M ^ 2 := by
    rw [abs_div, abs_of_pos hφ0, div_eq_mul_inv]
    calc |h| * φ⁻¹ ≤ M * M := mul_le_mul hh hφi (inv_pos.2 hφ0).le hM0.le
      _ = M ^ 2 := by ring
  have ha2 : (h / φ) ^ 2 ≤ M ^ 4 := by
    have := sq_le_sq' (by linarith [(abs_le.1 ha).1]) (abs_le.1 ha).2
    calc _ ≤ _ := this
      _ = _ := by ring
  have hr : √((h / φ) ^ 2 + c) ^ 2 = (h / φ) ^ 2 + c := Real.sq_sqrt (by positivity)
  have hM2 : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  unfold sPl sMi
  generalize √((h / φ) ^ 2 + c) = r at *
  generalize h / φ = a at *
  constructor
  · nlinarith [sq_nonneg (a + r)]
  · nlinarith [sq_nonneg (a - r)]

/-- Non-negativity of `∫ (aQ + b/Q + d)²`, multiplied out. -/
lemma C5c_quad {Q : ℝ → ℝ} (hQ : Continuous Q) (hpos : ∀ θ, 0 < Q θ) (a b d : ℝ) :
    ∫ θ in (0:ℝ)..1, (a * Q θ + b * (Q θ)⁻¹ + d) ^ 2 =
      a ^ 2 * (∫ θ in (0:ℝ)..1, Q θ ^ 2) + b ^ 2 * (∫ θ in (0:ℝ)..1, (Q θ)⁻¹ ^ 2) + d ^ 2 + 2 * a * b
      + 2 * a * d * (∫ θ in (0:ℝ)..1, Q θ) + 2 * b * d * ∫ θ in (0:ℝ)..1, (Q θ)⁻¹ := by
  have hQi : Continuous fun θ => (Q θ)⁻¹ := hQ.inv₀ fun θ => (hpos θ).ne'
  have i1 : IntervalIntegrable (fun θ => a ^ 2 * Q θ ^ 2) volume 0 1 :=
    (continuous_const.mul (hQ.pow 2)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => b ^ 2 * (Q θ)⁻¹ ^ 2) volume 0 1 :=
    (continuous_const.mul (hQi.pow 2)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun _ : ℝ => d ^ 2 + 2 * a * b) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun θ => 2 * a * d * Q θ) volume 0 1 :=
    (continuous_const.mul hQ).intervalIntegrable _ _
  have i5 : IntervalIntegrable (fun θ => 2 * b * d * (Q θ)⁻¹) volume 0 1 :=
    (continuous_const.mul hQi).intervalIntegrable _ _
  have e : (fun θ => (a * Q θ + b * (Q θ)⁻¹ + d) ^ 2) = fun θ =>
      a ^ 2 * Q θ ^ 2 + b ^ 2 * (Q θ)⁻¹ ^ 2 + (d ^ 2 + 2 * a * b) + 2 * a * d * Q θ + 2 * b * d * (Q θ)⁻¹ := by
    funext θ
    have : Q θ * (Q θ)⁻¹ = 1 := mul_inv_cancel₀ (hpos θ).ne'
    linear_combination (2 * a * b) * this
  rw [e, intervalIntegral.integral_add (((i1.add i2).add i3).add i4) i5,
    intervalIntegral.integral_add ((i1.add i2).add i3) i4, intervalIntegral.integral_add (i1.add i2) i3,
    intervalIntegral.integral_add i1 i2]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  simp only [sub_zero, one_smul]
  ring

lemma C5c_quad_nonneg {Q : ℝ → ℝ} (hQ : Continuous Q) (hpos : ∀ θ, 0 < Q θ) (a b d : ℝ) :
    0 ≤ a ^ 2 * (∫ θ in (0:ℝ)..1, Q θ ^ 2) + b ^ 2 * (∫ θ in (0:ℝ)..1, (Q θ)⁻¹ ^ 2) + d ^ 2 + 2 * a * b
      + 2 * a * d * (∫ θ in (0:ℝ)..1, Q θ) + 2 * b * d * ∫ θ in (0:ℝ)..1, (Q θ)⁻¹ := by
  rw [← C5c_quad hQ hpos]
  exact intervalIntegral.integral_nonneg zero_le_one fun θ _ => sq_nonneg _

/-- The algebra: `u, v` are the relative variances of `Q` and `1/Q`. -/
lemma C5c_alg {p₁ p₂ q₁ q₂ A L : ℝ} (hL : 1 ≤ L) (hA : 0 ≤ A) (hp : L⁻¹ ≤ p₁) (hq : L⁻¹ ≤ q₁)
    (h : ∀ a b d : ℝ, 0 ≤ a ^ 2 * p₂ + b ^ 2 * q₂ + d ^ 2 + 2 * a * b + 2 * a * d * p₁ + 2 * b * d * q₁)
    (h1 : p₂ - 2 * p₁ + 1 = A) (h2 : q₂ - 2 * q₁ + 1 ≤ L ^ 2 * A) :
    let W := 2 * L ^ 4 * A
    |(p₂ / p₁ ^ 2 + 2 / (p₁ * q₁) + q₂ / q₁ ^ 2) / 4 - 1| ≤ W / 2 ∧
    |(p₂ / p₁ ^ 2 - q₂ / q₁ ^ 2) / 4| ≤ W / 4 ∧
    |(p₂ / p₁ ^ 2 - 2 / (p₁ * q₁) + q₂ / q₁ ^ 2) / 4| ≤ W / 2 := by
  intro W
  have hLi : 0 < L⁻¹ := inv_pos.2 (by linarith)
  have hp0 : 0 < p₁ := hLi.trans_le hp
  have hq0 : 0 < q₁ := hLi.trans_le hq
  have hpi : p₁⁻¹ ≤ L := by
    have := inv_anti₀ hLi hp
    rwa [inv_inv] at this
  have hqi : q₁⁻¹ ≤ L := by
    have := inv_anti₀ hLi hq
    rwa [inv_inv] at this
  have hpi0 : 0 < p₁⁻¹ := inv_pos.2 hp0
  have hqi0 : 0 < q₁⁻¹ := inv_pos.2 hq0
  have ep : p₁⁻¹ * p₁ = 1 := inv_mul_cancel₀ hp0.ne'
  have eq : q₁⁻¹ * q₁ = 1 := inv_mul_cancel₀ hq0.ne'
  have a1 := h p₁⁻¹ 0 (-1)
  have a2 := h 0 q₁⁻¹ (-1)
  have a3 := h p₁⁻¹ q₁⁻¹ (-2)
  have a4 := h p₁⁻¹ (-q₁⁻¹) 0
  have hp2 : p₁⁻¹ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hpi0.le hpi 2
  have hq2 : q₁⁻¹ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hqi0.le hqi 2
  have eP : p₂ / p₁ ^ 2 = p₁⁻¹ ^ 2 * p₂ := by field_simp
  have eQ : q₂ / q₁ ^ 2 = q₁⁻¹ ^ 2 * q₂ := by field_simp
  have eR : 2 / (p₁ * q₁) = 2 * p₁⁻¹ * q₁⁻¹ := by field_simp
  rw [eP, eQ, eR]
  have u1 : p₁⁻¹ ^ 2 * p₂ - 1 ≤ L ^ 2 * A := by
    have e1 : p₁⁻¹ ^ 2 * p₂ - 1 = p₁⁻¹ ^ 2 * (A - (p₁ - 1) ^ 2) := by
      rw [← h1]; linear_combination (p₁⁻¹ * p₁ + 1) * ep
    rw [e1]
    calc _ ≤ p₁⁻¹ ^ 2 * A := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (p₁ - 1)]) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hp2 hA
  have v1 : q₁⁻¹ ^ 2 * q₂ - 1 ≤ L ^ 4 * A := by
    have e1 : q₁⁻¹ ^ 2 * q₂ - 1 = q₁⁻¹ ^ 2 * ((q₂ - 2 * q₁ + 1) - (q₁ - 1) ^ 2) := by
      linear_combination (q₁⁻¹ * q₁ + 1) * eq
    rw [e1]
    calc _ ≤ q₁⁻¹ ^ 2 * (L ^ 2 * A) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (q₁ - 1)]) (sq_nonneg _)
      _ ≤ L ^ 2 * (L ^ 2 * A) := mul_le_mul_of_nonneg_right hq2 (by positivity)
      _ = _ := by ring
  have hL2 : L ^ 2 * A ≤ L ^ 4 * A :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by norm_num)) hA
  have hW : W = 2 * (L ^ 4 * A) := by simp only [W]; ring
  have b1 : 0 ≤ p₁⁻¹ ^ 2 * p₂ - 1 := by nlinarith
  have b2 : 0 ≤ q₁⁻¹ ^ 2 * q₂ - 1 := by nlinarith
  have b3 : 0 ≤ (p₁⁻¹ ^ 2 * p₂ - 1) + (q₁⁻¹ ^ 2 * q₂ - 1) + 2 * (p₁⁻¹ * q₁⁻¹ - 1) := by nlinarith
  have b4 : 0 ≤ (p₁⁻¹ ^ 2 * p₂ - 1) + (q₁⁻¹ ^ 2 * q₂ - 1) - 2 * (p₁⁻¹ * q₁⁻¹ - 1) := by nlinarith
  rw [hW]
  generalize p₁⁻¹ ^ 2 * p₂ = P at *
  generalize q₁⁻¹ ^ 2 * q₂ = R at *
  have eS : 2 * p₁⁻¹ * q₁⁻¹ = 2 * (p₁⁻¹ * q₁⁻¹) := by ring
  rw [eS]
  generalize p₁⁻¹ * q₁⁻¹ = S at *
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith

/-- The three moments from the bounds of `CC, CS, SS`. -/
lemma C5c_final {M j h φ c L A CC CS SS : ℝ} (hM : 1 ≤ M) (hj : 0 < j) (hjM : j ≤ M) (hh : |h| ≤ M)
    (hφ : M⁻¹ ≤ φ) (hc : 0 ≤ c) (hW : 0 ≤ 2 * L ^ 4 * A)
    (a1 : |CC - 1| ≤ 2 * L ^ 4 * A / 2) (a2 : |CS| ≤ 2 * L ^ 4 * A / 4) (a3 : |SS| ≤ 2 * L ^ 4 * A / 2) :
    |CC + 2 * CS * h / (√j * √(φ + h ^ 2 / j)) + SS * h ^ 2 / (j * √(φ + h ^ 2 / j) ^ 2) - 1|
      ≤ c + 4 * M ^ 2 * L ^ 4 * A ∧
    |CS * √j / √(φ + h ^ 2 / j) + SS * h / √(φ + h ^ 2 / j) ^ 2| ≤ c + 4 * M ^ 2 * L ^ 4 * A ∧
    |j * SS / √(φ + h ^ 2 / j) ^ 2 - c| ≤ c + 4 * M ^ 2 * L ^ 4 * A := by
  have hM0 : 0 < M := by linarith
  have hMi : 0 < M⁻¹ := inv_pos.2 hM0
  have hφ0 : 0 < φ := hMi.trans_le hφ
  have hφi : φ⁻¹ ≤ M := by
    have := inv_anti₀ hMi hφ
    rwa [inv_inv] at this
  have hN0 : 0 < φ + h ^ 2 / j := by positivity
  have hN : 0 < √(φ + h ^ 2 / j) := Real.sqrt_pos.2 hN0
  have hN2 : √(φ + h ^ 2 / j) ^ 2 = φ + h ^ 2 / j := Real.sq_sqrt hN0.le
  have hw : 0 < √j := Real.sqrt_pos.2 hj
  have hw2 : √j ^ 2 = j := Real.sq_sqrt hj.le
  have hNφ : (√(φ + h ^ 2 / j) ^ 2)⁻¹ ≤ M := by
    refine le_trans (inv_anti₀ hφ0 ?_) hφi
    rw [hN2]; have : 0 ≤ h ^ 2 / j := by positivity
    linarith
  have hjN : h ^ 2 ≤ j * √(φ + h ^ 2 / j) ^ 2 := by
    rw [hN2]
    have : j * (φ + h ^ 2 / j) = j * φ + h ^ 2 := by field_simp
    rw [this]; have := mul_pos hj hφ0; linarith
  generalize √(φ + h ^ 2 / j) = N at *
  have hNi : 0 < (N ^ 2)⁻¹ := by positivity
  -- the three factors
  have r1 : |h / (√j * N)| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, div_pow, mul_pow, hw2]
    exact (div_le_one (by positivity)).2 hjN
  have r1' : (h / (√j * N)) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 r1
  have r2 : |√j / N| ≤ M := by
    refine abs_le_of_sq_le_sq ?_ hM0.le
    rw [div_pow, hw2, div_eq_mul_inv, sq M]
    exact mul_le_mul hjM hNφ hNi.le hM0.le
  have r3 : |h / N ^ 2| ≤ M ^ 2 := by
    rw [abs_div, abs_of_pos (show 0 < N ^ 2 by positivity), div_eq_mul_inv, sq M]
    exact mul_le_mul hh hNφ hNi.le hM0.le
  have r4 : |j / N ^ 2| ≤ M ^ 2 := by
    rw [abs_of_pos (by positivity), div_eq_mul_inv, sq M]
    exact mul_le_mul hjM hNφ hNi.le hM0.le
  have e0 : 4 * M ^ 2 * L ^ 4 * A = 2 * M ^ 2 * (2 * L ^ 4 * A) := by ring
  rw [e0]
  generalize 2 * L ^ 4 * A = W at *
  have hMM : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hWM : W ≤ M ^ 2 * W := le_mul_of_one_le_left hW hMM
  have hWM2 : M * W ≤ M ^ 2 * W := mul_le_mul_of_nonneg_right hM2 hW
  have e1 : CC + 2 * CS * h / (√j * N) + SS * h ^ 2 / (j * N ^ 2) - 1
      = (CC - 1) + 2 * (CS * (h / (√j * N))) + SS * (h / (√j * N)) ^ 2 := by
    rw [div_pow, mul_pow, hw2]; ring
  have e2 : CS * √j / N + SS * h / N ^ 2 = CS * (√j / N) + SS * (h / N ^ 2) := by ring
  have e3 : j * SS / N ^ 2 = SS * (j / N ^ 2) := by ring
  rw [e1, e2, e3]
  have b1 : |CS * (h / (√j * N))| ≤ W / 4 * 1 := by
    rw [abs_mul]; exact mul_le_mul a2 r1 (abs_nonneg _) (by positivity)
  have b2 : |SS * (h / (√j * N)) ^ 2| ≤ W / 2 * 1 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (h / (√j * N)))]
    exact mul_le_mul a3 r1' (sq_nonneg _) (by positivity)
  have b3 : |CS * (√j / N)| ≤ W / 4 * M := by
    rw [abs_mul]; exact mul_le_mul a2 r2 (abs_nonneg _) (by positivity)
  have b4 : |SS * (h / N ^ 2)| ≤ W / 2 * M ^ 2 := by
    rw [abs_mul]; exact mul_le_mul a3 r3 (abs_nonneg _) (by positivity)
  have b5 : |SS * (j / N ^ 2)| ≤ W / 2 * M ^ 2 := by
    rw [abs_mul]; exact mul_le_mul a3 r4 (abs_nonneg _) (by positivity)
  rw [abs_le] at a1 b1 b2 b3 b4 b5
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith

/-- The three moments of the loop of a function `Q` between `1/L` and `L`. -/
lemma C5c_moments {M j h φ c L A : ℝ} {Q : ℝ → ℝ} (hM : 1 ≤ M) (hj : 0 < j) (hjM : j ≤ M) (hh : |h| ≤ M)
    (hφ : M⁻¹ ≤ φ) (hc : 0 ≤ c) (hL : 1 ≤ L) (hQ : Continuous Q) (hl : ∀ θ, L⁻¹ ≤ Q θ) (hu : ∀ θ, Q θ ≤ L)
    (hA : ∫ θ in (0:ℝ)..1, (Q θ - 1) ^ 2 = A) :
    |(∫ θ in (0:ℝ)..1, loopAl j h φ Q θ ^ 2) - 1| ≤ c + 4 * M ^ 2 * L ^ 4 * A ∧
    |∫ θ in (0:ℝ)..1, loopAl j h φ Q θ * loopGa j h φ Q θ| ≤ c + 4 * M ^ 2 * L ^ 4 * A ∧
    |(∫ θ in (0:ℝ)..1, loopGa j h φ Q θ ^ 2) - c| ≤ c + 4 * M ^ 2 * L ^ 4 * A := by
  have hM0 : 0 < M := by linarith
  have hMi : 0 < M⁻¹ := inv_pos.2 hM0
  have hφ0 : 0 < φ := hMi.trans_le hφ
  have hL0 : 0 < L := by linarith
  have hpos : ∀ θ, 0 < Q θ := fun θ => (inv_pos.2 hL0).trans_le (hl θ)
  have hQi : Continuous fun θ => (Q θ)⁻¹ := hQ.inv₀ fun θ => (hpos θ).ne'
  have hA0 : 0 ≤ A := by
    rw [← hA]; exact intervalIntegral.integral_nonneg zero_le_one fun θ _ => sq_nonneg _
  have hconst : ∫ _ in (0:ℝ)..1, L⁻¹ = L⁻¹ := by simp
  have hp : L⁻¹ ≤ ∫ θ in (0:ℝ)..1, Q θ := by
    conv_lhs => rw [← hconst]
    exact intervalIntegral.integral_mono_on zero_le_one (continuous_const.intervalIntegrable _ _)
      (hQ.intervalIntegrable _ _) fun θ _ => hl θ
  have hq : L⁻¹ ≤ ∫ θ in (0:ℝ)..1, (Q θ)⁻¹ := by
    conv_lhs => rw [← hconst]
    exact intervalIntegral.integral_mono_on zero_le_one (continuous_const.intervalIntegrable _ _)
      (hQi.intervalIntegrable _ _) fun θ _ => inv_anti₀ (hpos θ) (hu θ)
  have h1 : (∫ θ in (0:ℝ)..1, Q θ ^ 2) - 2 * (∫ θ in (0:ℝ)..1, Q θ) + 1 = A := by
    have e := C5c_quad hQ hpos 1 0 (-1)
    have e2 : (fun θ => (1 * Q θ + 0 * (Q θ)⁻¹ + -1) ^ 2) = fun θ => (Q θ - 1) ^ 2 := by funext θ; ring
    rw [e2, hA] at e
    rw [e]; ring
  have h2 : (∫ θ in (0:ℝ)..1, (Q θ)⁻¹ ^ 2) - 2 * (∫ θ in (0:ℝ)..1, (Q θ)⁻¹) + 1 ≤ L ^ 2 * A := by
    have e := C5c_quad hQ hpos 0 1 (-1)
    have e2 : ∫ θ in (0:ℝ)..1, (0 * Q θ + 1 * (Q θ)⁻¹ + -1) ^ 2 ≤ ∫ θ in (0:ℝ)..1, L ^ 2 * (Q θ - 1) ^ 2 := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun θ _ => ?_
      · exact ((((continuous_const.mul hQ).add (continuous_const.mul hQi)).add continuous_const).pow 2).intervalIntegrable _ _
      · exact (continuous_const.mul ((hQ.sub continuous_const).pow 2)).intervalIntegrable _ _
      · have hi : (Q θ)⁻¹ ≤ L := by
          have := inv_anti₀ (inv_pos.2 hL0) (hl θ)
          rwa [inv_inv] at this
        have hi2 : (Q θ)⁻¹ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (inv_pos.2 (hpos θ)).le hi 2
        have e3 : (0 * Q θ + 1 * (Q θ)⁻¹ + -1) ^ 2 = (Q θ)⁻¹ ^ 2 * (Q θ - 1) ^ 2 := by
          have := (hpos θ).ne'
          field_simp; ring
        rw [e3]
        exact mul_le_mul_of_nonneg_right hi2 (sq_nonneg _)
    rw [e, intervalIntegral.integral_const_mul, hA] at e2
    linarith
  obtain ⟨a1, a2, a3⟩ := C5c_alg hL hA0 hp hq (fun a b d => C5c_quad_nonneg hQ hpos a b d) h1 h2
  obtain ⟨m1, m2, m3⟩ := loop_moments_eq (h := h) hj hφ0 hQ hpos
  rw [m1, m2, m3]
  generalize (∫ θ in (0:ℝ)..1, Q θ) = p₁ at *
  generalize (∫ θ in (0:ℝ)..1, Q θ ^ 2) = p₂ at *
  generalize (∫ θ in (0:ℝ)..1, (Q θ)⁻¹) = q₁ at *
  generalize (∫ θ in (0:ℝ)..1, (Q θ)⁻¹ ^ 2) = q₂ at *
  exact C5c_final hM hj hjM hh hφ hc (by positivity) a1 a2 a3

/-- `Q` lies between `1/L` and `L`, and `∫(Q-1)² ≤ λ₊(X₊-1)² + λ₋(X₋-1)² + L²δ`. -/
lemma C5c_Q {Φ : ℝ × ℝ → ℝ} {c₁ lmin δ : ℝ} (q : LPar) {L Xp Xm l : ℝ} (hL : 1 ≤ L)
    (hΦ : StepApprox lmin δ Φ)
    (eXp : expAngle q.1 q.2.1 q.2.2.1 q.2.2.2 (sPl q.2.1 q.2.2.1 q.2.2.2) = Xp)
    (eXm : expAngle q.1 q.2.1 q.2.2.1 q.2.2.2 (sMi q.2.1 q.2.2.1 q.2.2.2) = Xm)
    (el : lamPl q.2.1 q.2.2.1 q.2.2.2 = l) (h1 : lmin ≤ l) (h2 : l ≤ 1 - lmin)
    (hm : L⁻¹ ≤ Xm) (hm1 : Xm ≤ 1) (hp1 : 1 ≤ Xp) (hp : Xp ≤ L) :
    Continuous (loopQ Φ c₁ q) ∧ (∀ θ, L⁻¹ ≤ loopQ Φ c₁ q θ) ∧ (∀ θ, loopQ Φ c₁ q θ ≤ L) ∧
    ∫ θ in (0:ℝ)..1, (loopQ Φ c₁ q θ - 1) ^ 2 ≤ l * (Xp - 1) ^ 2 + (1 - l) * (Xm - 1) ^ 2 + L ^ 2 * δ := by
  have hL0 : 0 < L := by linarith
  have hXm : 0 < Xm := (inv_pos.2 hL0).trans_le hm
  have hLi1 : L⁻¹ ≤ 1 := hm.trans hm1
  have h0' : 0 ≤ Real.smoothTransition ((q.2.2.2 - c₁) / c₁) := Real.smoothTransition.nonneg _
  have h1' : Real.smoothTransition ((q.2.2.2 - c₁) / c₁) ≤ 1 := Real.smoothTransition.le_one _
  have hf : ∀ θ, loopQ Φ c₁ q θ =
      1 + Real.smoothTransition ((q.2.2.2 - c₁) / c₁) * (Xm + (Xp - Xm) * Φ (θ, l) - 1) := by
    intro θ; unfold loopQ; rw [eXp, eXm, el]
  generalize Real.smoothTransition ((q.2.2.2 - c₁) / c₁) = χ at *
  have hΦ1 : Continuous fun θ : ℝ => Φ (θ, l) := hΦ.1.continuous.comp (continuous_id.prodMk continuous_const)
  have hcont : Continuous (loopQ Φ c₁ q) := by
    rw [show loopQ Φ c₁ q = fun θ => 1 + χ * (Xm + (Xp - Xm) * Φ (θ, l) - 1) from funext hf]
    exact continuous_const.add (continuous_const.mul
      ((continuous_const.add (continuous_const.mul hΦ1)).sub continuous_const))
  have hin : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Xm ≤ Xm + (Xp - Xm) * s ∧ Xm + (Xp - Xm) * s ≤ Xp := by
    intro s hs0 hs1
    have : 0 ≤ Xp - Xm := by linarith
    constructor
    · have := mul_nonneg this hs0; linarith
    · have := mul_le_mul_of_nonneg_left hs1 this; linarith
  refine ⟨hcont, fun θ => ?_, fun θ => ?_, ?_⟩
  · obtain ⟨g1, g2⟩ := hin _ (hΦ.2.2.1 (θ, l)).1 (hΦ.2.2.1 (θ, l)).2
    rw [hf]
    nlinarith [mul_nonneg h0' (sub_nonneg.2 g1), mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 hm1)]
  · obtain ⟨g1, g2⟩ := hin _ (hΦ.2.2.1 (θ, l)).1 (hΦ.2.2.1 (θ, l)).2
    rw [hf]
    nlinarith [mul_nonneg h0' (sub_nonneg.2 g2), mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 hp1)]
  · have hG : Continuous fun s : ℝ => (Xm + (Xp - Xm) * s - 1) ^ 2 :=
      ((continuous_const.add (continuous_const.mul continuous_id)).sub continuous_const).pow 2
    have hS := hΦ.2.2.2 l h1 h2 (fun s => (Xm + (Xp - Xm) * s - 1) ^ 2) hG (L ^ 2) (by
      intro s hs
      obtain ⟨g1, g2⟩ := hin s hs.1 hs.2
      show |(Xm + (Xp - Xm) * s - 1) ^ 2| ≤ L ^ 2
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith) (by linarith))
    have hS2 := (abs_le.1 hS).2
    have hle : ∫ θ in (0:ℝ)..1, (loopQ Φ c₁ q θ - 1) ^ 2
        ≤ ∫ θ in (0:ℝ)..1, (Xm + (Xp - Xm) * Φ (θ, l) - 1) ^ 2 := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (((hcont.sub continuous_const).pow 2).intervalIntegrable _ _)
        ((hG.comp hΦ1).intervalIntegrable _ _) fun θ _ => ?_
      rw [hf]
      have e : (1 + χ * (Xm + (Xp - Xm) * Φ (θ, l) - 1) - 1) ^ 2
          = χ ^ 2 * (Xm + (Xp - Xm) * Φ (θ, l) - 1) ^ 2 := by ring
      rw [e]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h0' h1')
    have e1 : l * (Xm + (Xp - Xm) * 1 - 1) ^ 2 + (1 - l) * (Xm + (Xp - Xm) * 0 - 1) ^ 2
        = l * (Xp - 1) ^ 2 + (1 - l) * (Xm - 1) ^ 2 := by ring
    simp only [e1] at hS2
    linarith

/-- **C5c. Small amplitudes.** `|Q - 1|` is at most the same quantity for the smoothed step, so
`∫(Q-1)² ≤ λ₊(X₊-1)² + λ₋(X₋-1)² + Kδ ≤ K(c + δ)`, since `(X_± - 1)² ≤ K(s_±² + c²)` and `λ₊s₊² + λ₋s₋² = c`.
Hence `∫(α-1)², ∫γ² ≤ K(c + δ)`; and `∫α² - 1 = ∫(α-1)²`, `∫αγ = ∫(α-1)γ` by C3. -/
theorem loop_moments_small : ∃ K : ℝ → ℝ, Monotone K ∧ (∀ M, 1 ≤ K M) ∧ ∀ (M : ℝ) (q : LPar) (Φ : ℝ × ℝ → ℝ)
    (c₁ lmin δ : ℝ), 1 ≤ M → LoopDom M q → 0 < c₁ → c₁ < q.2.2.2 → 0 < lmin → 0 < δ → StepApprox lmin δ Φ →
      lmin ≤ lamPl q.2.1 q.2.2.1 q.2.2.2 → lamPl q.2.1 q.2.2.1 q.2.2.2 ≤ 1 - lmin →
      MomErr Φ c₁ q (K M * (q.2.2.2 + δ)) := by
  refine ⟨fun M => 5 * 10 ^ 6 * (max M 1) ^ 26, ?_, ?_, ?_⟩
  · intro a b hab
    have : max a 1 ≤ max b 1 := max_le_max_right 1 hab
    have h1 : (0:ℝ) ≤ max a 1 := zero_le_one.trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 this 26) (by norm_num)
  · intro M
    have : (1:ℝ) ≤ (max M 1) ^ 26 := one_le_pow₀ (le_max_right _ _)
    show (1:ℝ) ≤ 5 * 10 ^ 6 * (max M 1) ^ 26
    linarith
  intro M q Φ c₁ lmin δ hM hq hc₁ hc hl0 hδ hΦ hl1 hl2
  show MomErr Φ c₁ q (5 * 10 ^ 6 * (max M 1) ^ 26 * (q.2.2.2 + δ))
  rw [max_eq_left hM]
  obtain ⟨hj, hjM, hh, hφ, hφM, hc0, hm⟩ := hq
  have hM0 : 0 < M := by linarith
  have hMi : 0 < M⁻¹ := inv_pos.2 hM0
  have hcp : 0 < q.2.2.2 := hc₁.trans hc
  have hj0 : 0 < q.1 := hMi.trans_le hj
  have hφ0 : 0 < q.2.2.1 := hMi.trans_le hφ
  have hm0 : 0 < q.1 - q.2.2.2 * q.2.2.1 := hMi.trans_le hm
  have hcM : q.2.2.2 ≤ M ^ 2 := by
    have h1 : q.2.2.2 * M⁻¹ ≤ M := by
      have := mul_le_mul_of_nonneg_left hφ hc0
      linarith
    calc q.2.2.2 = q.2.2.2 * M⁻¹ * M := by field_simp
      _ ≤ M * M := mul_le_mul_of_nonneg_right h1 hM0.le
      _ = M ^ 2 := by ring
  obtain ⟨l0, l1, xm0, xm1, xp1, -, -, -, mom2, hX⟩ := two_points (h := q.2.1) hj0 hφ0 hcp hm0
  obtain ⟨s1, s2⟩ := C5c_s hM hh hφ hc0 hcM
  have hNsq : √(q.2.2.1 + q.2.1 ^ 2 / q.1) ^ 2 = q.2.2.1 + q.2.1 ^ 2 / q.1 := Real.sq_sqrt (by positivity)
  have hNsq' : (-√(q.2.2.1 + q.2.1 ^ 2 / q.1)) ^ 2 = q.2.2.1 + q.2.1 ^ 2 / q.1 := by rw [neg_sq, hNsq]
  have hbd : ∀ s : ℝ, s ^ 2 ≤ 6 * M ^ 4 → ∀ y : ℝ, (y - 1) ^ 2 ≤ 2 * M ^ 2 * q.2.2.2 + 12 * M ^ 4 * s ^ 2 →
      y ≤ 10 * M ^ 4 := by
    intro s hs y hy
    have hM4 : 1 ≤ M ^ 4 := one_le_pow₀ hM
    have h1 : (y - 1) ^ 2 ≤ (9 * M ^ 4) ^ 2 := by
      have k1 : 2 * M ^ 2 * q.2.2.2 ≤ 2 * M ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left hcM (by positivity)
      have k2 : 12 * M ^ 4 * s ^ 2 ≤ 12 * M ^ 4 * (6 * M ^ 4) := mul_le_mul_of_nonneg_left hs (by positivity)
      have k3 : M ^ 4 ≤ M ^ 4 * M ^ 4 := le_mul_of_one_le_left (by positivity) hM4
      nlinarith
    have h2 := abs_le_of_sq_le_sq h1 (by positivity)
    have h3 := (abs_le.1 h2).2
    linarith
  -- `X_±` and `1/X_±`
  have hXs : ∀ s ∈ ({sPl q.2.1 q.2.2.1 q.2.2.2, sMi q.2.1 q.2.2.1 q.2.2.2} : Set ℝ),
      (expAngle q.1 q.2.1 q.2.2.1 q.2.2.2 s - 1) ^ 2 ≤ 2 * M ^ 2 * q.2.2.2 + 12 * M ^ 4 * s ^ 2 ∧
      ((expAngle q.1 q.2.1 q.2.2.1 q.2.2.2 s)⁻¹ - 1) ^ 2 ≤ 2 * M ^ 2 * q.2.2.2 + 12 * M ^ 4 * s ^ 2 := by
    intro s hs
    obtain ⟨x1, x2⟩ := hX s hs
    refine ⟨C5c_X hM hj hh hφ0 hφM hc0 hm hNsq, ?_⟩
    have e : (expAngle q.1 q.2.1 q.2.2.1 q.2.2.2 s)⁻¹
        = (√q.1 - s * q.2.1 / √q.1 + s * -√(q.2.2.1 + q.2.1 ^ 2 / q.1)) / √(q.1 - q.2.2.2 * q.2.2.1) := by
      linear_combination x1 - x2
    rw [e]
    exact C5c_X hM hj hh hφ0 hφM hc0 hm hNsq'
  obtain ⟨xp2, -⟩ := hXs _ (Set.mem_insert _ _)
  obtain ⟨xm2, xm3⟩ := hXs _ (Set.mem_insert_of_mem _ rfl)
  have xpL := hbd _ s1 _ xp2
  have xmL : (10 * M ^ 4)⁻¹ ≤ expAngle q.1 q.2.1 q.2.2.1 q.2.2.2 (sMi q.2.1 q.2.2.1 q.2.2.2) := by
    have := inv_anti₀ (inv_pos.2 xm0) (hbd _ s2 _ xm3)
    rwa [inv_inv] at this
  have hM4 : 1 ≤ M ^ 4 := one_le_pow₀ hM
  have hL : 1 ≤ 10 * M ^ 4 := by linarith
  obtain ⟨c1, c2, c3, c4⟩ := C5c_Q (c₁ := c₁) q hL hΦ rfl rfl rfl hl1 hl2 xmL xm1 xp1 xpL
  have hA : ∫ θ in (0:ℝ)..1, (loopQ Φ c₁ q θ - 1) ^ 2 ≤ 100 * M ^ 8 * (q.2.2.2 + δ) := by
    have k1 := mul_le_mul_of_nonneg_left xp2 l0.le
    have k2 := mul_le_mul_of_nonneg_left xm2 (sub_nonneg.2 l1.le)
    have k3 : M ^ 2 * q.2.2.2 ≤ M ^ 8 * q.2.2.2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hc0
    have k4 : M ^ 4 * q.2.2.2 ≤ M ^ 8 * q.2.2.2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hc0
    have k5 : 0 ≤ M ^ 8 * q.2.2.2 := by positivity
    refine c4.trans ?_
    have e : lamPl q.2.1 q.2.2.1 q.2.2.2 * (2 * M ^ 2 * q.2.2.2 + 12 * M ^ 4 * sPl q.2.1 q.2.2.1 q.2.2.2 ^ 2)
        + (1 - lamPl q.2.1 q.2.2.1 q.2.2.2) * (2 * M ^ 2 * q.2.2.2 + 12 * M ^ 4 * sMi q.2.1 q.2.2.1 q.2.2.2 ^ 2)
        = 2 * (M ^ 2 * q.2.2.2) + 12 * (M ^ 4 * q.2.2.2) := by
      linear_combination (12 * M ^ 4) * mom2
    have e2 : (10 * M ^ 4) ^ 2 * δ = 100 * (M ^ 8 * δ) := by ring
    have e3 : 100 * M ^ 8 * (q.2.2.2 + δ) = 100 * (M ^ 8 * q.2.2.2) + 100 * (M ^ 8 * δ) := by ring
    rw [e2, e3]
    linarith
  obtain ⟨d1, d2, d3⟩ := C5c_moments (c := q.2.2.2) hM hj0 hjM hh hφ hc0 hL c1 c2 c3 rfl
  have hfin : q.2.2.2 + 4 * M ^ 2 * (10 * M ^ 4) ^ 4 * (∫ θ in (0:ℝ)..1, (loopQ Φ c₁ q θ - 1) ^ 2)
      ≤ 5 * 10 ^ 6 * M ^ 26 * (q.2.2.2 + δ) := by
    have k1 : 4 * M ^ 2 * (10 * M ^ 4) ^ 4 * (∫ θ in (0:ℝ)..1, (loopQ Φ c₁ q θ - 1) ^ 2)
        ≤ 4 * M ^ 2 * (10 * M ^ 4) ^ 4 * (100 * M ^ 8 * (q.2.2.2 + δ)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have k2 : q.2.2.2 + δ ≤ M ^ 26 * (q.2.2.2 + δ) := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hM)
    have e : 4 * M ^ 2 * (10 * M ^ 4) ^ 4 * (100 * M ^ 8 * (q.2.2.2 + δ))
        = 4 * 10 ^ 6 * (M ^ 26 * (q.2.2.2 + δ)) := by ring
    have e2 : 5 * 10 ^ 6 * M ^ 26 * (q.2.2.2 + δ) = 5 * 10 ^ 6 * (M ^ 26 * (q.2.2.2 + δ)) := by ring
    rw [e] at k1
    rw [e2]
    linarith
  exact ⟨d1.trans hfin, d2.trans hfin, d3.trans hfin⟩

/-! Helper lemmas for C5d. -/

/-- Bounds of the parameters by `M`. -/
lemma C5d_params {M j h φ c : ℝ} (hM : 1 ≤ M) (hq : LoopDom M (j, h, φ, c)) (hc : 0 < c) :
    √j ≤ M ∧ (√j)⁻¹ ≤ M ∧ (√(j - c * φ))⁻¹ ≤ M ∧ φ⁻¹ ≤ M ∧ |h| ≤ M ∧
    |sPl h φ c| ≤ 3 * M ^ 2 ∧ |sMi h φ c| ≤ 3 * M ^ 2 := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := hq
  simp only at d1 d2 d3 d4 d5 d6 d7
  have hM0 : 0 < M := by linarith
  have hMi : 0 < M⁻¹ := inv_pos.2 hM0
  have hMi1 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  have hφ : 0 < φ := hMi.trans_le d4
  have hφi : φ⁻¹ ≤ M := by rw [inv_le_comm₀ hφ hM0]; exact d4
  have hsq : ∀ x, M⁻¹ ≤ x → (√x)⁻¹ ≤ M := fun x hx => by
    have h1 : M⁻¹ ≤ √x := Real.le_sqrt_of_sq_le (by nlinarith)
    exact inv_le_of_inv_le₀ hM0 h1
  have ha : |h / φ| ≤ M ^ 2 := by
    rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.2 hφ), sq]
    exact mul_le_mul d3 hφi (inv_pos.2 hφ).le hM0.le
  have hcM : c ≤ M ^ 2 := by
    have h1 : c * φ ≤ M := by linarith
    calc c = c * φ * φ⁻¹ := by field_simp
      _ ≤ M * M := mul_le_mul h1 hφi (inv_pos.2 hφ).le hM0.le
      _ = M ^ 2 := by ring
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hr : √((h / φ) ^ 2 + c) ≤ 2 * M ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : (h / φ) ^ 2 ≤ (M ^ 2) ^ 2 := by
      rw [← sq_abs (h / φ)]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    nlinarith
  have hr0 : 0 ≤ √((h / φ) ^ 2 + c) := Real.sqrt_nonneg _
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  refine ⟨Real.sqrt_le_iff.2 ⟨hM0.le, by nlinarith⟩, hsq _ d1, hsq _ d7, hφi, d3, ?_, ?_⟩
  · unfold sPl; rw [abs_le]; constructor <;> linarith
  · unfold sMi; rw [abs_le]; constructor <;> linarith

/-- `X + X⁻¹ ≤ 8 M⁵`, from the formula for `cosh`. -/
lemma C5d_bound {M w w' h s X : ℝ} (hM : 1 ≤ M) (hw0 : 0 ≤ w) (hw : w ≤ M) (hwi : w⁻¹ ≤ M) (hw' : 0 < w')
    (hwi' : w'⁻¹ ≤ M) (hh : |h| ≤ M) (hs : |s| ≤ 3 * M ^ 2) (hX : 0 < X)
    (e : (X + X⁻¹) / 2 = (w - s * h / w) / w') : X ≤ 8 * M ^ 5 ∧ X⁻¹ ≤ 8 * M ^ 5 := by
  have hM0 : 0 < M := by linarith
  have h1 : |s * h / w| ≤ 3 * M ^ 4 := by
    rw [div_eq_mul_inv, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hw0)]
    calc |s| * |h| * w⁻¹ ≤ (3 * M ^ 2 * M) * M :=
          mul_le_mul (mul_le_mul hs hh (abs_nonneg _) (by positivity)) hwi (inv_nonneg.2 hw0) (by positivity)
      _ = 3 * M ^ 4 := by ring
  have h2 : M ≤ M ^ 4 := le_self_pow₀ hM (by norm_num)
  have h3 : w - s * h / w ≤ 4 * M ^ 4 := by have := (abs_le.1 h1).1; linarith
  have h4 : (w - s * h / w) / w' ≤ 4 * M ^ 4 * M := by
    rw [div_eq_mul_inv]
    exact mul_le_mul h3 hwi' (inv_pos.2 hw').le (by positivity)
  have h5 : 0 < X⁻¹ := inv_pos.2 hX
  have h6 : 4 * M ^ 4 * M = 4 * M ^ 5 := by ring
  constructor <;> linarith

/-- `Q` for `c ≥ 2c₁`. -/
lemma C5d_Q {Φ : ℝ × ℝ → ℝ} {c₁ j h φ c : ℝ} (hc₁ : 0 < c₁) (hc : 2 * c₁ ≤ c) :
    loopQ Φ c₁ (j, h, φ, c) = fun θ => expAngle j h φ c (sMi h φ c)
      + (expAngle j h φ c (sPl h φ c) - expAngle j h φ c (sMi h φ c)) * Φ (θ, lamPl h φ c) := by
  funext θ
  unfold loopQ
  dsimp only
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hc₁]; linarith)]
  ring

/-- The four integrals of the smoothed step. -/
lemma C5d_integrals {lmin δ : ℝ} {Φ : ℝ × ℝ → ℝ} (hΦ : StepApprox lmin δ Φ) {l Xm Xp L : ℝ} (h1 : lmin ≤ l)
    (h2 : l ≤ 1 - lmin) (hm : 0 < Xm) (hmp : Xm ≤ Xp) (hL : Xp ≤ L) (hL' : Xm⁻¹ ≤ L) :
    |(∫ θ in (0:ℝ)..1, (Xm + (Xp - Xm) * Φ (θ, l))) - (l * Xp + (1 - l) * Xm)| ≤ L * δ ∧
    |(∫ θ in (0:ℝ)..1, (Xm + (Xp - Xm) * Φ (θ, l))⁻¹) - (l * Xp⁻¹ + (1 - l) * Xm⁻¹)| ≤ L * δ ∧
    |(∫ θ in (0:ℝ)..1, (Xm + (Xp - Xm) * Φ (θ, l)) ^ 2) - (l * Xp ^ 2 + (1 - l) * Xm ^ 2)| ≤ L ^ 2 * δ ∧
    |(∫ θ in (0:ℝ)..1, (Xm + (Xp - Xm) * Φ (θ, l))⁻¹ ^ 2) - (l * Xp⁻¹ ^ 2 + (1 - l) * Xm⁻¹ ^ 2)| ≤ L ^ 2 * δ := by
  obtain ⟨-, -, hb, H⟩ := hΦ
  have H := H l h1 h2
  have hs : ∀ s ∈ Set.Icc (0:ℝ) 1, Xm ≤ Xm + (Xp - Xm) * s ∧ Xm + (Xp - Xm) * s ≤ Xp := fun s hs => by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 hmp) hs.1]
    · nlinarith [mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.2 hmp)]
  have hmax : ∀ s ∈ Set.Icc (0:ℝ) 1, max (Xm + (Xp - Xm) * s) Xm = Xm + (Xp - Xm) * s := fun s h =>
    max_eq_left (hs s h).1
  have hmax1 : max (Xm + (Xp - Xm) * 1) Xm = Xp := by rw [hmax 1 (by simp)]; ring
  have hmax0 : max (Xm + (Xp - Xm) * 0) Xm = Xm := by rw [hmax 0 (by simp)]; ring
  have hc : Continuous fun s : ℝ => max (Xm + (Xp - Xm) * s) Xm := by fun_prop
  have hci : Continuous fun s : ℝ => (max (Xm + (Xp - Xm) * s) Xm)⁻¹ :=
    hc.inv₀ fun s => (hm.trans_le (le_max_right _ _)).ne'
  have bd : ∀ s ∈ Set.Icc (0:ℝ) 1, |max (Xm + (Xp - Xm) * s) Xm| ≤ L := fun s h => by
    rw [hmax s h, abs_of_pos (hm.trans_le (hs s h).1)]; exact (hs s h).2.trans hL
  have bdi : ∀ s ∈ Set.Icc (0:ℝ) 1, |(max (Xm + (Xp - Xm) * s) Xm)⁻¹| ≤ L := fun s h => by
    rw [hmax s h, abs_of_pos (inv_pos.2 (hm.trans_le (hs s h).1))]
    exact (inv_anti₀ hm (hs s h).1).trans hL'
  have hz : ∀ θ, Φ (θ, l) ∈ Set.Icc (0:ℝ) 1 := fun θ => hb (θ, l)
  have k1 := H _ hc L bd
  have k2 := H _ hci L bdi
  have k3 := H (fun s => max (Xm + (Xp - Xm) * s) Xm ^ 2) (hc.pow 2) (L ^ 2) fun s h => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bd s h) 2
  have k4 := H (fun s => (max (Xm + (Xp - Xm) * s) Xm)⁻¹ ^ 2) (hci.pow 2) (L ^ 2) fun s h => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bdi s h) 2
  simp only [hmax _ (hz _), hmax1, hmax0] at k1 k2 k3 k4
  exact ⟨k1, k2, k3, k4⟩

/-- Difference of two quotients. -/
lemma C5d_div {L δ x y u v : ℝ} (hL : 1 ≤ L) (hu : (L ^ 2)⁻¹ ≤ u) (hv : (L ^ 2)⁻¹ ≤ v)
    (hv' : v ≤ L ^ 2) (hy : |y| ≤ L ^ 2) (hxy : |x - y| ≤ L ^ 2 * δ) (huv : |v - u| ≤ 2 * L ^ 2 * δ) :
    |x / u - y / v| ≤ 3 * L ^ 8 * δ := by
  have hL0 : 0 < L := by linarith
  have hi : 0 < (L ^ 2)⁻¹ := by positivity
  have hu0 : 0 < u := hi.trans_le hu
  have hv0 : 0 < v := hi.trans_le hv
  have hui : u⁻¹ ≤ L ^ 2 := inv_le_of_inv_le₀ (by positivity) hu
  have hvi : v⁻¹ ≤ L ^ 2 := inv_le_of_inv_le₀ (by positivity) hv
  have e : x / u - y / v = ((x - y) * v + y * (v - u)) * (u⁻¹ * v⁻¹) := by field_simp; ring
  have h1 : |(x - y) * v + y * (v - u)| ≤ 3 * L ^ 4 * δ := by
    calc |(x - y) * v + y * (v - u)| ≤ |(x - y) * v| + |y * (v - u)| := abs_add_le _ _
      _ = |x - y| * v + |y| * |v - u| := by rw [abs_mul, abs_mul, abs_of_pos hv0]
      _ ≤ (L ^ 2 * δ) * L ^ 2 + L ^ 2 * (2 * L ^ 2 * δ) :=
        add_le_add (mul_le_mul hxy hv' hv0.le ((abs_nonneg _).trans hxy))
          (mul_le_mul hy huv (abs_nonneg _) (by positivity))
      _ = 3 * L ^ 4 * δ := by ring
  rw [e, abs_mul, abs_of_pos (mul_pos (inv_pos.2 hu0) (inv_pos.2 hv0))]
  calc _ ≤ (3 * L ^ 4 * δ) * (L ^ 2 * L ^ 2) :=
        mul_le_mul h1 (mul_le_mul hui hvi (inv_pos.2 hv0).le (by positivity))
          (mul_pos (inv_pos.2 hu0) (inv_pos.2 hv0)).le ((abs_nonneg _).trans h1)
    _ = 3 * L ^ 8 * δ := by ring

/-- The three quotients of C5a, compared with those of the step function. -/
lemma C5d_quot {L δ p₁ q₁ p₂ q₂ μ P₂ Q₂ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) (hp : L⁻¹ ≤ p₁) (hq : L⁻¹ ≤ q₁)
    (hμ : L⁻¹ ≤ μ) (hp' : p₁ ≤ L) (hq' : q₁ ≤ L) (hμ' : μ ≤ L) (hP : |P₂| ≤ L ^ 2) (hQ : |Q₂| ≤ L ^ 2)
    (e1 : |p₁ - μ| ≤ L * δ) (e2 : |q₁ - μ| ≤ L * δ) (e3 : |p₂ - P₂| ≤ L ^ 2 * δ) (e4 : |q₂ - Q₂| ≤ L ^ 2 * δ) :
    |p₂ / p₁ ^ 2 - P₂ / μ ^ 2| ≤ 3 * L ^ 8 * δ ∧ |1 / (p₁ * q₁) - 1 / μ ^ 2| ≤ 3 * L ^ 8 * δ ∧
    |q₂ / q₁ ^ 2 - Q₂ / μ ^ 2| ≤ 3 * L ^ 8 * δ := by
  have hL0 : 0 < L := by linarith
  have hi : 0 < L⁻¹ := inv_pos.2 hL0
  have lo : ∀ a b : ℝ, L⁻¹ ≤ a → L⁻¹ ≤ b → (L ^ 2)⁻¹ ≤ a * b := fun a b ha hb => by
    rw [← inv_pow, sq]; exact mul_le_mul ha hb hi.le (hi.le.trans ha)
  have key : ∀ a b : ℝ, 0 < a → a ≤ L → |a - μ| ≤ L * δ → |b - μ| ≤ L * δ → |μ ^ 2 - a * b| ≤ 2 * L ^ 2 * δ := by
    intro a b ha haL h1 h2
    have hμ0 : 0 < μ := hi.trans_le hμ
    have e : μ ^ 2 - a * b = -((a - μ) * μ + a * (b - μ)) := by ring
    rw [e, abs_neg]
    calc _ ≤ |(a - μ) * μ| + |a * (b - μ)| := abs_add_le _ _
      _ = |a - μ| * μ + a * |b - μ| := by rw [abs_mul, abs_mul, abs_of_pos hμ0, abs_of_pos ha]
      _ ≤ (L * δ) * L + L * (L * δ) :=
        add_le_add (mul_le_mul h1 hμ' hμ0.le (by positivity)) (mul_le_mul haL h2 (abs_nonneg _) hL0.le)
      _ = 2 * L ^ 2 * δ := by ring
  have hμ2 : (L ^ 2)⁻¹ ≤ μ ^ 2 := by rw [sq μ]; exact lo _ _ hμ hμ
  have hμ2' : μ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (hi.le.trans hμ) hμ' 2
  have hp0 : 0 < p₁ := hi.trans_le hp
  have hq0 : 0 < q₁ := hi.trans_le hq
  refine ⟨C5d_div hL ?_ hμ2 hμ2' hP e3 ?_, C5d_div hL (lo _ _ hp hq) hμ2 hμ2' ?_ ?_ (key _ _ hp0 hp' e1 e2),
    C5d_div hL ?_ hμ2 hμ2' hQ e4 ?_⟩
  · rw [sq p₁]; exact lo _ _ hp hp
  · rw [sq p₁]; exact key _ _ hp0 hp' e1 e1
  · rw [abs_one]; exact one_le_pow₀ hL
  · rw [sub_self, abs_zero]; positivity
  · rw [sq q₁]; exact lo _ _ hq hq
  · rw [sq q₁]; exact key _ _ hq0 hq' e2 e2

/-- For the step function the moments are `1, 0, c`. -/
lemma C5d_step {j h φ c : ℝ} (hj : 0 < j) (hφ : 0 < φ) (hc : 0 < c) (hm : 0 < j - c * φ) {l Xp Xm μ N : ℝ}
    (hl : l = lamPl h φ c) (hXp : Xp = expAngle j h φ c (sPl h φ c)) (hXm : Xm = expAngle j h φ c (sMi h φ c))
    (hμ : μ = √j / √(j - c * φ)) (hN : N = √(φ + h ^ 2 / j)) {A B D : ℝ}
    (hA : A = (l * Xp ^ 2 + (1 - l) * Xm ^ 2) / μ ^ 2) (hB : B = 1 / μ ^ 2)
    (hD : D = (l * Xp⁻¹ ^ 2 + (1 - l) * Xm⁻¹ ^ 2) / μ ^ 2) :
    (A + 2 * B + D) / 4 + 2 * ((A - D) / 4) * h / (√j * N) + (A - 2 * B + D) / 4 * h ^ 2 / (j * N ^ 2) = 1 ∧
    (A - D) / 4 * √j / N + (A - 2 * B + D) / 4 * h / N ^ 2 = 0 ∧
    j * ((A - 2 * B + D) / 4) / N ^ 2 = c := by
  obtain ⟨-, -, t3, -, t5, -, -, E1, E2, t10⟩ := two_points (h := h) hj hφ hc hm
  obtain ⟨cp, sp⟩ := t10 _ (Or.inl rfl)
  obtain ⟨cm, sm⟩ := t10 _ (Or.inr rfl)
  rw [← hXp] at cp sp t5
  rw [← hXm] at cm sm t3
  rw [← hN] at sp sm
  rw [← hl] at E1 E2
  have hw : 0 < √j := Real.sqrt_pos.2 hj
  have hw2 : √j ^ 2 = j := Real.sq_sqrt hj.le
  have hv : 0 < √(j - c * φ) := Real.sqrt_pos.2 hm
  have hN0 : 0 < N := by rw [hN]; exact Real.sqrt_pos.2 (by positivity)
  have hp0 : 0 < Xp := by linarith
  have ip : Xp * Xp⁻¹ = 1 := mul_inv_cancel₀ hp0.ne'
  have im : Xm * Xm⁻¹ = 1 := mul_inv_cancel₀ t3.ne'
  generalize √(j - c * φ) = v at *
  generalize √j = w at *
  generalize sPl h φ c = s at *
  generalize sMi h φ c = r at *
  generalize Xp⁻¹ = Yp at *
  generalize Xm⁻¹ = Ym at *
  clear hXp hXm hl hN t5 hp0 t3 hm t10
  have hB' : B = v ^ 2 / w ^ 2 := by rw [hB, hμ]; field_simp
  have hA' : A = (l * Xp ^ 2 + (1 - l) * Xm ^ 2) * (v ^ 2 / w ^ 2) := by rw [hA, hμ]; field_simp
  have hD' : D = (l * Yp ^ 2 + (1 - l) * Ym ^ 2) * (v ^ 2 / w ^ 2) := by rw [hD, hμ]; field_simp
  have fCC : (A + 2 * B + D) / 4 = 1 + c * h ^ 2 / w ^ 4 := by
    have e1 : (A + 2 * B + D) / 4 = (l * ((Xp + Yp) / 2) ^ 2 + (1 - l) * ((Xm + Ym) / 2) ^ 2) * (v ^ 2 / w ^ 2) := by
      rw [hA', hB', hD']; linear_combination (-(l / 2) * ip - (1 - l) / 2 * im) * (v ^ 2 / w ^ 2)
    have e2 : (l * ((w - s * h / w) / v) ^ 2 + (1 - l) * ((w - r * h / w) / v) ^ 2) * (v ^ 2 / w ^ 2) =
        1 - 2 * h / w ^ 2 * (l * s + (1 - l) * r) + (l * s ^ 2 + (1 - l) * r ^ 2) * h ^ 2 / w ^ 4 := by
      field_simp; ring
    rw [e1, cp, cm, e2, E1, E2]; ring
  have fCS : (A - D) / 4 = -(c * h * N / w ^ 3) := by
    have e1 : (A - D) / 4 = (l * ((Xp + Yp) / 2 * ((Xp - Yp) / 2)) + (1 - l) * ((Xm + Ym) / 2 * ((Xm - Ym) / 2)))
        * (v ^ 2 / w ^ 2) := by
      rw [hA', hD']; ring
    have e2 : (l * ((w - s * h / w) / v * (s * N / v)) + (1 - l) * ((w - r * h / w) / v * (r * N / v)))
        * (v ^ 2 / w ^ 2) = N / w * (l * s + (1 - l) * r) - (l * s ^ 2 + (1 - l) * r ^ 2) * h * N / w ^ 3 := by
      field_simp; ring
    rw [e1, cp, cm, sp, sm, e2, E1, E2]; ring
  have fSS : (A - 2 * B + D) / 4 = c * N ^ 2 / w ^ 2 := by
    have e1 : (A - 2 * B + D) / 4 = (l * ((Xp - Yp) / 2) ^ 2 + (1 - l) * ((Xm - Ym) / 2) ^ 2) * (v ^ 2 / w ^ 2) := by
      rw [hA', hB', hD']; linear_combination (l / 2 * ip + (1 - l) / 2 * im) * (v ^ 2 / w ^ 2)
    have e2 : (l * (s * N / v) ^ 2 + (1 - l) * (r * N / v) ^ 2) * (v ^ 2 / w ^ 2) =
        (l * s ^ 2 + (1 - l) * r ^ 2) * N ^ 2 / w ^ 2 := by
      field_simp
    rw [e1, sp, sm, e2, E2]
  rw [fCC, fCS, fSS, ← hw2]
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp

/-- From the errors of the quotients to the errors of the moments. -/
lemma C5d_final {M j h φ e N : ℝ} (hM : 1 ≤ M) (hj : 0 < j) (hjM : j ≤ M) (hφ : 0 < φ) (hφM : φ⁻¹ ≤ M) (hh : |h| ≤ M)
    (hN : N = √(φ + h ^ 2 / j))
    {A B D A₀ B₀ D₀ : ℝ} (hA : |A - A₀| ≤ e) (hB : |B - B₀| ≤ e) (hD : |D - D₀| ≤ e) :
    |((A + 2 * B + D) / 4 + 2 * ((A - D) / 4) * h / (√j * N) + (A - 2 * B + D) / 4 * h ^ 2 / (j * N ^ 2))
      - ((A₀ + 2 * B₀ + D₀) / 4 + 2 * ((A₀ - D₀) / 4) * h / (√j * N) + (A₀ - 2 * B₀ + D₀) / 4 * h ^ 2 / (j * N ^ 2))|
        ≤ 4 * M ^ 2 * e ∧
    |((A - D) / 4 * √j / N + (A - 2 * B + D) / 4 * h / N ^ 2)
      - ((A₀ - D₀) / 4 * √j / N + (A₀ - 2 * B₀ + D₀) / 4 * h / N ^ 2)| ≤ 4 * M ^ 2 * e ∧
    |j * ((A - 2 * B + D) / 4) / N ^ 2 - j * ((A₀ - 2 * B₀ + D₀) / 4) / N ^ 2| ≤ 4 * M ^ 2 * e := by
  have hM0 : 0 < M := by linarith
  have he : 0 ≤ e := (abs_nonneg _).trans hA
  have hw : 0 < √j := Real.sqrt_pos.2 hj
  have hw2 : √j ^ 2 = j := Real.sq_sqrt hj.le
  have hN0 : 0 < N := by rw [hN]; exact Real.sqrt_pos.2 (by positivity)
  have hN2 : N ^ 2 = φ + h ^ 2 / j := by rw [hN]; exact Real.sq_sqrt (by positivity)
  have hNφ : φ ≤ N ^ 2 := by rw [hN2]; have : 0 ≤ h ^ 2 / j := by positivity
                             linarith
  have hNi : (N ^ 2)⁻¹ ≤ M := (inv_anti₀ hφ hNφ).trans hφM
  have hNi0 : 0 ≤ (N ^ 2)⁻¹ := by positivity
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hMM : M ≤ M ^ 2 := le_self_pow₀ hM (by norm_num)
  -- the three factors
  have ha : |h / (√j * N)| ≤ 1 := by
    refine abs_le_one_iff_mul_self_le_one.2 ?_
    have e1 : h / (√j * N) * (h / (√j * N)) = h ^ 2 / (j * N ^ 2) := by
      rw [div_mul_div_comm, show √j * N * (√j * N) = √j ^ 2 * N ^ 2 by ring, hw2, sq h]
    rw [e1, div_le_one (by positivity), hN2]
    have : j * (φ + h ^ 2 / j) = j * φ + h ^ 2 := by field_simp
    rw [this]; nlinarith
  have hjN : j / N ^ 2 ≤ M ^ 2 := by
    rw [div_eq_mul_inv, sq M]; exact mul_le_mul hjM hNi hNi0 hM0.le
  have hjN0 : 0 ≤ j / N ^ 2 := by positivity
  have hb0 : 0 ≤ √j / N := by positivity
  have hb : √j / N ≤ M := by
    refine abs_le_of_sq_le_sq' ?_ hM0.le |>.2
    rw [div_pow, hw2]; exact hjN
  have hd : |h / N ^ 2| ≤ M ^ 2 := by
    rw [div_eq_mul_inv, abs_mul, abs_of_nonneg hNi0, sq M]; exact mul_le_mul hh hNi hNi0 hM0.le
  have c1 : |((A - A₀) + 2 * (B - B₀) + (D - D₀)) / 4| ≤ e := by
    rw [abs_le] at *; constructor <;> linarith
  have c2 : |((A - A₀) - (D - D₀)) / 4| ≤ e / 2 := by
    rw [abs_le] at *; constructor <;> linarith
  have c3 : |((A - A₀) - 2 * (B - B₀) + (D - D₀)) / 4| ≤ e := by
    rw [abs_le] at *; constructor <;> linarith
  have hM2e : e ≤ M ^ 2 * e := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have e1 : ((A + 2 * B + D) / 4 + 2 * ((A - D) / 4) * h / (√j * N) + (A - 2 * B + D) / 4 * h ^ 2 / (j * N ^ 2))
      - ((A₀ + 2 * B₀ + D₀) / 4 + 2 * ((A₀ - D₀) / 4) * h / (√j * N) + (A₀ - 2 * B₀ + D₀) / 4 * h ^ 2 / (j * N ^ 2))
      = ((A - A₀) + 2 * (B - B₀) + (D - D₀)) / 4 + 2 * (((A - A₀) - (D - D₀)) / 4 * (h / (√j * N)))
        + ((A - A₀) - 2 * (B - B₀) + (D - D₀)) / 4 * (h / (√j * N)) ^ 2 := by
      have : h ^ 2 / (j * N ^ 2) = (h / (√j * N)) ^ 2 := by rw [div_pow, mul_pow, hw2]
      rw [mul_div_assoc, mul_div_assoc, this, mul_div_assoc, mul_div_assoc, this]; ring
    rw [e1]
    have t2 : |((A - A₀) - (D - D₀)) / 4 * (h / (√j * N))| ≤ e / 2 * 1 := by
      rw [abs_mul]; exact mul_le_mul c2 ha (abs_nonneg _) (by positivity)
    have t3 : |((A - A₀) - 2 * (B - B₀) + (D - D₀)) / 4 * (h / (√j * N)) ^ 2| ≤ e * 1 := by
      rw [abs_mul, abs_pow]; exact mul_le_mul c3 (pow_le_one₀ (abs_nonneg _) ha) (by positivity) he
    rw [abs_le] at c1 t2 t3 ⊢
    constructor <;> linarith
  · have e1 : ((A - D) / 4 * √j / N + (A - 2 * B + D) / 4 * h / N ^ 2)
      - ((A₀ - D₀) / 4 * √j / N + (A₀ - 2 * B₀ + D₀) / 4 * h / N ^ 2)
      = ((A - A₀) - (D - D₀)) / 4 * (√j / N) + ((A - A₀) - 2 * (B - B₀) + (D - D₀)) / 4 * (h / N ^ 2) := by ring
    rw [e1]
    have t2 : |((A - A₀) - (D - D₀)) / 4 * (√j / N)| ≤ e / 2 * M := by
      rw [abs_mul, abs_of_nonneg hb0]; exact mul_le_mul c2 hb hb0 (by positivity)
    have t3 : |((A - A₀) - 2 * (B - B₀) + (D - D₀)) / 4 * (h / N ^ 2)| ≤ e * M ^ 2 := by
      rw [abs_mul]; exact mul_le_mul c3 hd (abs_nonneg _) he
    have t4 : e / 2 * M ≤ e / 2 * M ^ 2 := mul_le_mul_of_nonneg_left hMM (by positivity)
    have t5 : 0 ≤ e * M ^ 2 := by positivity
    rw [abs_le] at t2 t3 ⊢
    constructor <;> linarith
  · have e1 : j * ((A - 2 * B + D) / 4) / N ^ 2 - j * ((A₀ - 2 * B₀ + D₀) / 4) / N ^ 2
      = ((A - A₀) - 2 * (B - B₀) + (D - D₀)) / 4 * (j / N ^ 2) := by ring
    rw [e1, abs_mul, abs_of_nonneg hjN0]
    have t3 := mul_le_mul c3 hjN hjN0 he
    have t5 : 0 ≤ e * M ^ 2 := by positivity
    linarith

/-- Mean values of a function between two bounds. -/
lemma C5d_mean {Q : ℝ → ℝ} (hQ : Continuous Q) {a b : ℝ} (h : ∀ θ, a ≤ Q θ ∧ Q θ ≤ b) :
    a ≤ ∫ θ in (0:ℝ)..1, Q θ ∧ ∫ θ in (0:ℝ)..1, Q θ ≤ b := by
  have i := hQ.intervalIntegrable (μ := volume) 0 1
  have c : ∀ k : ℝ, IntervalIntegrable (fun _ : ℝ => k) volume 0 1 := fun k =>
    continuous_const.intervalIntegrable _ _
  constructor
  · have := intervalIntegral.integral_mono_on zero_le_one (c a) i fun θ _ => (h θ).1
    simpa using this
  · have := intervalIntegral.integral_mono_on zero_le_one i (c b) fun θ _ => (h θ).2
    simpa using this

/-- A convex combination of two numbers in `[a, b]`. -/
lemma C5d_convex {l a b x y : ℝ} (h0 : 0 < l) (h1 : l < 1) (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b) :
    a ≤ l * x + (1 - l) * y ∧ l * x + (1 - l) * y ≤ b := by
  have h2 : 0 ≤ 1 - l := by linarith
  have k1 := mul_le_mul_of_nonneg_left hx.1 h0.le
  have k2 := mul_le_mul_of_nonneg_left hx.2 h0.le
  have k3 := mul_le_mul_of_nonneg_left hy.1 h2
  have k4 := mul_le_mul_of_nonneg_left hy.2 h2
  constructor <;> linarith

lemma C5d_convex_sq {l L a b : ℝ} (h0 : 0 < l) (h1 : l < 1) (ha : 0 < a) (haL : a ≤ L) (hb : 0 < b) (hbL : b ≤ L) :
    |l * a ^ 2 + (1 - l) * b ^ 2| ≤ L ^ 2 := by
  obtain ⟨k1, k2⟩ := C5d_convex h0 h1 ⟨sq_nonneg a, pow_le_pow_left₀ ha.le haL 2⟩
    ⟨sq_nonneg b, pow_le_pow_left₀ hb.le hbL 2⟩
  rw [abs_of_nonneg k1]; exact k2

set_option maxHeartbeats 1000000 in
/-- C5d with separate parameters. -/
lemma C5d_core {M j h φ c c₁ lmin δ : ℝ} {Φ : ℝ × ℝ → ℝ} (hM : 1 ≤ M) (hq : LoopDom M (j, h, φ, c)) (hc₁ : 0 < c₁)
    (hc : 2 * c₁ ≤ c) (hδ : 0 < δ) (hΦ : StepApprox lmin δ Φ) (l1 : lmin ≤ lamPl h φ c)
    (l2 : lamPl h φ c ≤ 1 - lmin) :
    MomErr Φ c₁ (j, h, φ, c) (4 * M ^ 2 * (3 * (8 * M ^ 5) ^ 8 * δ)) := by
  have hc0 : 0 < c := by linarith
  have hM0 : 0 < M := by linarith
  have hop := hq.mem_open hM
  have hj : 0 < j := hop.1
  have hφ : 0 < φ := hop.2.1
  have hm : 0 < j - c * φ := hop.2.2
  have hjM : j ≤ M := hq.2.1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := C5d_params hM hq hc0
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, -, -, t10⟩ := two_points (h := h) hj hφ hc0 hm
  have hv : 0 < √(j - c * φ) := Real.sqrt_pos.2 hm
  obtain ⟨bp1, bp2⟩ := C5d_bound hM (Real.sqrt_nonneg _) b1 b2 hv b3 b5 b6 (by linarith) (t10 _ (Or.inl rfl)).1
  obtain ⟨bm1, bm2⟩ := C5d_bound hM (Real.sqrt_nonneg _) b1 b2 hv b3 b5 b7 t3 (t10 _ (Or.inr rfl)).1
  have hstep := C5d_step (h := h) hj hφ hc0 hm rfl rfl rfl rfl rfl rfl rfl rfl
  have hint := C5d_integrals hΦ l1 l2 t3 (t4.trans t5) bp1 bm2
  have hΦc : Continuous Φ := hΦ.1.continuous
  have hΦb := hΦ.2.2.1
  have hQe := C5d_Q (Φ := Φ) (j := j) (h := h) (φ := φ) hc₁ hc
  have hL1 : 1 ≤ 8 * M ^ 5 := by have := one_le_pow₀ (n := 5) hM; linarith
  rw [t6, t7] at hint
  unfold MomErr
  dsimp only
  rw [hQe]
  clear hQe t10 hop
  generalize expAngle j h φ c (sPl h φ c) = Xp at *
  generalize expAngle j h φ c (sMi h φ c) = Xm at *
  generalize lamPl h φ c = l at *
  generalize 8 * M ^ 5 = L at *
  have hL0 : 0 < L := by linarith
  have bm3 : L⁻¹ ≤ Xm := inv_le_of_inv_le₀ t3 bm2
  have hp0 : 0 < Xp := by linarith
  have hμ : L⁻¹ ≤ √j / √(j - c * φ) ∧ √j / √(j - c * φ) ≤ L := by
    rw [← t6]
    exact C5d_convex t1 t2 ⟨bm3.trans (t4.trans t5), bp1⟩ ⟨bm3, bm1⟩
  have hQb : ∀ θ, L⁻¹ ≤ Xm + (Xp - Xm) * Φ (θ, l) ∧ Xm + (Xp - Xm) * Φ (θ, l) ≤ L := fun θ => by
    obtain ⟨f1, f2⟩ := hΦb (θ, l)
    have g0 : 0 ≤ Xp - Xm := by linarith
    have g1 : 0 ≤ (Xp - Xm) * Φ (θ, l) := mul_nonneg g0 f1
    have g2 : (Xp - Xm) * Φ (θ, l) ≤ (Xp - Xm) * 1 := mul_le_mul_of_nonneg_left f2 g0
    constructor <;> linarith
  have hLi : 0 < L⁻¹ := inv_pos.2 hL0
  have hQpos : ∀ θ, 0 < Xm + (Xp - Xm) * Φ (θ, l) := fun θ => hLi.trans_le (hQb θ).1
  have hQc : Continuous fun θ => Xm + (Xp - Xm) * Φ (θ, l) := by fun_prop
  have hQic : Continuous fun θ => (Xm + (Xp - Xm) * Φ (θ, l))⁻¹ := hQc.inv₀ fun θ => (hQpos θ).ne'
  obtain ⟨m1, m2⟩ := C5d_mean hQc hQb
  obtain ⟨m3, m4⟩ := C5d_mean hQic fun θ => ⟨inv_anti₀ (hQpos θ) (hQb θ).2, inv_le_of_inv_le₀ hL0 (hQb θ).1⟩
  obtain ⟨i1, i2, i3, i4⟩ := hint
  obtain ⟨r1, r2, r3⟩ := C5d_quot hL1 hδ m1 m3 hμ.1 m2 m4 hμ.2 (C5d_convex_sq t1 t2 hp0 bp1 t3 bm1)
    (C5d_convex_sq t1 t2 (inv_pos.2 hp0) bp2 (inv_pos.2 t3) bm2) i1 i2 i3 i4
  obtain ⟨u1, u2, u3⟩ := C5d_final hM hj hjM hφ b4 b5 rfl r1 r2 r3
  obtain ⟨w1, w2, w3⟩ := loop_moments_eq (h := h) hj hφ hQc hQpos
  rw [hstep.1] at u1
  rw [hstep.2.1, sub_zero] at u2
  rw [hstep.2.2] at u3
  rw [w1, w2, w3]
  simp only [mul_one_div] at u1 u2 u3
  exact ⟨u1, u2, u3⟩

/-- **C5d. Large amplitudes.** For `c ≥ 2c₁` the function `Q` is the smoothed step, `∫Q^{±1}, ∫Q^{±2}` differ from the
values of the step function by `Kδ` (`StepApprox` with `G(s) = (X₋ + (X₊-X₋) s)^k`, `s` restricted to `[0,1]`); C5a and
C2: for the step function the moments are `1, 0, c`. -/
theorem loop_moments_large : ∃ K : ℝ → ℝ, Monotone K ∧ (∀ M, 1 ≤ K M) ∧ ∀ (M : ℝ) (q : LPar) (Φ : ℝ × ℝ → ℝ)
    (c₁ lmin δ : ℝ), 1 ≤ M → LoopDom M q → 0 < c₁ → 2 * c₁ ≤ q.2.2.2 → 0 < lmin → 0 < δ → StepApprox lmin δ Φ →
      lmin ≤ lamPl q.2.1 q.2.2.1 q.2.2.2 → lamPl q.2.1 q.2.2.1 q.2.2.2 ≤ 1 - lmin →
      MomErr Φ c₁ q (K M * δ) := by
  refine ⟨fun M => 4 * max M 1 ^ 2 * (3 * (8 * max M 1 ^ 5) ^ 8), ?_, ?_, ?_⟩
  · intro a b hab
    have h1 : max a 1 ≤ max b 1 := max_le_max hab le_rfl
    have h0 : 0 ≤ max a 1 := zero_le_one.trans (le_max_right _ _)
    dsimp only
    gcongr
  · intro M
    have h0 : 1 ≤ max M 1 := le_max_right _ _
    have h1 : 1 ≤ max M 1 ^ 2 := one_le_pow₀ h0
    have h2 : 1 ≤ max M 1 ^ 5 := one_le_pow₀ h0
    have h3 : 1 ≤ (8 * max M 1 ^ 5) ^ 8 := one_le_pow₀ (by linarith)
    dsimp only
    nlinarith
  · rintro M ⟨j, h, φ, c⟩ Φ c₁ lmin δ hM hq hc₁ hc - hδ hΦ l1 l2
    have h1 := C5d_core hM hq hc₁ hc hδ hΦ l1 l2
    have h2 : 4 * M ^ 2 * (3 * (8 * M ^ 5) ^ 8 * δ) = 4 * max M 1 ^ 2 * (3 * (8 * max M 1 ^ 5) ^ 8) * δ := by
      rw [max_eq_left hM]; ring
    rw [h2] at h1
    exact h1

/-- **C5. Second moments** ((c) of Lemma 3.1): first choose `c₁ ≤ η/(3K)`, then `lmin` by C5b, then `δ ≤ η/(3K)`. -/
theorem loop_moments {M η : ℝ} (hM : 1 ≤ M) (hη : 0 < η) :
    ∃ c₁ lmin δ : ℝ, 0 < c₁ ∧ c₁ ≤ η ∧ 0 < lmin ∧ lmin < 1 / 2 ∧ 0 < δ ∧ ∀ Φ, StepApprox lmin δ Φ →
      ∀ q, LoopDom M q → c₁ < q.2.2.2 → MomErr Φ c₁ q η := by
  obtain ⟨K₁, -, h1, H₁⟩ := loop_moments_small
  obtain ⟨K₂, -, h2, H₂⟩ := loop_moments_large
  have k1 := h1 M
  have k2 := h2 M
  have hk : 0 < K₁ M + K₂ M := by linarith
  have hd : 0 < η / (3 * (K₁ M + K₂ M)) := by positivity
  have hd2 : (K₁ M + K₂ M) * (η / (3 * (K₁ M + K₂ M))) = η / 3 := by field_simp
  have hd3 : η / (3 * (K₁ M + K₂ M)) ≤ η := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  set d := η / (3 * (K₁ M + K₂ M)) with hddef
  obtain ⟨lmin, l1, l2, l3⟩ := lam_lower hM hd
  refine ⟨d, lmin, d, hd, hd3, l1, l2, hd, fun Φ hΦ q hq hc => ?_⟩
  obtain ⟨m1, m2⟩ := l3 q hq hc.le
  rcases le_total (2 * d) q.2.2.2 with h | h
  · obtain ⟨a1, a2, a3⟩ := H₂ M q Φ d lmin d hM hq hd h l1 hd hΦ m1 m2
    have h3 : K₂ M * d ≤ η := by nlinarith
    exact ⟨a1.trans h3, a2.trans h3, a3.trans h3⟩
  · obtain ⟨a1, a2, a3⟩ := H₁ M q Φ d lmin d hM hq hd hc l1 hd hΦ m1 m2
    have h3 : K₁ M * (q.2.2.2 + d) ≤ η := by
      have : K₁ M * (q.2.2.2 + d) ≤ K₁ M * (3 * d) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    exact ⟨a1.trans h3, a2.trans h3, a3.trans h3⟩

/-! Helper lemmas for C6. -/

/-- The open set of parameters of C6. -/
def C6_U (c₁ : ℝ) : Set LPar := LoopOpen ∩ {q | c₁ / 2 < q.2.2.2}

lemma C6_isOpen (c₁ : ℝ) : IsOpen (C6_U c₁) :=
  isOpen_loopOpen.inter (isOpen_lt continuous_const (continuous_snd.comp (continuous_snd.comp continuous_snd)))

section
variable {c₁ : ℝ}

lemma C6_j : ContDiffOn ℝ ∞ (fun q : LPar => q.1) (C6_U c₁) := contDiff_fst.contDiffOn
lemma C6_h : ContDiffOn ℝ ∞ (fun q : LPar => q.2.1) (C6_U c₁) := (contDiff_fst.comp contDiff_snd).contDiffOn
lemma C6_φ : ContDiffOn ℝ ∞ (fun q : LPar => q.2.2.1) (C6_U c₁) :=
  (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
lemma C6_c : ContDiffOn ℝ ∞ (fun q : LPar => q.2.2.2) (C6_U c₁) :=
  (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn

lemma C6_pos (hc₁ : 0 < c₁) {q : LPar} (hq : q ∈ C6_U c₁) :
    0 < q.1 ∧ 0 < q.2.2.1 ∧ 0 < q.2.2.2 ∧ 0 < q.1 - q.2.2.2 * q.2.2.1 := by
  obtain ⟨⟨a, b, c⟩, d⟩ := hq
  have d' : c₁ / 2 < q.2.2.2 := d
  exact ⟨a, b, by linarith, c⟩

lemma C6_sqrtj (hc₁ : 0 < c₁) : ContDiffOn ℝ ∞ (fun q : LPar => √q.1) (C6_U c₁) :=
  C6_j.sqrt fun _ hq => (C6_pos hc₁ hq).1.ne'

lemma C6_disc (hc₁ : 0 < c₁) : ContDiffOn ℝ ∞ (fun q : LPar => √((q.2.1 / q.2.2.1) ^ 2 + q.2.2.2)) (C6_U c₁) :=
  (((C6_h.div C6_φ fun _ hq => (C6_pos hc₁ hq).2.1.ne').pow 2).add C6_c).sqrt fun q hq => by
    have := (C6_pos hc₁ hq).2.2.1
    positivity

lemma C6_sPl (hc₁ : 0 < c₁) : ContDiffOn ℝ ∞ (fun q : LPar => sPl q.2.1 q.2.2.1 q.2.2.2) (C6_U c₁) :=
  (C6_h.div C6_φ fun _ hq => (C6_pos hc₁ hq).2.1.ne').neg.add (C6_disc hc₁)

lemma C6_sMi (hc₁ : 0 < c₁) : ContDiffOn ℝ ∞ (fun q : LPar => sMi q.2.1 q.2.2.1 q.2.2.2) (C6_U c₁) :=
  (C6_h.div C6_φ fun _ hq => (C6_pos hc₁ hq).2.1.ne').neg.sub (C6_disc hc₁)

lemma C6_lam (hc₁ : 0 < c₁) : ContDiffOn ℝ ∞ (fun q : LPar => lamPl q.2.1 q.2.2.1 q.2.2.2) (C6_U c₁) := by
  refine (C6_sMi hc₁).neg.div ((C6_sPl hc₁).sub (C6_sMi hc₁)) fun q hq => ?_
  have h1 := (C6_pos hc₁ hq).2.2.1
  have h2 : 0 < √((q.2.1 / q.2.2.1) ^ 2 + q.2.2.2) := Real.sqrt_pos.2 (by positivity)
  unfold sPl sMi
  have : -(q.2.1 / q.2.2.1) + √((q.2.1 / q.2.2.1) ^ 2 + q.2.2.2)
      - (-(q.2.1 / q.2.2.1) - √((q.2.1 / q.2.2.1) ^ 2 + q.2.2.2)) = 2 * √((q.2.1 / q.2.2.1) ^ 2 + q.2.2.2) := by ring
  rw [this]; positivity

lemma C6_N_pos (hc₁ : 0 < c₁) {q : LPar} (hq : q ∈ C6_U c₁) : 0 < q.2.2.1 + q.2.1 ^ 2 / q.1 := by
  have h1 := (C6_pos hc₁ hq).1
  have h2 := (C6_pos hc₁ hq).2.1
  positivity

lemma C6_N (hc₁ : 0 < c₁) : ContDiffOn ℝ ∞ (fun q : LPar => √(q.2.2.1 + q.2.1 ^ 2 / q.1)) (C6_U c₁) :=
  (C6_φ.add ((C6_h.pow 2).div C6_j fun _ hq => (C6_pos hc₁ hq).1.ne')).sqrt fun _ hq => (C6_N_pos hc₁ hq).ne'

lemma C6_expAngle (hc₁ : 0 < c₁) {s : LPar → ℝ} (hs : ContDiffOn ℝ ∞ s (C6_U c₁)) :
    ContDiffOn ℝ ∞ (fun q : LPar => expAngle q.1 q.2.1 q.2.2.1 q.2.2.2 (s q)) (C6_U c₁) := by
  unfold expAngle
  refine ContDiffOn.div (((C6_sqrtj hc₁).sub ((hs.mul C6_h).div (C6_sqrtj hc₁) fun q hq => ?_)).add
    (hs.mul (C6_N hc₁))) ((C6_j.sub (C6_c.mul C6_φ)).sqrt fun q hq => (C6_pos hc₁ hq).2.2.2.ne') fun q hq => ?_
  · exact (Real.sqrt_pos.2 (C6_pos hc₁ hq).1).ne'
  · exact (Real.sqrt_pos.2 (C6_pos hc₁ hq).2.2.2).ne'

lemma C6_lift {f : LPar → ℝ} (hf : ContDiffOn ℝ ∞ f (C6_U c₁)) :
    ContDiffOn ℝ ∞ (fun z : LPar × ℝ => f z.1) (C6_U c₁ ×ˢ Set.univ) :=
  hf.comp contDiff_fst.contDiffOn fun _ hz => hz.1

lemma C6_Q {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc₁ : 0 < c₁) :
    ContDiffOn ℝ ∞ (fun z : LPar × ℝ => loopQ Φ c₁ z.1 z.2) (C6_U c₁ ×ˢ Set.univ) := by
  unfold loopQ
  have h1 : ContDiffOn ℝ ∞ (fun q : LPar => Real.smoothTransition ((q.2.2.2 - c₁) / c₁)) (C6_U c₁) :=
    Real.smoothTransition.contDiff.comp_contDiffOn ((C6_c.sub contDiffOn_const).div_const c₁)
  have hm := C6_lift (C6_expAngle hc₁ (C6_sMi hc₁))
  have hp := C6_lift (C6_expAngle hc₁ (C6_sPl hc₁))
  have h2 : ContDiffOn ℝ ∞ (fun z : LPar × ℝ => Φ (z.2, lamPl z.1.2.1 z.1.2.2.1 z.1.2.2.2)) (C6_U c₁ ×ˢ Set.univ) :=
    hΦ.comp_contDiffOn (contDiff_snd.contDiffOn.prodMk (C6_lift (C6_lam hc₁)))
  exact contDiffOn_const.add ((C6_lift h1).mul ((hm.add ((hp.sub hm).mul h2)).sub contDiffOn_const))

lemma C6_Q_pos {Φ : ℝ × ℝ → ℝ} (hb : ∀ z, 0 ≤ Φ z ∧ Φ z ≤ 1) (hc₁ : 0 < c₁) {q : LPar} (hq : q ∈ C6_U c₁) (θ : ℝ) :
    0 < loopQ Φ c₁ q θ := by
  obtain ⟨p1, p2, p3, p4⟩ := C6_pos hc₁ hq
  obtain ⟨-, -, x1, x2, x3, -⟩ := two_points (h := q.2.1) p1 p2 p3 p4
  unfold loopQ
  set Xm := expAngle q.1 q.2.1 q.2.2.1 q.2.2.2 (sMi q.2.1 q.2.2.1 q.2.2.2)
  set Xp := expAngle q.1 q.2.1 q.2.2.1 q.2.2.2 (sPl q.2.1 q.2.2.1 q.2.2.2)
  obtain ⟨b1, b2⟩ := hb (θ, lamPl q.2.1 q.2.2.1 q.2.2.2)
  set F := Φ (θ, lamPl q.2.1 q.2.2.1 q.2.2.2)
  have t1 := Real.smoothTransition.nonneg ((q.2.2.2 - c₁) / c₁)
  have t2 := Real.smoothTransition.le_one ((q.2.2.2 - c₁) / c₁)
  set t := Real.smoothTransition ((q.2.2.2 - c₁) / c₁)
  have h1 : 0 ≤ (Xp - Xm) * F := mul_nonneg (by linarith) b1
  have h2 : t * (Xm - 1) ≤ t * (Xm + (Xp - Xm) * F - 1) := mul_le_mul_of_nonneg_left (by linarith) t1
  have h3 : 1 * (Xm - 1) ≤ t * (Xm - 1) := mul_le_mul_of_nonpos_right t2 (by linarith)
  linarith

lemma C6_Q_cont {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (q : LPar) : Continuous (loopQ Φ c₁ q) := by
  unfold loopQ
  have : Continuous fun θ : ℝ => Φ (θ, lamPl q.2.1 q.2.2.1 q.2.2.2) :=
    hΦ.continuous.comp (continuous_id.prodMk continuous_const)
  fun_prop

/-- `R`, `m`, and the product `R Q` are smooth and positive. -/
lemma C6_int {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hb : ∀ z, 0 ≤ Φ z ∧ Φ z ≤ 1) (hc₁ : 0 < c₁) :
    ContDiffOn ℝ ∞ (fun q : LPar => ∫ θ in (0:ℝ)..1, loopQ Φ c₁ q θ) (C6_U c₁) ∧
    ContDiffOn ℝ ∞ (fun q : LPar => ∫ θ in (0:ℝ)..1, (loopQ Φ c₁ q θ)⁻¹) (C6_U c₁) ∧
    ∀ q ∈ C6_U c₁, 0 < (∫ θ in (0:ℝ)..1, loopQ Φ c₁ q θ) ∧ 0 < ∫ θ in (0:ℝ)..1, (loopQ Φ c₁ q θ)⁻¹ := by
  refine ⟨contDiffOn_integral_param (C6_isOpen c₁) (C6_Q hΦ hc₁),
    contDiffOn_integral_param (F := fun z : LPar × ℝ => (loopQ Φ c₁ z.1 z.2)⁻¹) (C6_isOpen c₁)
      ((C6_Q hΦ hc₁).inv fun z hz => (C6_Q_pos hb hc₁ hz.1 z.2).ne'), fun q hq => ⟨?_, ?_⟩⟩
  · exact intervalIntegral.intervalIntegral_pos_of_pos ((C6_Q_cont hΦ q).intervalIntegrable _ _)
      (C6_Q_pos hb hc₁ hq) zero_lt_one
  · exact intervalIntegral.intervalIntegral_pos_of_pos
      (((C6_Q_cont hΦ q).inv₀ fun θ => (C6_Q_pos hb hc₁ hq θ).ne').intervalIntegrable _ _)
      (fun θ => inv_pos.2 (C6_Q_pos hb hc₁ hq θ)) zero_lt_one

lemma C6_R {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hb : ∀ z, 0 ≤ Φ z ∧ Φ z ≤ 1) (hc₁ : 0 < c₁) :
    ContDiffOn ℝ ∞ (fun q : LPar => loopR (loopQ Φ c₁ q)) (C6_U c₁) ∧
    ∀ q ∈ C6_U c₁, 0 < loopR (loopQ Φ c₁ q) := by
  obtain ⟨h1, h2, h3⟩ := C6_int hΦ hb hc₁
  exact ⟨(h2.div h1 fun q hq => (h3 q hq).1.ne').sqrt fun q hq => (div_pos (h3 q hq).2 (h3 q hq).1).ne',
    fun q hq => Real.sqrt_pos.2 (div_pos (h3 q hq).2 (h3 q hq).1)⟩

lemma C6_m {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hb : ∀ z, 0 ≤ Φ z ∧ Φ z ≤ 1) (hc₁ : 0 < c₁) :
    ContDiffOn ℝ ∞ (fun q : LPar => loopm q.1 (loopQ Φ c₁ q)) (C6_U c₁) := by
  obtain ⟨h1, h2, h3⟩ := C6_int hΦ hb hc₁
  exact (C6_sqrtj hc₁).div ((h1.mul h2).sqrt fun q hq => (mul_pos (h3 q hq).1 (h3 q hq).2).ne')
    fun q hq => (Real.sqrt_pos.2 (mul_pos (h3 q hq).1 (h3 q hq).2)).ne'

end

/-- **C6. Smoothness** in all variables on an open set, for `c > c₁/2`. Uses A1 for `∫Q`, `∫Q⁻¹`. -/
theorem loop_smooth {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hb : ∀ z, 0 ≤ Φ z ∧ Φ z ≤ 1) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ContDiffOn ℝ ∞ (fun z : LPar × ℝ => loopAl z.1.1 z.1.2.1 z.1.2.2.1 (loopQ Φ c₁ z.1) z.2)
      ((LoopOpen ∩ {q | c₁ / 2 < q.2.2.2}) ×ˢ Set.univ) ∧
    ContDiffOn ℝ ∞ (fun z : LPar × ℝ => loopGa z.1.1 z.1.2.1 z.1.2.2.1 (loopQ Φ c₁ z.1) z.2)
      ((LoopOpen ∩ {q | c₁ / 2 < q.2.2.2}) ×ˢ Set.univ) := by
  change ContDiffOn ℝ ∞ _ (C6_U c₁ ×ˢ Set.univ) ∧ ContDiffOn ℝ ∞ _ (C6_U c₁ ×ˢ Set.univ)
  obtain ⟨r1, r2⟩ := C6_R hΦ hb hc₁
  have hm := C6_lift (C6_m hΦ hb hc₁)
  have hRQ := (C6_lift r1).mul (C6_Q hΦ hc₁)
  have hRQi := hRQ.inv fun z hz => (mul_pos (r2 z.1 hz.1) (C6_Q_pos hb hc₁ hz.1 z.2)).ne'
  have hN := C6_lift (C6_N hc₁)
  have hN0 : ∀ z ∈ C6_U c₁ ×ˢ (Set.univ : Set ℝ), √(z.1.2.2.1 + z.1.2.1 ^ 2 / z.1.1) ≠ 0 :=
    fun z hz => (Real.sqrt_pos.2 (C6_N_pos hc₁ hz.1)).ne'
  have hS := hm.mul ((hRQ.sub hRQi).div_const 2)
  have hC := hm.mul ((hRQ.add hRQi).div_const 2)
  constructor
  · unfold loopAl
    exact (hC.div (C6_lift (C6_sqrtj hc₁)) fun z hz => (Real.sqrt_pos.2 (C6_pos hc₁ hz.1).1).ne').add
      ((hS.mul (C6_lift C6_h)).div ((C6_lift C6_j).mul hN) fun z hz =>
        mul_ne_zero (C6_pos hc₁ hz.1).1.ne' (hN0 z hz))
  · unfold loopGa
    exact hS.div hN hN0

/-- What the rest of the proof uses of the loops: coefficient functions `α, γ` of `(q, θ)`, for parameters with
bound `M` and accuracy `η`; `Kf` is the size function, it does not depend on `M`, `η`. -/
structure LoopCoeffs (Kf : ℝ → ℝ) (M η : ℝ) (α γ : LPar × ℝ → ℝ) (c₁ : ℝ) : Prop where
  c₁_pos : 0 < c₁
  smooth : ContDiffOn ℝ ∞ α (LoopOpen ×ˢ Set.univ) ∧ ContDiffOn ℝ ∞ γ (LoopOpen ×ˢ Set.univ)
  periodic : ∀ q θ, α (q, θ + 1) = α (q, θ) ∧ γ (q, θ + 1) = γ (q, θ)
  trivial : ∀ q θ, q.2.2.2 ≤ c₁ → α (q, θ) = 1 ∧ γ (q, θ) = 0
  mean : ∀ q, LoopDom M q → ∫ θ in (0:ℝ)..1, α (q, θ) = 1 ∧ ∫ θ in (0:ℝ)..1, γ (q, θ) = 0
  norm : ∀ q, LoopDom M q → ∀ θ,
    -q.1 * α (q, θ) ^ 2 + 2 * q.2.1 * (α (q, θ) * γ (q, θ)) + q.2.2.1 * γ (q, θ) ^ 2
      = -q.1 * (∫ θ in (0:ℝ)..1, α (q, θ) ^ 2) + 2 * q.2.1 * (∫ θ in (0:ℝ)..1, α (q, θ) * γ (q, θ))
        + q.2.2.1 * ∫ θ in (0:ℝ)..1, γ (q, θ) ^ 2
  moments : ∀ q, LoopDom M q → |(∫ θ in (0:ℝ)..1, α (q, θ) ^ 2) - 1| ≤ η ∧
    |∫ θ in (0:ℝ)..1, α (q, θ) * γ (q, θ)| ≤ η ∧ |(∫ θ in (0:ℝ)..1, γ (q, θ) ^ 2) - q.2.2.2| ≤ η
  size : ∀ M₁ q, 1 ≤ M₁ → LoopDom M₁ q → LoopDom M q → ∀ θ, |α (q, θ) - 1| ≤ Kf M₁ * (|q.2.1| + √q.2.2.2) ∧
    |γ (q, θ)| ≤ Kf M₁ * (|q.2.1| + √q.2.2.2)

/-! Helper lemmas for C7. -/

/-- `α`: the loop for `c > c₁`, constant for `c ≤ c₁`. -/
def C7_al (Φ : ℝ × ℝ → ℝ) (c₁ : ℝ) (z : LPar × ℝ) : ℝ :=
  if z.1.2.2.2 ≤ c₁ then 1 else loopAl z.1.1 z.1.2.1 z.1.2.2.1 (loopQ Φ c₁ z.1) z.2
/-- `γ`: the loop for `c > c₁`, zero for `c ≤ c₁`. -/
def C7_ga (Φ : ℝ × ℝ → ℝ) (c₁ : ℝ) (z : LPar × ℝ) : ℝ :=
  if z.1.2.2.2 ≤ c₁ then 0 else loopGa z.1.1 z.1.2.1 z.1.2.2.1 (loopQ Φ c₁ z.1) z.2

lemma C7_Q_one {Φ : ℝ × ℝ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁) {q : LPar} (hq : q.2.2.2 ≤ c₁) :
    loopQ Φ c₁ q = fun _ => 1 := by
  funext θ
  have h : (q.2.2.2 - c₁) / c₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc₁.le
  unfold loopQ
  rw [Real.smoothTransition.zero_of_nonpos h]
  ring

lemma C7_al_one {j h φ : ℝ} (hj : 0 < j) (θ : ℝ) : loopAl j h φ (fun _ => 1) θ = 1 := by
  have : √j ≠ 0 := (Real.sqrt_pos.2 hj).ne'
  simp [loopAl, loopR, loopm, this]

lemma C7_ga_one {j h φ : ℝ} (θ : ℝ) : loopGa j h φ (fun _ => 1) θ = 0 := by
  simp [loopGa, loopR, loopm]

lemma C7_al_eq {Φ : ℝ × ℝ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁) {z : LPar × ℝ} (hj : 0 < z.1.1) :
    C7_al Φ c₁ z = loopAl z.1.1 z.1.2.1 z.1.2.2.1 (loopQ Φ c₁ z.1) z.2 := by
  unfold C7_al
  split_ifs with h
  · rw [C7_Q_one hc₁ h, C7_al_one hj]
  · rfl

lemma C7_ga_eq {Φ : ℝ × ℝ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁) (z : LPar × ℝ) :
    C7_ga Φ c₁ z = loopGa z.1.1 z.1.2.1 z.1.2.2.1 (loopQ Φ c₁ z.1) z.2 := by
  unfold C7_ga
  split_ifs with h
  · rw [C7_Q_one hc₁ h, C7_ga_one]
  · rfl

/-- Gluing: a function that is smooth for `c > c₁/2` and constant for `c ≤ c₁` is smooth. -/
lemma C7_glue {F : LPar × ℝ → ℝ} {c₁ k : ℝ} (hc₁ : 0 < c₁)
    (h1 : ContDiffOn ℝ ∞ F ((LoopOpen ∩ {q | c₁ / 2 < q.2.2.2}) ×ˢ Set.univ))
    (h2 : ∀ z : LPar × ℝ, z.1.2.2.2 ≤ c₁ → F z = k) : ContDiffOn ℝ ∞ F (LoopOpen ×ˢ Set.univ) := by
  have hcc : Continuous fun q : LPar => q.2.2.2 := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hcz : Continuous fun z : LPar × ℝ => z.1.2.2.2 := hcc.comp continuous_fst
  intro z hz
  rcases lt_or_ge (c₁ / 2) z.1.2.2.2 with h | h
  · have hU : IsOpen ((LoopOpen ∩ {q : LPar | c₁ / 2 < q.2.2.2}) ×ˢ (Set.univ : Set ℝ)) :=
      (isOpen_loopOpen.inter (isOpen_lt continuous_const hcc)).prod isOpen_univ
    exact (h1.contDiffAt (hU.mem_nhds ⟨⟨hz.1, h⟩, trivial⟩)).contDiffWithinAt
  · have hlt : z.1.2.2.2 < c₁ := by linarith
    have e : F =ᶠ[nhds z] fun _ => k := by
      filter_upwards [(isOpen_lt hcz continuous_const).mem_nhds hlt] with y hy
      exact h2 y (le_of_lt hy)
    exact (contDiffAt_const.congr_of_eventuallyEq e).contDiffWithinAt

lemma C7_Q_cont {Φ : ℝ × ℝ → ℝ} (hΦ : Continuous Φ) (c₁ : ℝ) (q : LPar) : Continuous (loopQ Φ c₁ q) := by
  have h1 : Continuous fun θ : ℝ => Φ (θ, lamPl q.2.1 q.2.2.1 q.2.2.2) :=
    hΦ.comp (continuous_id.prodMk continuous_const)
  unfold loopQ
  exact continuous_const.add (continuous_const.mul
    ((continuous_const.add (continuous_const.mul h1)).sub continuous_const))

lemma C7_Q_per {Φ : ℝ × ℝ → ℝ} (hΦ : ∀ θ l, Φ (θ + 1, l) = Φ (θ, l)) (c₁ : ℝ) (q : LPar) (θ : ℝ) :
    loopQ Φ c₁ q (θ + 1) = loopQ Φ c₁ q θ := by
  unfold loopQ; rw [hΦ]

lemma C7_al_cont {j h φ : ℝ} {Q : ℝ → ℝ} (hQ : Continuous Q) (hpos : ∀ θ, 0 < Q θ) :
    Continuous (loopAl j h φ Q) ∧ Continuous (loopGa j h φ Q) := by
  have hQi : Continuous fun θ => (Q θ)⁻¹ := hQ.inv₀ fun θ => (hpos θ).ne'
  have h1 : Continuous fun θ => loopR Q * Q θ := continuous_const.mul hQ
  have h2 : Continuous fun θ => (loopR Q * Q θ)⁻¹ := by
    have : (fun θ => (loopR Q * Q θ)⁻¹) = fun θ => (loopR Q)⁻¹ * (Q θ)⁻¹ := by funext θ; rw [mul_inv]
    rw [this]; exact continuous_const.mul hQi
  have hC := (h1.add h2).div_const 2
  have hS := (h1.sub h2).div_const 2
  constructor
  · exact ((continuous_const.mul hC).div_const _).add (((continuous_const.mul hS).mul continuous_const).div_const _)
  · exact (continuous_const.mul hS).div_const _

/-- If `-jα² + 2hαγ + φγ²` is constant, it is the same expression in the second moments. -/
lemma C7_norm {a g : ℝ → ℝ} (ha : Continuous a) (hg : Continuous g) {j h φ k : ℝ}
    (H : ∀ θ, -j * a θ ^ 2 + 2 * h * (a θ * g θ) + φ * g θ ^ 2 = k) :
    k = -j * (∫ θ in (0:ℝ)..1, a θ ^ 2) + 2 * h * (∫ θ in (0:ℝ)..1, a θ * g θ)
      + φ * ∫ θ in (0:ℝ)..1, g θ ^ 2 := by
  have i1 : IntervalIntegrable (fun θ => -j * a θ ^ 2) volume 0 1 :=
    (continuous_const.mul (ha.pow 2)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => 2 * h * (a θ * g θ)) volume 0 1 :=
    (continuous_const.mul (ha.mul hg)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ => φ * g θ ^ 2) volume 0 1 :=
    (continuous_const.mul (hg.pow 2)).intervalIntegrable _ _
  have e : ∫ θ in (0:ℝ)..1, (-j * a θ ^ 2 + 2 * h * (a θ * g θ) + φ * g θ ^ 2) = k := by
    simp only [H]; simp
  rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at e
  exact e.symm

/-- **C7. The loop lemma**, from C1 to C6: `α = loopAl …` for `c > c₁` and `α = 1` for `c ≤ c₁`. -/
theorem exists_loopCoeffs : ∃ Kf : ℝ → ℝ, Monotone Kf ∧ (∀ M, 1 ≤ Kf M) ∧
    ∀ M η : ℝ, 1 ≤ M → 0 < η → ∃ α γ c₁, LoopCoeffs Kf M η α γ c₁ := by
  obtain ⟨Kf, hmono, hone, hsize⟩ := loop_size
  refine ⟨Kf, hmono, hone, fun M η hM hη => ?_⟩
  obtain ⟨c₁, lmin, δ, hc₁, hcη, hl0, hl1, hδ, hmom⟩ := loop_moments hM hη
  obtain ⟨Φ, hΦ⟩ := exists_stepApprox hl0 hl1 hδ
  have hΦs := hΦ.1
  have hΦp := hΦ.2.1
  have hΦb := hΦ.2.2.1
  have hΦc : Continuous Φ := hΦs.continuous
  have lo : ∀ (q : LPar) θ, q.2.2.2 ≤ c₁ → C7_al Φ c₁ (q, θ) = 1 ∧ C7_ga Φ c₁ (q, θ) = 0 := by
    intro q θ hq
    exact ⟨ite_eq_left hq, ite_eq_left hq⟩
  have hi : ∀ (q : LPar) θ, c₁ < q.2.2.2 →
      C7_al Φ c₁ (q, θ) = loopAl q.1 q.2.1 q.2.2.1 (loopQ Φ c₁ q) θ ∧
      C7_ga Φ c₁ (q, θ) = loopGa q.1 q.2.1 q.2.2.1 (loopQ Φ c₁ q) θ := by
    intro q θ hq
    exact ⟨ite_eq_right (not_le.2 hq), ite_eq_right (not_le.2 hq)⟩
  have hK : ∀ M₁, 0 ≤ Kf M₁ := fun M₁ => zero_le_one.trans (hone M₁)
  have hpos : ∀ q, LoopDom M q → c₁ < q.2.2.2 → ∀ θ, 0 < loopQ Φ c₁ q θ := fun q hq hc θ =>
    (hsize M q Φ c₁ hM hq hc₁ hc hΦc hΦb θ).1
  have hM0 : 0 < M⁻¹ := inv_pos.2 (by linarith)
  have hsm := loop_smooth hΦs hΦb hc₁
  refine ⟨C7_al Φ c₁, C7_ga Φ c₁, c₁, ⟨hc₁, ⟨?_, ?_⟩, ?_, lo, ?_, ?_, ?_, ?_⟩⟩
  · refine C7_glue (k := 1) hc₁ (hsm.1.congr fun z hz => C7_al_eq hc₁ hz.1.1.1) fun z hz => ite_eq_left hz
  · refine C7_glue (k := 0) hc₁ (hsm.2.congr fun z _ => C7_ga_eq hc₁ z) fun z hz => ite_eq_left hz
  · intro q θ
    unfold C7_al C7_ga loopAl loopGa
    simp only [C7_Q_per hΦp]
    exact ⟨trivial, trivial⟩
  · intro q hq
    rcases le_or_gt q.2.2.2 c₁ with hc | hc
    · simp only [(lo q _ hc).1, (lo q _ hc).2]; simp
    · simp only [(hi q _ hc).1, (hi q _ hc).2]
      have := loop_means (h := q.2.1) (hM0.trans_le hq.1) (hM0.trans_le hq.2.2.2.1) (C7_Q_cont hΦc c₁ q) (hpos q hq hc)
      exact ⟨this.1, this.2.1⟩
  · intro q hq θ
    rcases le_or_gt q.2.2.2 c₁ with hc | hc
    · simp only [(lo q _ hc).1, (lo q _ hc).2]; simp
    · simp only [(hi q _ hc).1, (hi q _ hc).2]
      have H := (loop_means (h := q.2.1) (hM0.trans_le hq.1) (hM0.trans_le hq.2.2.2.1) (C7_Q_cont hΦc c₁ q)
        (hpos q hq hc)).2.2
      obtain ⟨ca, cg⟩ := C7_al_cont (j := q.1) (h := q.2.1) (φ := q.2.2.1) (C7_Q_cont hΦc c₁ q) (hpos q hq hc)
      rw [H θ]
      exact C7_norm ca cg H
  · intro q hq
    rcases le_or_gt q.2.2.2 c₁ with hc | hc
    · simp only [(lo q _ hc).1, (lo q _ hc).2]
      have h0 : 0 ≤ q.2.2.2 := hq.2.2.2.2.2.1
      have h3 : |(0:ℝ) - q.2.2.2| ≤ η := by rw [zero_sub, abs_neg, abs_of_nonneg h0]; linarith
      refine ⟨?_, ?_, ?_⟩
      · simp [hη.le]
      · simp [hη.le]
      · simpa using h3
    · simp only [(hi q _ hc).1, (hi q _ hc).2]
      exact hmom Φ hΦ q hq hc
  · intro M₁ q hM₁ hq₁ hq θ
    rcases le_or_gt q.2.2.2 c₁ with hc | hc
    · rw [(lo q θ hc).1, (lo q θ hc).2]
      have : 0 ≤ Kf M₁ * (|q.2.1| + √q.2.2.2) := mul_nonneg (hK M₁) (by positivity)
      simpa using this
    · rw [(hi q θ hc).1, (hi q θ hc).2]
      exact (hsize M₁ q Φ c₁ hM₁ hq₁ hc₁ hc hΦc hΦb θ).2

end Flexibility
