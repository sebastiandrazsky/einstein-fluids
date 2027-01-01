import Flex.Stationary
import Flex.Sanity

/-!
# Audit of the statement of Theorem A

Tests of the definitions and of the statements `TheoremA`, `TheoremAStationary`. Nothing in the proof of the theorem
uses this file.

1. The basic notions are the usual ones: positive definite, partial derivative, volume, `C²`.
2. `strictSub_not_fluid`: an exact perfect fluid is not a strict subsolution. `solution_ne`: so the solution of
   Theorem A differs from `g₀` near every point.
3. `exists_strictSub`: every law with `I ≠ ∅` has a strict subsolution, for every value `t₁ ∈ I` of the trace at `0`.
4. `einstein_pg`, `einstein_ks`: the Einstein tensor of two metrics that are not diagonal (de Sitter space in
   Painlevé-Gullstrand coordinates, plane-fronted waves in Kerr-Schild form).
5. `curvature_regular`, `solution_integrable`: no derivative and no integral in the statement is a junk value.
   `weak_iff_divergence`: the weak form of a conservation law is equivalent to the pointwise one for smooth densities.
6. `exists_future_radius`: for small `η` every solution has `u` in the same half of the light cone as `J₀`.
7. `divDens_eq`: `∂_a (√|g| Jᵃ) = √|g| ∇_a Jᵃ` with the Christoffel symbols of `Defs`.
8. `theoremA_text`, `stationary_text`: Theorem A in the form of the paper, with the direction of time.
   `infinitely_many`: infinitely many solutions within `η` of every strict subsolution.

Not proved here: the contracted Bianchi identity.
-/

set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Audit2

/-! ## 1. The basic notions mean what they should -/

/-- `Matrix.PosDef` is the usual notion: symmetric, and `A^{ab} ξ_a ξ_b > 0` for every covector `ξ ≠ 0`. -/
theorem posDef_iff (A : Mat4) :
    A.PosDef ↔ A.IsSymm ∧ ∀ ξ : Vec4, ξ ≠ 0 → 0 < ∑ a, ∑ b, A a b * (ξ a * ξ b) := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have h : ∀ ξ : Vec4, star ξ ⬝ᵥ (A *ᵥ ξ) = ∑ a, ∑ b, A a b * (ξ a * ξ b) := fun ξ => by
    rw [← ip_eq_sum]; simp [ip]
  simp only [h]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa [Matrix.IsHermitian, Matrix.IsSymm] using h1, fun ξ hξ => h2 hξ⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa [Matrix.IsHermitian, Matrix.IsSymm] using h1, fun ξ hξ => h2 ξ hξ⟩

/-- For `P = std` the operator `∂_a` is the ordinary partial derivative with respect to `xᵃ`. -/
theorem pd_std_hasDerivAt {F : Pt 4 → ℝ} {x : Pt 4} (hF : DifferentiableAt ℝ F x) (a : Fin 4) :
    HasDerivAt (fun s => F (Function.update x a s)) (pd std a F x) (x a) := by
  have h1 : HasDerivAt (Function.update x a) (Pi.single a (1 : ℝ)) (x a) := hasDerivAt_update x a (x a)
  have h2 : HasFDerivAt F (fderiv ℝ F x) (Function.update x a (x a)) := by
    rw [Function.update_eq_self]; exact hF.hasFDerivAt
  exact h2.comp_hasDerivAt (x a) h1

/-- The integrals are Lebesgue integrals on `ℝ⁴`, normalised so that the unit cube has volume 1. -/
theorem volume_cube : (volume : Measure (Pt 4)) (Set.univ.pi fun _ => Set.Icc (0:ℝ) 1) = 1 := by
  rw [volume_pi_pi]; simp

/-- `C²` for the metric is `C²` for each of the 16 component functions. -/
theorem contDiffOn_two_iff {Ω : Set (Pt 4)} {g : Pt 4 → Mat4} :
    ContDiffOn ℝ 2 g Ω ↔ ∀ a b, ContDiffOn ℝ 2 (fun x => g x a b) Ω := contDiffOn_mat

/-! ## 2. A perfect fluid is not a strict subsolution -/

/-- For every `u ∈ ℝ⁴` there is a covector `ξ ≠ 0` with `ξ(u) = 0`. -/
lemma exists_annihilator (u : Vec4) : ∃ ξ : Vec4, ξ ≠ 0 ∧ ∑ a, ξ a * u a = 0 := by
  by_cases h : u 0 = 0
  · refine ⟨![1, 0, 0, 0], fun h1 => ?_, by simp [Fin.sum_univ_four, h]⟩
    have := congrFun h1 0; simp at this
  · refine ⟨![-u 1, u 0, 0, 0], fun h1 => h ?_, by simp [Fin.sum_univ_four]; ring⟩
    have := congrFun h1 1; simpa using this

/-- **If `T` is the tensor of a perfect fluid, then `A` is not positive definite, whatever `J` is.** (`w` may be any
number; `ξ(u) = 0` gives `A(ξ,ξ) = -κ ξ(J)² ≤ 0`.) -/
theorem fluid_not_posDef (L : Law) {g T : Mat4} {u : Vec4} {w : ℝ} (ht : gtr g T ∈ L.I)
    (hT : T = w • dyad u + L.p (gtr g T) • g⁻¹) (J : Vec4) : ¬(L.A g T J).PosDef := by
  intro h
  obtain ⟨ξ, h0, h1⟩ := exists_annihilator u
  have h2 := ((posDef_iff _).1 h).2 ξ h0
  have h3 : L.A g T J = w • dyad u - L.κ (gtr g T) • dyad J := by
    unfold Law.A
    generalize L.p (gtr g T) = p at *
    generalize L.κ (gtr g T) = k at *
    rw [hT]; abel
  have h4 : ∑ a, ∑ b, L.A g T J a b * (ξ a * ξ b)
      = w * (∑ a, ξ a * u a) ^ 2 - L.κ (gtr g T) * (∑ a, ξ a * J a) ^ 2 := by
    rw [h3]; simp [Fin.sum_univ_four]; ring
  rw [h4, h1] at h2
  have := L.κ_pos ht
  nlinarith [mul_nonneg this.le (sq_nonneg (∑ a, ξ a * J a))]

/-- Consequence: no strict subsolution satisfies Einstein's equations with a perfect fluid of the same law, at any
point and with any `u`. -/
theorem strictSub_not_fluid {m : ℕ} {P : Fin 4 → Pt m} {L : Law} {Ω : Set (Pt m)} {g : Pt m → Mat4}
    {J : Pt m → Vec4} (h : StrictSub P L Ω g J) {x : Pt m} (hx : x ∈ Ω) (u : Vec4) :
    ¬∀ a b, einstein P g x a b = 8 * Real.pi *
      ((L.ε (trT P g x) + L.p (trT P g x)) * (u a * u b) + L.p (trT P g x) * (g x)⁻¹ a b) := by
  intro h1
  have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
  refine fluid_not_posDef L (T := energy P g x) (u := u) (w := L.ε (trT P g x) + L.p (trT P g x))
    (h.strict x hx).mem ?_ (J x) (h.strict x hx).posDef
  ext a b
  show (8 * Real.pi)⁻¹ * einstein P g x a b = _
  rw [h1 a b, inv_mul_cancel_left₀ h8]
  rfl

/-! The curvature at a point depends only on the metric near the point. -/

lemma christoffel_congr {m : ℕ} (P : Fin 4 → Pt m) {g g' : Pt m → Mat4} {x : Pt m} (h : g =ᶠ[𝓝 x] g') (a b c : Fin 4) :
    christoffel P g x a b c = christoffel P g' x a b c := by
  have h1 : ∀ e a b, pd P e (fun y => g y a b) x = pd P e (fun y => g' y a b) x := fun e a b =>
    pd_congr P (h.mono fun y hy => by simp only [hy])
  unfold christoffel
  simp only [h1, h.self_of_nhds]

lemma energy_congr' {m : ℕ} (P : Fin 4 → Pt m) {g g' : Pt m → Mat4} {x : Pt m} (h : g =ᶠ[𝓝 x] g') :
    energy P g x = energy P g' x := by
  have h1 : ∀ e a b c, pd P e (fun y => christoffel P g y a b c) x
      = pd P e (fun y => christoffel P g' y a b c) x := fun e a b c =>
    pd_congr P (h.eventuallyEq_nhds.mono fun y hy => christoffel_congr P hy a b c)
  ext a b
  simp only [energy, einstein, einsteinLow, scalarCurv, ricci, h1, christoffel_congr P h, h.self_of_nhds]

/-- **The solution is never the subsolution itself.** Near no point of `Ω` does the metric `g` of a solution
(`Conclusion`) coincide with `g₀`. So the theorem is not true for the trivial reason `g = g₀`. -/
theorem solution_ne {m : ℕ} {P : Fin 4 → Pt m} {L : Law} {Ω : Set (Pt m)} {g₀ : Pt m → Mat4} {J₀ : Pt m → Vec4}
    {η : Pt m → ℝ} {g : Pt m → Mat4} {u : Pt m → Vec4} {B : Pt m → Mat4} (h : StrictSub P L Ω g₀ J₀)
    (H : Conclusion P L Ω g₀ J₀ η g u B) {x : Pt m} (hx : x ∈ Ω) : ¬g =ᶠ[𝓝 x] g₀ := by
  intro h1
  have e1 := energy_congr' P h1
  have e2 := h1.self_of_nhds
  have e3 : trT P g x = trT P g₀ x := by unfold trT; rw [e1, e2]
  refine strictSub_not_fluid h hx (u x) fun a b => ?_
  have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
  have e4 : einstein P g₀ x = einstein P g x := by
    have : ∀ G : Pt m → Mat4, einstein P G x = (8 * Real.pi) • energy P G x := fun G => by
      rw [energy, smul_smul, mul_inv_cancel₀ h8, one_smul]
    rw [this, this, e1]
  rw [e4, H.einstein_eq x hx a b, e3, e2]

/-! ## 3. Every law has strict subsolutions -/

section everyLaw

/-- `h(t) = u₀ t + v₀ t²/2`. -/
def qH (u₀ v₀ t : ℝ) : ℝ := u₀ * t + v₀ / 2 * t ^ 2
def qU (u₀ v₀ t : ℝ) : ℝ := u₀ + v₀ * t

lemma qH_deriv (u₀ v₀ t : ℝ) : HasDerivAt (qH u₀ v₀) (qU u₀ v₀ t) t := by
  have h1 : HasDerivAt (fun t : ℝ => u₀ * t + v₀ / 2 * t ^ 2) (u₀ * 1 + v₀ / 2 * ((2 : ℕ) * t ^ (2 - 1))) t :=
    ((hasDerivAt_id' t).const_mul u₀).add ((hasDerivAt_pow 2 t).const_mul (v₀ / 2))
  have h2 : (u₀ * 1 + v₀ / 2 * ((2 : ℕ) * t ^ (2 - 1)) : ℝ) = qU u₀ v₀ t := by unfold qU; push_cast; ring
  rw [← h2]; exact h1

lemma qU_deriv (u₀ v₀ t : ℝ) : HasDerivAt (qU u₀ v₀) v₀ t := by
  have h1 : HasDerivAt (fun t : ℝ => u₀ + v₀ * t) (v₀ * 1) t := ((hasDerivAt_id' t).const_mul v₀).const_add u₀
  rw [mul_one] at h1; exact h1

/-- Energy density and pressure of `frw (qH u₀ v₀)`. -/
def qE (u₀ v₀ t : ℝ) : ℝ := (8 * Real.pi)⁻¹ * (3 / 4 * qU u₀ v₀ t ^ 2)
def qQ (u₀ v₀ t : ℝ) : ℝ := -((8 * Real.pi)⁻¹ * (v₀ + 3 / 4 * qU u₀ v₀ t ^ 2))
/-- The current `N₀ a⁻³ e₀`, `a = e^{h/2}`. -/
def qN (u₀ v₀ N₀ t : ℝ) : ℝ := N₀ * Real.exp (-(3 / 2 * qH u₀ v₀ t))
def qJ (u₀ v₀ N₀ : ℝ) (x : Pt 4) : Vec4 := Pi.single 0 (qN u₀ v₀ N₀ (x 0))

variable (u₀ v₀ N₀ : ℝ)

lemma q_energy (x : Pt 4) : energy std (frw (qH u₀ v₀)) x = Matrix.diagonal ![qE u₀ v₀ (x 0),
    Real.exp (-qH u₀ v₀ (x 0)) * qQ u₀ v₀ (x 0), Real.exp (-qH u₀ v₀ (x 0)) * qQ u₀ v₀ (x 0),
    Real.exp (-qH u₀ v₀ (x 0)) * qQ u₀ v₀ (x 0)] := by
  rw [energy, einstein_frw (qH_deriv u₀ v₀) (qU_deriv u₀ v₀) x]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [qE, qQ] <;> ring

lemma q_trace (x : Pt 4) : gtr (frw (qH u₀ v₀) x) (energy std (frw (qH u₀ v₀)) x)
    = 3 * qQ u₀ v₀ (x 0) - qE u₀ v₀ (x 0) := by
  have he : Real.exp (qH u₀ v₀ (x 0)) * Real.exp (-qH u₀ v₀ (x 0)) = 1 := by rw [← Real.exp_add]; simp
  rw [q_energy]
  simp [gtr, Fin.sum_univ_four, frw, frwE]
  linear_combination 3 * qQ u₀ v₀ (x 0) * he

lemma q_ip (x : Pt 4) : ip (frw (qH u₀ v₀) x) (qJ u₀ v₀ N₀ x) (qJ u₀ v₀ N₀ x) = -(qN u₀ v₀ N₀ (x 0)) ^ 2 := by
  simp [ip_eq_sum, Fin.sum_univ_four, frw, frwE, qJ]; ring

lemma q_dens (x : Pt 4) (a : Fin 4) : dens (frw (qH u₀ v₀)) (qJ u₀ v₀ N₀) x a = if a = 0 then N₀ else 0 := by
  set s := qH u₀ v₀ (x 0) with hs0
  have hdet : (frw (qH u₀ v₀) x).det = -Real.exp (3 * s) := by
    have : Real.exp (3 * s) = Real.exp s * Real.exp s * Real.exp s := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [this, frw, frwE, Matrix.det_diagonal]
    simp [Fin.prod_univ_four, ← hs0]
  have hs : √|(frw (qH u₀ v₀) x).det| = Real.exp (3 / 2 * s) := by
    rw [hdet, abs_neg, abs_of_pos (Real.exp_pos _)]
    have : Real.exp (3 * s) = Real.exp (3 / 2 * s) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this, Real.sqrt_sq (Real.exp_pos _).le]
  have he : Real.exp (3 / 2 * s) * Real.exp (-(3 / 2 * s)) = 1 := by rw [← Real.exp_add]; simp
  unfold dens
  rw [hs]
  by_cases ha : a = 0
  · subst ha
    simp only [qJ, Pi.single_eq_same, qN, ite_true, ← hs0]
    linear_combination N₀ * he
  · simp [qJ, ha]

/-- The condition (2.3) for these data, at one time. -/
lemma q_strictAt (L : Law) {x : Pt 4} (hN : 0 < N₀) (h1 : 3 * qQ u₀ v₀ (x 0) - qE u₀ v₀ (x 0) ∈ L.I)
    (h2 : L.p (3 * qQ u₀ v₀ (x 0) - qE u₀ v₀ (x 0)) < qQ u₀ v₀ (x 0))
    (h3 : L.κ (3 * qQ u₀ v₀ (x 0) - qE u₀ v₀ (x 0)) * qN u₀ v₀ N₀ (x 0) ^ 2
      < qE u₀ v₀ (x 0) + L.p (3 * qQ u₀ v₀ (x 0) - qE u₀ v₀ (x 0)))
    (h4 : L.n (3 * qQ u₀ v₀ (x 0) - qE u₀ v₀ (x 0)) < qN u₀ v₀ N₀ (x 0)) :
    L.StrictAt (frw (qH u₀ v₀) x) (energy std (frw (qH u₀ v₀)) x) (qJ u₀ v₀ N₀ x) := by
  have hN' : 0 < qN u₀ v₀ N₀ (x 0) := mul_pos hN (Real.exp_pos _)
  have ht := q_trace u₀ v₀ x
  have hinv : (frw (qH u₀ v₀) x)⁻¹ = _ := frwE_inv (qH u₀ v₀ (x 0))
  refine ⟨?_, by rw [ht]; exact h1, ?_, ?_⟩
  · rw [q_ip, neg_lt_zero]; positivity
  · have hA : L.A (frw (qH u₀ v₀) x) (energy std (frw (qH u₀ v₀)) x) (qJ u₀ v₀ N₀ x) = Matrix.diagonal
        ![qE u₀ v₀ (x 0) + L.p (3 * qQ u₀ v₀ (x 0) - qE u₀ v₀ (x 0))
            - L.κ (3 * qQ u₀ v₀ (x 0) - qE u₀ v₀ (x 0)) * qN u₀ v₀ N₀ (x 0) ^ 2,
          Real.exp (-qH u₀ v₀ (x 0)) * (qQ u₀ v₀ (x 0) - L.p (3 * qQ u₀ v₀ (x 0) - qE u₀ v₀ (x 0))),
          Real.exp (-qH u₀ v₀ (x 0)) * (qQ u₀ v₀ (x 0) - L.p (3 * qQ u₀ v₀ (x 0) - qE u₀ v₀ (x 0))),
          Real.exp (-qH u₀ v₀ (x 0)) * (qQ u₀ v₀ (x 0) - L.p (3 * qQ u₀ v₀ (x 0) - qE u₀ v₀ (x 0)))] := by
      rw [Law.A, ht, q_energy, hinv]
      generalize L.p _ = p
      generalize L.κ _ = k
      ext a b
      fin_cases a <;> fin_cases b <;> simp [qJ] <;> first | ring1 | (left; ring1)
    rw [hA]
    refine Matrix.PosDef.diagonal fun a => ?_
    have h5 := sub_pos.2 h2
    have h6 := sub_pos.2 h3
    have h7 := Real.exp_pos (-qH u₀ v₀ (x 0))
    fin_cases a
    · exact h6
    all_goals exact mul_pos h7 h5
  · rw [ht, tlen, q_ip, neg_neg, Real.sqrt_sq hN'.le]; exact h4

end everyLaw

/-- **The hypotheses can be satisfied for every law whose interval is not empty:** for every `t₁ ∈ I` there is a
strict subsolution on a nonempty open set, with `t = t₁` at the origin (a Friedmann metric whose pressure is larger
than the pressure `p(t₁)` of the law). -/
theorem exists_strictSub (L : Law) {t₁ : ℝ} (ht₁ : t₁ ∈ L.I) :
    ∃ (Ω : Set (Pt 4)) (g : Pt 4 → Mat4) (J : Pt 4 → Vec4), IsOpen Ω ∧ (0 : Pt 4) ∈ Ω ∧ StrictSub std L Ω g J ∧
      trT std g 0 = t₁ := by
  have hc : 0 < (8 * Real.pi)⁻¹ := by positivity
  have hκ := L.κ_pos ht₁
  have hn := L.n_pos t₁ ht₁
  have hw := L.w_eq ht₁
  have hκn := L.κ_mul ht₁
  -- pressure `Q > p(t₁)`, energy density `E = 3Q - t₁ > 0`
  obtain ⟨Q, hQ1, hQ2⟩ : ∃ Q, L.p t₁ < Q ∧ 0 < 3 * Q - t₁ :=
    ⟨|L.p t₁| + |t₁| + 1, by linarith [le_abs_self (L.p t₁), abs_nonneg t₁],
      by linarith [le_abs_self t₁, abs_nonneg t₁, abs_nonneg (L.p t₁)]⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ℝ, (8 * Real.pi)⁻¹ * (3 / 4 * u₀ ^ 2) = 3 * Q - t₁ := by
    refine ⟨√(4 / 3 * (8 * Real.pi) * (3 * Q - t₁)), ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ℝ, -((8 * Real.pi)⁻¹ * (v₀ + 3 / 4 * u₀ ^ 2)) = Q := by
    refine ⟨-(8 * Real.pi) * Q - 3 / 4 * u₀ ^ 2, ?_⟩
    field_simp
    ring
  -- the current: `n² < N₀²`, `κ N₀² < E + p`
  obtain ⟨N₀, hN0, hN1, hN2⟩ : ∃ N₀ : ℝ, 0 < N₀ ∧ L.n t₁ < N₀ ∧ L.κ t₁ * N₀ ^ 2 < 3 * Q - t₁ + L.p t₁ := by
    have h1 : 0 < 3 * (Q - L.p t₁) / (2 * L.κ t₁) := by have := sub_pos.2 hQ1; positivity
    refine ⟨√(L.n t₁ ^ 2 + 3 * (Q - L.p t₁) / (2 * L.κ t₁)), by positivity, ?_, ?_⟩
    · exact Real.lt_sqrt_of_sq_lt (by linarith)
    · rw [Real.sq_sqrt (by positivity), mul_add, hκn, hw]
      have : L.κ t₁ * (3 * (Q - L.p t₁) / (2 * L.κ t₁)) = 3 / 2 * (Q - L.p t₁) := by field_simp
      rw [this]; linarith
  -- the values at time `0`
  have e1 : qE u₀ v₀ 0 = 3 * Q - t₁ := by simp only [qE, qU, mul_zero, add_zero]; exact hu₀
  have e2 : qQ u₀ v₀ 0 = Q := by simp only [qQ, qU, mul_zero, add_zero]; exact hv₀
  have e3 : qN u₀ v₀ N₀ 0 = N₀ := by simp [qN, qH]
  have e4 : 3 * qQ u₀ v₀ 0 - qE u₀ v₀ 0 = t₁ := by rw [e1, e2]; ring
  -- continuity at time `0`
  have c1 : ContinuousAt (qE u₀ v₀) 0 := by unfold qE qU; fun_prop
  have c2 : ContinuousAt (qQ u₀ v₀) 0 := by unfold qQ qU; fun_prop
  have c3 : ContinuousAt (qN u₀ v₀ N₀) 0 := by unfold qN qH; fun_prop
  have c4 : ContinuousAt (fun t => 3 * qQ u₀ v₀ t - qE u₀ v₀ t) 0 := (c2.const_mul 3).sub c1
  have hI : L.I ∈ 𝓝 (3 * qQ u₀ v₀ 0 - qE u₀ v₀ 0) := by rw [e4]; exact L.isOpen_I.mem_nhds ht₁
  have c5 : ContinuousAt (fun t => L.p (3 * qQ u₀ v₀ t - qE u₀ v₀ t)) 0 :=
    ContinuousAt.comp (g := L.p) (L.smooth_p.continuousOn.continuousAt hI) c4
  have c6 : ContinuousAt (fun t => L.n (3 * qQ u₀ v₀ t - qE u₀ v₀ t)) 0 :=
    ContinuousAt.comp (g := L.n) (L.smooth_n.continuousOn.continuousAt hI) c4
  have hκc : ContinuousOn L.κ L.I := by
    unfold Law.κ Law.w
    exact (L.smooth_ε.continuousOn.add L.smooth_p.continuousOn).div (L.smooth_n.continuousOn.pow 2)
      fun t ht => (pow_pos (L.n_pos t ht) 2).ne'
  have c7 : ContinuousAt (fun t => L.κ (3 * qQ u₀ v₀ t - qE u₀ v₀ t)) 0 :=
    ContinuousAt.comp (g := L.κ) (hκc.continuousAt hI) c4
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), 3 * qQ u₀ v₀ t - qE u₀ v₀ t ∈ L.I ∧
      L.p (3 * qQ u₀ v₀ t - qE u₀ v₀ t) < qQ u₀ v₀ t ∧
      L.κ (3 * qQ u₀ v₀ t - qE u₀ v₀ t) * qN u₀ v₀ N₀ t ^ 2 < qE u₀ v₀ t + L.p (3 * qQ u₀ v₀ t - qE u₀ v₀ t) ∧
      L.n (3 * qQ u₀ v₀ t - qE u₀ v₀ t) < qN u₀ v₀ N₀ t :=
    (c4.eventually_mem hI).and ((c5.eventually_lt c2 (by rw [e4, e2]; exact hQ1)).and
      (((c7.mul (c3.pow 2)).eventually_lt (c1.add c5) (by
        show L.κ (3 * qQ u₀ v₀ 0 - qE u₀ v₀ 0) * qN u₀ v₀ N₀ 0 ^ 2
          < qE u₀ v₀ 0 + L.p (3 * qQ u₀ v₀ 0 - qE u₀ v₀ 0)
        rw [e4, e3, e1]; exact hN2)).and
        (c6.eventually_lt c3 (by rw [e4, e3]; exact hN1))))
  obtain ⟨V, hV, hVo, hV0⟩ := eventually_nhds_iff.1 hev
  refine ⟨(fun x : Pt 4 => x 0) ⁻¹' V, frw (qH u₀ v₀), qJ u₀ v₀ N₀, hVo.preimage (continuous_apply 0), hV0,
    ⟨?_, ?_, fun x _ => frwE_lorentzian _, fun x _ => ?_, fun x hx => ?_⟩, ?_⟩
  · refine contDiffOn_mat.2 fun a b => ContDiff.contDiffOn ?_
    have h1 : ContDiff ℝ ∞ fun x : Pt 4 => Real.exp (qH u₀ v₀ (x 0)) := by unfold qH; fun_prop
    by_cases hab : a = b
    · subst hab
      fin_cases a
      · simpa [frw, frwE] using contDiff_const
      all_goals simpa [frw, frwE] using h1
    · simpa [frw, frwE, hab] using contDiff_const
  · refine contDiffOn_vec.2 fun a => ContDiff.contDiffOn ?_
    by_cases ha : a = 0
    · subst ha
      simp only [qJ, Pi.single_eq_same, qN, qH]; fun_prop
    · simpa [qJ, ha] using contDiff_const
  · have h1 : ∀ a, (fun y => dens (frw (qH u₀ v₀)) (qJ u₀ v₀ N₀) y a) = fun _ => if a = 0 then N₀ else 0 :=
      fun a => funext fun y => q_dens u₀ v₀ N₀ y a
    simp only [divDens, h1, pd_const, Finset.sum_const_zero]
  · obtain ⟨h1, h2, h3, h4⟩ := hV (x 0) hx
    exact q_strictAt u₀ v₀ N₀ L hN0 h1 h2 h3 h4
  · rw [trT, q_trace]; exact e4

/-! ## 4. The Einstein tensor of metrics that are not diagonal -/

lemma pd_id (i c : Fin 4) (x : Pt 4) : pd std c (fun y => y i) x = if c = i then 1 else 0 :=
  pd_coord i (F := fun t => t) (hasDerivAt_id' (x i)) c

lemma pd_neg (c : Fin 4) (F : Pt 4 → ℝ) (x : Pt 4) : pd std c (fun y => -F y) x = -pd std c F x := by
  unfold pd; rw [fderiv_fun_neg]; rfl

/-! ### De Sitter space in Painlevé-Gullstrand coordinates -/

/-- `-dt² + ∑ (dxⁱ - H xⁱ dt)²`. The metric depends on `x¹, x², x³`, and all components `g_{0i}` are different from 0. -/
def pg (H : ℝ) (x : Pt 4) : Mat4 := !![-1 + H ^ 2 * (x 1 * x 1 + x 2 * x 2 + x 3 * x 3), -(H * x 1), -(H * x 2), -(H * x 3);
  -(H * x 1), 1, 0, 0; -(H * x 2), 0, 1, 0; -(H * x 3), 0, 0, 1]

lemma pg_inv (H : ℝ) (x : Pt 4) : (pg H x)⁻¹ = !![-1, -(H * x 1), -(H * x 2), -(H * x 3);
    -(H * x 1), 1 - H ^ 2 * (x 1 * x 1), -(H ^ 2 * (x 1 * x 2)), -(H ^ 2 * (x 1 * x 3));
    -(H * x 2), -(H ^ 2 * (x 1 * x 2)), 1 - H ^ 2 * (x 2 * x 2), -(H ^ 2 * (x 2 * x 3));
    -(H * x 3), -(H ^ 2 * (x 1 * x 3)), -(H ^ 2 * (x 2 * x 3)), 1 - H ^ 2 * (x 3 * x 3)] := by
  refine Matrix.inv_eq_right_inv ?_
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pg, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- `Γ^0_{bc}`. -/
def pgΓ₀ (H : ℝ) (y : Pt 4) : Fin 4 → Fin 4 → ℝ := ![![H ^ 3 * (y 1 * y 1 + y 2 * y 2 + y 3 * y 3), -(H ^ 2 * y 1), -(H ^ 2 * y 2), -(H ^ 2 * y 3)],
  ![-(H ^ 2 * y 1), H, 0, 0], ![-(H ^ 2 * y 2), 0, H, 0], ![-(H ^ 2 * y 3), 0, 0, H]]

/-- `Γ^i_{bc} = H xⁱ Γ^0_{bc} - H² xⁱ δ_{b0} δ_{c0}`. -/
def pgΓ (H : ℝ) (y : Pt 4) (a b c : Fin 4) : ℝ :=
  if a = 0 then pgΓ₀ H y b c else H * (y a * pgΓ₀ H y b c) - (if b = 0 ∧ c = 0 then H ^ 2 * y a else 0)

lemma pd_pg (H : ℝ) (x : Pt 4) (e a b : Fin 4) : pd std e (fun y => pg H y a b) x =
    (![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
      ![![2 * H ^ 2 * x 1, -H, 0, 0], ![-H, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
      ![![2 * H ^ 2 * x 2, 0, -H, 0], ![0, 0, 0, 0], ![-H, 0, 0, 0], ![0, 0, 0, 0]],
      ![![2 * H ^ 2 * x 3, 0, 0, -H], ![0, 0, 0, 0], ![0, 0, 0, 0], ![-H, 0, 0, 0]]] : Fin 4 → Fin 4 → Fin 4 → ℝ) e a b := by
  fin_cases a <;> fin_cases b <;> simp only [pg, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_fin_one] <;>
    simp (disch := fun_prop) only [pd_add, pd_mul, pd_const, pd_neg, pd_id] <;>
    fin_cases e <;> simp <;> ring

lemma christoffel_pg (H : ℝ) (x : Pt 4) (a b c : Fin 4) : christoffel std (pg H) x a b c = pgΓ H x a b c := by
  unfold christoffel
  simp only [pd_pg, pg_inv]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Fin.sum_univ_four, pgΓ, pgΓ₀] <;> ring

/-- `∂_e Γ^0_{bc}`. -/
def pgD₀ (H : ℝ) (y : Pt 4) (e : Fin 4) : Fin 4 → Fin 4 → ℝ :=
  let d : Fin 4 → ℝ := fun i => if e = i then 1 else 0
  ![![H ^ 3 * (2 * (y 1 * d 1 + y 2 * d 2 + y 3 * d 3)), -(H ^ 2 * d 1), -(H ^ 2 * d 2), -(H ^ 2 * d 3)],
    ![-(H ^ 2 * d 1), 0, 0, 0], ![-(H ^ 2 * d 2), 0, 0, 0], ![-(H ^ 2 * d 3), 0, 0, 0]]

lemma pd_pgΓ₀ (H : ℝ) (x : Pt 4) (e b c : Fin 4) :
    DifferentiableAt ℝ (fun y => pgΓ₀ H y b c) x ∧ pd std e (fun y => pgΓ₀ H y b c) x = pgD₀ H x e b c := by
  fin_cases b <;> fin_cases c <;> simp only [pgΓ₀, pgD₀, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_fin_one] <;>
    refine ⟨by fun_prop, ?_⟩ <;>
    simp (disch := fun_prop) only [pd_add, pd_mul, pd_const, pd_neg, pd_id] <;> ring

/-- `∂_e Γ^a_{bc}`. -/
def pgD (H : ℝ) (y : Pt 4) (e a b c : Fin 4) : ℝ :=
  if a = 0 then pgD₀ H y e b c else H * ((if e = a then 1 else 0) * pgΓ₀ H y b c + y a * pgD₀ H y e b c)
    - (if b = 0 ∧ c = 0 then H ^ 2 * (if e = a then 1 else 0) else 0)

lemma pd_pgΓ (H : ℝ) (x : Pt 4) (e a b c : Fin 4) : pd std e (fun y => pgΓ H y a b c) x = pgD H x e a b c := by
  obtain ⟨h1, h2⟩ := pd_pgΓ₀ H x e b c
  have h3 : DifferentiableAt ℝ (fun y : Pt 4 => y a) x := by fun_prop
  unfold pgΓ pgD
  by_cases ha : a = 0
  · simp only [ha, ite_true]; exact h2
  · simp only [ha, ite_false]
    have h4 : DifferentiableAt ℝ (fun y : Pt 4 => H * (y a * pgΓ₀ H y b c)) x := (h3.fun_mul h1).const_mul H
    by_cases hbc : b = 0 ∧ c = 0
    · simp only [hbc, and_self, ite_true] at h4 h1 h2 ⊢
      rw [pd_sub std h4 (h3.const_mul _), pd_const_mul std _ (h3.fun_mul h1), pd_mul std h3 h1, pd_const_mul std _ h3,
        pd_id, h2]
    · simp only [hbc, ite_false]
      rw [pd_sub std h4 (differentiableAt_const _), pd_const_mul std _ (h3.fun_mul h1), pd_mul std h3 h1, pd_const,
        pd_id, h2]

/-- `R_{bc} = 3H² g_{bc}`. -/
lemma ricci_pg (H : ℝ) (x : Pt 4) (b c : Fin 4) : ricci std (pg H) x b c = 3 * H ^ 2 * pg H x b c := by
  have h1 : ∀ e a b c, pd std e (fun y => christoffel std (pg H) y a b c) x = pgD H x e a b c := fun e a b c => by
    simp only [christoffel_pg]; exact pd_pgΓ H x e a b c
  unfold ricci
  simp only [h1]
  simp only [christoffel_pg]
  fin_cases b <;> fin_cases c <;> simp [Fin.sum_univ_four, pgΓ, pgΓ₀, pgD, pgD₀, pg] <;> ring

/-- **De Sitter space in Painlevé-Gullstrand coordinates:** `G^{ab} = -3H² g^{ab}`, the same result as for the
diagonal form of the same space in `einstein_deSitter`. -/
theorem einstein_pg (H : ℝ) (x : Pt 4) : einstein std (pg H) x = -(3 * H ^ 2) • (pg H x)⁻¹ := by
  have hd : IsUnit (pg H x).det := by
    refine Matrix.isUnit_det_of_left_inverse (B := (pg H x)⁻¹) ?_
    rw [pg_inv]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pg, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have hs : (pg H x)ᵀ = pg H x := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pg]
  have h1 : (pg H x)⁻¹ * pg H x = 1 := Matrix.nonsing_inv_mul _ hd
  have hsi : ((pg H x)⁻¹)ᵀ = (pg H x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hs]
  have hR : scalarCurv std (pg H) x = 12 * H ^ 2 := by
    unfold scalarCurv
    simp only [ricci_pg]
    have h2 : ∑ a, ∑ b, (pg H x)⁻¹ a b * (3 * H ^ 2 * pg H x a b) = 3 * H ^ 2 * ((pg H x)⁻¹ * pg H x).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have : pg H x a b = pg H x b a := congrFun (congrFun hs b) a
      rw [this]; ring
    rw [h2, h1, Matrix.trace_one]; norm_num; ring
  ext a b
  have h3 : einstein std (pg H) x a b = -(3 * H ^ 2) * ((pg H x)⁻¹ * pg H x * ((pg H x)⁻¹)ᵀ) a b := by
    simp only [einstein, einsteinLow, Matrix.of_apply, hR, ricci_pg, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [h3, h1, Matrix.one_mul, hsi, Matrix.smul_apply, smul_eq_mul]

/-! ### Plane-fronted waves in Kerr-Schild form -/

/-- The null covector `k_a = (1,0,0,-1)`, `k = dt - dz`, and the vector `k^a = (-1,0,0,-1)`. -/
def kl : Vec4 := ![1, 0, 0, -1]
def ku : Vec4 := ![-1, 0, 0, -1]

/-- `g_{ab} = η_{ab} + F k_a k_b`. -/
def ks (F : Pt 4 → ℝ) (x : Pt 4) : Mat4 := !![-1 + F x, 0, 0, -F x; 0, 1, 0, 0; 0, 0, 1, 0; -F x, 0, 0, 1 + F x]

lemma ks_inv (F : Pt 4 → ℝ) (x : Pt 4) :
    (ks F x)⁻¹ = !![-1 - F x, 0, 0, -F x; 0, 1, 0, 0; 0, 0, 1, 0; -F x, 0, 0, 1 - F x] := by
  refine Matrix.inv_eq_right_inv ?_
  ext a b
  fin_cases a <;> fin_cases b <;> simp [ks, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- `½ [k^a (k_c p_b + k_b p_c) - p^a k_b k_c]`. -/
def ksΓ (p : Fin 4 → ℝ) (a b c : Fin 4) : ℝ :=
  1 / 2 * (ku a * kl c * p b + ku a * kl b * p c - (if a = 0 then -1 else 1) * kl b * kl c * p a)

lemma pd_ks {F : Pt 4 → ℝ} (hF : ContDiff ℝ 2 F) (x : Pt 4) (e a b : Fin 4) :
    pd std e (fun y => ks F y a b) x = kl a * kl b * pd std e F x := by
  have h1 : DifferentiableAt ℝ F x := (hF.differentiable (by norm_num)).differentiableAt
  fin_cases a <;> fin_cases b <;> simp only [ks, kl, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_fin_one] <;>
    simp (disch := fun_prop) only [pd_add, pd_const, pd_neg] <;> ring

lemma christoffel_ks {F : Pt 4 → ℝ} (hF : ContDiff ℝ 2 F) (h3 : ∀ y, pd std 3 F y = -pd std 0 F y) (x : Pt 4)
    (a b c : Fin 4) : christoffel std (ks F) x a b c = ksΓ (fun e => pd std e F x) a b c := by
  unfold christoffel
  simp only [pd_ks hF, ks_inv]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Fin.sum_univ_four, ksΓ, kl, ku, h3 x] <;> ring

/-- **The Einstein tensor of a plane-fronted wave.** If `F ∈ C²` depends on `t - z`, `x`, `y` only, then
`G^{ab} = -½ (∂₁²F + ∂₂²F) k^a k^b`. -/
theorem einstein_ks {F : Pt 4 → ℝ} (hF : ContDiff ℝ 2 F) (h3 : ∀ y, pd std 3 F y = -pd std 0 F y) (x : Pt 4) :
    einstein std (ks F) x
      = (-(1 / 2) * (pd std 1 (pd std 1 F) x + pd std 2 (pd std 2 F) x)) • dyad ku := by
  have hd : ∀ e, DifferentiableAt ℝ (fun y => pd std e F y) x := fun e =>
    ((hF.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hs : ∀ e f, pd std e (pd std f F) x = pd std f (pd std e F) x := fun e f => pd_comm std hF.contDiffAt
  have hs3 : ∀ e, pd std e (pd std 3 F) x = -pd std e (pd std 0 F) x := fun e => by
    have : pd std 3 F = fun y => -pd std 0 F y := funext h3
    rw [this, pd_neg]
  have h1 : ∀ e a b c, pd std e (fun y => christoffel std (ks F) y a b c) x
      = ksΓ (fun f => pd std e (pd std f F) x) a b c := fun e a b c => by
    simp only [christoffel_ks hF h3, ksΓ]
    rw [pd_const_mul std _ (((hd b).const_mul _ |>.fun_add ((hd c).const_mul _)).fun_sub ((hd a).const_mul _)),
      pd_sub std ((hd b).const_mul _ |>.fun_add ((hd c).const_mul _)) ((hd a).const_mul _),
      pd_add std ((hd b).const_mul _) ((hd c).const_mul _), pd_const_mul std _ (hd b), pd_const_mul std _ (hd c),
      pd_const_mul std _ (hd a)]
  have e30 : pd std 3 (pd std 0 F) x = -pd std 0 (pd std 0 F) x := by rw [hs 3 0, hs3 0]
  have e31 : pd std 3 (pd std 1 F) x = -pd std 0 (pd std 1 F) x := by rw [hs 3 1, hs3 1, hs 1 0]
  have e32 : pd std 3 (pd std 2 F) x = -pd std 0 (pd std 2 F) x := by rw [hs 3 2, hs3 2, hs 2 0]
  have hR : ∀ b c, ricci std (ks F) x b c
      = -(1 / 2) * (pd std 1 (pd std 1 F) x + pd std 2 (pd std 2 F) x) * (kl b * kl c) := by
    intro b c
    unfold ricci
    simp only [h1]
    simp only [christoffel_ks hF h3]
    fin_cases b <;> fin_cases c <;>
      simp [Fin.sum_univ_four, ksΓ, kl, ku, hs3, e30, e31, e32, h3 x, hs 1 0, hs 2 0, hs 2 1] <;> ring
  have hS : scalarCurv std (ks F) x = 0 := by
    unfold scalarCurv
    simp only [hR, ks_inv]
    simp [Fin.sum_univ_four, kl]; ring
  ext a b
  unfold einstein einsteinLow
  simp only [hR, hS, ks_inv, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four, kl, ku] <;> ring

/-! ## 5. No integral in the statement is a junk value; what the weak equation says -/

section integrals
variable {m : ℕ} (P : Fin 4 → Pt m)

/-- A function that is continuous on `Ω`, times a continuous function with compact support in `Ω`, is integrable. -/
lemma integrable_mul_test {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F ψ : Pt m → ℝ} (hF : ContinuousOn F Ω) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) : Integrable fun x => F x * ψ x := by
  have h1 : Continuous fun x => F x * ψ x := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport ψ
    · exact (hF.continuousAt (hΩ.mem_nhds (hs hx))).mul hψ.continuousAt
    · have h : (fun y => F y * ψ y) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
        rw [hy]; simp
      exact continuousAt_const.congr h.symm
  exact h1.integrable_of_hasCompactSupport hc.mul_left

lemma test_pd {Ω : Set (Pt m)} {φ : Pt m → ℝ} (hφ : IsTest Ω φ) (a : Fin 4) :
    Continuous (pd P a φ) ∧ HasCompactSupport (pd P a φ) ∧ tsupport (pd P a φ) ⊆ Ω := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have hsub : tsupport (pd P a φ) ⊆ tsupport φ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
    by_contra hn
    have h4 : φ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hn
    exact hx (by rw [pd_congr P h4, pd_const])
  refine ⟨?_, ?_, hsub.trans h3⟩
  · exact continuousOn_univ.1 (contDiffOn_pd P isOpen_univ h1.contDiffOn a).continuousOn
  · exact h2.of_isClosed_subset (isClosed_tsupport _) hsub

lemma continuousOn_dens' {Ω : Set (Pt m)} {g : Pt m → Mat4} {J : Pt m → Vec4} (hg : ContinuousOn g Ω)
    (hJ : ContinuousOn J Ω) (a : Fin 4) : ContinuousOn (fun x => dens g J x a) Ω := by
  have h1 : ContinuousOn (fun x => (g x).det) Ω := (contDiffOn_det (contDiffOn_zero.2 hg)).continuousOn
  exact (Real.continuous_sqrt.comp_continuousOn h1.abs).mul (continuousOn_pi.1 hJ a)

/-- For a `C²` metric with `det g ≠ 0` all derivatives in the curvature formulas are derivatives of differentiable
functions, so no junk value of `fderiv` occurs; and the energy tensor and its trace are continuous. -/
theorem curvature_regular {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : Pt m → Mat4} (hg : ContDiffOn ℝ 2 g Ω)
    (hd : ∀ x ∈ Ω, (g x).det ≠ 0) :
    (∀ x ∈ Ω, ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x) ∧
    (∀ x ∈ Ω, ∀ a b c, DifferentiableAt ℝ (fun y => christoffel P g y a b c) x) ∧
    ContinuousOn (energy P g) Ω ∧ ContinuousOn (trT P g) Ω := by
  have h1 : ContDiffOn ℝ 1 g Ω := hg.of_le (by norm_num)
  have hi1 : ∀ a b, ContDiffOn ℝ 1 (fun x => (g x)⁻¹ a b) Ω := contDiffOn_entry (contDiffOn_inv h1 hd)
  have hi : ∀ a b, ContinuousOn (fun x => (g x)⁻¹ a b) Ω := fun a b => (hi1 a b).continuousOn
  have hgc : ∀ a b, ContinuousOn (fun x => g x a b) Ω := fun a b => (contDiffOn_entry h1 a b).continuousOn
  have hp : ∀ e a b, ContDiffOn ℝ 1 (pd P e fun y => g y a b) Ω := fun e a b => by
    have h : ContDiffOn ℝ ((1 : ℕ) + 1) (fun y => g y a b) Ω := (contDiffOn_entry hg a b).of_le (by norm_num)
    simpa using contDiffOn_pd_nat P hΩ 1 h e
  have hc : ∀ a b c, ContDiffOn ℝ 1 (fun x => christoffel P g x a b c) Ω := fun a b c => by
    unfold christoffel
    exact contDiffOn_const.mul (ContDiffOn.sum fun d _ => (hi1 a d).mul (((hp b d c).add (hp c d b)).sub (hp d b c)))
  have hc0 : ∀ a b c, ContinuousOn (fun x => christoffel P g x a b c) Ω := fun a b c => (hc a b c).continuousOn
  have hdc : ∀ e a b c, ContinuousOn (pd P e fun x => christoffel P g x a b c) Ω := fun e a b c => by
    have h : ContDiffOn ℝ ((0 : ℕ) + 1) (fun x => christoffel P g x a b c) Ω := (hc a b c).of_le (by norm_num)
    exact (contDiffOn_pd_nat P hΩ 0 h e).continuousOn
  have hr : ∀ b c, ContinuousOn (fun x => ricci P g x b c) Ω := fun b c => by
    unfold ricci
    exact ((continuousOn_finsetSum _ fun a _ => hdc a a b c).sub (continuousOn_finsetSum _ fun a _ => hdc c a b a)).add
      (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun d _ =>
        ((hc0 a a d).mul (hc0 d b c)).sub ((hc0 a c d).mul (hc0 d b a)))
  have hs : ContinuousOn (fun x => scalarCurv P g x) Ω := by
    unfold scalarCurv
    exact continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => (hi a b).mul (hr a b)
  have hE : ∀ a b, ContinuousOn (fun x => energy P g x a b) Ω := fun a b => by
    have h : ContinuousOn (fun x => (8 * Real.pi)⁻¹ *
        ∑ c, ∑ d, (g x)⁻¹ a c * (g x)⁻¹ b d * (ricci P g x c d - 1 / 2 * scalarCurv P g x * g x c d)) Ω :=
      continuousOn_const.mul (continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun d _ =>
        ((hi a c).mul (hi b d)).mul ((hr c d).sub ((continuousOn_const.mul hs).mul (hgc c d))))
    exact h.congr fun x _ => rfl
  refine ⟨fun x hx a b => ?_, fun x hx a b c => ?_, ?_, ?_⟩
  · exact ((contDiffOn_entry h1 a b).contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  · exact ((hc a b c).contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  · exact continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => hE a b
  · unfold trT gtr
    exact continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => (hgc a b).mul (hE a b)

variable {P} {L : Law} {Ω : Set (Pt m)} {g₀ : Pt m → Mat4} {J₀ : Pt m → Vec4} {η : Pt m → ℝ} {g : Pt m → Mat4}
  {u : Pt m → Vec4} {B : Pt m → Mat4}

/-- The density `√|g| n(t) uᵃ` of a solution is continuous on `Ω`. -/
lemma solution_dens (hΩ : IsOpen Ω) (H : Conclusion P L Ω g₀ J₀ η g u B) (a : Fin 4) :
    ContinuousOn (fun x => dens g (current P L g u) x a) Ω := by
  have hd : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (H.lorentz x hx).isUnit_det.ne_zero
  have h1 := (curvature_regular P hΩ H.metric_C2 hd).2.2.2
  exact continuousOn_dens' H.metric_C2.continuousOn ((L.smooth_n.continuousOn.comp h1 H.trace_mem).smul H.velocity_cont) a

/-- **All integrands in the statement are integrable**, so none of the integrals is the value `0` that Lean gives to
functions that are not integrable. -/
theorem solution_integrable (hΩ : IsOpen Ω) (h : StrictSub P L Ω g₀ J₀) (H : Conclusion P L Ω g₀ J₀ η g u B)
    {φ : Pt m → ℝ} (hφ : IsTest Ω φ) :
    Integrable (fun x => ∑ a, dens g (current P L g u) x a * pd P a φ x) ∧
    (∀ a, Integrable fun x => (dens g (current P L g u) x a - dens g₀ J₀ x a) * φ x) ∧
    ∀ a, Integrable fun x => ∑ b, B x a b * pd P b φ x := by
  have h1 := solution_dens hΩ H
  have h2 := continuousOn_dens' h.smooth_g.continuousOn h.smooth_J.continuousOn
  refine ⟨integrable_finsetSum _ fun a _ => ?_, fun a => ?_, fun a => integrable_finsetSum _ fun b _ => ?_⟩
  · obtain ⟨t1, t2, t3⟩ := test_pd P hφ a
    exact integrable_mul_test hΩ (h1 a) t1 t2 t3
  · exact integrable_mul_test hΩ ((h1 a).sub (h2 a)) hφ.1.continuous hφ.2.1 hφ.2.2
  · obtain ⟨t1, t2, t3⟩ := test_pd P hφ b
    exact integrable_mul_test hΩ (continuousOn_pi.1 (continuousOn_pi.1 H.potential_cont a) b) t1 t2 t3

/-- **What the weak form of a conservation law says:** for a smooth density `W` on `Ω` it is equivalent to
`∂_a Wᵃ = 0` at every point. So the test functions of `IsTest` are sufficiently many and the sign is right. -/
theorem weak_iff_divergence (hΩ : IsOpen Ω) {W : Pt m → Vec4} (hW : ContDiffOn ℝ ∞ W Ω) :
    (∀ φ, IsTest Ω φ → ∫ x, ∑ a, W x a * pd P a φ x = 0) ↔ ∀ x ∈ Ω, ∑ a, pd P a (fun y => W y a) x = 0 := by
  have hWa : ∀ a, ContDiffOn ℝ ∞ (fun y => W y a) Ω := contDiffOn_vec.1 hW
  have hDc : ContinuousOn (fun x => ∑ a, pd P a (fun y => W y a) x) Ω :=
    continuousOn_finsetSum _ fun a _ => (contDiffOn_pd P hΩ (hWa a) a).continuousOn
  have key : ∀ φ, IsTest Ω φ → ∫ x, ∑ a, W x a * pd P a φ x = -∫ x, φ x • ∑ a, pd P a (fun y => W y a) x := by
    intro φ hφ
    have hI1 : ∀ a, Integrable fun x => W x a * pd P a φ x := fun a => by
      obtain ⟨t1, t2, t3⟩ := test_pd P hφ a
      exact integrable_mul_test hΩ (hWa a).continuousOn t1 t2 t3
    have hI2 : ∀ a, Integrable fun x => pd P a (fun y => W y a) x * φ x := fun a =>
      integrable_mul_test hΩ (contDiffOn_pd P hΩ (hWa a) a).continuousOn hφ.1.continuous hφ.2.1 hφ.2.2
    have h1 : ∀ a, ∫ x, W x a * pd P a φ x = -∫ x, pd P a (fun y => W y a) x * φ x := fun a =>
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Pt m))) (𝕜 := ℝ)
        (f := fun y => W y a) (g := φ) (v := P a) (hI2 a) (hI1 a)
        (integrable_mul_test hΩ (hWa a).continuousOn hφ.1.continuous hφ.2.1 hφ.2.2)
        (fun x hx => ((hWa a).contDiffAt (hΩ.mem_nhds (hφ.2.2 hx))).differentiableAt (by simp))
        (fun x _ => hφ.1.contDiffAt.differentiableAt (by simp))
    have h2 : ∀ x, φ x • ∑ a, pd P a (fun y => W y a) x = ∑ a, pd P a (fun y => W y a) x * φ x := fun x => by
      rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    simp only [h2]
    rw [integral_finsetSum _ fun a _ => hI1 a, integral_finsetSum _ fun a _ => hI2 a, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => h1 a
  constructor
  · intro h
    have h1 := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure (Pt m)))
      (hDc.locallyIntegrableOn hΩ.measurableSet) (fun φ h1 h2 h3 => by
        have := key φ ⟨h1, h2, h3⟩
        rw [h φ ⟨h1, h2, h3⟩] at this
        linarith)
    -- a continuous function that is 0 almost everywhere on an open set is 0 on it
    have h2 : (fun x => ∑ a, pd P a (fun y => W y a) x) =ᵐ[volume.restrict Ω] fun _ => 0 :=
      (ae_restrict_iff' hΩ.measurableSet).2 h1
    exact Measure.eqOn_open_of_ae_eq h2 hΩ hDc continuousOn_const
  · intro h φ hφ
    rw [key φ hφ, neg_eq_zero]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · show φ x • _ = _
      rw [h x (hφ.2.2 hx)]; simp
    · show φ x • _ = _
      rw [image_eq_zero_of_notMem_tsupport hx]; simp

end integrals

/-! ## 6. The direction of time of `u`

`Conclusion` does not say that `u` lies in the same half of the light cone as `J₀`. But it follows, if `η` is small
enough: `n u` is close to `J₀` in the weak sense. -/

section future

/-- Two timelike vectors are never orthogonal. -/
lemma ip_ne_zero {g : Mat4} (hg : IsLorentzian g) {v w : Vec4} (hv : ip g v v < 0) (hw : ip g w w < 0) :
    ip g v w ≠ 0 := fun h => by
  have hw0 : w ≠ 0 := fun h0 => by rw [h0] at hw; simp at hw
  exact absurd (hg.pos_of_orthogonal hv h hw0) (not_lt.2 hw.le)

/-- "In the same half of the light cone" is transitive: `g(a,b) < 0`, `g(b,c) < 0` give `g(a,c) < 0`. -/
lemma cone_trans {g : Mat4} (hg : IsLorentzian g) {a b c : Vec4} (ha : ip g a a < 0) (hb : ip g b b < 0)
    (hc : ip g c c < 0) (hab : ip g a b < 0) (hbc : ip g b c < 0) : ip g a c < 0 := by
  by_contra hcon
  have h0 : 0 < ip g a c := lt_of_le_of_ne (not_lt.1 hcon) (ip_ne_zero hg ha hc).symm
  -- `a + s b` is timelike for `s ≥ 0` and orthogonal to `c` for `s = -g(a,c)/g(b,c)`
  set s := ip g a c / (-ip g b c) with hs
  have hs0 : 0 < s := div_pos h0 (by linarith)
  have h1 : ip g (a + s • b) (a + s • b) < 0 := by
    simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, ip_comm hg.symm b a]
    nlinarith [mul_pos hs0 hs0, mul_pos hs0 (neg_pos.2 hab), mul_pos (mul_pos hs0 hs0) (neg_pos.2 hb)]
  refine ip_ne_zero hg h1 hc ?_
  have h2 : s * ip g b c = -ip g a c := by
    rw [hs, div_neg, neg_mul, div_mul_cancel₀ _ hbc.ne]
  rw [ip_add_left, ip_smul_left, h2, add_neg_cancel]

/-- Triples `(A, A₀, J)`: `J` is timelike for `A`, and so is the vector `A⁻¹ A₀ J`. -/
def coneSet : Set (Mat4 × Mat4 × Vec4) :=
  {z | z.1.det ≠ 0 ∧ ip z.1 z.2.2 z.2.2 < 0 ∧ ip z.1⁻¹ (z.2.1 *ᵥ z.2.2) (z.2.1 *ᵥ z.2.2) < 0}

lemma isOpen_coneSet : IsOpen coneSet := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨h1, h2, h3⟩
  have t1 : Tendsto (fun z : Mat4 × Mat4 × Vec4 => z.1) (𝓝 z) (𝓝 z.1) := continuous_fst.tendsto z
  have t2 : Tendsto (fun z : Mat4 × Mat4 × Vec4 => z.2.1) (𝓝 z) (𝓝 z.2.1) := (continuous_fst.comp continuous_snd).tendsto z
  have t3 : Tendsto (fun z : Mat4 × Mat4 × Vec4 => z.2.2) (𝓝 z) (𝓝 z.2.2) := (continuous_snd.comp continuous_snd).tendsto z
  have t4 : Tendsto (fun z : Mat4 × Mat4 × Vec4 => z.2.1 *ᵥ z.2.2) (𝓝 z) (𝓝 (z.2.1 *ᵥ z.2.2)) := by
    refine tendsto_pi_nhds.2 fun a => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum _ fun b _ => (tendsto_entry t2 a b).mul (tendsto_coord t3 b)
  filter_upwards [(tendsto_det t1).eventually_ne h1, (tendsto_ip t1 t3 t3).eventually_lt_const h2,
    (tendsto_ip (tendsto_matInv t1 h1) t4 t4).eventually_lt_const h3] with y y1 y2 y3
  exact ⟨y1, y2, y3⟩

variable {m : ℕ} {P : Fin 4 → Pt m} {L : Law} {Ω : Set (Pt m)} {g₀ : Pt m → Mat4} {J₀ : Pt m → Vec4}

/-- For Lorentzian `g` within a small distance `r` of `g₀`, `J₀` is timelike for `g`, and for all vectors `u` that are
timelike for `g`: `g₀(J₀,u) ≠ 0`, and `g₀(J₀,u) < 0` implies `g(J₀,u) < 0`. -/
lemma cone_radius (h : StrictSub P L Ω g₀ J₀) :
    ∃ r : Mat4 × Vec4 → ℝ, ContinuousOn (fun x => r (g₀ x, J₀ x)) Ω ∧ (∀ x ∈ Ω, 0 < r (g₀ x, J₀ x)) ∧
      ∀ x ∈ Ω, ∀ g : Mat4, IsLorentzian g → (∀ a b, |g a b - g₀ x a b| ≤ r (g₀ x, J₀ x)) →
        ip g (J₀ x) (J₀ x) < 0 ∧ ∀ u, ip g u u < 0 →
          ip (g₀ x) (J₀ x) u ≠ 0 ∧ (ip (g₀ x) (J₀ x) u < 0 → ip g (J₀ x) u < 0) := by
  have hne : (coneSetᶜ).Nonempty := ⟨(0, 0, 0), fun h => by have := h.2.1; simp at this⟩
  have hmem : ∀ x ∈ Ω, (g₀ x, g₀ x, J₀ x) ∈ coneSet := fun x hx => by
    have hu := (h.lorentz x hx).isUnit_det
    refine ⟨hu.ne_zero, (h.strict x hx).timelike, ?_⟩
    rw [ip, inv_mulVec_mulVec hu, dotProduct_comm]
    exact (h.strict x hx).timelike
  have hpos : ∀ x ∈ Ω, 0 < Metric.infDist (g₀ x, g₀ x, J₀ x) coneSetᶜ := fun x hx =>
    (isOpen_coneSet.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h (hmem x hx)
  have hc := h.smooth_g.continuousOn
  refine ⟨fun z => Metric.infDist (z.1, z.1, z.2) coneSetᶜ / 2, ?_, fun x hx => half_pos (hpos x hx),
    fun x hx g hg hd => ?_⟩
  · exact ((Metric.continuous_infDist_pt _).comp_continuousOn
      (hc.prodMk (hc.prodMk h.smooth_J.continuousOn))).div_const 2
  · have hdist : dist (g₀ x, g₀ x, J₀ x) (g, g₀ x, J₀ x) < Metric.infDist (g₀ x, g₀ x, J₀ x) coneSetᶜ := by
      refine lt_of_le_of_lt ?_ (half_lt_self (hpos x hx))
      rw [dist_comm, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      exact (Matrix.norm_le_iff (half_pos (hpos x hx)).le).2 fun a b => by
        rw [Real.norm_eq_abs]; exact hd a b
    have hin : (g, g₀ x, J₀ x) ∈ coneSet := by
      by_contra hc
      exact Metric.notMem_of_dist_lt_infDist hdist hc
    obtain ⟨-, h2, h3⟩ := hin
    have hu := hg.isUnit_det
    -- the vector `v = g⁻¹ g₀ J₀`: `g(v, u) = g₀(J₀, u)`
    set v := g⁻¹ *ᵥ (g₀ x *ᵥ J₀ x) with hv
    have hgv : g *ᵥ v = g₀ x *ᵥ J₀ x := mulVec_inv_mulVec hu _
    have hvu : ∀ u, ip g v u = ip (g₀ x) (J₀ x) u := fun u => by
      rw [ip_comm hg.symm, ip, hgv, ip_comm (h.lorentz x hx).symm, ip]
    have hvv : ip g v v < 0 := by
      have : ip g v v = ip g⁻¹ (g₀ x *ᵥ J₀ x) (g₀ x *ᵥ J₀ x) := by
        rw [ip, hgv, dotProduct_comm, hv, ip]
      rw [this]; exact h3
    have hvJ : ip g v (J₀ x) < 0 := by rw [hvu]; exact (h.strict x hx).timelike
    refine ⟨h2, fun u hu' => ⟨?_, fun hneg => ?_⟩⟩
    · rw [← hvu]; exact ip_ne_zero hg hvv hu'
    · rw [← hvu] at hneg
      exact cone_trans hg h2 hvv hu' (by rw [ip_comm hg.symm]; exact hvJ) hneg

/-- For every `x₀ ∈ Ω` there are a connected set `S ⊆ Ω` that contains `x₀` (a ball) and `δ > 0` such that every solution
with `η ≤ δ` on `S` has `g₀(J₀,u) < 0` at some point of `S`. Proof: test the equation for `B` with `φ_a = χ (g₀ J₀)_a`,
`χ` a bump function. -/
lemma local_future (hΩ : IsOpen Ω) (h : StrictSub P L Ω g₀ J₀) {x₀ : Pt m} (hx₀ : x₀ ∈ Ω) :
    ∃ S ⊆ Ω, IsPreconnected S ∧ x₀ ∈ S ∧ ∃ δ > 0, ∀ (η : Pt m → ℝ) (g : Pt m → Mat4) (u : Pt m → Vec4)
      (B : Pt m → Mat4), Conclusion P L Ω g₀ J₀ η g u B → (∀ x ∈ S, η x ≤ δ) →
        ∃ x ∈ S, ip (g₀ x) (J₀ x) (u x) < 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  let χ : ContDiffBump x₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hSΩ : Metric.closedBall x₀ (ε / 2) ⊆ Ω := (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hχt : tsupport χ = Metric.closedBall x₀ (ε / 2) := χ.tsupport_eq
  -- the covector `ξ = g₀ J₀`
  set ξ : Pt m → Vec4 := fun x => g₀ x *ᵥ J₀ x with hξ
  have hξs : ContDiffOn ℝ ∞ ξ Ω := contDiffOn_mulVec h.smooth_g h.smooth_J
  have hξu : ∀ x ∈ Ω, ∀ u : Vec4, ∑ a, u a * ξ x a = ip (g₀ x) (J₀ x) u := fun x hx u => by
    rw [ip_comm (h.lorentz x hx).symm]; rfl
  have htest : ∀ a, IsTest Ω fun x => χ x * ξ x a := fun a => by
    have hsub : tsupport (fun x => χ x * ξ x a) ⊆ tsupport χ := closure_mono (Function.support_mul_subset_left _ _)
    refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, χ.hasCompactSupport.mul_right, (hsub.trans hχt.le).trans hSΩ⟩
    by_cases hx : x ∈ tsupport χ
    · have hxΩ : x ∈ Ω := hSΩ (hχt ▸ hx)
      exact χ.contDiffAt.mul ((contDiffOn_vec.1 hξs a).contDiffAt (hΩ.mem_nhds hxΩ))
    · have h0 : (fun x => χ x * ξ x a) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
        rw [hy]; simp
      exact contDiffAt_const.congr_of_eventuallyEq h0
  -- `c = ∫ χ √|g₀| (-g₀(J₀,J₀)) > 0`
  have hdc := fun a => continuousOn_dens' h.smooth_g.continuousOn h.smooth_J.continuousOn (a := a)
  have hI0 : ∀ a, Integrable fun x => dens g₀ J₀ x a * (χ x * ξ x a) := fun a =>
    integrable_mul_test hΩ (hdc a) (htest a).1.continuous (htest a).2.1 (htest a).2.2
  have hsum0 : ∀ x ∈ Ω, ∑ a, dens g₀ J₀ x a * (χ x * ξ x a) = χ x * (√|(g₀ x).det| * ip (g₀ x) (J₀ x) (J₀ x)) := by
    intro x hx
    rw [← hξu x hx, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by unfold dens; ring
  have hc0 : 0 < ∫ x, -∑ a, dens g₀ J₀ x a * (χ x * ξ x a) := by
    have hcont : Continuous fun x => -∑ a, dens g₀ J₀ x a * (χ x * ξ x a) := by
      refine (continuous_finsetSum _ fun a _ => ?_).neg
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ tsupport fun x => χ x * ξ x a
      · exact ((hdc a).continuousAt (hΩ.mem_nhds ((htest a).2.2 hx))).mul (htest a).1.continuous.continuousAt
      · have : (fun y => dens g₀ J₀ y a * (χ y * ξ y a)) =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
          rw [hy]; simp
        exact continuousAt_const.congr this.symm
    have hval : ∀ x ∈ Ω, -∑ a, dens g₀ J₀ x a * (χ x * ξ x a)
        = χ x * (√|(g₀ x).det| * -ip (g₀ x) (J₀ x) (J₀ x)) := fun x hx => by rw [hsum0 x hx]; ring
    have hoff : ∀ x, x ∉ Ω → -∑ a, dens g₀ J₀ x a * (χ x * ξ x a) = 0 := fun x hx => by
      have : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hx' => hx (hSΩ (hχt ▸ hx'))
      simp [this]
    refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x₀) ?_ (fun x => ?_) ?_
    · refine HasCompactSupport.intro (isCompact_closedBall x₀ (ε / 2)) fun x hx => ?_
      have : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hx' => hx (hχt ▸ hx')
      simp [this]
    · by_cases hx : x ∈ Ω
      · show 0 ≤ -∑ a, dens g₀ J₀ x a * (χ x * ξ x a)
        rw [hval x hx]
        have := (h.strict x hx).timelike
        exact mul_nonneg χ.nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
      · exact (hoff x hx).ge
    · rw [hval x₀ hx₀]
      have h1 := (h.strict x₀ hx₀).timelike
      have h2 : 0 < √|(g₀ x₀).det| := Real.sqrt_pos.2 (abs_pos.2 (h.lorentz x₀ hx₀).isUnit_det.ne_zero)
      have h3 : χ x₀ = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
      rw [h3, one_mul]
      exact (mul_pos h2 (by linarith)).ne'
  set c := ∫ x, -∑ a, dens g₀ J₀ x a * (χ x * ξ x a) with hcdef
  -- `K = ∑ ∫ |∂_b φ_a|`
  set K := ∑ a, ∑ b, ∫ x, |pd P b (fun x => χ x * ξ x a) x| with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => integral_nonneg fun x => abs_nonneg _
  refine ⟨Metric.closedBall x₀ (ε / 2), hSΩ, (convex_closedBall x₀ _).isPreconnected,
    Metric.mem_closedBall_self (by positivity), c / (K + 1), by positivity, fun η g u B H hη => ?_⟩
  by_contra hcon
  push Not at hcon
  have hWc := solution_dens hΩ H
  have hI1 : ∀ a, Integrable fun x => dens g (current P L g u) x a * (χ x * ξ x a) := fun a =>
    integrable_mul_test hΩ (hWc a) (htest a).1.continuous (htest a).2.1 (htest a).2.2
  -- left side
  have hL : c ≤ ∑ a, ∫ x, (dens g (current P L g u) x a - dens g₀ J₀ x a) * (χ x * ξ x a) := by
    have e1 : ∀ a, ∫ x, (dens g (current P L g u) x a - dens g₀ J₀ x a) * (χ x * ξ x a)
        = (∫ x, dens g (current P L g u) x a * (χ x * ξ x a)) - ∫ x, dens g₀ J₀ x a * (χ x * ξ x a) := fun a => by
      rw [← integral_sub (hI1 a) (hI0 a)]
      exact integral_congr_ae (Eventually.of_forall fun x => sub_mul _ _ _)
    have e2 : 0 ≤ ∫ x, ∑ a, dens g (current P L g u) x a * (χ x * ξ x a) := by
      refine integral_nonneg fun x => ?_
      show 0 ≤ ∑ a, dens g (current P L g u) x a * (χ x * ξ x a)
      by_cases hx : x ∈ Metric.closedBall x₀ (ε / 2)
      · have hxΩ := hSΩ hx
        have e3 : ∑ a, dens g (current P L g u) x a * (χ x * ξ x a)
            = χ x * (√|(g x).det| * (L.n (trT P g x) * ip (g₀ x) (J₀ x) (u x))) := by
          rw [← hξu x hxΩ, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by simp only [dens, current, Pi.smul_apply, smul_eq_mul]; ring
        rw [e3]
        exact mul_nonneg χ.nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg (L.n_pos _ (H.trace_mem x hxΩ)).le (hcon x hx)))
      · have : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hx' => hx (hχt ▸ hx')
        simp [this]
    have e4 : c = -∫ x, ∑ a, dens g₀ J₀ x a * (χ x * ξ x a) := by rw [hcdef, integral_neg]
    rw [Finset.sum_congr rfl fun a _ => e1 a, Finset.sum_sub_distrib, ← integral_finsetSum _ fun a _ => hI1 a,
      ← integral_finsetSum _ fun a _ => hI0 a]
    linarith
  -- right side
  have hR : ∀ a, ∫ x, (dens g (current P L g u) x a - dens g₀ J₀ x a) * (χ x * ξ x a)
      ≤ c / (K + 1) * ∑ b, ∫ x, |pd P b (fun x => χ x * ξ x a) x| := fun a => by
    rw [H.potential_eq _ (htest a) a]
    have hb : ∀ b, Integrable fun x => c / (K + 1) * |pd P b (fun x => χ x * ξ x a) x| := fun b => by
      obtain ⟨t1, t2, -⟩ := test_pd P (htest a) b
      exact ((t1.integrable_of_hasCompactSupport t2).abs).const_mul _
    have h1 : ‖∫ x, ∑ b, B x a b * pd P b (fun x => χ x * ξ x a) x‖
        ≤ ∫ x, ∑ b, c / (K + 1) * |pd P b (fun x => χ x * ξ x a) x| := by
      refine norm_integral_le_of_norm_le (integrable_finsetSum _ fun b _ => hb b) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [abs_mul]
      by_cases hx : x ∈ Metric.closedBall x₀ (ε / 2)
      · exact mul_le_mul_of_nonneg_right ((H.potential_small x (hSΩ hx) a b).trans (hη x hx)) (abs_nonneg _)
      · have h0 : pd P b (fun x => χ x * ξ x a) x = 0 := by
          have : (fun x => χ x * ξ x a) =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (hχt ▸ hx : x ∉ tsupport χ)] with y hy
            rw [hy]; simp
          rw [pd_congr P this, pd_const]
        rw [h0]; simp
    rw [integral_finsetSum _ fun b _ => hb b] at h1
    simp only [integral_const_mul, ← Finset.mul_sum] at h1
    rw [Real.norm_eq_abs] at h1
    linarith [neg_abs_le (∫ x, ∑ b, B x a b * pd P b (fun x => χ x * ξ x a) x)]
  have hR' := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hR a
  rw [← Finset.mul_sum, ← hK] at hR'
  have h5 : c / (K + 1) * K < c := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **The direction of time.** There is a positive continuous function `δ` on `Ω` such that for every solution with
`η ≤ δ` the field `J₀` is timelike for the new metric and `u` lies in the same half of the light cone as `J₀`.
`δ` has the same value at points of the same component of `Ω` with the same `g₀, J₀`. -/
theorem exists_future_radius (hΩ : IsOpen Ω) (h : StrictSub P L Ω g₀ J₀) :
    ∃ δ : Pt m → ℝ, ContinuousOn δ Ω ∧ (∀ x ∈ Ω, 0 < δ x) ∧
      (∀ x ∈ Ω, ∀ y ∈ connectedComponentIn Ω x, g₀ y = g₀ x → J₀ y = J₀ x → δ y = δ x) ∧
      ∀ (η : Pt m → ℝ) (g : Pt m → Mat4) (u : Pt m → Vec4) (B : Pt m → Mat4), Conclusion P L Ω g₀ J₀ η g u B →
        (∀ x ∈ Ω, η x ≤ δ x) → ∀ x ∈ Ω, ip (g x) (J₀ x) (J₀ x) < 0 ∧ ip (g x) (J₀ x) (u x) < 0 := by
  obtain ⟨r, hr1, hr2, hr3⟩ := cone_radius h
  -- a number for every component of `Ω`
  have hcomp : ∀ C : Set (Pt m), ∃ δ > 0, (∃ x₀ ∈ Ω, C = connectedComponentIn Ω x₀) → ∃ S ⊆ C,
      ∀ (η : Pt m → ℝ) (g : Pt m → Mat4) (u : Pt m → Vec4) (B : Pt m → Mat4), Conclusion P L Ω g₀ J₀ η g u B →
        (∀ x ∈ S, η x ≤ δ) → ∃ x ∈ S, ip (g₀ x) (J₀ x) (u x) < 0 := by
    intro C
    by_cases hC : ∃ x₀ ∈ Ω, C = connectedComponentIn Ω x₀
    · obtain ⟨x₀, hx₀, rfl⟩ := hC
      obtain ⟨S, hS, hSc, hxS, δ, hδ, H⟩ := local_future hΩ h hx₀
      exact ⟨δ, hδ, fun _ => ⟨S, hSc.subset_connectedComponentIn hxS hS, H⟩⟩
    · exact ⟨1, one_pos, fun h => absurd h hC⟩
  choose D hD0 hD using hcomp
  have hDloc : ∀ x ∈ Ω, ∀ y ∈ connectedComponentIn Ω x, connectedComponentIn Ω y = connectedComponentIn Ω x :=
    fun x _ y hy => (connectedComponentIn_eq hy).symm
  have hDc : ContinuousOn (fun x => D (connectedComponentIn Ω x)) Ω := fun x hx => by
    refine ContinuousAt.continuousWithinAt ?_
    have : (fun y => D (connectedComponentIn Ω y)) =ᶠ[𝓝 x] fun _ => D (connectedComponentIn Ω x) := by
      filter_upwards [hΩ.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx)] with y hy
      rw [hDloc x hx y hy]
    exact continuousAt_const.congr this.symm
  refine ⟨fun x => min (r (g₀ x, J₀ x)) (D (connectedComponentIn Ω x)), hr1.inf hDc,
    fun x hx => lt_min (hr2 x hx) (hD0 _), fun x hx y hy e1 e2 => ?_, fun η g u B H hη x hx => ?_⟩
  · simp only [e1, e2, hDloc x hx y hy]
  · have hη1 : ∀ y ∈ Ω, ∀ a b, |g y a b - g₀ y a b| ≤ r (g₀ y, J₀ y) := fun y hy a b =>
      (H.close_g y hy a b).trans ((hη y hy).trans (min_le_left _ _))
    have hut : ∀ y ∈ Ω, ip (g y) (u y) (u y) < 0 := fun y hy => by rw [H.unit y hy]; norm_num
    have hcone := fun y hy => hr3 y hy (g y) (H.lorentz y hy) (hη1 y hy)
    refine ⟨(hcone x hx).1, ((hcone x hx).2 (u x) (hut x hx)).2 ?_⟩
    -- the sign of `g₀(J₀,u)` is constant on the component of `x`, and negative at one point
    have hCΩ : connectedComponentIn Ω x ⊆ Ω := connectedComponentIn_subset Ω x
    obtain ⟨S, hSC, hS⟩ := hD (connectedComponentIn Ω x) ⟨x, hx, rfl⟩
    obtain ⟨y, hyS, hy⟩ := hS η g u B H fun y hy => by
      have := (hη y (hCΩ (hSC hy))).trans (min_le_right _ _)
      rwa [hDloc x hx y (hSC hy)] at this
    have hsc : ContinuousOn (fun y => ip (g₀ y) (J₀ y) (u y)) (connectedComponentIn Ω x) := by
      have := contDiffOn_ip (contDiffOn_zero.2 h.smooth_g.continuousOn) (contDiffOn_zero.2 h.smooth_J.continuousOn)
        (contDiffOn_zero.2 H.velocity_cont)
      exact this.continuousOn.mono hCΩ
    by_contra hcon
    obtain ⟨z, hz, hz0⟩ := isPreconnected_connectedComponentIn.intermediate_value (hSC hyS)
      (mem_connectedComponentIn hx) hsc ⟨hy.le, not_lt.1 hcon⟩
    exact ((hcone z (hCΩ hz)).2 (u z) (hut z (hCΩ hz))).1 hz0

end future

/-! ## 7. `∂_a (√|g| Jᵃ) = √|g| ∇_a Jᵃ` -/

section divergence

/-- The derivative of the determinant at an invertible matrix `A` in the direction `D`: `det A · tr (A⁻¹ D)`. -/
lemma fderiv_det {A D : Mat4} (hA : IsUnit A.det) :
    DifferentiableAt ℝ (fun X : Mat4 => X.det) A ∧ fderiv ℝ (fun X : Mat4 => X.det) A D = A.det * (A⁻¹ * D).trace := by
  have h1 : ContDiffOn ℝ 1 (fun X : Mat4 => X.det) Set.univ := contDiffOn_det contDiffOn_id
  have h2 : DifferentiableAt ℝ (fun X : Mat4 => X.det) A := (contDiffOn_univ.1 h1).differentiable one_ne_zero A
  refine ⟨h2, ?_⟩
  have h3 : HasDerivAt (fun s : ℝ => A + s • D) D 0 := by
    have h := ((hasDerivAt_id' (0:ℝ)).smul_const D).const_add A
    rw [one_smul] at h; exact h
  have h4 : HasDerivAt (fun s : ℝ => (A + s • D).det) (fderiv ℝ (fun X : Mat4 => X.det) A D) 0 := by
    have h5 : HasFDerivAt (fun X : Mat4 => X.det) (fderiv ℝ (fun X : Mat4 => X.det) A) (A + (0:ℝ) • D) := by
      rw [zero_smul, add_zero]; exact h2.hasFDerivAt
    exact h5.comp_hasDerivAt (0:ℝ) h3
  have h6 : (fun s : ℝ => (A + s • D).det) = fun s => A.det * (1 + (A⁻¹ * D).trace * s
      + (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • (A⁻¹ * D).map Polynomial.C)).divX.divX.eval s * s ^ 2) := by
    funext s
    rw [← Matrix.det_one_add_smul, ← Matrix.det_mul, mul_add, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A hA, Matrix.one_mul]
  have h7 : HasDerivAt (fun s : ℝ => A.det * (1 + (A⁻¹ * D).trace * s
      + (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • (A⁻¹ * D).map Polynomial.C)).divX.divX.eval s * s ^ 2))
      (A.det * (A⁻¹ * D).trace) 0 := by
    generalize (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • (A⁻¹ * D).map Polynomial.C)).divX.divX = q
    have h8 := (((hasDerivAt_id' (0:ℝ)).const_mul (A⁻¹ * D).trace).const_add 1).add
      ((q.hasDerivAt 0).mul (hasDerivAt_pow 2 (0:ℝ)))
    have h9 := h8.const_mul A.det
    simpa using h9
  rw [h6] at h4
  exact h4.unique h7

/-- `∂_e √|g| = ½ √|g| g^{ab} ∂_e g_{ab}`. -/
lemma pd_sqrtDet {m : ℕ} (P : Fin 4 → Pt m) {g : Pt m → Mat4} {x : Pt m} (hg : DifferentiableAt ℝ g x)
    (hs : (g x).IsSymm) (hd : (g x).det ≠ 0) (e : Fin 4) :
    DifferentiableAt ℝ (fun y => √|(g y).det|) x ∧
    pd P e (fun y => √|(g y).det|) x
      = √|(g x).det| * (1 / 2 * ∑ a, ∑ b, (g x)⁻¹ a b * pd P e (fun y => g y a b) x) := by
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.2 hd
  have h1 : HasFDerivAt (fun y => (g y).det) ((fderiv ℝ (fun X : Mat4 => X.det) (g x)).comp (fderiv ℝ g x)) x :=
    (fderiv_det (D := 0) hu).1.hasFDerivAt.comp x hg.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => √|t|) (1 / (2 * √|(g x).det|) * (SignType.sign (g x).det : ℝ)) (g x).det :=
    (Real.hasDerivAt_sqrt (abs_ne_zero.2 hd)).comp _ (hasDerivAt_abs hd)
  have h3 := h2.comp_hasFDerivAt x h1
  refine ⟨h3.differentiableAt, ?_⟩
  have h4 : ∀ a b, (fderiv ℝ g x (P e) : Mat4) a b = pd P e (fun y => g y a b) x := fun a b => by
    have h5 : HasFDerivAt (fun y => g y a b)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) b).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → ℝ) a).comp (fderiv ℝ g x))) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) b).hasFDerivAt.comp x
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → ℝ) a).hasFDerivAt.comp x hg.hasFDerivAt)
    unfold pd; rw [h5.fderiv]; rfl
  have h6 : ((g x)⁻¹ * (fderiv ℝ g x (P e) : Mat4)).trace = ∑ a, ∑ b, (g x)⁻¹ a b * pd P e (fun y => g y a b) x := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [(inv_isSymm hs).apply a b, h4]
  have h7 : pd P e (fun y => √|(g y).det|) x = (1 / (2 * √|(g x).det|) * (SignType.sign (g x).det : ℝ))
      * ((g x).det * ((g x)⁻¹ * (fderiv ℝ g x (P e) : Mat4)).trace) := by
    rw [← (fderiv_det hu).2]
    show fderiv ℝ (fun y => √|(g y).det|) x (P e) = _
    have : (fun y => √|(g y).det|) = (fun t : ℝ => √|t|) ∘ fun y => (g y).det := rfl
    rw [this, h3.fderiv]; rfl
  have hpos : 0 < √|(g x).det| := Real.sqrt_pos.2 (abs_pos.2 hd)
  have h8 : (SignType.sign (g x).det : ℝ) * (g x).det = √|(g x).det| ^ 2 := by
    rw [Real.sq_sqrt (abs_nonneg _), sign_mul_self]
  rw [h7, h6]
  generalize ∑ a, ∑ b, (g x)⁻¹ a b * pd P e (fun y => g y a b) x = T
  calc 1 / (2 * √|(g x).det|) * (SignType.sign (g x).det : ℝ) * ((g x).det * T)
      = 1 / (2 * √|(g x).det|) * ((SignType.sign (g x).det : ℝ) * (g x).det) * T := by ring
    _ = _ := by rw [h8]; field_simp

/-- `Γ^a_{ab} = ½ g^{ac} ∂_b g_{ac}`. -/
lemma christoffel_contract {m : ℕ} (P : Fin 4 → Pt m) {g : Pt m → Mat4} {x : Pt m} (hs : ∀ᶠ y in 𝓝 x, (g y).IsSymm)
    (b : Fin 4) : ∑ a, christoffel P g x a a b = 1 / 2 * ∑ a, ∑ c, (g x)⁻¹ a c * pd P b (fun y => g y a c) x := by
  have h1 : ∀ e a c, pd P e (fun y => g y a c) x = pd P e (fun y => g y c a) x := fun e a c =>
    pd_congr P (hs.mono fun y hy => hy.apply c a)
  have h2 := fun a c => (inv_isSymm hs.self_of_nhds).apply a c
  simp only [christoffel, ← Finset.mul_sum]
  congr 1
  have h3 : ∑ a, ∑ c, (g x)⁻¹ a c * pd P a (fun y => g y c b) x = ∑ a, ∑ c, (g x)⁻¹ a c * pd P c (fun y => g y a b) x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by rw [h2]
  calc ∑ a, ∑ c, (g x)⁻¹ a c * (pd P a (fun y => g y c b) x + pd P b (fun y => g y c a) x - pd P c (fun y => g y a b) x)
      = ∑ a, ∑ c, (g x)⁻¹ a c * pd P a (fun y => g y c b) x + ∑ a, ∑ c, (g x)⁻¹ a c * pd P b (fun y => g y c a) x
        - ∑ a, ∑ c, (g x)⁻¹ a c * pd P c (fun y => g y a b) x := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
    _ = _ := by
        rw [h3, add_sub_cancel_left]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by rw [h1 b c a]

/-- **The conservation law of `StrictSub` is `∇_a Jᵃ = 0`:** `∂_a(√|g| Jᵃ) = √|g| (∂_a Jᵃ + Γ^a_{ab} Jᵇ)`, with the
Christoffel symbols of the file `Defs`. -/
theorem divDens_eq {m : ℕ} (P : Fin 4 → Pt m) {g : Pt m → Mat4} {J : Pt m → Vec4} {x : Pt m}
    (hg : DifferentiableAt ℝ g x) (hJ : ∀ a, DifferentiableAt ℝ (fun y => J y a) x)
    (hs : ∀ᶠ y in 𝓝 x, (g y).IsSymm) (hd : (g x).det ≠ 0) :
    divDens P g J x = √|(g x).det| *
      (∑ a, pd P a (fun y => J y a) x + ∑ a, ∑ b, christoffel P g x a a b * J x b) := by
  have h1 := pd_sqrtDet P hg hs.self_of_nhds hd
  have h2 : ∀ a, pd P a (fun y => dens g J y a) x = √|(g x).det| * (∑ c, christoffel P g x c c a) * J x a
      + √|(g x).det| * pd P a (fun y => J y a) x := fun a => by
    unfold dens
    rw [pd_mul P (h1 a).1 (hJ a), (h1 a).2, christoffel_contract P hs a]
  unfold divDens
  simp only [h2, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => christoffel P g x a a b * J x b), mul_add, add_comm, Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul]; ring

end divergence

/-! ## 8. Consequences of `TheoremA` and `TheoremAStationary`

These theorems have the statement `TheoremA` (or `TheoremAStationary`) as a hypothesis; Section 9 applies them to the
proofs in `Main` and `Stationary`. -/

section consequences
variable {m : ℕ} {P : Fin 4 → Pt m} {L : Law} {Ω : Set (Pt m)} {g₀ g₁ : Pt m → Mat4} {J₀ J₁ : Pt m → Vec4}
  {η η' : Pt m → ℝ} {g : Pt m → Mat4} {u : Pt m → Vec4} {B : Pt m → Mat4}

/-- A smaller bound is a stronger statement. -/
lemma conclusion_mono (H : Conclusion P L Ω g₀ J₀ η g u B) (h : ∀ x ∈ Ω, η x ≤ η' x) :
    Conclusion P L Ω g₀ J₀ η' g u B :=
  { H with
    close_g := fun x hx a b => (H.close_g x hx a b).trans (h x hx)
    close_dg := fun x hx c a b => (H.close_dg x hx c a b).trans (h x hx)
    close_t := fun x hx => (H.close_t x hx).trans (h x hx)
    potential_small := fun x hx a b => (H.potential_small x hx a b).trans (h x hx) }

/-- `StrictSub` on `Ω` depends only on the values on `Ω`. -/
lemma strictSub_congr (hΩ : IsOpen Ω) (e1 : ∀ x ∈ Ω, g₁ x = g₀ x) (e2 : ∀ x ∈ Ω, J₁ x = J₀ x)
    (h : StrictSub P L Ω g₀ J₀) : StrictSub P L Ω g₁ J₁ := by
  have n1 : ∀ x ∈ Ω, g₁ =ᶠ[𝓝 x] g₀ := fun x hx => Filter.eventually_of_mem (hΩ.mem_nhds hx) e1
  have n2 : ∀ x ∈ Ω, J₁ =ᶠ[𝓝 x] J₀ := fun x hx => Filter.eventually_of_mem (hΩ.mem_nhds hx) e2
  refine ⟨h.smooth_g.congr e1, h.smooth_J.congr e2, fun x hx => by rw [e1 x hx]; exact h.lorentz x hx, fun x hx => ?_,
    fun x hx => by rw [e1 x hx, e2 x hx, energy_congr' P (n1 x hx)]; exact h.strict x hx⟩
  rw [← h.conserved x hx]
  unfold divDens
  refine Finset.sum_congr rfl fun a _ => pd_congr P ?_
  filter_upwards [n1 x hx, n2 x hx] with y y1 y2
  simp only [dens, y1, y2]

/-- `Conclusion` depends on `g₀, J₀, η` only through their values on `Ω`. -/
lemma conclusion_congr (hΩ : IsOpen Ω) (e1 : ∀ x ∈ Ω, g₁ x = g₀ x) (e2 : ∀ x ∈ Ω, J₁ x = J₀ x)
    (e3 : ∀ x ∈ Ω, η' x = η x) (H : Conclusion P L Ω g₀ J₀ η g u B) : Conclusion P L Ω g₁ J₁ η' g u B := by
  have n1 : ∀ x ∈ Ω, g₁ =ᶠ[𝓝 x] g₀ := fun x hx => Filter.eventually_of_mem (hΩ.mem_nhds hx) e1
  refine { conclusion_mono H fun x hx => (e3 x hx).ge with
    close_g := fun x hx a b => by rw [e1 x hx, e3 x hx]; exact H.close_g x hx a b
    close_dg := fun x hx c a b => by
      have : pd P c (fun y => g₁ y a b) x = pd P c (fun y => g₀ y a b) x :=
        pd_congr P ((n1 x hx).mono fun y hy => by simp only [hy])
      rw [this, e3 x hx]; exact H.close_dg x hx c a b
    close_t := fun x hx => by
      have : trT P g₁ x = trT P g₀ x := by unfold trT; rw [energy_congr' P (n1 x hx), e1 x hx]
      rw [this, e3 x hx]; exact H.close_t x hx
    potential_eq := fun φ hφ a => ?_ }
  rw [← H.potential_eq φ hφ a]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport φ
  · simp only [dens, e1 x (hφ.2.2 hx), e2 x (hφ.2.2 hx)]
  · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- **Theorem A as in the paper, with the direction of time.** In addition to `Conclusion`: the sum of the three
differences (for all choices of the components) is at most `η₀`; `J₀` is timelike for the new metric and `u` lies in the same half of the light cone; and
near no point of `Ω` is `g` equal to `g₀`. -/
theorem theoremA_text (hA : TheoremA) (L : Law) {Ω : Set (Pt 4)} {g₀ : Pt 4 → Mat4} {J₀ : Pt 4 → Vec4} {η₀ : Pt 4 → ℝ}
    (hΩ : IsOpen Ω) (h : StrictSub std L Ω g₀ J₀) (hη : ContinuousOn η₀ Ω) (hη0 : ∀ x ∈ Ω, 0 < η₀ x) :
    ∃ g u B, Conclusion std L Ω g₀ J₀ η₀ g u B ∧
      (∀ x ∈ Ω, ∀ a b c a' b', |g x a b - g₀ x a b|
        + |pd std c (fun y => g y a' b') x - pd std c (fun y => g₀ y a' b') x| + |trT std g x - trT std g₀ x| ≤ η₀ x) ∧
      (∀ x ∈ Ω, ip (g x) (J₀ x) (J₀ x) < 0 ∧ ip (g x) (J₀ x) (u x) < 0) ∧
      ∀ x ∈ Ω, ¬g =ᶠ[𝓝 x] g₀ := by
  obtain ⟨δ, d1, d2, -, d3⟩ := exists_future_radius hΩ h
  obtain ⟨g, u, B, H⟩ := hA L Ω g₀ J₀ (fun x => min (η₀ x / 3) (δ x)) hΩ h ((hη.div_const 3).inf d1)
    fun x hx => lt_min (by have := hη0 x hx; positivity) (d2 x hx)
  have h3 : ∀ x, min (η₀ x / 3) (δ x) ≤ η₀ x / 3 := fun x => min_le_left _ _
  refine ⟨g, u, B, conclusion_mono H fun x hx => (h3 x).trans (by have := hη0 x hx; linarith),
    fun x hx a b c a' b' => ?_, d3 _ g u B H fun x _ => min_le_right _ _, fun x hx => solution_ne h H hx⟩
  linarith [H.close_g x hx a b, H.close_dg x hx c a' b', H.close_t x hx, h3 x]

/-- **No uniqueness near a subsolution:** the metrics of solutions within `η` of the same `(g₀, J₀)`, as functions on
`Ω ≠ ∅`, form an infinite set. (This is weaker than Theorem E of the paper: the solutions are different functions; it is
not claimed that they are not isometric, nor that they agree on a part of `Ω`.) -/
theorem infinitely_many (hA : TheoremA) (L : Law) {Ω : Set (Pt 4)} {g₀ : Pt 4 → Mat4} {J₀ : Pt 4 → Vec4} {η₀ : Pt 4 → ℝ}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (h : StrictSub std L Ω g₀ J₀) (hη : ContinuousOn η₀ Ω) (hη0 : ∀ x ∈ Ω, 0 < η₀ x) :
    {G : Ω → Mat4 | ∃ g u B, Conclusion std L Ω g₀ J₀ η₀ g u B ∧ G = Ω.domRestrict g}.Infinite := by
  intro hfin
  have h1 : ∀ G ∈ {G : Ω → Mat4 | ∃ g u B, Conclusion std L Ω g₀ J₀ η₀ g u B ∧ G = Ω.domRestrict g},
      ∀ᶠ c in 𝓝[>] (0:ℝ), ∃ (x : Ω) (a b : Fin 4), c < |G x a b - g₀ x a b| := by
    rintro G ⟨g, u, B, H, rfl⟩
    obtain ⟨x, a, b, hx⟩ : ∃ (x : Ω) (a b : Fin 4), 0 < |g x a b - g₀ x a b| := by
      by_contra hcon
      push Not at hcon
      obtain ⟨x, hx⟩ := hne
      refine solution_ne h H hx (Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy => ?_)
      ext a b
      have := hcon ⟨y, hy⟩ a b
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
    filter_upwards [Ioo_mem_nhdsGT hx] with c hc
    exact ⟨x, a, b, hc.2⟩
  obtain ⟨c, hc, hc0⟩ := (((Filter.eventually_all_finite hfin).2 h1).and self_mem_nhdsWithin).exists
  obtain ⟨g, u, B, H⟩ := hA L Ω g₀ J₀ (fun x => min (η₀ x) c) hΩ h (hη.inf continuousOn_const)
    fun x hx => lt_min (hη0 x hx) hc0
  obtain ⟨x, a, b, hx⟩ := hc (Ω.domRestrict g) ⟨g, u, B, conclusion_mono H fun x _ => min_le_left _ _, rfl⟩
  exact absurd ((H.close_g x x.2 a b).trans (min_le_right _ _)) (not_le.2 hx)

/-- **Part 4 in the words of the paper, with the direction of time.** `Ω`, `g₀, J₀, η₀` do not change under
translations of `x⁰`; then `g, u, B` can be chosen with the same property. -/
theorem stationary_text (hS : TheoremAStationary) (L : Law) {Ω : Set (Pt 4)} {g₀ : Pt 4 → Mat4} {J₀ : Pt 4 → Vec4}
    {η₀ : Pt 4 → ℝ} (hΩ : IsOpen Ω) (h : StrictSub std L Ω g₀ J₀) (hη : ContinuousOn η₀ Ω) (hη0 : ∀ x ∈ Ω, 0 < η₀ x)
    (hinv : ∀ x ∈ Ω, ∀ s : ℝ, x + s • std 0 ∈ Ω ∧ g₀ (x + s • std 0) = g₀ x ∧ J₀ (x + s • std 0) = J₀ x ∧
      η₀ (x + s • std 0) = η₀ x) :
    ∃ g u B, Conclusion std L Ω g₀ J₀ η₀ g u B ∧
      (∀ x, ∀ s : ℝ, g (x + s • std 0) = g x ∧ u (x + s • std 0) = u x ∧ B (x + s • std 0) = B x) ∧
      ∀ x ∈ Ω, ip (g x) (J₀ x) (J₀ x) < 0 ∧ ip (g x) (J₀ x) (u x) < 0 := by
  obtain ⟨δ, d1, d2, d3, d4⟩ := exists_future_radius hΩ h
  -- the points `x` and `(0, x¹, x², x³)`
  have hpr : ∀ x : Pt 4, secL (proj x) = x + (-x 0) • std 0 := fun x => by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [secL, std]
    · simp [secL, std, proj]
  have hprs : ∀ (x : Pt 4) (s : ℝ), proj (x + s • std 0) = proj x := fun x s => by
    funext i; simp [proj, std]
  have hδ : ∀ x ∈ Ω, ∀ s : ℝ, δ (x + s • std 0) = δ x := fun x hx s => by
    refine d3 x hx _ ?_ (hinv x hx s).2.1 (hinv x hx s).2.2.1
    have hr : IsPreconnected (Set.range fun s : ℝ => x + s • std 0) := isPreconnected_range (by fun_prop)
    exact hr.subset_connectedComponentIn ⟨0, by simp⟩ (by rintro _ ⟨s, rfl⟩; exact (hinv x hx s).1) ⟨s, rfl⟩
  have hset : proj ⁻¹' (secL ⁻¹' Ω) = Ω := by
    ext x
    show secL (proj x) ∈ Ω ↔ x ∈ Ω
    rw [hpr]
    refine ⟨fun hx => ?_, fun hx => (hinv x hx _).1⟩
    have := (hinv _ hx (x 0)).1
    simpa [add_assoc, ← add_smul] using this
  have hc : ContinuousOn (fun y => min (η₀ (secL y)) (δ (secL y))) (secL ⁻¹' Ω) :=
    (hη.comp secL.continuous.continuousOn fun y hy => hy).inf (d1.comp secL.continuous.continuousOn fun y hy => hy)
  have e1 : ∀ x ∈ Ω, g₀ (secL (proj x)) = g₀ x := fun x hx => by rw [hpr]; exact (hinv x hx _).2.1
  have e2 : ∀ x ∈ Ω, J₀ (secL (proj x)) = J₀ x := fun x hx => by rw [hpr]; exact (hinv x hx _).2.2.1
  have e3 : ∀ x ∈ Ω, min (η₀ x) (δ x) = min (η₀ (secL (proj x))) (δ (secL (proj x))) := fun x hx => by
    rw [hpr, (hinv x hx _).2.2.2, hδ x hx]
  obtain ⟨g, u, B, H⟩ := hS L (secL ⁻¹' Ω) (fun y => g₀ (secL y)) (fun y => J₀ (secL y)) _
    (hΩ.preimage secL.continuous) (by rw [hset]; exact strictSub_congr hΩ e1 e2 h) hc
    fun y hy => lt_min (hη0 _ hy) (d2 _ hy)
  rw [hset] at H
  have H' : Conclusion std L Ω g₀ J₀ (fun x => min (η₀ x) (δ x)) _ _ _ :=
    conclusion_congr hΩ (fun x hx => (e1 x hx).symm) (fun x hx => (e2 x hx).symm) e3 H
  exact ⟨_, _, _, conclusion_mono H' fun x _ => min_le_left _ _, fun x s => by simp only [hprs, and_self],
    d4 _ _ _ _ H' fun x _ => min_le_right _ _⟩

end consequences

/-! ## 9. The hypotheses of Section 8 are proved -/

example := @theoremA_text theoremA
example := @infinitely_many theoremA
example := @stationary_text theoremA_stationary

/-! ## 10. Axioms: only `propext`, `Classical.choice`, `Quot.sound` -/

#print axioms posDef_iff
#print axioms pd_std_hasDerivAt
#print axioms volume_cube
#print axioms contDiffOn_two_iff
#print axioms strictSub_not_fluid
#print axioms solution_ne
#print axioms exists_strictSub
#print axioms einstein_pg
#print axioms einstein_ks
#print axioms curvature_regular
#print axioms solution_integrable
#print axioms weak_iff_divergence
#print axioms exists_future_radius
#print axioms divDens_eq
#print axioms theoremA_text
#print axioms infinitely_many
#print axioms stationary_text
#print axioms theoremA
#print axioms theoremA_stationary

end Audit2
end Flexibility
