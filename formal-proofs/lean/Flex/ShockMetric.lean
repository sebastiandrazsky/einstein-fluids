import Flex.Sanity

/-!
# The Einstein tensor of a family of metrics

`tilt α β = -e^{α(ξ)} dτ² + dξ² + e^{β(ξ) + 2τ} (dy² + dz²)`, coordinates `(τ, ξ, y, z) = (x⁰, x¹, x², x³)`. With `α' = 2a`, `β' = 2b`
the Einstein tensor is computed in `einstein_tilt`. The hypotheses on the derivatives are needed only near the point. The
component `G^{01} = 2(b - a) e^{-α}` need not vanish: such metrics contain fluids that move in the direction `ξ`.
-/

open Matrix Filter Topology
open scoped ContDiff
noncomputable section
namespace Flexibility
namespace Shock

/-- `diag(-e^r, 1, e^s, e^s)`. -/
def tiltE (r s : ℝ) : Mat4 := Matrix.diagonal ![-Real.exp r, 1, Real.exp s, Real.exp s]

/-- `-e^{α(ξ)} dτ² + dξ² + e^{β(ξ) + 2τ} (dy² + dz²)`. -/
def tilt (α β : ℝ → ℝ) (x : Pt 4) : Mat4 := tiltE (α (x 1)) (β (x 1) + 2 * x 0)

lemma tiltE_inv (r s : ℝ) : (tiltE r s)⁻¹ = Matrix.diagonal ![-Real.exp (-r), 1, Real.exp (-s), Real.exp (-s)] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [tiltE, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  fin_cases a <;> simp [← Real.exp_add]

lemma tiltE_lorentzian (r s : ℝ) : IsLorentzian (tiltE r s) := by
  have hr := Real.exp_pos r
  have hs := Real.exp_pos s
  refine ⟨Matrix.isSymm_diagonal _, Pi.single 0 1, ?_, fun v h1 h2 => ?_⟩
  · simp [ip_eq_sum, tiltE, Fin.sum_univ_four, hr]
  · have h0 : v 0 = 0 := by simpa [ip_eq_sum, tiltE, Fin.sum_univ_four] using h1
    have h3 : ip (tiltE r s) v v = v 1 ^ 2 + Real.exp s * (v 2 ^ 2 + v 3 ^ 2) := by
      simp [ip_eq_sum, tiltE, Fin.sum_univ_four, h0]; ring
    rw [h3]
    by_cases h4 : v 1 = 0
    · have h5 : 0 < v 2 ^ 2 + v 3 ^ 2 := by
        by_contra h6
        refine h2 (funext fun a => ?_)
        have h7 : v 2 = 0 := by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]
        have h8 : v 3 = 0 := by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]
        fin_cases a <;> assumption
      positivity
    · positivity

/-- `∂_c` of `F(ξ) e^{2τ}`. -/
lemma pd_tx {F : ℝ → ℝ} {F' : ℝ} {x : Pt 4} (hF : HasDerivAt F F' (x 1)) (c : Fin 4) :
    pd std c (fun y => F (y 1) * Real.exp (2 * y 0)) x
      = if c = 1 then F' * Real.exp (2 * x 0) else if c = 0 then 2 * F (x 1) * Real.exp (2 * x 0) else 0 := by
  have h0 : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (2 * Real.exp (2 * x 0))
      ((ContinuousLinearMap.proj 0 : Pt 4 →L[ℝ] ℝ) x) := by
    show HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (2 * Real.exp (2 * x 0)) (x 0)
    have := ((hasDerivAt_id (x 0)).const_mul 2).exp
    simpa [mul_comm] using this
  have e1 : HasFDerivAt (fun y : Pt 4 => F (y 1)) (F' • (ContinuousLinearMap.proj 1 : Pt 4 →L[ℝ] ℝ)) x :=
    hF.comp_hasFDerivAt x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt
  have e2 : HasFDerivAt (fun y : Pt 4 => Real.exp (2 * y 0))
      ((2 * Real.exp (2 * x 0)) • (ContinuousLinearMap.proj 0 : Pt 4 →L[ℝ] ℝ)) x :=
    h0.comp_hasFDerivAt x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
  unfold pd
  rw [(e1.fun_mul e2).fderiv]
  fin_cases c <;> simp [std] <;> ring

/-- The Christoffel symbols: `Γ^1_{00} = A`, `Γ^1_{22} = Γ^1_{33} = B`, `Γ^0_{22} = Γ^0_{33} = C`, `Γ^0_{01} = p`,
`Γ^2_{12} = Γ^3_{13} = q`, `Γ^2_{02} = Γ^3_{03} = k`. -/
def chrT (A B C p q k : ℝ) (i j l : Fin 4) : ℝ :=
  if i = 0 then (if (j = 0 ∧ l = 1) ∨ (j = 1 ∧ l = 0) then p else if j = l ∧ (j = 2 ∨ j = 3) then C else 0)
  else if i = 1 then (if j = l then (if j = 0 then A else if j = 1 then 0 else B) else 0)
  else (if (i = j ∧ l = 1) ∨ (i = l ∧ j = 1) then q else if (i = j ∧ l = 0) ∨ (i = l ∧ j = 0) then k else 0)

lemma pd_chrT {A B C p q : Pt 4 → ℝ} {k : ℝ} (x : Pt 4) (e i j l : Fin 4) :
    pd std e (fun y => chrT (A y) (B y) (C y) (p y) (q y) k i j l) x
      = chrT (pd std e A x) (pd std e B x) (pd std e C x) (pd std e p x) (pd std e q x) 0 i j l := by
  unfold chrT
  split_ifs <;> first | rfl | exact pd_const _ _ _ _

variable {α β a b : ℝ → ℝ} {J : Set ℝ}

lemma tilt_entry (y : Pt 4) : (∀ i j, i ≠ j → tilt α β y i j = 0) ∧ tilt α β y 0 0 = -Real.exp (α (y 1)) ∧
    tilt α β y 1 1 = 1 ∧ tilt α β y 2 2 = Real.exp (β (y 1)) * Real.exp (2 * y 0) ∧
    tilt α β y 3 3 = Real.exp (β (y 1)) * Real.exp (2 * y 0) := by
  refine ⟨fun i j h => by simp [tilt, tiltE, h], ?_, ?_, ?_, ?_⟩ <;> simp [tilt, tiltE, Real.exp_add]

lemma pd_tilt {x : Pt 4} (h1 : HasDerivAt α (2 * a (x 1)) (x 1)) (h2 : HasDerivAt β (2 * b (x 1)) (x 1)) (c i j : Fin 4) :
    pd std c (fun y => tilt α β y i j) x = if i = j then
      ![if c = 1 then -(2 * a (x 1) * Real.exp (α (x 1))) else 0, 0,
        if c = 1 then 2 * b (x 1) * Real.exp (β (x 1)) * Real.exp (2 * x 0) else if c = 0 then
          2 * Real.exp (β (x 1)) * Real.exp (2 * x 0) else 0,
        if c = 1 then 2 * b (x 1) * Real.exp (β (x 1)) * Real.exp (2 * x 0) else if c = 0 then
          2 * Real.exp (β (x 1)) * Real.exp (2 * x 0) else 0] i else 0 := by
  have e1 : HasDerivAt (fun t => -Real.exp (α t)) (-(2 * a (x 1) * Real.exp (α (x 1)))) (x 1) := by
    simpa [mul_comm, mul_left_comm] using (h1.exp).fun_neg
  have e2 : HasDerivAt (fun t => Real.exp (β t)) (2 * b (x 1) * Real.exp (β (x 1))) (x 1) := by
    simpa [mul_comm, mul_left_comm] using h2.exp
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    fin_cases i
    · have : (fun y => tilt α β y 0 0) = fun y => -Real.exp (α (y 1)) := funext fun y => (tilt_entry y).2.1
      show pd std c (fun y => tilt α β y 0 0) x = _
      rw [this, pd_coord 1 e1 c]; simp
    · have : (fun y => tilt α β y 1 1) = fun _ => (1:ℝ) := funext fun y => (tilt_entry y).2.2.1
      show pd std c (fun y => tilt α β y 1 1) x = _
      rw [this, pd_const]; simp
    · have : (fun y => tilt α β y 2 2) = fun y => Real.exp (β (y 1)) * Real.exp (2 * y 0) :=
        funext fun y => (tilt_entry y).2.2.2.1
      show pd std c (fun y => tilt α β y 2 2) x = _
      rw [this, pd_tx e2 c]; simp
    · have : (fun y => tilt α β y 3 3) = fun y => Real.exp (β (y 1)) * Real.exp (2 * y 0) :=
        funext fun y => (tilt_entry y).2.2.2.2
      show pd std c (fun y => tilt α β y 3 3) x = _
      rw [this, pd_tx e2 c]; simp
  · have : (fun y => tilt α β y i j) = fun _ => (0:ℝ) := funext fun y => (tilt_entry y).1 i j hij
    rw [this, pd_const, ite_eq_right hij]

lemma christoffel_tilt {x : Pt 4} (h1 : HasDerivAt α (2 * a (x 1)) (x 1)) (h2 : HasDerivAt β (2 * b (x 1)) (x 1))
    (i j k : Fin 4) : christoffel std (tilt α β) x i j k
      = chrT (a (x 1) * Real.exp (α (x 1))) (-(b (x 1) * Real.exp (β (x 1))) * Real.exp (2 * x 0))
        (Real.exp (β (x 1) - α (x 1)) * Real.exp (2 * x 0)) (a (x 1)) (b (x 1)) 1 i j k := by
  have he : Real.exp (-α (x 1)) * Real.exp (α (x 1)) = 1 := by rw [← Real.exp_add]; simp
  have he' : Real.exp (-β (x 1)) * Real.exp (-(2 * x 0)) * (Real.exp (β (x 1)) * Real.exp (2 * x 0)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf; simp
  have hE : Real.exp (-(β (x 1) + 2 * x 0)) = Real.exp (-β (x 1)) * Real.exp (-(2 * x 0)) := by
    rw [← Real.exp_add]; ring_nf
  have hs : Real.exp (β (x 1) - α (x 1)) = Real.exp (β (x 1)) * Real.exp (-α (x 1)) := by
    rw [← Real.exp_add]; ring_nf
  have hinv : (tilt α β x)⁻¹ = _ := tiltE_inv (α (x 1)) (β (x 1) + 2 * x 0)
  unfold christoffel
  simp only [pd_tilt h1 h2, hinv, hs, hE]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_four, chrT] <;>
    first | ring1 | linear_combination (a (x 1)) * he | linear_combination (b (x 1)) * he' | linear_combination he'

/-- **The Ricci tensor.** -/
lemma ricci_tilt {a₁ b₁ : ℝ} (hJ : IsOpen J) (h1 : ∀ t ∈ J, HasDerivAt α (2 * a t) t)
    (h2 : ∀ t ∈ J, HasDerivAt β (2 * b t) t) {x : Pt 4} (hx : x 1 ∈ J) (h3 : HasDerivAt a a₁ (x 1))
    (h4 : HasDerivAt b b₁ (x 1)) (i j : Fin 4) : ricci std (tilt α β) x i j =
      if i = j then ![Real.exp (α (x 1)) * (a₁ + a (x 1) ^ 2 + 2 * a (x 1) * b (x 1)) - 2,
        -(2 * b₁ + 2 * b (x 1) ^ 2 + a₁ + a (x 1) ^ 2),
        Real.exp (β (x 1)) * Real.exp (2 * x 0) * (2 * Real.exp (-α (x 1)) - b₁ - 2 * b (x 1) ^ 2 - a (x 1) * b (x 1)),
        Real.exp (β (x 1)) * Real.exp (2 * x 0) * (2 * Real.exp (-α (x 1)) - b₁ - 2 * b (x 1) ^ 2 - a (x 1) * b (x 1))] i
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2 * (a (x 1) - b (x 1)) else 0 := by
  have hA : HasDerivAt (fun t => a t * Real.exp (α t)) ((a₁ + 2 * a (x 1) ^ 2) * Real.exp (α (x 1))) (x 1) := by
    have := h3.mul (h1 _ hx).exp
    convert this using 1; ring
  have hB : HasDerivAt (fun t => -(b t * Real.exp (β t))) (-((b₁ + 2 * b (x 1) ^ 2) * Real.exp (β (x 1)))) (x 1) := by
    have := (h4.mul (h2 _ hx).exp).neg
    convert this using 1; ring
  have hC : HasDerivAt (fun t => Real.exp (β t - α t)) (2 * (b (x 1) - a (x 1)) * Real.exp (β (x 1) - α (x 1))) (x 1) := by
    have := ((h2 _ hx).sub (h1 _ hx)).exp
    convert this using 1; simp only [Pi.sub_apply]; ring
  have hev : ∀ᶠ y : Pt 4 in 𝓝 x, y 1 ∈ J := (continuous_apply 1).continuousAt.eventually (hJ.mem_nhds hx)
  have h5 : ∀ e i j k, pd std e (fun y => christoffel std (tilt α β) y i j k) x
      = chrT (if e = 1 then (a₁ + 2 * a (x 1) ^ 2) * Real.exp (α (x 1)) else 0)
        (if e = 1 then -((b₁ + 2 * b (x 1) ^ 2) * Real.exp (β (x 1))) * Real.exp (2 * x 0) else if e = 0 then
          2 * -(b (x 1) * Real.exp (β (x 1))) * Real.exp (2 * x 0) else 0)
        (if e = 1 then 2 * (b (x 1) - a (x 1)) * Real.exp (β (x 1) - α (x 1)) * Real.exp (2 * x 0) else if e = 0 then
          2 * Real.exp (β (x 1) - α (x 1)) * Real.exp (2 * x 0) else 0)
        (if e = 1 then a₁ else 0) (if e = 1 then b₁ else 0) 0 i j k := by
    intro e i j k
    rw [pd_congr std (show (fun y => christoffel std (tilt α β) y i j k) =ᶠ[𝓝 x] _ from
      hev.mono fun y hy => christoffel_tilt (h1 _ hy) (h2 _ hy) i j k), pd_chrT]
    rw [pd_coord 1 hA e, pd_tx hB e, pd_tx hC e, pd_coord 1 h3 e, pd_coord 1 h4 e]
  have hs : Real.exp (β (x 1) - α (x 1)) = Real.exp (β (x 1)) * Real.exp (-α (x 1)) := by
    rw [← Real.exp_add]; ring_nf
  have he : Real.exp (-α (x 1)) * Real.exp (α (x 1)) = 1 := by rw [← Real.exp_add]; simp
  unfold ricci
  simp only [h5]
  simp only [christoffel_tilt (h1 _ hx) (h2 _ hx), hs]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, chrT] <;> ring1

/-- **The Einstein tensor** of `-e^α dτ² + dξ² + e^{β+2τ} (dy² + dz²)`. -/
theorem einstein_tilt {a₁ b₁ : ℝ} (hJ : IsOpen J) (h1 : ∀ t ∈ J, HasDerivAt α (2 * a t) t)
    (h2 : ∀ t ∈ J, HasDerivAt β (2 * b t) t) {x : Pt 4} (hx : x 1 ∈ J) (h3 : HasDerivAt a a₁ (x 1))
    (h4 : HasDerivAt b b₁ (x 1)) (i j : Fin 4) : einstein std (tilt α β) x i j =
      if i = j then ![Real.exp (-α (x 1)) * (Real.exp (-α (x 1)) - 2 * b₁ - 3 * b (x 1) ^ 2),
        b (x 1) ^ 2 + 2 * a (x 1) * b (x 1) - 3 * Real.exp (-α (x 1)),
        Real.exp (-(β (x 1) + 2 * x 0)) * (a₁ + a (x 1) ^ 2 + b₁ + b (x 1) ^ 2 + a (x 1) * b (x 1) - Real.exp (-α (x 1))),
        Real.exp (-(β (x 1) + 2 * x 0)) * (a₁ + a (x 1) ^ 2 + b₁ + b (x 1) ^ 2 + a (x 1) * b (x 1) - Real.exp (-α (x 1)))] i
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2 * (b (x 1) - a (x 1)) * Real.exp (-α (x 1)) else 0 := by
  have he : Real.exp (-α (x 1)) * Real.exp (α (x 1)) = 1 := by rw [← Real.exp_add]; simp
  have he' : Real.exp (-(β (x 1) + 2 * x 0)) * (Real.exp (β (x 1)) * Real.exp (2 * x 0)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; simp
  have hinv : (tilt α β x)⁻¹ = _ := tiltE_inv (α (x 1)) (β (x 1) + 2 * x 0)
  obtain ⟨g0, g1, g2, g3, g4⟩ := tilt_entry (α := α) (β := β) x
  have hR : scalarCurv std (tilt α β) x = -(4 * b₁ + 6 * b (x 1) ^ 2 + 2 * a₁ + 2 * a (x 1) ^ 2
      + 4 * a (x 1) * b (x 1) - 6 * Real.exp (-α (x 1))) := by
    unfold scalarCurv
    simp only [ricci_tilt hJ h1 h2 hx h3 h4, hinv]
    clear hinv
    generalize Real.exp (-(β (x 1) + 2 * x 0)) = E at he' ⊢
    simp [Fin.sum_univ_four]
    linear_combination -(a₁ + a (x 1) ^ 2 + 2 * a (x 1) * b (x 1)) * he
      + 2 * (2 * Real.exp (-α (x 1)) - b₁ - 2 * b (x 1) ^ 2 - a (x 1) * b (x 1)) * he'
  unfold einstein einsteinLow
  simp only [hR, ricci_tilt hJ h1 h2 hx h3 h4, hinv, Matrix.of_apply]
  generalize Real.exp (-(β (x 1) + 2 * x 0)) = E at *
  generalize Real.exp (-α (x 1)) = D at *
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, g0, g1, g2, g3, g4]
  · linear_combination (-2 * b₁ - 3 * b (x 1) ^ 2 + 3 * D) * D * he
  · ring
  · ring
  · ring
  · linear_combination ((a₁ + a (x 1) ^ 2 + b₁ + b (x 1) ^ 2 + a (x 1) * b (x 1) - D) * E) * he'
  · linear_combination ((a₁ + a (x 1) ^ 2 + b₁ + b (x 1) ^ 2 + a (x 1) * b (x 1) - D) * E) * he'

end Shock
end Flexibility
