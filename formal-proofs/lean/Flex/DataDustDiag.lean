import Flex.DataDustLin

/-!
# Package 1 (Dust), part 3: the Einstein tensor of `-dτ² + X² dψ² + r² (dy² + dz²)` with `r_ψ = b(ψ) X`

`einstein_diag`: if `X`, `r` do not depend on `y, z`, `∂_ψ r = b X`, `∂_τ b = 0`, and at the point the three equations

* `2 r r_ττ + r_τ² = b²`,
* `X r_ττ + r X_ττ + r_τ X_τ = b_ψ`,
* `X r_τ² + 2 r r_τ X_τ = 2 b_ψ r + b² X + μ r² X`

hold, then the Einstein tensor is `μ u u` with `u = ∂_τ`. The directions `P` are arbitrary.
-/

open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Data
namespace Dust

variable {m : ℕ} {P : Fin 4 → Pt m} {X r b : Pt m → ℝ} {x : Pt m}

/-- `diag(-1, X², r², r²)`. -/
def diagM (X r : ℝ) : Mat4 := Matrix.diagonal ![-1, X ^ 2, r ^ 2, r ^ 2]

/-- `-dτ² + X² dψ² + r² (dy² + dz²)`. -/
def diagG (X r : Pt m → ℝ) (y : Pt m) : Mat4 := diagM (X y) (r y)

lemma diagM_inv {X r : ℝ} (hX : X ≠ 0) (hr : r ≠ 0) :
    (diagM X r)⁻¹ = Matrix.diagonal ![-1, (X ^ 2)⁻¹, (r ^ 2)⁻¹, (r ^ 2)⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagM, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  fin_cases a <;> simp [hX, hr]

lemma diagM_det (X r : ℝ) : (diagM X r).det = -(X ^ 2 * r ^ 4) := by
  simp [diagM, Matrix.det_diagonal, Fin.prod_univ_four]; ring

lemma contDiff_diagG {n : WithTop ℕ∞} (hX : ContDiff ℝ n X) (hr : ContDiff ℝ n r) : ContDiff ℝ n (diagG X r) := by
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun c => ?_
  by_cases h : a = c
  · subst h
    fin_cases a
    · simpa [diagG, diagM] using contDiff_const
    · simpa [diagG, diagM] using hX.pow 2
    · simpa [diagG, diagM] using hr.pow 2
    · simpa [diagG, diagM] using hr.pow 2
  · simpa [diagG, diagM, h] using contDiff_const

lemma pd_mul_inv {a : Fin 4} {F G : Pt m → ℝ} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (h : G x ≠ 0) :
    pd P a (fun y => F y * (G y)⁻¹) x = (pd P a F x * G x - F x * pd P a G x) / G x ^ 2 := by
  have h1 : pd P a (fun y => (G y)⁻¹) x = -(pd P a G x) / G x ^ 2 := by
    have h2 : HasFDerivAt (fun y => (G y)⁻¹) (-(G x ^ 2)⁻¹ • fderiv ℝ G x) x :=
      (hasDerivAt_inv h).comp_hasFDerivAt x hG.hasFDerivAt
    unfold pd
    rw [h2.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul]; ring
  rw [pd_mul P hF (hG.fun_inv h), h1]
  field_simp
  ring

/-- The Christoffel symbols: `Γ^0_{11} = A`, `Γ^1_{01} = B`, `Γ^1_{11} = C`, `Γ^0_{22} = Γ^0_{33} = E`, `Γ^1_{22} = Γ^1_{33} = F`,
`Γ^2_{02} = Γ^3_{03} = H`, `Γ^2_{12} = Γ^3_{13} = K`. -/
def chrD (A B C E F H K : ℝ) (i j l : Fin 4) : ℝ :=
  if i = 0 then (if j = 1 ∧ l = 1 then A else if j = l ∧ (j = 2 ∨ j = 3) then E else 0)
  else if i = 1 then (if (j = 0 ∧ l = 1) ∨ (j = 1 ∧ l = 0) then B else if j = 1 ∧ l = 1 then C else
    if j = l ∧ (j = 2 ∨ j = 3) then F else 0)
  else (if (i = j ∧ l = 0) ∨ (i = l ∧ j = 0) then H else if (i = j ∧ l = 1) ∨ (i = l ∧ j = 1) then K else 0)

lemma pd_chrD {A B C E F H K : Pt m → ℝ} (x : Pt m) (e i j l : Fin 4) :
    pd P e (fun y => chrD (A y) (B y) (C y) (E y) (F y) (H y) (K y) i j l) x
      = chrD (pd P e A x) (pd P e B x) (pd P e C x) (pd P e E x) (pd P e F x) (pd P e H x) (pd P e K x) i j l := by
  unfold chrD
  split_ifs <;> first | rfl | exact pd_const _ _ _ _

/-- What is needed of the functions `X, r, b`. -/
structure DustFun (P : Fin 4 → Pt m) (X r b : Pt m → ℝ) : Prop where
  smooth_X : ContDiff ℝ ∞ X
  smooth_r : ContDiff ℝ ∞ r
  smooth_b : ContDiff ℝ ∞ b
  X2 : ∀ y, pd P 2 X y = 0
  X3 : ∀ y, pd P 3 X y = 0
  r2 : ∀ y, pd P 2 r y = 0
  r3 : ∀ y, pd P 3 r y = 0
  b0 : ∀ y, pd P 0 b y = 0
  b2 : ∀ y, pd P 2 b y = 0
  b3 : ∀ y, pd P 3 b y = 0
  r1 : ∀ y, pd P 1 r y = b y * X y

lemma contDiff_pd' {F : Pt m → ℝ} (P : Fin 4 → Pt m) (h : ContDiff ℝ ∞ F) (a : Fin 4) : ContDiff ℝ ∞ (pd P a F) :=
  contDiffOn_univ.1 (contDiffOn_pd P isOpen_univ h.contDiffOn a)

lemma pd_comm' {F : Pt m → ℝ} (P : Fin 4 → Pt m) (h : ContDiff ℝ ∞ F) (a c : Fin 4) (y : Pt m) :
    pd P a (pd P c F) y = pd P c (pd P a F) y :=
  pd_comm P (h.contDiffAt.of_le (by simp))

lemma pd_diagG (hX : DifferentiableAt ℝ X x) (hr : DifferentiableAt ℝ r x) (c i j : Fin 4) :
    pd P c (fun y => diagG X r y i j) x = if i = j then
      ![0, 2 * X x * pd P c X x, 2 * r x * pd P c r x, 2 * r x * pd P c r x] i else 0 := by
  have e : ∀ {F : Pt m → ℝ}, DifferentiableAt ℝ F x → pd P c (fun y => F y ^ 2) x = 2 * F x * pd P c F x := fun {F} hF => by
    have : (fun y => F y ^ 2) = fun y => F y * F y := funext fun y => sq _
    rw [this, pd_mul P hF hF]; ring
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl]
    fin_cases i
    · simpa [diagG, diagM] using pd_const P c (-1) x
    · simpa [diagG, diagM] using e hX
    · simpa [diagG, diagM] using e hr
    · simpa [diagG, diagM] using e hr
  · simpa [diagG, diagM, h] using pd_const P c 0 x

lemma christoffel_diag (H : DustFun P X r b) (hX : X x ≠ 0) (hr : r x ≠ 0) (i j k : Fin 4) :
    christoffel P (diagG X r) x i j k = chrD (X x * pd P 0 X x) (pd P 0 X x * (X x)⁻¹) (pd P 1 X x * (X x)⁻¹)
      (r x * pd P 0 r x) (-(r x * b x) * (X x)⁻¹) (pd P 0 r x * (r x)⁻¹) (b x * X x * (r x)⁻¹) i j k := by
  have hd := fun c i j => pd_diagG (P := P) (H.smooth_X.differentiable (by simp) x) (H.smooth_r.differentiable (by simp) x) c i j
  have hinv : (diagG X r x)⁻¹ = _ := diagM_inv hX hr
  unfold christoffel
  simp only [hd, hinv]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_four, chrD, H.X2, H.X3, H.r2, H.r3, H.r1] <;> field_simp

/-- **The Ricci tensor**, with `r_ψ = b X`. -/
lemma ricci_diag (H : DustFun P X r b) (hX : X x ≠ 0) (hr : r x ≠ 0) (i j : Fin 4) :
    ricci P (diagG X r) x i j = if i = j then
      ![-(pd P 0 (pd P 0 X) x / X x) - 2 * pd P 0 (pd P 0 r) x / r x,
        X x * pd P 0 (pd P 0 X) x + 2 * X x * pd P 0 X x * pd P 0 r x / r x - 2 * pd P 1 b x * X x / r x,
        r x * pd P 0 (pd P 0 r) x + pd P 0 r x ^ 2 + r x * pd P 0 r x * pd P 0 X x / X x - r x * pd P 1 b x / X x - b x ^ 2,
        r x * pd P 0 (pd P 0 r) x + pd P 0 r x ^ 2 + r x * pd P 0 r x * pd P 0 X x / X x - r x * pd P 1 b x / X x - b x ^ 2] i
      else 0 := by
  have dX : ∀ y, DifferentiableAt ℝ X y := H.smooth_X.differentiable (by simp)
  have dr : ∀ y, DifferentiableAt ℝ r y := H.smooth_r.differentiable (by simp)
  have db : ∀ y, DifferentiableAt ℝ b y := H.smooth_b.differentiable (by simp)
  have dX' : ∀ a y, DifferentiableAt ℝ (pd P a X) y := fun a => (contDiff_pd' P H.smooth_X a).differentiable (by simp)
  have dr' : ∀ a y, DifferentiableAt ℝ (pd P a r) y := fun a => (contDiff_pd' P H.smooth_r a).differentiable (by simp)
  -- second derivatives
  have z : ∀ a : Fin 4, pd P a (fun _ => (0:ℝ)) x = 0 := fun a => pd_const P a 0 x
  have X2 : pd P 2 X = fun _ => 0 := funext H.X2
  have X3 : pd P 3 X = fun _ => 0 := funext H.X3
  have r2 : pd P 2 r = fun _ => 0 := funext H.r2
  have r3 : pd P 3 r = fun _ => 0 := funext H.r3
  have r1 : pd P 1 r = fun y => b y * X y := funext H.r1
  have X20 : pd P 2 (pd P 0 X) x = 0 := by rw [pd_comm' P H.smooth_X, X2, z]
  have X30 : pd P 3 (pd P 0 X) x = 0 := by rw [pd_comm' P H.smooth_X, X3, z]
  have X21 : pd P 2 (pd P 1 X) x = 0 := by rw [pd_comm' P H.smooth_X, X2, z]
  have X31 : pd P 3 (pd P 1 X) x = 0 := by rw [pd_comm' P H.smooth_X, X3, z]
  have X01 : pd P 0 (pd P 1 X) x = pd P 1 (pd P 0 X) x := pd_comm' P H.smooth_X _ _ _
  have r20 : pd P 2 (pd P 0 r) x = 0 := by rw [pd_comm' P H.smooth_r, r2, z]
  have r30 : pd P 3 (pd P 0 r) x = 0 := by rw [pd_comm' P H.smooth_r, r3, z]
  have r10 : pd P 1 (pd P 0 r) x = b x * pd P 0 X x := by
    rw [pd_comm' P H.smooth_r, r1, pd_mul P (db x) (dX x), H.b0]; ring
  have hev : ∀ᶠ y in 𝓝 x, X y ≠ 0 ∧ r y ≠ 0 :=
    (H.smooth_X.continuous.continuousAt.eventually_ne hX).and (H.smooth_r.continuous.continuousAt.eventually_ne hr)
  have h5 : ∀ e i j k, pd P e (fun y => christoffel P (diagG X r) y i j k) x
      = chrD (pd P e X x * pd P 0 X x + X x * pd P e (pd P 0 X) x)
        ((pd P e (pd P 0 X) x * X x - pd P 0 X x * pd P e X x) / X x ^ 2)
        ((pd P e (pd P 1 X) x * X x - pd P 1 X x * pd P e X x) / X x ^ 2)
        (pd P e r x * pd P 0 r x + r x * pd P e (pd P 0 r) x)
        ((-(pd P e r x * b x + r x * pd P e b x) * X x + r x * b x * pd P e X x) / X x ^ 2)
        ((pd P e (pd P 0 r) x * r x - pd P 0 r x * pd P e r x) / r x ^ 2)
        (((pd P e b x * X x + b x * pd P e X x) * r x - b x * X x * pd P e r x) / r x ^ 2) i j k := by
    intro e i j k
    rw [pd_congr P (show (fun y => christoffel P (diagG X r) y i j k) =ᶠ[𝓝 x] _ from
      hev.mono fun y hy => christoffel_diag H hy.1 hy.2 i j k), pd_chrD]
    have hF : pd P e (fun y => -(r y * b y) * (X y)⁻¹) x
        = (-(pd P e r x * b x + r x * pd P e b x) * X x + r x * b x * pd P e X x) / X x ^ 2 := by
      have e1 : (fun y => -(r y * b y) * (X y)⁻¹) = fun y => (-1) * ((r y * b y) * (X y)⁻¹) := funext fun y => by ring
      rw [e1, pd_const_mul P _ (((dr x).fun_mul (db x)).fun_mul ((dX x).fun_inv hX)),
        pd_mul_inv ((dr x).fun_mul (db x)) (dX x) hX, pd_mul P (dr x) (db x)]
      ring
    rw [hF, pd_mul P (dX x) (dX' 0 x), pd_mul_inv (dX' 0 x) (dX x) hX, pd_mul_inv (dX' 1 x) (dX x) hX,
      pd_mul P (dr x) (dr' 0 x), pd_mul_inv (dr' 0 x) (dr x) hr, pd_mul_inv ((db x).fun_mul (dX x)) (dr x) hr,
      pd_mul P (db x) (dX x)]
  unfold ricci
  simp only [h5]
  simp only [christoffel_diag H hX hr]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, chrD, H.X2, H.X3, H.r2, H.r3, H.r1, H.b0, H.b2, H.b3, X20, X30, X21, X31, X01, r20, r30, r10] <;>
    field_simp <;> ring

/-- **The Einstein tensor of dust.** -/
theorem einstein_diag (H : DustFun P X r b) (hX : X x ≠ 0) (hr : r x ≠ 0) {μ : ℝ}
    (e1 : 2 * r x * pd P 0 (pd P 0 r) x + pd P 0 r x ^ 2 = b x ^ 2)
    (e2 : X x * pd P 0 (pd P 0 r) x + r x * pd P 0 (pd P 0 X) x + pd P 0 r x * pd P 0 X x = pd P 1 b x)
    (e3 : X x * pd P 0 r x ^ 2 + 2 * r x * pd P 0 r x * pd P 0 X x
      = 2 * pd P 1 b x * r x + b x ^ 2 * X x + μ * r x ^ 2 * X x) :
    einstein P (diagG X r) x = μ • dyad (Pi.single 0 1) := by
  have hR : ricM P (diagG X r) x = Matrix.diagonal ![μ / 2, μ / 2 * X x ^ 2, μ / 2 * r x ^ 2, μ / 2 * r x ^ 2] := by
    ext i j
    rw [ricM, Matrix.of_apply, ricci_diag H hX hr]
    generalize pd P 0 (pd P 0 r) x = R at *
    generalize pd P 0 (pd P 0 X) x = Y at *
    generalize pd P 0 r x = p at *
    generalize pd P 0 X x = q at *
    generalize pd P 1 b x = c at *
    have hY : Y = (c - X x * R - p * q) / r x := by rw [eq_div_iff hr]; linear_combination e2
    have hμ : μ = (X x * p ^ 2 + 2 * r x * p * q - 2 * c * r x - b x ^ 2 * X x) / (r x ^ 2 * X x) := by
      rw [eq_div_iff (by positivity)]; linear_combination -e3
    rw [hY, hμ, ← e1]
    by_cases h : i = j
    · subst h
      rw [ite_eq_left rfl]
      fin_cases i <;> simp <;> field_simp <;> ring
    · simp [h]
  have hinv : (diagG X r x)⁻¹ = _ := diagM_inv hX hr
  have hs : scalarCurv P (diagG X r) x = μ := by
    rw [scalarCurv_eq_trace, hR, hinv, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp [Fin.sum_univ_four]
    field_simp
    ring
  rw [einstein_eq_mul, hR, hs, hinv, diagG, diagM, Matrix.diagonal_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, hX, hr] <;> field_simp <;> ring_nf

end Dust
end Data
end Flexibility
