import Flex.DataDustFun
import Flex.DataDustDiag

/-!
# Package 1 (Dust): `Data.DustStatement` is proved

The dust metric `dustG e` (`e = 1` right cloud, `e = -1` left cloud) is `Lᵀ D L` with the constant matrix `L = dL e` and
`D = -dτ² + X² dψ² + r² (dy² + dz²)`, `X = str`, `r = rad` (`dustG_eq_conj`). In the directions `∂_τ, ∂_ψ` (`dP e`) we have
`∂_τ r = -a' y'`, `∂_ψ r = a' X` with `a = 1 - α(ψ)`. The equations that `einstein_diag` needs follow from `y'² = 1 - 1/y`,
`y'' = 1/(2y²)` and one more derivative in `ψ`: the result has the factor `a'`, which is not zero for `ψ > 0`; for `ψ ≤ 0`
everything is constant along `∂_τ`. Main result: `dustStatement`.
-/

open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Data
namespace Dust

/-! ## 1. Smoothness and the flat part -/

lemma contDiff_psi : ContDiff ℝ ∞ (fun q : ℝ × ℝ => psi q.1 q.2) := by unfold psi; fun_prop

lemma contDiff_arg : ContDiff ℝ ∞ (fun q : ℝ × ℝ => arg q.1 q.2) := by
  unfold arg
  refine ContDiff.div ?_ (contDiff_const.sub (contDiff_al.comp contDiff_psi)) fun q => (one_sub_al_pos _).ne'
  exact (contDiff_dal.comp contDiff_psi).neg.mul (by fun_prop)

lemma contDiff_rad : ContDiff ℝ ∞ (fun q : ℝ × ℝ => rad q.1 q.2) := by
  unfold rad
  exact (contDiff_const.sub (contDiff_al.comp contDiff_psi)).mul (contDiff_dY.comp contDiff_arg)

lemma contDiff_str : ContDiff ℝ ∞ (fun q : ℝ × ℝ => str q.1 q.2) := by
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => 1 - al (psi q.1 q.2)) := contDiff_const.sub (contDiff_al.comp contDiff_psi)
  have h2 : ∀ q : ℝ × ℝ, 1 - al (psi q.1 q.2) ≠ 0 := fun q => (one_sub_al_pos _).ne'
  have h3 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => dal (psi q.1 q.2) / (1 - al (psi q.1 q.2))) :=
    (contDiff_dal.comp contDiff_psi).div h1 h2
  have h4 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => -ddal (psi q.1 q.2) / (1 - al (psi q.1 q.2))) :=
    (contDiff_ddal.comp contDiff_psi).neg.div h1 h2
  have h5 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => 3 * q.2 / 4) := by fun_prop
  unfold str
  exact (contDiff_dY.comp contDiff_arg).add (((contDiff_dW.comp contDiff_arg).mul h5).mul
    ((h5.mul (h4.sub (h3.pow 2))).sub (contDiff_const.mul h3)))

lemma flat_of_nonpos {t S : ℝ} (h : psi t S ≤ 0) : str t S = 1 ∧ rad t S = 1 := by
  have h1 : arg t S = 0 := by simp [arg, dal_nonpos h]
  exact ⟨by simp [str, h1, dY_zero, dal_nonpos h, ddal_nonpos h], by simp [rad, h1, dY_zero, al_nonpos h]⟩

lemma rad_pos (t S : ℝ) : 0 < rad t S := mul_pos (one_sub_al_pos _) (dY_pos _)

/-! ## 2. The change of coordinates -/

/-- The directions `∂_τ, ∂_ψ, ∂_y, ∂_z` in the coordinates `(t, x, y, z)`. -/
def dP (e : ℝ) : Fin 4 → Pt 4 := ![![5 / 3, -(4 / 3) * e, 0, 0], ![-(4 / 3), 5 / 3 * e, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- `τ = (5t + 4ex)/3`, `ψ = (4t + 5ex)/3`, and the inverse. -/
def dL (e : ℝ) : Mat4 := !![5 / 3, 4 / 3 * e, 0, 0; 4 / 3, 5 / 3 * e, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
def dM (e : ℝ) : Mat4 := !![5 / 3, -(4 / 3), 0, 0; -(4 / 3) * e, 5 / 3 * e, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

variable {e : ℝ}

lemma std_eq_dP (he : e ^ 2 = 1) (a : Fin 4) : std a = ∑ i, dL e i a • dP e i := by
  funext c
  fin_cases a <;> fin_cases c <;> simp [std, dL, dP, Fin.sum_univ_four] <;> first | ring1 | linear_combination -he

lemma dL_mul_dM (he : e ^ 2 = 1) : dL e * dM e = 1 := by
  ext a c
  fin_cases a <;> fin_cases c <;> simp [dL, dM, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first | linear_combination (-16 / 9) * he | linear_combination (20 / 9) * he | linear_combination (-20 / 9) * he |
      linear_combination (25 / 9) * he

/-- `X`, `r` and `b = a'` as functions of the point. -/
def fX (e : ℝ) (y : Pt 4) : ℝ := str (y 0) (e * y 1)
def fr (e : ℝ) (y : Pt 4) : ℝ := rad (y 0) (e * y 1)
def fp (e : ℝ) (y : Pt 4) : ℝ := psi (y 0) (e * y 1)
def fb (e : ℝ) (y : Pt 4) : ℝ := -dal (fp e y)
def fa (e : ℝ) (y : Pt 4) : ℝ := 1 - al (fp e y)
def fq (e : ℝ) (y : Pt 4) : ℝ := 3 * (e * y 1) / 4
def fs (e : ℝ) (y : Pt 4) : ℝ := arg (y 0) (e * y 1)

lemma dustG_eq_conj (he : e ^ 2 = 1) : dustG e = conj (dL e) (diagG (fX e) (fr e)) := by
  have key : ∀ X r : ℝ, blk (16 / 9 * (X ^ 2 - 1)) (e * (20 / 9 * (X ^ 2 - 1))) (25 / 9 * (X ^ 2 - 1)) r
      = (dL e)ᵀ * diagM X r * dL e := by
    intro X r
    ext a c
    fin_cases a <;> fin_cases c <;> simp [blk, dL, diagM, Matrix.mul_apply, Fin.sum_univ_four] <;>
      first | ring1 | linear_combination (16 / 9 - 25 / 9 * X ^ 2) * he
  funext y
  exact key (fX e y) (fr e y)

/-! ## 3. Derivatives along `∂_τ, ∂_ψ, ∂_y, ∂_z` -/

section
variable {P : Fin 4 → Pt 4} {x : Pt 4}

lemma pd_comp1 {F : ℝ → ℝ} {h : Pt 4 → ℝ} {F' : ℝ} (hF : HasDerivAt F F' (h x)) (hh : DifferentiableAt ℝ h x) (a : Fin 4) :
    pd P a (fun y => F (h y)) x = F' * pd P a h x := by
  have h1 : HasFDerivAt (fun y => F (h y)) (F' • fderiv ℝ h x) x := hF.comp_hasFDerivAt x hh.hasFDerivAt
  unfold pd
  rw [h1.fderiv]
  simp

lemma pd_two (a : Fin 4) (α β : ℝ) : pd P a (fun y => α * y 0 + β * y 1) x = α * P a 0 + β * P a 1 := by
  have h1 : HasFDerivAt (fun y : Pt 4 => α * y 0 + β * y 1) (α • (ContinuousLinearMap.proj 0 : Pt 4 →L[ℝ] ℝ)
      + β • (ContinuousLinearMap.proj 1 : Pt 4 →L[ℝ] ℝ)) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt.const_mul α).add
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt.const_mul β)
  unfold pd
  rw [h1.fderiv]
  simp

/-- A function that is constant along the lines in the direction `P a` has `∂_a F = 0`. -/
lemma pd_zero_of_line {F : Pt 4 → ℝ} {a : Fin 4} (hF : DifferentiableAt ℝ F x) (h : ∀ s : ℝ, F (x + s • P a) = F x) :
    pd P a F x = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => F (x + s • P a)) (fderiv ℝ F x (P a)) 0 := hF.hasFDerivAt.hasLineDerivAt (P a)
  have h2 : HasDerivAt (fun s : ℝ => F (x + s • P a)) 0 0 := by
    have : (fun s : ℝ => F (x + s • P a)) = fun _ => F x := funext h
    rw [this]; exact hasDerivAt_const _ _
  exact h1.unique h2

end

lemma contDiff_two (e : ℝ) {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ ∞ (fun q : ℝ × ℝ => F q.1 q.2)) :
    ContDiff ℝ ∞ (fun y : Pt 4 => F (y 0) (e * y 1)) :=
  hF.comp (g := fun q : ℝ × ℝ => F q.1 q.2) (f := fun y : Pt 4 => (y 0, e * y 1)) (by fun_prop)

lemma contDiff_fX : ContDiff ℝ ∞ (fX e) := contDiff_two e contDiff_str
lemma contDiff_fr : ContDiff ℝ ∞ (fr e) := contDiff_two e contDiff_rad
lemma contDiff_fp : ContDiff ℝ ∞ (fp e) := contDiff_two e contDiff_psi
lemma contDiff_fs : ContDiff ℝ ∞ (fs e) := contDiff_two e contDiff_arg
lemma contDiff_fb : ContDiff ℝ ∞ (fb e) := (contDiff_dal.comp contDiff_fp).neg
lemma contDiff_fa : ContDiff ℝ ∞ (fa e) := contDiff_const.sub (contDiff_al.comp contDiff_fp)
lemma contDiff_fq : ContDiff ℝ ∞ (fq e) := by unfold fq; fun_prop

/-- A function of `(t, x)` does not depend on `y, z`. -/
lemma pd_two_zero (F : ℝ → ℝ → ℝ) (hF : ContDiff ℝ ∞ (fun q : ℝ × ℝ => F q.1 q.2)) (y : Pt 4) :
    pd (dP e) 2 (fun y => F (y 0) (e * y 1)) y = 0 ∧ pd (dP e) 3 (fun y => F (y 0) (e * y 1)) y = 0 := by
  have h := (contDiff_two e hF).differentiable (by simp) y
  exact ⟨pd_zero_of_line h fun s => by simp [dP], pd_zero_of_line h fun s => by simp [dP]⟩

lemma pd_fp (he : e ^ 2 = 1) (a : Fin 4) (y : Pt 4) : pd (dP e) a (fp e) y = if a = 1 then 1 else 0 := by
  have h : fp e = fun y => 4 / 3 * y 0 + 5 / 3 * e * y 1 := by funext y; simp only [fp, psi]; ring
  rw [h, pd_two]
  fin_cases a <;> simp [dP] <;> first | linear_combination (-20 / 9) * he | linear_combination (25 / 9) * he

lemma pd_fq (he : e ^ 2 = 1) (y : Pt 4) : pd (dP e) 0 (fq e) y = -1 ∧ pd (dP e) 1 (fq e) y = 5 / 4 := by
  have h : fq e = fun y => 0 * y 0 + 3 / 4 * e * y 1 := by funext y; simp only [fq]; ring
  rw [h, pd_two, pd_two]
  constructor <;> simp [dP]
  · linear_combination he
  · linear_combination (5 / 4) * he

lemma pd_fb (he : e ^ 2 = 1) (a : Fin 4) (y : Pt 4) : pd (dP e) a (fb e) y = if a = 1 then -ddal (fp e y) else 0 := by
  have h : fb e = fun y => (fun p => -dal p) (fp e y) := rfl
  rw [h, pd_comp1 (hasDerivAt_dal _).fun_neg (contDiff_fp.differentiable (by simp) y), pd_fp he]
  split_ifs <;> simp

lemma pd_fa (he : e ^ 2 = 1) (a : Fin 4) (y : Pt 4) : pd (dP e) a (fa e) y = if a = 1 then fb e y else 0 := by
  have h : fa e = fun y => (fun p => 1 - al p) (fp e y) := rfl
  rw [h, pd_comp1 ((hasDerivAt_al _).const_sub 1) (contDiff_fp.differentiable (by simp) y), pd_fp he]
  split_ifs <;> simp [fb]

lemma fa_pos (y : Pt 4) : 0 < fa e y := one_sub_al_pos _

lemma fs_eq (y : Pt 4) : fs e y = fb e y * fq e y * (fa e y)⁻¹ := by
  simp only [fs, arg, fb, fq, fa, fp]; rw [div_eq_mul_inv]

lemma fr_eq (y : Pt 4) : fr e y = fa e y * dY (fs e y) := rfl

lemma fX_eq (y : Pt 4) : fX e y = dY (fs e y) + dW (fs e y) * fq e y *
    (fq e y * (-ddal (fp e y) / fa e y - (fb e y / fa e y) ^ 2) + 5 / 4 * (fb e y / fa e y)) := by
  simp only [fX, str, fs, fq, fb, fa, fp]; ring

lemma pd_fs (he : e ^ 2 = 1) (y : Pt 4) : pd (dP e) 0 (fs e) y = -(fb e y / fa e y) ∧
    pd (dP e) 1 (fs e) y = fq e y * (-ddal (fp e y) / fa e y - (fb e y / fa e y) ^ 2) + 5 / 4 * (fb e y / fa e y) := by
  have db := (contDiff_fb (e := e)).differentiable (by simp) y
  have dq := (contDiff_fq (e := e)).differentiable (by simp) y
  have da := (contDiff_fa (e := e)).differentiable (by simp) y
  have h0 := (fa_pos (e := e) y).ne'
  have h : fs e = fun y => (fb e y * fq e y) * (fa e y)⁻¹ := funext fs_eq
  rw [h, pd_mul_inv (db.fun_mul dq) da h0, pd_mul_inv (db.fun_mul dq) da h0, pd_mul _ db dq, pd_mul _ db dq,
    pd_fb he, pd_fb he, pd_fa he, pd_fa he, (pd_fq he y).1, (pd_fq he y).2]
  constructor
  · simp; field_simp
  · simp; field_simp; ring

/-- `∂_τ r = -a' y'` and `∂_ψ r = a' X`. -/
lemma pd_fr (he : e ^ 2 = 1) (y : Pt 4) : pd (dP e) 0 (fr e) y = -(fb e y) * dV (fs e y) ∧
    pd (dP e) 1 (fr e) y = fb e y * fX e y := by
  have da := (contDiff_fa (e := e)).differentiable (by simp) y
  have ds := (contDiff_fs (e := e)).differentiable (by simp) y
  have h0 := (fa_pos (e := e) y).ne'
  have h : fr e = fun y => fa e y * dY (fs e y) := rfl
  have h1 : DifferentiableAt ℝ (fun y => dY (fs e y)) y := (hasDerivAt_dY _).differentiableAt.comp y ds
  have h2 := dW_mul (fs e y)
  rw [fs_eq y] at h2
  rw [h, pd_mul _ da h1, pd_mul _ da h1, pd_comp1 (hasDerivAt_dY _) ds, pd_comp1 (hasDerivAt_dY _) ds, pd_fa he, pd_fa he,
    (pd_fs he y).1, (pd_fs he y).2, fX_eq]
  constructor
  · simp; field_simp
  · rw [← fs_eq y] at h2
    rw [← h2, fs_eq y]; simp; field_simp

/-- `X`, `r`, `b` satisfy the hypotheses of `einstein_diag`. -/
lemma dustFun (he : e ^ 2 = 1) : DustFun (dP e) (fX e) (fr e) (fb e) where
  smooth_X := contDiff_fX
  smooth_r := contDiff_fr
  smooth_b := contDiff_fb
  X2 y := (pd_two_zero str contDiff_str y).1
  X3 y := (pd_two_zero str contDiff_str y).2
  r2 y := (pd_two_zero rad contDiff_rad y).1
  r3 y := (pd_two_zero rad contDiff_rad y).2
  b0 y := by rw [pd_fb he]; simp
  b2 y := by rw [pd_fb he]; simp
  b3 y := by rw [pd_fb he]; simp
  r1 y := (pd_fr he y).2

/-! ## 4. The equations -/

/-- `2 r r_ττ + r_τ² = b²`. -/
lemma eq_one (he : e ^ 2 = 1) (y : Pt 4) : 2 * fr e y * pd (dP e) 0 (pd (dP e) 0 (fr e)) y + pd (dP e) 0 (fr e) y ^ 2
    = fb e y ^ 2 := by
  have db := (contDiff_fb (e := e)).differentiable (by simp) y
  have ds := (contDiff_fs (e := e)).differentiable (by simp) y
  have h0 := (fa_pos (e := e) y).ne'
  have hY := (dY_pos (fs e y)).ne'
  have h : pd (dP e) 0 (fr e) = fun y => (-1) * (fb e y * dV (fs e y)) := funext fun y => by rw [(pd_fr he y).1]; ring
  have h1 : DifferentiableAt ℝ (fun y => dV (fs e y)) y := (hasDerivAt_dV _).differentiableAt.comp y ds
  have h2 := dV_sq (fs e y)
  have h3 : dV (fs e y) ^ 2 = (dY (fs e y) - 1) / dY (fs e y) := by rw [eq_div_iff hY, h2]
  rw [h, pd_const_mul _ _ (db.fun_mul h1), pd_mul _ db h1, pd_comp1 (hasDerivAt_dV _) ds, pd_fb he, (pd_fs he y).1, fr_eq]
  simp only [mul_pow, h3]
  simp
  field_simp
  ring

/-- `r r_τ² = b² (r - a)`. -/
lemma eq_two (he : e ^ 2 = 1) (y : Pt 4) : fr e y * pd (dP e) 0 (fr e) y ^ 2 = fb e y ^ 2 * (fr e y - fa e y) := by
  have h2 := dV_sq (fs e y)
  rw [(pd_fr he y).1, fr_eq]
  linear_combination fa e y * fb e y ^ 2 * h2

lemma eq_neg (he : e ^ 2 = 1) {x : Pt 4} (hx : fp e x ≤ 0) : fb e x = 0 ∧ pd (dP e) 1 (fb e) x = 0 ∧
    pd (dP e) 0 (fr e) x = 0 ∧ pd (dP e) 0 (pd (dP e) 0 (fr e)) x = 0 ∧ pd (dP e) 0 (pd (dP e) 0 (fX e)) x = 0 := by
  have hb : fb e x = 0 := by simp [fb, dal_nonpos hx]
  have h1 : pd (dP e) 0 (fr e) x = 0 := by rw [(pd_fr he x).1, hb]; ring
  have hl : ∀ y : Pt 4, ∀ s : ℝ, fp e (y + s • dP e 0) = fp e y := fun y s => by
    simp [fp, psi, dP]; linear_combination (-20 / 3 * s) * he
  have h2 : ∀ y : Pt 4, fp e y ≤ 0 → pd (dP e) 0 (fX e) y = 0 := fun y hy =>
    pd_zero_of_line (contDiff_fX.differentiable (by simp) y) fun s => by
      have e1 : fX e (y + s • dP e 0) = 1 := (flat_of_nonpos (by rw [← hl y s] at hy; exact hy)).1
      have e2 : fX e y = 1 := (flat_of_nonpos hy).1
      rw [e1, e2]
  refine ⟨hb, by rw [pd_fb he]; simp [ddal_nonpos hx], h1, ?_, ?_⟩
  · have h3 := eq_one he x
    rw [h1, hb] at h3
    have h4 : fr e x ≠ 0 := (rad_pos _ _).ne'
    have h5 : 2 * fr e x * pd (dP e) 0 (pd (dP e) 0 (fr e)) x = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_left (by simpa using h4)
  · refine pd_zero_of_line ((contDiff_pd' _ contDiff_fX 0).differentiable (by simp) x) fun s => ?_
    rw [h2 _ (by rw [hl]; exact hx), h2 x hx]

/-- The remaining two equations: `∂_ψ` of `eq_one` and `eq_two`, divided by `b`. -/
lemma eq_three (he : e ^ 2 = 1) (x : Pt 4) :
    fX e x * pd (dP e) 0 (pd (dP e) 0 (fr e)) x + fr e x * pd (dP e) 0 (pd (dP e) 0 (fX e)) x
        + pd (dP e) 0 (fr e) x * pd (dP e) 0 (fX e) x = pd (dP e) 1 (fb e) x ∧
      fX e x * pd (dP e) 0 (fr e) x ^ 2 + 2 * fr e x * pd (dP e) 0 (fr e) x * pd (dP e) 0 (fX e) x
        = 2 * pd (dP e) 1 (fb e) x * fr e x + fb e x ^ 2 * fX e x + (-(fb e x ^ 2) - 2 * fa e x * pd (dP e) 1 (fb e) x) := by
  rcases le_or_gt (fp e x) 0 with hx | hx
  · obtain ⟨h1, h2, h3, h4, h5⟩ := eq_neg he hx
    rw [h1, h2, h3, h4, h5]
    constructor <;> ring
  have hb : fb e x ≠ 0 := neg_ne_zero.2 (dal_pos hx).ne'
  have H := dustFun he
  have dr : ∀ y, DifferentiableAt ℝ (fr e) y := contDiff_fr.differentiable (by simp)
  have db : ∀ y, DifferentiableAt ℝ (fb e) y := contDiff_fb.differentiable (by simp)
  have da : ∀ y, DifferentiableAt ℝ (fa e) y := contDiff_fa.differentiable (by simp)
  have dX : ∀ y, DifferentiableAt ℝ (fX e) y := contDiff_fX.differentiable (by simp)
  have sr0 : ContDiff ℝ ∞ (pd (dP e) 0 (fr e)) := contDiff_pd' _ contDiff_fr 0
  have dr0 := sr0.differentiable (by simp) x
  have dr00 := (contDiff_pd' (dP e) sr0 0).differentiable (by simp) x
  have dX0 : ∀ y, DifferentiableAt ℝ (pd (dP e) 0 (fX e)) y := (contDiff_pd' _ contDiff_fX 0).differentiable (by simp)
  have r1 : pd (dP e) 1 (fr e) = fun y => fb e y * fX e y := funext H.r1
  have r10 : pd (dP e) 1 (pd (dP e) 0 (fr e)) = fun y => fb e y * pd (dP e) 0 (fX e) y := funext fun y => by
    rw [pd_comm' _ contDiff_fr, r1, pd_mul _ (db y) (dX y), H.b0]; ring
  have r100 : pd (dP e) 1 (pd (dP e) 0 (pd (dP e) 0 (fr e))) x = fb e x * pd (dP e) 0 (pd (dP e) 0 (fX e)) x := by
    rw [pd_comm' _ sr0, r10, pd_mul _ (db x) (dX0 x), H.b0]; ring
  have a1 : pd (dP e) 1 (fa e) x = fb e x := by rw [pd_fa he]; simp
  constructor
  · have h1 : (fun y => 2 * (fr e y * pd (dP e) 0 (pd (dP e) 0 (fr e)) y) + pd (dP e) 0 (fr e) y * pd (dP e) 0 (fr e) y)
        = fun y => fb e y * fb e y := funext fun y => by linear_combination eq_one he y
    have h2 := congrArg (fun F => pd (dP e) 1 F x) h1
    rw [pd_add _ (((dr x).fun_mul dr00).const_mul 2) (dr0.fun_mul dr0), pd_const_mul _ _ ((dr x).fun_mul dr00),
      pd_mul _ (dr x) dr00, pd_mul _ dr0 dr0, pd_mul _ (db x) (db x), r100, r10, r1] at h2
    refine mul_left_cancel₀ hb ?_
    linear_combination h2 / 2
  · have h1 : (fun y => fr e y * (pd (dP e) 0 (fr e) y * pd (dP e) 0 (fr e) y)) = fun y => fb e y * fb e y * (fr e y - fa e y) :=
      funext fun y => by linear_combination eq_two he y
    have h2 := congrArg (fun F => pd (dP e) 1 F x) h1
    rw [pd_mul _ (dr x) (dr0.fun_mul dr0), pd_mul _ dr0 dr0, pd_mul _ ((db x).fun_mul (db x)) ((dr x).fun_sub (da x)),
      pd_mul _ (db x) (db x), pd_sub _ (dr x) (da x), r10, r1, a1] at h2
    refine mul_left_cancel₀ hb ?_
    linear_combination h2

/-! ## 5. The dust metrics -/

lemma diagM_lorentzian {X r : ℝ} (hX : X ≠ 0) (hr : r ≠ 0) : IsLorentzian (diagM X r) := by
  refine ⟨Matrix.isSymm_diagonal _, Pi.single 0 1, ?_, fun v h1 h2 => ?_⟩
  · simp [ip_eq_sum, diagM, Fin.sum_univ_four]
  · have h0 : v 0 = 0 := by simpa [ip_eq_sum, diagM, Fin.sum_univ_four] using h1
    have h3 : ip (diagM X r) v v = (X * v 1) ^ 2 + (r * v 2) ^ 2 + (r * v 3) ^ 2 := by
      simp [ip_eq_sum, diagM, Fin.sum_univ_four, h0]; ring
    rw [h3]
    by_contra h4
    refine h2 (funext fun a => ?_)
    have k1 : (X * v 1) ^ 2 = 0 := by nlinarith [sq_nonneg (X * v 1), sq_nonneg (r * v 2), sq_nonneg (r * v 3)]
    have k2 : (r * v 2) ^ 2 = 0 := by nlinarith [sq_nonneg (X * v 1), sq_nonneg (r * v 2), sq_nonneg (r * v 3)]
    have k3 : (r * v 3) ^ 2 = 0 := by nlinarith [sq_nonneg (X * v 1), sq_nonneg (r * v 2), sq_nonneg (r * v 3)]
    have k1' : v 1 = 0 := by simpa [hX] using k1
    have k2' : v 2 = 0 := by simpa [hr] using k2
    have k3' : v 3 = 0 := by simpa [hr] using k3
    fin_cases a <;> assumption

/-- `Lᵀ D L` is Lorentzian when `D` is and `L` is invertible. -/
lemma lorentzian_conj {D L M : Mat4} (hD : IsLorentzian D) (h : L * M = 1) : IsLorentzian (Lᵀ * D * L) := by
  have h' : M * L = 1 := mul_eq_one_comm.1 h
  have hip : ∀ v w, ip (Lᵀ * D * L) v w = ip D (L *ᵥ v) (L *ᵥ w) := fun v w => by
    rw [ip, ip, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  obtain ⟨u, h1, h2⟩ := hD.exists_timelike
  have hu : L *ᵥ (M *ᵥ u) = u := by rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  refine ⟨?_, M *ᵥ u, by rw [hip, hu]; exact h1, fun v hv hv0 => ?_⟩
  · unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD.symm, Matrix.mul_assoc]
  · rw [hip] at hv ⊢
    rw [hu] at hv
    refine h2 _ hv fun h3 => hv0 ?_
    have := congrArg (M *ᵥ ·) h3
    simpa [Matrix.mulVec_mulVec, h'] using this

lemma dustG_lorentzian (he : e ^ 2 = 1) (x : Pt 4) (hX : str (x 0) (e * x 1) ≠ 0) : IsLorentzian (dustG e x) := by
  rw [dustG_eq_conj he]
  exact lorentzian_conj (diagM_lorentzian hX (rad_pos _ _).ne') (dL_mul_dM he)

lemma dustU_unit (he : e ^ 2 = 1) (x : Pt 4) : ip (dustG e x) (dustU e) (dustU e) = -1 := by
  simp [ip_eq_sum, dustG, blk, dustU, Fin.sum_univ_four]
  linear_combination (16 / 9 - 400 / 81 * kap (x 0) (e * x 1)) * he

lemma dyad_conj (A : Mat4) (v : Vec4) : A * dyad v * Aᵀ = dyad (A *ᵥ v) := by
  ext a c
  rw [mul3_apply]
  simp only [dyad_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The dust metrics solve Einstein's equations.** -/
theorem einstein_dustG (he : e ^ 2 = 1) (x : Pt 4) (hX : str (x 0) (e * x 1) ≠ 0) :
    einstein std (dustG e) x = (8 * Real.pi * dustRho (x 0) (e * x 1)) • dyad (dustU e) := by
  have hX' : fX e x ≠ 0 := hX
  have hr : fr e x ≠ 0 := (rad_pos _ _).ne'
  have hdet : (diagG (fX e) (fr e) x).det ≠ 0 := by
    rw [diagG, diagM_det]; exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ hX') (pow_ne_zero _ hr))
  have hD : ContDiffAt ℝ 2 (diagG (fX e) (fr e)) x :=
    ((contDiff_diagG contDiff_fX contDiff_fr).of_le (by simp)).contDiffAt
  have hμ : (8 * Real.pi * dustRho (x 0) (e * x 1)) * fr e x ^ 2 * fX e x
      = -(fb e x ^ 2) - 2 * fa e x * pd (dP e) 1 (fb e) x := by
    have h1 : 8 * Real.pi * dustRho (x 0) (e * x 1) * fr e x ^ 2 * fX e x = 8 * Real.pi * mas (fp e x) := by
      have : dustRho (x 0) (e * x 1) = mas (fp e x) / (fr e x ^ 2 * fX e x) := rfl
      rw [this]; field_simp
    rw [h1, pd_fb he]
    have := Real.pi_pos.ne'
    simp only [mas, fb, fa]
    simp
    field_simp
    ring
  have h3 := eq_three he x
  have key := einstein_diag (dustFun he) hX' hr (μ := 8 * Real.pi * dustRho (x 0) (e * x 1)) (eq_one he x) h3.1
    (by rw [hμ]; exact h3.2)
  have hu : ∀ c : ℝ, dM e * (c • dyad (Pi.single 0 1 : Vec4)) * (dM e)ᵀ = c • dyad (dustU e) := fun c => by
    have h1 : dM e *ᵥ (Pi.single 0 1 : Vec4) = dustU e := by
      funext a
      fin_cases a <;> simp [dM, dustU]
    rw [Matrix.mul_smul, Matrix.smul_mul, dyad_conj, h1]
  rw [dustG_eq_conj he, einstein_linear (std_eq_dP he) (dL_mul_dM he) hD hdet, key, hu]

end Dust
open Dust

/-- **Package 1 (Dust) is proved**, without hypotheses. -/
theorem dustStatement : DustStatement := by
  refine ⟨contDiff_dY, contDiff_dW, dY_zero, contDiff_str, contDiff_rad, contDiff_mas, fun t S h => flat_of_nonpos h,
    fun e he x hX _ => ?_⟩
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  exact ⟨dustG_lorentzian he2 x hX.ne', dustU_unit he2 x, einstein_dustG he2 x hX.ne'⟩

end Data
end Flexibility
