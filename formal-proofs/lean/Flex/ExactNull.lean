import Flex.ExactStatement

/-!
# Package 1: null geometry

`nullAlgebra`, `kerrSchild`, `gaugeFix_ok`, together `nullGeometry : NullGeometry`.

Proof of `kerrSchild`. For `g' = g + f dx¹dx¹` the difference of the Christoffel symbols is
`C^a_{bc} = δ^a_0 X_{bc} + V^a δ_{b1} δ_{c1}` (`chr_kg`). Hence `R'_{bc} - R_{bc}` is linear in `∂_0 X, X, V` up to terms that vanish
in the contraction (`ric_kg`), and `g^{bc}(R'_{bc} - R_{bc}) = ∂_0 u + L u` with `u = g^{bc} X_{bc} = ∂_0 f + L f`,
`L = ½ g^{bc} ∂_0 g_{bc} = ∂_0 ln √|g|`. So `√|g| (R' - R) = ∂_0² (√|g| f) - R_00 √|g| f`.
-/

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Exact
-- lemmas of package 1; the result `nullGeometry` is in `Flexibility.Exact`
namespace P1

/-! ## 1. Algebra -/

/-- `δ_{a0}` and `δ_{a1}`. -/
def e0 (a : Fin 4) : ℝ := if a = 0 then 1 else 0
def e1 (a : Fin 4) : ℝ := if a = 1 then 1 else 0

@[simp] lemma e0_0 : e0 0 = 1 := rfl
@[simp] lemma e0_1 : e0 1 = 0 := by simp [e0]
@[simp] lemma e0_2 : e0 2 = 0 := by simp [e0]
@[simp] lemma e0_3 : e0 3 = 0 := by simp [e0]
@[simp] lemma e1_0 : e1 0 = 0 := by simp [e1]
@[simp] lemma e1_1 : e1 1 = 1 := rfl
@[simp] lemma e1_2 : e1 2 = 0 := by simp [e1]
@[simp] lemma e1_3 : e1 3 = 0 := by simp [e1]

lemma dyad_e0 (a b : Fin 4) : dyad (Pi.single 0 1 : Vec4) a b = e0 a * e0 b := by
  simp [e0, Pi.single_apply]
lemma dyad_e1 (a b : Fin 4) : dyad (Pi.single 1 1 : Vec4) a b = e1 a * e1 b := by
  simp [e1, Pi.single_apply]

lemma addE_apply (f : ℝ) (g : Mat4) (a b : Fin 4) : addE f g a b = g a b + f * (e1 a * e1 b) := by
  rw [addE, Matrix.add_apply, Matrix.smul_apply, dyad_e1, smul_eq_mul]

lemma nullG_row {g : Mat4} (h : NullG g) (a : Fin 4) : g 0 a = -e1 a := by
  rw [h a, e1]; split_ifs <;> simp

lemma nullG_col {g : Mat4} (hs : g.IsSymm) (h : NullG g) (a : Fin 4) : g a 0 = -e1 a := by
  rw [hs.apply 0 a, nullG_row h]

/-- `det g = -(g_{22} g_{33} - g_{23}²)`. -/
lemma null_det {g : Mat4} (hs : g.IsSymm) (h : NullG g) : g.det = -(g 2 2 * g 3 3 - g 2 3 ^ 2) := by
  have r := nullG_row h
  have c := nullG_col hs h
  have h32 : g 3 2 = g 2 3 := hs.apply 2 3
  have a0 : Fin.succAbove (1 : Fin 4) 0 = 0 := by decide
  have a1 : Fin.succAbove (1 : Fin 4) 1 = 2 := by decide
  have a2 : Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
  have b0 : Fin.succ (0 : Fin 3) = 1 := by decide
  have b1 : Fin.succ (1 : Fin 3) = 2 := by decide
  have b2 : Fin.succ (2 : Fin 3) = 3 := by decide
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [r, e1_0, e1_1, e1_2, e1_3, Matrix.det_fin_three, Matrix.submatrix_apply, a0, a1, a2, b0, b1, b2, c]
  simp
  rw [h32]; ring

/-- The quadratic form in null coordinates. -/
lemma null_ip {g : Mat4} (hs : g.IsSymm) (h : NullG g) (v w : Vec4) : ip g v w =
    -(v 0 * w 1) - v 1 * w 0 + g 1 1 * (v 1 * w 1) + g 1 2 * (v 1 * w 2 + v 2 * w 1) + g 1 3 * (v 1 * w 3 + v 3 * w 1)
      + g 2 2 * (v 2 * w 2) + g 2 3 * (v 2 * w 3 + v 3 * w 2) + g 3 3 * (v 3 * w 3) := by
  rw [ip_eq_sum]
  simp only [Fin.sum_univ_four, nullG_row h, nullG_col hs h, e1_0, e1_1, e1_2, e1_3, hs.apply 2 3, hs.apply 1 2, hs.apply 1 3]
  ring

/-- **Signature in null coordinates:** Lorentzian if and only if the block `(2,3)` is positive definite. -/
theorem null_lorentzian_iff {g : Mat4} (hs : g.IsSymm) (h : NullG g) :
    IsLorentzian g ↔ ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → 0 < g 2 2 * a ^ 2 + 2 * g 2 3 * (a * b) + g 3 3 * b ^ 2 := by
  constructor
  · intro hL a b hab
    obtain ⟨J, hJ, hJp⟩ := hL.exists_timelike
    set k : Vec4 := ![1, 0, 0, 0] with hk
    set v : Vec4 := ![0, 0, a, b] with hv
    have hkk : ip g k k = 0 := by rw [null_ip hs h]; simp [hk]
    have hJk : ip g J k ≠ 0 := fun h0 => by
      have := hL.pos_of_orthogonal hJ h0 (fun h1 => by simpa [hk] using congrFun h1 0)
      rw [hkk] at this; exact lt_irrefl _ this
    set s : ℝ := -(ip g J v) / ip g J k with hs'
    have h1 : ip g J (v + s • k) = 0 := by
      rw [ip_add_right, ip_smul_right, hs']; field_simp; ring
    have h2 : v + s • k ≠ 0 := fun h0 => by
      rcases hab with h3 | h3
      · exact h3 (by simpa [hv, hk] using congrFun h0 2)
      · exact h3 (by simpa [hv, hk] using congrFun h0 3)
    have h3 := hL.pos_of_orthogonal hJ h1 h2
    have h4 : ip g (v + s • k) (v + s • k) = g 2 2 * a ^ 2 + 2 * g 2 3 * (a * b) + g 3 3 * b ^ 2 := by
      rw [null_ip hs h]; simp [hv, hk]; ring
    rwa [h4] at h3
  · intro hB
    set α : ℝ := (g 1 1 + 1) / 2 with hα
    refine ⟨hs, ![α, 1, 0, 0], ?_, fun v h1 h2 => ?_⟩
    · rw [null_ip hs h]; simp [hα]; linarith
    · rw [null_ip hs h] at h1
      have h3 : v 0 = (g 1 1 - α) * v 1 + g 1 2 * v 2 + g 1 3 * v 3 := by
        simp at h1; linarith
      have h4 : ip g v v = v 1 ^ 2 + (g 2 2 * v 2 ^ 2 + 2 * g 2 3 * (v 2 * v 3) + g 3 3 * v 3 ^ 2) := by
        rw [null_ip hs h, h3, hα]; ring
      rw [h4]
      by_cases h5 : v 2 ≠ 0 ∨ v 3 ≠ 0
      · have := hB _ _ h5
        positivity
      · push Not at h5
        have h6 : v 1 ≠ 0 := fun h6 => h2 (funext fun a => by
          have h7 : v 0 = 0 := by rw [h3, h6, h5.1, h5.2]; ring
          fin_cases a
          exacts [h7, h6, h5.1, h5.2])
        rw [h5.1, h5.2]
        have := sq_pos_of_ne_zero h6
        nlinarith

lemma addE_null {g : Mat4} (h : NullG g) (f : ℝ) : NullG (addE f g) := fun a => by
  rw [addE_apply, e1_0, h a]; ring

lemma addE_symm {g : Mat4} (hs : g.IsSymm) (f : ℝ) : (addE f g).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, addE_apply, addE_apply, hs.apply a b]; ring

lemma addE_det {g : Mat4} (hs : g.IsSymm) (h : NullG g) (f : ℝ) : (addE f g).det = g.det := by
  rw [null_det hs h, null_det (addE_symm hs f) (addE_null h f)]
  simp [addE_apply]

lemma addE_lorentzian {g : Mat4} (hL : IsLorentzian g) (h : NullG g) (f : ℝ) : IsLorentzian (addE f g) := by
  have h1 := (null_lorentzian_iff hL.symm h).1 hL
  refine (null_lorentzian_iff (addE_symm hL.symm f) (addE_null h f)).2 fun a b hab => ?_
  simpa [addE_apply] using h1 a b hab

/-- `g^{a1} = -δ^a_0`. -/
lemma null_inv_col {g : Mat4} (hs : g.IsSymm) (h : NullG g) (hd : IsUnit g.det) (a : Fin 4) : g⁻¹ a 1 = -e0 a := by
  have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul g hd) a) 0
  rw [Matrix.mul_apply] at h1
  simp only [Fin.sum_univ_four, nullG_col hs h, e1_0, e1_1, e1_2, e1_3] at h1
  have h2 : (1 : Mat4) a 0 = e0 a := by rw [Matrix.one_apply, e0]
  rw [h2] at h1; linarith

lemma null_inv_row {g : Mat4} (hs : g.IsSymm) (h : NullG g) (hd : IsUnit g.det) (a : Fin 4) : g⁻¹ 1 a = -e0 a := by
  rw [(inv_isSymm hs).apply a 1, null_inv_col hs h hd]

lemma addE_inv {g : Mat4} (hs : g.IsSymm) (h : NullG g) (hd : IsUnit g.det) (f : ℝ) :
    (addE f g)⁻¹ = g⁻¹ - f • dyad (Pi.single 0 1) := by
  refine Matrix.inv_eq_right_inv ?_
  ext a b
  have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv g hd) a) b
  rw [Matrix.mul_apply] at h1
  rw [Matrix.mul_apply, ← h1]
  simp only [Fin.sum_univ_four, addE_apply, Matrix.sub_apply, Matrix.smul_apply, dyad_e0, smul_eq_mul, e0_0, e0_1,
    e0_2, e0_3, e1_0, e1_1, e1_2, e1_3, nullG_col hs h, null_inv_row hs h hd]
  ring

/-- **P1a.** -/
theorem nullAlgebra : NullAlgebra := fun _ f hs h =>
  ⟨addE_null h f, addE_symm hs f, addE_det hs h f, fun hL => ⟨addE_lorentzian hL h f, addE_inv hs h hL.isUnit_det f⟩⟩

/-! ## 2. The gauge -/

/-- **P1c.** -/
theorem gaugeFix_ok : GaugeFix := by
  intro k h hk hs
  have hk2 : k 0 ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hdef : ∀ a b, gaugeFix k h a b = h a b - (k a * h 0 b + h 0 a * k b) / k 0 + h 0 0 * (k a * k b) / k 0 ^ 2 :=
    fun _ _ => rfl
  refine ⟨?_, fun a => ?_, fun g hg => ?_, fun B hB hk1 a b => ?_⟩
  · ext a b
    rw [Matrix.transpose_apply, hdef, hdef, hs.apply a b]; ring
  · rw [hdef]; field_simp; ring
  · set ξ : Vec4 := fun a => -(h 0 a) / k 0 + h 0 0 * k a / (2 * k 0 ^ 2) with hξ
    have h1 : ∀ a b, gaugeFix k h a b = h a b + (k a * ξ b + ξ a * k b) := fun a b => by
      rw [hdef, hξ]; field_simp; ring
    have hG : ∀ a b, g⁻¹ a b = g⁻¹ b a := fun a b => (inv_isSymm hg).apply b a
    set v : Vec4 := g⁻¹ *ᵥ k with hv
    set q : ℝ := ∑ c, v c * ξ c with hq
    have e2 : ip g⁻¹ k k = ∑ c, v c * k c := by
      rw [ip, dotProduct]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    have e1 : ∀ b, ∑ c, v c * gaugeFix k h b c = ∑ c, v c * h b c + (k b * q + ξ b * ip g⁻¹ k k) := fun b => by
      rw [e2, hq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by rw [h1]; ring
    have e4 : ∀ c, ∑ d, g⁻¹ c d * k d = v c := fun c => rfl
    have e3 : ∑ c, ∑ d, g⁻¹ c d * gaugeFix k h c d = ∑ c, ∑ d, g⁻¹ c d * h c d + 2 * q := by
      have h2 : ∑ c, ∑ d, g⁻¹ c d * (ξ c * k d) = q := by
        rw [hq]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← e4 c, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
      have h3 : ∑ c, ∑ d, g⁻¹ c d * (k c * ξ d) = q := by
        rw [Finset.sum_comm, ← h2]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [hG d c]; ring
      rw [two_mul]
      nth_rewrite 1 [← h3]
      rw [← h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by rw [h1]; ring
    ext a b
    unfold ricSymbol
    rw [← hv, e1, e1, e3, h1]; ring
  · have hk0 : ∀ c, |k c| ≤ 1 := fun c => (norm_le_pi_norm k c).trans hk1
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
    have hp : 0 < |k 0| := abs_pos.2 hk
    set t : ℝ := |k 0|⁻¹ with ht
    have ht1 : 1 ≤ t := (one_le_inv₀ hp).2 (hk0 0)
    have h1 : 4 * B / k 0 ^ 2 = 4 * B * t ^ 2 := by rw [ht, ← sq_abs (k 0), inv_pow]; rfl
    have h2 : |(k a * h 0 b + h 0 a * k b) / k 0| ≤ 2 * B * t := by
      rw [abs_div, div_eq_mul_inv, ← ht]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [mul_le_mul (hk0 a) (hB 0 b) (abs_nonneg _) zero_le_one, mul_le_mul (hB 0 a) (hk0 b) (abs_nonneg _) hB0]
    have h3 : |h 0 0 * (k a * k b) / k 0 ^ 2| ≤ B * t ^ 2 := by
      rw [abs_div, abs_pow, div_eq_mul_inv, ← inv_pow, ← ht]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [abs_mul, abs_mul]
      have h4 : |k a| * |k b| ≤ 1 := by
        simpa using mul_le_mul (hk0 a) (hk0 b) (abs_nonneg _) zero_le_one
      simpa using mul_le_mul (hB 0 0) h4 (by positivity) hB0
    rw [h1, hdef]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (hB a b) h2)) h3).trans ?_)
    nlinarith [mul_nonneg hB0 (sub_nonneg.2 ht1), mul_nonneg (mul_nonneg hB0 (sub_nonneg.2 ht1)) (by linarith : (0:ℝ) ≤ t)]

/-! ## 3. The difference of the Christoffel symbols -/

/-- `g + f dx¹dx¹` for a function `f`. -/
def kg (f : Pt 4 → ℝ) (g : Pt 4 → Mat4) (y : Pt 4) : Mat4 := addE (f y) (g y)

/-- `X_{bc} = -½(∂_b f δ_{c1} + ∂_c f δ_{b1}) + ½ f ∂_0 g_{bc} + ½ f ∂_0 f δ_{b1} δ_{c1}`. -/
def kX (f : Pt 4 → ℝ) (g : Pt 4 → Mat4) (b c : Fin 4) (y : Pt 4) : ℝ :=
  -(1 / 2) * (pd std b f y * e1 c + pd std c f y * e1 b) + 1 / 2 * f y * pd std 0 (fun z => g z b c) y
    + 1 / 2 * f y * pd std 0 f y * (e1 b * e1 c)

/-- `V^a = -½ g^{ad} ∂_d f`. -/
def kV (f : Pt 4 → ℝ) (g : Pt 4 → Mat4) (a : Fin 4) (y : Pt 4) : ℝ :=
  -(1 / 2) * ∑ d, (g y)⁻¹ a d * pd std d f y

/-- The difference of the Christoffel symbols. -/
def kC (f : Pt 4 → ℝ) (g : Pt 4 → Mat4) (a b c : Fin 4) (y : Pt 4) : ℝ :=
  e0 a * kX f g b c y + kV f g a y * (e1 b * e1 c)

/-- The hypotheses of this section. -/
structure NullData (Ω : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Pt 4 → ℝ) : Prop where
  isOpen : IsOpen Ω
  smooth_g : ContDiffOn ℝ ∞ g Ω
  smooth_f : ContDiffOn ℝ ∞ f Ω
  lor : ∀ x ∈ Ω, IsLorentzian (g x)
  null : ∀ x ∈ Ω, NullG (g x)

/-- `∂_a` of a function that is constant on a neighbourhood. -/
lemma pd_of_const {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) {F : Pt 4 → ℝ} {c : ℝ} (h : ∀ y ∈ Ω, F y = c) {x : Pt 4}
    (hx : x ∈ Ω) (a : Fin 4) : pd std a F x = 0 := by
  rw [pd_congr std (G := fun _ => c) (Filter.eventually_of_mem (hΩ.mem_nhds hx) h), pd_const]

lemma diffAt {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) {F : Pt 4 → ℝ} (h : ContDiffOn ℝ ∞ F Ω) {x : Pt 4} (hx : x ∈ Ω) :
    DifferentiableAt ℝ F x := (h.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)

namespace NullData
variable {Ω : Set (Pt 4)} {g : Pt 4 → Mat4} {f : Pt 4 → ℝ} (H : NullData Ω g f)
include H

lemma det_ne {x : Pt 4} (hx : x ∈ Ω) : (g x).det ≠ 0 := (H.lor x hx).isUnit_det.ne_zero

lemma smooth_e (b c : Fin 4) : ContDiffOn ℝ ∞ (fun y => g y b c) Ω := contDiffOn_entry H.smooth_g b c

lemma smooth_inv (b c : Fin 4) : ContDiffOn ℝ ∞ (fun y => (g y)⁻¹ b c) Ω :=
  contDiffOn_entry (contDiffOn_inv H.smooth_g fun _ hx => H.det_ne hx) b c

lemma smooth_X (b c : Fin 4) : ContDiffOn ℝ ∞ (kX f g b c) Ω := by
  have h1 := fun a => contDiffOn_pd std H.isOpen H.smooth_f a
  have h2 := contDiffOn_pd std H.isOpen (H.smooth_e b c) 0
  exact ((contDiffOn_const.mul (((h1 b).mul contDiffOn_const).add ((h1 c).mul contDiffOn_const))).add
    ((contDiffOn_const.mul H.smooth_f).mul h2)).add (((contDiffOn_const.mul H.smooth_f).mul (h1 0)).mul contDiffOn_const)

lemma smooth_V (a : Fin 4) : ContDiffOn ℝ ∞ (kV f g a) Ω :=
  contDiffOn_const.mul (ContDiffOn.sum fun d _ => (H.smooth_inv a d).mul (contDiffOn_pd std H.isOpen H.smooth_f d))

lemma smooth_chr (a b c : Fin 4) : ContDiffOn ℝ ∞ (fun y => christoffel std g y a b c) Ω :=
  B6_christoffel std H.smooth_g (fun _ hx => H.det_ne hx) (fun e a b => contDiffOn_pd std H.isOpen (H.smooth_e a b) e) a b c

lemma pd_row {x : Pt 4} (hx : x ∈ Ω) (d b : Fin 4) : pd std d (fun y => g y 0 b) x = 0 :=
  pd_of_const H.isOpen (fun y hy => nullG_row (H.null y hy) b) hx d

lemma pd_col {x : Pt 4} (hx : x ∈ Ω) (d b : Fin 4) : pd std d (fun y => g y b 0) x = 0 :=
  pd_of_const H.isOpen (fun y hy => nullG_col (H.lor y hy).symm (H.null y hy) b) hx d

lemma pd_symm {x : Pt 4} (hx : x ∈ Ω) (d b c : Fin 4) :
    pd std d (fun y => g y b c) x = pd std d (fun y => g y c b) x :=
  pd_congr std (Filter.eventually_of_mem (H.isOpen.mem_nhds hx) fun y hy => (H.lor y hy).symm.apply c b)

lemma pd_kg {x : Pt 4} (hx : x ∈ Ω) (d b c : Fin 4) : pd std d (fun y => kg f g y b c) x
    = pd std d (fun y => g y b c) x + pd std d f x * (e1 b * e1 c) := by
  have h1 : (fun y => kg f g y b c) = fun y => g y b c + (e1 b * e1 c) * f y := funext fun y => by
    rw [kg, addE_apply]; ring
  have h2 := diffAt H.isOpen H.smooth_f hx
  rw [h1, pd_add std (diffAt H.isOpen (H.smooth_e b c) hx) (h2.const_mul _), pd_const_mul std _ h2]
  ring

/-- **`Γ' = Γ + C`.** -/
theorem chr_kg {x : Pt 4} (hx : x ∈ Ω) (a b c : Fin 4) :
    christoffel std (kg f g) x a b c = christoffel std g x a b c + kC f g a b c x := by
  have hL := H.lor x hx
  have hN := H.null x hx
  have h1 : ∀ d, (kg f g x)⁻¹ a d = (g x)⁻¹ a d - f x * (e0 a * e0 d) := fun d => by
    rw [kg, addE_inv hL.symm hN hL.isUnit_det, Matrix.sub_apply, Matrix.smul_apply, dyad_e0, smul_eq_mul]
  unfold christoffel kC kX kV
  simp only [h1, H.pd_kg hx, Fin.sum_univ_four, H.pd_row hx, null_inv_col hL.symm hN hL.isUnit_det,
    e0_0, e0_1, e0_2, e0_3, e1_0, e1_1, e1_2, e1_3]
  ring

/-! ## 4. The Ricci tensor -/

lemma X_symm {x : Pt 4} (hx : x ∈ Ω) (b c : Fin 4) : kX f g b c x = kX f g c b x := by
  unfold kX; rw [H.pd_symm hx 0 b c]; ring

lemma V_one {x : Pt 4} (hx : x ∈ Ω) : kV f g 1 x = 1 / 2 * pd std 0 f x := by
  have hL := H.lor x hx
  unfold kV
  simp only [null_inv_row hL.symm (H.null x hx) hL.isUnit_det, Fin.sum_univ_four, e0_0, e0_1, e0_2, e0_3]
  ring

lemma X_row {x : Pt 4} (hx : x ∈ Ω) (d : Fin 4) : kX f g 0 d x = -(kV f g 1 x * e1 d) := by
  rw [H.V_one hx]; unfold kX; rw [H.pd_row hx, e1_0]; ring

lemma smooth_C (a b c : Fin 4) : ContDiffOn ℝ ∞ (kC f g a b c) Ω :=
  (contDiffOn_const.mul (H.smooth_X b c)).add ((H.smooth_V a).mul contDiffOn_const)

omit H in
/-- The quadratic part of the change of the Ricci tensor, algebra only. -/
lemma alg_ric (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (X : Fin 4 → Fin 4 → ℝ) (V : Vec4)
    (h0 : ∀ d, X 0 d = -(V 1 * e1 d)) (b c : Fin 4) :
    ∑ a, ∑ d, ((Γ a a d + (e0 a * X a d + V a * (e1 a * e1 d))) * (Γ d b c + (e0 d * X b c + V d * (e1 b * e1 c)))
        - (Γ a c d + (e0 a * X c d + V a * (e1 c * e1 d))) * (Γ d b a + (e0 d * X b a + V d * (e1 b * e1 a))))
      = ∑ a, ∑ d, (Γ a a d * Γ d b c - Γ a c d * Γ d b a)
        + ((∑ a, Γ a a 0) * X b c + (∑ d, (∑ a, Γ a a d) * V d) * (e1 b * e1 c)
          - (∑ d, X c d * Γ d b 0 + e1 c * ∑ a, V a * Γ 1 b a)
          - (∑ a, Γ a c 0 * X b a + e1 b * ∑ d, Γ 1 c d * V d)
          - (X c 0 * X b 0 + V 1 * V 1 * (e1 c * e1 b))) := by
  simp only [Fin.sum_univ_four, e0_0, e0_1, e0_2, e0_3, e1_0, e1_1, e1_2, e1_3, h0]
  ring

/-- **The change of the Ricci tensor.** -/
theorem ric_kg {x : Pt 4} (hx : x ∈ Ω) (b c : Fin 4) :
    ricci std (kg f g) x b c = ricci std g x b c + (pd std 0 (kX f g b c) x
      + (∑ a, pd std a (kV f g a) x) * (e1 b * e1 c)
      + ((∑ a, christoffel std g x a a 0) * kX f g b c x
          + (∑ d, (∑ a, christoffel std g x a a d) * kV f g d x) * (e1 b * e1 c)
          - (∑ d, kX f g c d x * christoffel std g x d b 0 + e1 c * ∑ a, kV f g a x * christoffel std g x 1 b a)
          - (∑ a, christoffel std g x a c 0 * kX f g b a x + e1 b * ∑ d, christoffel std g x 1 c d * kV f g d x)
          - (kX f g c 0 x * kX f g b 0 x + kV f g 1 x * kV f g 1 x * (e1 c * e1 b)))) := by
  have hn := H.isOpen.mem_nhds hx
  have h1 : ∀ e a b c, pd std e (fun y => christoffel std (kg f g) y a b c) x
      = pd std e (fun y => christoffel std g y a b c) x + pd std e (kC f g a b c) x := fun e a b c => by
    rw [← pd_add std (diffAt H.isOpen (H.smooth_chr a b c) hx) (diffAt H.isOpen (H.smooth_C a b c) hx)]
    exact pd_congr std (Filter.eventually_of_mem hn fun y hy => H.chr_kg hy a b c)
  have h2 : ∑ a, pd std c (kC f g a b a) x = 0 := by
    rw [← pd_sum std _ fun a _ => diffAt H.isOpen (H.smooth_C a b a) hx]
    refine pd_of_const H.isOpen (c := 0) (fun y hy => ?_) hx c
    simp only [kC, Fin.sum_univ_four, e0_0, e0_1, e0_2, e0_3, e1_0, e1_1, e1_2, e1_3, H.X_symm hy b 0, H.X_row hy]
    ring
  have h3 : ∑ a, pd std a (kC f g a b c) x = pd std 0 (kX f g b c) x + (∑ a, pd std a (kV f g a) x) * (e1 b * e1 c) := by
    have h4 : ∀ a, pd std a (kC f g a b c) x = e0 a * pd std a (kX f g b c) x + pd std a (kV f g a) x * (e1 b * e1 c) :=
      fun a => by
        have h5 := diffAt H.isOpen (H.smooth_X b c) hx
        have h6 := diffAt H.isOpen (H.smooth_V a) hx
        have h7 : kC f g a b c = fun y => e0 a * kX f g b c y + (e1 b * e1 c) * kV f g a y := funext fun y => by
          rw [kC]; ring
        rw [h7, pd_add std (h5.const_mul _) (h6.const_mul _), pd_const_mul std _ h5, pd_const_mul std _ h6]; ring
    simp only [h4, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp [Fin.sum_univ_four]
  have h8 := alg_ric (christoffel std g x) (fun b c => kX f g b c x) (fun a => kV f g a x) (H.X_row hx) b c
  unfold ricci
  simp only [h1, H.chr_kg hx, Finset.sum_add_distrib, h2, h3]
  unfold kC
  rw [h8]; ring

/-! ## 5. The contraction -/

/-- `L = ½ g^{bc} ∂_0 g_{bc} = ∂_0 ln √|g|`. -/
def _root_.Flexibility.Exact.P1.kL (g : Pt 4 → Mat4) (y : Pt 4) : ℝ :=
  1 / 2 * ∑ b, ∑ c, (g y)⁻¹ b c * pd std 0 (fun z => g z b c) y

lemma chr_trace {x : Pt 4} (hx : x ∈ Ω) : ∑ a, christoffel std g x a a 0 = kL g x := by
  unfold christoffel kL
  rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  rw [H.pd_col hx, H.pd_symm hx 0 d a]
  have h : pd std d (fun y => g y a 0) x = 0 := H.pd_col hx d a
  rw [h]; ring

lemma chr_d0 {x : Pt 4} (hx : x ∈ Ω) (d b : Fin 4) : christoffel std g x d b 0
    = 1 / 2 * ∑ e, (g x)⁻¹ d e * pd std 0 (fun z => g z e b) x := by
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [H.pd_col hx, H.pd_col hx]; ring

lemma chr_one {x : Pt 4} (hx : x ∈ Ω) (a : Fin 4) :
    christoffel std g x 1 0 a = 0 ∧ christoffel std g x 1 a 0 = 0 := by
  have hL := H.lor x hx
  have h := null_inv_row hL.symm (H.null x hx) hL.isUnit_det
  constructor <;>
  · unfold christoffel
    simp only [h, Fin.sum_univ_four, e0_0, e0_1, e0_2, e0_3, H.pd_row hx, H.pd_col hx]; ring

/-- `R'_{00} = R_{00}`. -/
theorem ric00_kg {x : Pt 4} (hx : x ∈ Ω) : ricci std (kg f g) x 0 0 = ricci std g x 0 0 := by
  have h1 : pd std 0 (kX f g 0 0) x = 0 :=
    pd_of_const H.isOpen (c := 0) (fun y hy => by rw [H.X_row hy, e1_0]; ring) hx 0
  rw [H.ric_kg hx, h1]
  simp only [H.X_row hx, Fin.sum_univ_four, e1_0, e1_1, e1_2, e1_3, (H.chr_one hx 0).1]
  ring

omit H in
/-- The contraction, algebra only. `dG` stands for `∂_0 g^{bc}`, `Y` for `∂_0 X`. -/
lemma alg_contract (G dG X Y : Fin 4 → Fin 4 → ℝ) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (V : Vec4) (W L : ℝ)
    (hG : ∀ a b, G a b = G b a) (hX : ∀ a b, X a b = X b a) (hG1 : ∀ a, G a 1 = -e0 a)
    (hdG : ∀ a c, dG a c = -2 * ∑ b, Γ a b 0 * G b c) (hΓ : ∀ a, Γ 1 0 a = 0) (h0 : ∀ d, X 0 d = -(V 1 * e1 d)) :
    ∑ b, ∑ c, G b c * (Y b c + W * (e1 b * e1 c) + (L * X b c + (∑ d, (∑ a, Γ a a d) * V d) * (e1 b * e1 c)
          - (∑ d, X c d * Γ d b 0 + e1 c * ∑ a, V a * Γ 1 b a)
          - (∑ a, Γ a c 0 * X b a + e1 b * ∑ d, Γ 1 c d * V d)
          - (X c 0 * X b 0 + V 1 * V 1 * (e1 c * e1 b))))
      = ∑ b, ∑ c, (dG b c * X b c + G b c * Y b c) + L * ∑ b, ∑ c, G b c * X b c := by
  have hG1' : ∀ a, G 1 a = -e0 a := fun a => by rw [hG, hG1]
  have a1 : ∑ b, ∑ c, G b c * ∑ d, X c d * Γ d b 0 = -(1 / 2) * ∑ b, ∑ c, dG b c * X b c := by
    simp only [hdG]
    have : ∀ b c, G b c * ∑ d, X c d * Γ d b 0 = ∑ d, X d c * (Γ d b 0 * G b c) := fun b c => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by rw [hX c d]; ring
    simp only [this]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]; ring
  have a2 : ∑ b, ∑ c, G b c * ∑ a, Γ a c 0 * X b a = -(1 / 2) * ∑ b, ∑ c, dG b c * X b c := by
    rw [← a1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hG c b]
    congr 1; exact Finset.sum_congr rfl fun d _ => mul_comm _ _
  have a3 : ∀ K : ℝ, ∑ b, ∑ c, G b c * (K * (e1 b * e1 c)) = 0 := fun K => by
    simp [Fin.sum_univ_four, hG1]
  have a4 : ∀ A : Vec4, A 0 = 0 → ∑ b, ∑ c, G b c * (e1 c * A b) = 0 := fun A hA => by
    simp [Fin.sum_univ_four, hG1, hA]
  have a5 : ∀ A : Vec4, A 0 = 0 → ∑ b, ∑ c, G b c * (e1 b * A c) = 0 := fun A hA => by
    simp [Fin.sum_univ_four, hG1', hA]
  have b1 := a3 (W + ∑ d, (∑ a, Γ a a d) * V d - 2 * (V 1 * V 1))
  have b2 := a4 (fun b => ∑ a, V a * Γ 1 b a) (by simp [hΓ])
  have b3 := a5 (fun c => ∑ d, Γ 1 c d * V d) (by simp [hΓ])
  have b4 : ∀ b c, G b c * (Y b c + W * (e1 b * e1 c) + (L * X b c + (∑ d, (∑ a, Γ a a d) * V d) * (e1 b * e1 c)
          - (∑ d, X c d * Γ d b 0 + e1 c * ∑ a, V a * Γ 1 b a)
          - (∑ a, Γ a c 0 * X b a + e1 b * ∑ d, Γ 1 c d * V d)
          - (X c 0 * X b 0 + V 1 * V 1 * (e1 c * e1 b))))
      = G b c * Y b c + L * (G b c * X b c) + G b c * ((W + ∑ d, (∑ a, Γ a a d) * V d - 2 * (V 1 * V 1)) * (e1 b * e1 c))
        - G b c * (∑ d, X c d * Γ d b 0) - G b c * (∑ a, Γ a c 0 * X b a) - G b c * (e1 c * ∑ a, V a * Γ 1 b a)
        - G b c * (e1 b * ∑ d, Γ 1 c d * V d) := fun b c => by
    rw [hX c 0, hX b 0, h0, h0]; ring
  simp only [b4, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at b1 b2 b3 a1 a2 ⊢
  linarith

/-- `u = ∂_0 f + L f`. -/
def _root_.Flexibility.Exact.P1.kU (f : Pt 4 → ℝ) (g : Pt 4 → Mat4) (y : Pt 4) : ℝ := pd std 0 f y + kL g y * f y

lemma contract_X {x : Pt 4} (hx : x ∈ Ω) : ∑ b, ∑ c, (g x)⁻¹ b c * kX f g b c x = kU f g x := by
  have hL := H.lor x hx
  have h1 := null_inv_col hL.symm (H.null x hx) hL.isUnit_det
  have h2 := null_inv_row hL.symm (H.null x hx) hL.isUnit_det
  have h3 : ∀ b c, (g x)⁻¹ b c * kX f g b c x = -(1 / 2) * ((g x)⁻¹ b c * (pd std b f x * e1 c))
      + -(1 / 2) * ((g x)⁻¹ b c * (pd std c f x * e1 b)) + 1 / 2 * f x * ((g x)⁻¹ b c * pd std 0 (fun z => g z b c) x)
      + 1 / 2 * f x * pd std 0 f x * ((g x)⁻¹ b c * (e1 b * e1 c)) := fun b c => by unfold kX; ring
  simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h4 : ∑ b, ∑ c, (g x)⁻¹ b c * (pd std b f x * e1 c) = -pd std 0 f x := by simp [Fin.sum_univ_four, h1]
  have h5 : ∑ b, ∑ c, (g x)⁻¹ b c * (pd std c f x * e1 b) = -pd std 0 f x := by simp [Fin.sum_univ_four, h2]
  have h6 : ∑ b, ∑ c, (g x)⁻¹ b c * (e1 b * e1 c) = 0 := by simp [Fin.sum_univ_four, h1]
  rw [h4, h5, h6, kU, kL]; ring

/-- **`R' - R = ∂_0 u + L u - f R_{00}`.** -/
theorem scal_kg {x : Pt 4} (hx : x ∈ Ω) : scalarCurv std (kg f g) x
    = scalarCurv std g x + (pd std 0 (kU f g) x + kL g x * kU f g x) - f x * ricci std g x 0 0 := by
  have hL := H.lor x hx
  have hN := H.null x hx
  have hs := hL.symm
  have hd := H.det_ne hx
  have hgx : DifferentiableAt ℝ g x := (H.smooth_g.contDiffAt (H.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have h1 : ∀ b c, (kg f g x)⁻¹ b c = (g x)⁻¹ b c - f x * (e0 b * e0 c) := fun b c => by
    rw [kg, addE_inv hs hN hL.isUnit_det, Matrix.sub_apply, Matrix.smul_apply, dyad_e0, smul_eq_mul]
  have h2 : ∑ b, ∑ c, f x * (e0 b * e0 c) * ricci std (kg f g) x b c = f x * ricci std g x 0 0 := by
    simp [Fin.sum_univ_four, H.ric00_kg hx]
  have h3 := alg_contract (fun b c => (g x)⁻¹ b c) (fun b c => pd std 0 (fun y => (g y)⁻¹ b c) x)
    (fun b c => kX f g b c x) (fun b c => pd std 0 (kX f g b c) x) (christoffel std g x) (fun a => kV f g a x)
    (∑ a, pd std a (kV f g a) x) (kL g x) (fun a b => (inv_isSymm hs).apply b a) (H.X_symm hx)
    (null_inv_col hs hN hL.isUnit_det) (fun a c => by
      rw [(pd_inv std hgx hd 0 a c).2]
      simp only [H.chr_d0 hx]
      rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring) (fun a => (H.chr_one hx a).1) (H.X_row hx)
  have h4 : pd std 0 (kU f g) x = ∑ b, ∑ c, (pd std 0 (fun y => (g y)⁻¹ b c) x * kX f g b c x
      + (g x)⁻¹ b c * pd std 0 (kX f g b c) x) := by
    have d1 := fun b c => diffAt H.isOpen (H.smooth_inv b c) hx
    have d2 := fun b c => diffAt H.isOpen (H.smooth_X b c) hx
    rw [pd_congr std (Filter.eventually_of_mem (H.isOpen.mem_nhds hx) fun y hy => (H.contract_X hy).symm),
      pd_sum std _ fun b _ => DifferentiableAt.fun_sum fun c _ => (d1 b c).fun_mul (d2 b c)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pd_sum std _ fun c _ => (d1 b c).fun_mul (d2 b c)]
    exact Finset.sum_congr rfl fun c _ => pd_mul std (d1 b c) (d2 b c)
  unfold scalarCurv
  simp only [h1, sub_mul, Finset.sum_sub_distrib]
  rw [h2]
  simp only [H.ric_kg hx, H.chr_trace hx, mul_add ((g x)⁻¹ _ _) (ricci std g x _ _), Finset.sum_add_distrib]
  simp only [Finset.sum_add_distrib] at h3 h4
  rw [h4, ← H.contract_X hx, h3]

/-! ## 6. The density -/

/-- `∂_0 √|g| = L √|g|`. -/
lemma pd_sqrt {x : Pt 4} (hx : x ∈ Ω) : pd std 0 (fun y => √|(g y).det|) x = kL g x * √|(g x).det| := by
  have hL := H.lor x hx
  have hN := H.null x hx
  have hd := H.det_ne hx
  have hS : 0 < √|(g x).det| := Real.sqrt_pos.2 (abs_pos.2 hd)
  have d := fun b c => diffAt H.isOpen (H.smooth_e b c) hx
  have dS : DifferentiableAt ℝ (fun y => √|(g y).det|) x :=
    diffAt H.isOpen (contDiffOn_sqrtDet H.smooth_g fun _ hy => H.det_ne hy) hx
  -- `S² = g_{22} g_{33} - g_{23}²`
  have h1 : ∀ y ∈ Ω, √|(g y).det| * √|(g y).det| = g y 2 2 * g y 3 3 - g y 2 3 * g y 2 3 := fun y hy => by
    have hB := (null_lorentzian_iff (H.lor y hy).symm (H.null y hy)).1 (H.lor y hy)
    have h2 := hB 1 0 (Or.inl one_ne_zero)
    have h3 := hB (g y 2 3) (-(g y 2 2)) (Or.inr (neg_ne_zero.2 (by nlinarith)))
    have h4 : 0 < g y 2 2 * g y 3 3 - g y 2 3 ^ 2 := by
      have h5 : 0 < g y 2 2 := by nlinarith
      have h6 : 0 < g y 2 2 * (g y 2 2 * g y 3 3 - g y 2 3 ^ 2) := by nlinarith
      exact (mul_pos_iff_of_pos_left h5).1 h6
    rw [Real.mul_self_sqrt (abs_nonneg _), null_det (H.lor y hy).symm (H.null y hy), abs_neg, abs_of_pos h4]; ring
  have h2 : pd std 0 (fun y => √|(g y).det| * √|(g y).det|) x
      = pd std 0 (fun y => g y 2 2 * g y 3 3 - g y 2 3 * g y 2 3) x :=
    pd_congr std (Filter.eventually_of_mem (H.isOpen.mem_nhds hx) h1)
  rw [pd_mul std dS dS, pd_sub std ((d 2 2).fun_mul (d 3 3)) ((d 2 3).fun_mul (d 2 3)), pd_mul std (d 2 2) (d 3 3),
    pd_mul std (d 2 3) (d 2 3)] at h2
  -- the inverse of the block
  have h3 : ∀ a b, ∑ c, (g x)⁻¹ a c * g x c b = (1 : Mat4) a b := fun a b => by
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hL.isUnit_det]
  have h32 : g x 3 2 = g x 2 3 := hL.symm.apply 2 3
  have i1 := null_inv_col hL.symm hN hL.isUnit_det
  have i2 := null_inv_row hL.symm hN hL.isUnit_det
  have r := nullG_row hN
  have k1 := h3 2 2
  have k2 := h3 2 3
  have k3 := h3 3 2
  have k4 := h3 3 3
  simp only [Fin.sum_univ_four, r, i1, h32, e0_2, e0_3, e1_2, e1_3, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (2 : Fin 4) ≠ 3 by decide), Matrix.one_apply_ne (show (3 : Fin 4) ≠ 2 by decide)] at k1 k2 k3 k4
  have hLx : 2 * kL g x = (g x)⁻¹ 2 2 * pd std 0 (fun y => g y 2 2) x + (g x)⁻¹ 2 3 * pd std 0 (fun y => g y 2 3) x
      + (g x)⁻¹ 3 2 * pd std 0 (fun y => g y 2 3) x + (g x)⁻¹ 3 3 * pd std 0 (fun y => g y 3 3) x := by
    unfold kL
    simp only [Fin.sum_univ_four, H.pd_row hx, H.pd_col hx, i1, i2, e0_1, e0_2, e0_3, H.pd_symm hx 0 3 2]; ring
  have h4 := h1 x hx
  set S := √|(g x).det|
  set A := g x 2 2
  set B := g x 2 3
  set D := g x 3 3
  set p := pd std 0 (fun y => g y 2 2) x
  set q := pd std 0 (fun y => g y 2 3) x
  set r' := pd std 0 (fun y => g y 3 3) x
  have m1 : (g x)⁻¹ 2 2 * (S * S) = D := by rw [h4]; linear_combination D * k1 - B * k2
  have m2 : (g x)⁻¹ 2 3 * (S * S) = -B := by rw [h4]; linear_combination A * k2 - B * k1
  have m3 : (g x)⁻¹ 3 2 * (S * S) = -B := by rw [h4]; linear_combination D * k3 - B * k4
  have m4 : (g x)⁻¹ 3 3 * (S * S) = A := by rw [h4]; linear_combination A * k4 - B * k3
  have h5 : 2 * S * (pd std 0 (fun y => √|(g y).det|) x) = 2 * S * (kL g x * S) := by
    linear_combination h2 - (S * S) * hLx - p * m1 - q * m2 - q * m3 - r' * m4
  exact mul_left_cancel₀ (by positivity) h5

/-- `∂_0² (√|g| f) = √|g| (∂_0 u + L u)`. -/
lemma pd2_density {x : Pt 4} (hx : x ∈ Ω) : pd std 0 (pd std 0 fun y => √|(g y).det| * f y) x
    = √|(g x).det| * (pd std 0 (kU f g) x + kL g x * kU f g x) := by
  have sS := contDiffOn_sqrtDet H.smooth_g fun _ hy => H.det_ne hy
  have sL : ContDiffOn ℝ ∞ (kL g) Ω := contDiffOn_const.mul (ContDiffOn.sum fun b _ => ContDiffOn.sum fun c _ =>
    (H.smooth_inv b c).mul (contDiffOn_pd std H.isOpen (H.smooth_e b c) 0))
  have sU : ContDiffOn ℝ ∞ (kU f g) Ω := (contDiffOn_pd std H.isOpen H.smooth_f 0).add (sL.mul H.smooth_f)
  have h1 : ∀ y ∈ Ω, pd std 0 (fun y => √|(g y).det| * f y) y = √|(g y).det| * kU f g y := fun y hy => by
    rw [pd_mul std (diffAt H.isOpen sS hy) (diffAt H.isOpen H.smooth_f hy), H.pd_sqrt hy, kU]; ring
  rw [pd_congr std (Filter.eventually_of_mem (H.isOpen.mem_nhds hx) h1),
    pd_mul std (diffAt H.isOpen sS hx) (diffAt H.isOpen sU hx), H.pd_sqrt hx]; ring

end NullData

/-! ## 7. The trace -/

/-- `t = -R/8π`. -/
theorem trT_eq (g : Pt 4 → Mat4) (x : Pt 4) (h : IsLorentzian (g x)) :
    trT std g x = -(8 * Real.pi)⁻¹ * scalarCurv std g x := by
  have hu := h.isUnit_det
  set E : Mat4 := Matrix.of (einsteinLow std g x) with hE
  have h1 : einstein std g x = (g x)⁻¹ * E * (g x)⁻¹ := by
    ext a b
    rw [← B5_raise_mat (inv_isSymm h.symm)]; rfl
  have h2 : g x * ((g x)⁻¹ * E * (g x)⁻¹) * g x = E := by
    calc g x * ((g x)⁻¹ * E * (g x)⁻¹) * g x = (g x * (g x)⁻¹) * E * ((g x)⁻¹ * g x) := by simp only [Matrix.mul_assoc]
      _ = E := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, Matrix.mul_one]
  have h3 : ∑ i, ∑ j, (g x)⁻¹ i j * g x i j = 4 := by
    have := gtr_inv h
    simp only [gtr, Fintype.card_fin] at this
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, ← this]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h4 : ∀ i j, (g x)⁻¹ i j * E i j
      = (g x)⁻¹ i j * ricci std g x i j - 1 / 2 * scalarCurv std g x * ((g x)⁻¹ i j * g x i j) := fun i j => by
    show _ * (ricci std g x i j - 1 / 2 * scalarCurv std g x * g x i j) = _; ring
  have h5 : ∑ i, ∑ j, (g x)⁻¹ i j * ricci std g x i j = scalarCurv std g x := rfl
  rw [trT, energy, gtr_smul, h1, ← B5_contract_low h.symm hu, h2]
  simp only [h4, Finset.sum_sub_distrib, ← Finset.mul_sum, h3, h5]
  ring

/-- **P1b.** -/
theorem kerrSchild : KerrSchild := by
  intro Ω g F hΩ hg hF hl x hx
  have hd : ∀ y ∈ Ω, (g y).det ≠ 0 := fun y hy => (hl y hy).1.isUnit_det.ne_zero
  have hS : ∀ y ∈ Ω, √|(g y).det| ≠ 0 := fun y hy => (Real.sqrt_pos.2 (abs_pos.2 (hd y hy))).ne'
  set f : Pt 4 → ℝ := fun y => (√|(g y).det|)⁻¹ * F y with hf
  have H : NullData Ω g f :=
    ⟨hΩ, hg, ((contDiffOn_sqrtDet hg hd).inv hS).mul hF, fun y hy => (hl y hy).1, fun y hy => (hl y hy).2⟩
  have h1 : ∀ y ∈ Ω, √|(g y).det| * f y = F y := fun y hy => by rw [hf, mul_inv_cancel_left₀ (hS y hy)]
  have h2 : pd std 0 (pd std 0 F) x = √|(g x).det| * (pd std 0 (kU f g) x + kL g x * kU f g x) := by
    rw [← H.pd2_density hx]
    refine pd_congr std (Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy => ?_)
    exact pd_congr std (Filter.eventually_of_mem (hΩ.mem_nhds hy) fun z hz => (h1 z hz).symm)
  have h3 := H.scal_kg hx
  have h4 : IsLorentzian (kg f g x) := addE_lorentzian (hl x hx).1 (hl x hx).2 _
  show trT std (kg f g) x = _
  rw [trT_eq _ _ h4, trT_eq _ _ (hl x hx).1, h3, h2, ← h1 x hx, mul_inv]
  have := hS x hx
  field_simp
  ring

end P1

/-- **Package 1.** -/
theorem nullGeometry : NullGeometry := ⟨P1.nullAlgebra, P1.kerrSchild, P1.gaugeFix_ok⟩

end Exact
end Flexibility
