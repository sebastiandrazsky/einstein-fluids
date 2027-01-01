import Flex.Audit2

/-!
# Boundary step, part 4a: the contracted Bianchi identity

For a smooth metric: `∂_c (√|g| G^c_e) = ½ √|g| G^{ab} ∂_e g_{ab}` (`einstein_divergence`), that is `∇_c G^c_e = 0`.

The proof writes the Christoffel symbols as matrices `Γ_c = (Γ^a_{cb})_{ab}` and the curvature as
`R_{cd} = ∂_c Γ_d - ∂_d Γ_c + [Γ_c, Γ_d]`. The second Bianchi identity for `S_{cd} = R_{cd} g⁻¹` is an identity in the ring of
matrices. `S_{cd}` is antisymmetric, since `∂_c g⁻¹ = -Γ_c g⁻¹ - g⁻¹ Γ_cᵀ`. The contraction gives the claim.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Bianchi

variable {m : ℕ} (P : Fin 4 → Pt m)

/-! ## Derivatives of functions with values in the matrices -/

/-- `∂_e F` for a matrix valued function, entry by entry. -/
def pdM (e : Fin 4) (F : Pt m → Mat4) (x : Pt m) : Mat4 := Matrix.of fun a b => pd P e (fun y => F y a b) x

lemma pdM_transpose (F : Pt m → Mat4) (x : Pt m) (e : Fin 4) : pdM P e (fun y => (F y)ᵀ) x = (pdM P e F x)ᵀ := rfl

section rules
variable {U : Set (Pt m)} (hU : IsOpen U) {F H : Pt m → Mat4} (hF : ContDiffOn ℝ ∞ F U) (hH : ContDiffOn ℝ ∞ H U)
  {x : Pt m} (hx : x ∈ U) (e : Fin 4)
include hU hF hx

lemma entry_diff (a b : Fin 4) : DifferentiableAt ℝ (fun y => F y a b) x :=
  ((contDiffOn_entry hF a b).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

omit hx in
lemma pdM_smooth : ContDiffOn ℝ ∞ (pdM P e F) U :=
  contDiffOn_mat.2 fun a b => contDiffOn_pd P hU (contDiffOn_entry hF a b) e

lemma pdM_comm (d : Fin 4) : pdM P e (pdM P d F) x = pdM P d (pdM P e F) x := by
  ext a b
  exact pd_comm P (((contDiffOn_entry hF a b).contDiffAt (hU.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top))

include hH

lemma pdM_add : pdM P e (fun y => F y + H y) x = pdM P e F x + pdM P e H x := by
  ext a b
  exact pd_add P (entry_diff hU hF hx a b) (entry_diff hU hH hx a b)

lemma pdM_sub : pdM P e (fun y => F y - H y) x = pdM P e F x - pdM P e H x := by
  ext a b
  exact pd_sub P (entry_diff hU hF hx a b) (entry_diff hU hH hx a b)

lemma pdM_mul : pdM P e (fun y => F y * H y) x = pdM P e F x * H x + F x * pdM P e H x := by
  ext a b
  have h1 : ∀ c, DifferentiableAt ℝ (fun y => F y a c * H y c b) x := fun c =>
    (entry_diff hU hF hx a c).mul (entry_diff hU hH hx c b)
  have h2 : pdM P e (fun y => F y * H y) x a b = pd P e (fun y => ∑ c, F y a c * H y c b) x := rfl
  rw [h2, pd_sum P Finset.univ fun c _ => h1 c, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => pd_mul P (entry_diff hU hF hx a c) (entry_diff hU hH hx c b)

end rules

/-! ## Christoffel symbols as matrices -/

variable (g : Pt m → Mat4)

/-- `(Γ_c)^a_b = Γ^a_{cb}`. -/
def Gam (c : Fin 4) (y : Pt m) : Mat4 := Matrix.of fun a b => christoffel P g y a c b

/-- `2 Γ_{a,cb}`. -/
def Low (c : Fin 4) (y : Pt m) : Mat4 := Matrix.of fun a b =>
  pd P c (fun z => g z a b) y + pd P b (fun z => g z a c) y - pd P a (fun z => g z c b) y

lemma Gam_eq (c : Fin 4) (y : Pt m) : Gam P g c y = (1 / 2 : ℝ) • ((g y)⁻¹ * Low P g c y) := by
  ext a b
  simp only [Gam, Low, christoffel, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]

variable {g} {U : Set (Pt m)} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hs : ∀ y ∈ U, (g y).IsSymm)
  (hd : ∀ y ∈ U, (g y).det ≠ 0)

include hU hg hd in
lemma Gam_smooth (c : Fin 4) : ContDiffOn ℝ ∞ (Gam P g c) U := by
  refine contDiffOn_mat.2 fun a b => ?_
  have hp : ∀ e a b, ContDiffOn ℝ ∞ (pd P e fun z => g z a b) U := fun e a b =>
    contDiffOn_pd P hU (contDiffOn_entry hg a b) e
  exact contDiffOn_const.mul (ContDiffOn.sum fun d _ => (contDiffOn_entry (contDiffOn_inv hg hd) a d).mul
    (((hp c d b).add (hp b d c)).sub (hp d c b)))

include hU hs in
lemma pd_symm {x : Pt m} (hx : x ∈ U) (e a b : Fin 4) : pd P e (fun z => g z a b) x = pd P e (fun z => g z b a) x := by
  refine pd_congr P ?_
  filter_upwards [hU.mem_nhds hx] with y hy using (hs y hy).apply b a

include hU hs in
lemma Gam_symm {x : Pt m} (hx : x ∈ U) (a b c : Fin 4) : Gam P g c x a b = Gam P g b x a c := by
  have h1 := pd_symm P hU hs hx
  simp only [Gam, christoffel, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [h1 d b c]; ring

include hd in
lemma g_mul_Gam {x : Pt m} (hx : x ∈ U) (c : Fin 4) : g x * Gam P g c x = (1 / 2 : ℝ) • Low P g c x := by
  rw [Gam_eq, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hd x hx)), Matrix.one_mul]

include hU hs hd in
/-- The metric is parallel: `∂_c g = Γ_cᵀ g + g Γ_c`. -/
lemma compat {x : Pt m} (hx : x ∈ U) (c : Fin 4) :
    pdM P c g x = (Gam P g c x)ᵀ * g x + g x * Gam P g c x := by
  have h1 : (Gam P g c x)ᵀ * g x = (g x * Gam P g c x)ᵀ := by rw [Matrix.transpose_mul, (hs x hx).eq]
  rw [h1, g_mul_Gam P hd hx]
  have h2 := pd_symm P hU hs hx
  ext a b
  simp only [pdM, Low, Matrix.of_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  rw [h2 c b a, h2 b c a, h2 a c b]; ring

include hU hg hs hd in
/-- `∂_c g⁻¹ = -(Γ_c g⁻¹ + g⁻¹ Γ_cᵀ)`. -/
lemma compat_inv {x : Pt m} (hx : x ∈ U) (c : Fin 4) :
    pdM P c (fun y => (g y)⁻¹) x = -(Gam P g c x * (g x)⁻¹ + (g x)⁻¹ * (Gam P g c x)ᵀ) := by
  have hu := isUnit_iff_ne_zero.2 (hd x hx)
  have hi := contDiffOn_inv hg hd
  have h1 := pdM_mul P hU hi hg hx c
  have h2 : pdM P c (fun y => (g y)⁻¹ * g y) x = 0 := by
    ext a b
    have h3 : (fun y => ((g y)⁻¹ * g y) a b) =ᶠ[𝓝 x] fun _ => (1 : Mat4) a b := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hd y hy))]
    exact (pd_congr P h3).trans (pd_const P c _ x)
  rw [h2, compat P hU hs hd hx] at h1
  have h4 : pdM P c (fun y => (g y)⁻¹) x * g x
      = -((g x)⁻¹ * ((Gam P g c x)ᵀ * g x + g x * Gam P g c x)) := eq_neg_of_add_eq_zero_left h1.symm
  have h5 := congrArg (· * (g x)⁻¹) h4
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one] at h5
  rw [h5]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  rw [← Matrix.mul_assoc (g x)⁻¹ (g x), Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, add_comm]

/-! ## The curvature -/

variable (g) in
/-- `R_{cd} = ∂_c Γ_d - ∂_d Γ_c + Γ_c Γ_d - Γ_d Γ_c`. -/
def Rm (c d : Fin 4) (y : Pt m) : Mat4 :=
  pdM P c (Gam P g d) y - pdM P d (Gam P g c) y + Gam P g c y * Gam P g d y - Gam P g d y * Gam P g c y

variable (g) in
/-- `S_{cd} = R_{cd} g⁻¹`, `S_{cd}^{ab} = R^{ab}{}_{cd}`. -/
def Sm (c d : Fin 4) (y : Pt m) : Mat4 := Rm P g c d y * (g y)⁻¹

lemma Rm_anti (c d : Fin 4) (y : Pt m) : Rm P g d c y = -Rm P g c d y := by unfold Rm; abel

lemma Sm_anti (c d : Fin 4) (y : Pt m) : Sm P g d c y = -Sm P g c d y := by
  unfold Sm; rw [Rm_anti, Matrix.neg_mul]

include hU hg hd in
lemma Rm_smooth (c d : Fin 4) : ContDiffOn ℝ ∞ (Rm P g c d) U := by
  have hG := Gam_smooth P hU hg hd
  exact (((pdM_smooth P hU (hG d) c).sub (pdM_smooth P hU (hG c) d)).add (contDiffOn_matMul (hG c) (hG d))).sub
    (contDiffOn_matMul (hG d) (hG c))

include hU hg hd in
lemma Sm_smooth (c d : Fin 4) : ContDiffOn ℝ ∞ (Sm P g c d) U :=
  contDiffOn_matMul (Rm_smooth P hU hg hd c d) (contDiffOn_inv hg hd)

include hU hg hs hd in
/-- `S_{cd}` is antisymmetric as a matrix. -/
lemma Sm_transpose {x : Pt m} (hx : x ∈ U) (c d : Fin 4) : (Sm P g c d x)ᵀ = -Sm P g c d x := by
  have hG := Gam_smooth P hU hg hd
  have hi := contDiffOn_inv hg hd
  have hGt : ∀ c, ContDiffOn ℝ ∞ (fun y => (Gam P g c y)ᵀ) U := fun c =>
    contDiffOn_mat.2 fun a b => contDiffOn_entry (hG c) b a
  have hsi : ((g x)⁻¹)ᵀ = (g x)⁻¹ := (inv_isSymm (hs x hx)).eq
  -- second derivatives of `g⁻¹`
  have h2 : ∀ c d, pdM P d (pdM P c fun y => (g y)⁻¹) x
      = -((pdM P d (Gam P g c) x * (g x)⁻¹ + Gam P g c x * -(Gam P g d x * (g x)⁻¹ + (g x)⁻¹ * (Gam P g d x)ᵀ))
        + (-(Gam P g d x * (g x)⁻¹ + (g x)⁻¹ * (Gam P g d x)ᵀ) * (Gam P g c x)ᵀ
          + (g x)⁻¹ * (pdM P d (Gam P g c) x)ᵀ)) := fun c d => by
    have e1 : pdM P d (pdM P c fun y => (g y)⁻¹) x
        = pdM P d (fun y => -(Gam P g c y * (g y)⁻¹ + (g y)⁻¹ * (Gam P g c y)ᵀ)) x := by
      ext a b
      refine pd_congr P ?_
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [compat_inv P hU hg hs hd hy]
    have e2 : pdM P d (fun y => -(Gam P g c y * (g y)⁻¹ + (g y)⁻¹ * (Gam P g c y)ᵀ)) x
        = -pdM P d (fun y => Gam P g c y * (g y)⁻¹ + (g y)⁻¹ * (Gam P g c y)ᵀ) x := by
      ext a b
      have := pd_const_mul P (a := d) (-1) (entry_diff hU ((contDiffOn_matMul (hG c) hi).add
        (contDiffOn_matMul hi (hGt c))) hx a b)
      simp only [neg_one_mul] at this
      exact this
    rw [e1, e2, pdM_add P hU (contDiffOn_matMul (hG c) hi) (contDiffOn_matMul hi (hGt c)) hx,
      pdM_mul P hU (hG c) hi hx, pdM_mul P hU hi (hGt c) hx, compat_inv P hU hg hs hd hx,
      pdM_transpose]
  have h3 := pdM_comm P hU hi hx c d
  rw [h2 d c, h2 c d] at h3
  unfold Sm
  rw [Matrix.transpose_mul, hsi]
  unfold Rm
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul]
  rw [← sub_eq_zero] at h3 ⊢
  rw [← neg_eq_zero.2 h3]
  noncomm_ring

/-- The second Bianchi identity as an identity in the ring of matrices. -/
lemma bianchi_alg (A B C h Ab Ac Ba Bc Ca Cb X Y Z : Mat4) :
    -- `Ab = ∂_b A` etc.; `X = ∂_b ∂_c A`, `Y = ∂_a ∂_c B`, `Z = ∂_a ∂_b C`
    ((Z - Y + (Ba * C + B * Ca) - (Ca * B + C * Ba)) * h + (Cb - Bc + B * C - C * B) * -(A * h + h * Aᵀ)
        + A * ((Cb - Bc + B * C - C * B) * h) + (Cb - Bc + B * C - C * B) * h * Aᵀ)
    + ((X - Z + (Cb * A + C * Ab) - (Ab * C + A * Cb)) * h + (Ac - Ca + C * A - A * C) * -(B * h + h * Bᵀ)
        + B * ((Ac - Ca + C * A - A * C) * h) + (Ac - Ca + C * A - A * C) * h * Bᵀ)
    + ((Y - X + (Ac * B + A * Bc) - (Bc * A + B * Ac)) * h + (Ba - Ab + A * B - B * A) * -(C * h + h * Cᵀ)
        + C * ((Ba - Ab + A * B - B * A) * h) + (Ba - Ab + A * B - B * A) * h * Cᵀ) = 0 := by
  noncomm_ring

include hU hg hs hd in
/-- **The second Bianchi identity** for `S_{cd}`. -/
lemma bianchi_second {x : Pt m} (hx : x ∈ U) (e c d : Fin 4) :
    (pdM P e (Sm P g c d) x + Gam P g e x * Sm P g c d x + Sm P g c d x * (Gam P g e x)ᵀ)
    + (pdM P c (Sm P g d e) x + Gam P g c x * Sm P g d e x + Sm P g d e x * (Gam P g c x)ᵀ)
    + (pdM P d (Sm P g e c) x + Gam P g d x * Sm P g e c x + Sm P g e c x * (Gam P g d x)ᵀ) = 0 := by
  have hG := Gam_smooth P hU hg hd
  have hi := contDiffOn_inv hg hd
  have hpG := fun c d => pdM_smooth P hU (hG d) c
  have hGG := fun c d => contDiffOn_matMul (hG c) (hG d)
  have h1 : ∀ e c d, pdM P e (Sm P g c d) x
      = (pdM P e (pdM P c (Gam P g d)) x - pdM P e (pdM P d (Gam P g c)) x
          + (pdM P e (Gam P g c) x * Gam P g d x + Gam P g c x * pdM P e (Gam P g d) x)
          - (pdM P e (Gam P g d) x * Gam P g c x + Gam P g d x * pdM P e (Gam P g c) x)) * (g x)⁻¹
        + Rm P g c d x * -(Gam P g e x * (g x)⁻¹ + (g x)⁻¹ * (Gam P g e x)ᵀ) := fun e c d => by
    have e1 := pdM_mul P hU (Rm_smooth P hU hg hd c d) hi hx e
    have e2 : pdM P e (Rm P g c d) x = pdM P e (pdM P c (Gam P g d)) x - pdM P e (pdM P d (Gam P g c)) x
          + (pdM P e (Gam P g c) x * Gam P g d x + Gam P g c x * pdM P e (Gam P g d) x)
          - (pdM P e (Gam P g d) x * Gam P g c x + Gam P g d x * pdM P e (Gam P g c) x) := by
      have f1 := pdM_sub P hU (((hpG c d).sub (hpG d c)).add (hGG c d)) (hGG d c) hx e
      have f2 := pdM_add P hU ((hpG c d).sub (hpG d c)) (hGG c d) hx e
      have f3 := pdM_sub P hU (hpG c d) (hpG d c) hx e
      have f4 := pdM_mul P hU (hG c) (hG d) hx e
      have f5 := pdM_mul P hU (hG d) (hG c) hx e
      rw [← f4, ← f5, ← f3, ← f2, ← f1]
      rfl
    rw [← e2, ← compat_inv P hU hg hs hd hx, ← e1]
    rfl
  rw [h1 e c d, h1 c d e, h1 d e c, pdM_comm P hU (hG d) hx c e, pdM_comm P hU (hG c) hx d e,
    pdM_comm P hU (hG e) hx d c]
  exact bianchi_alg (Gam P g e x) (Gam P g c x) (Gam P g d x) (g x)⁻¹ _ _ _ _ _ _ _ _ _

/-! ## The contraction -/

variable (g) in
/-- `Q^f_c = S_{cd}^{fd}`; this is the Ricci tensor `g^{fe} R_{ec}` (`Qm_eq`). -/
def Qm (f c : Fin 4) (y : Pt m) : ℝ := ∑ d, Sm P g c d y f d

include hU hs in
lemma ricci_eq {x : Pt m} (hx : x ∈ U) (b c : Fin 4) : ricci P g x b c = ∑ a, Rm P g a c x a b := by
  have h1 : ∀ e a c b, pd P e (fun y => christoffel P g y a b c) x = pdM P e (Gam P g c) x a b := fun e a c b => by
    refine pd_congr P ?_
    filter_upwards [hU.mem_nhds hx] with y hy
    exact Gam_symm P hU hs hy a c b
  have h2 : ∀ a b c, christoffel P g x a b c = Gam P g b x a c := fun _ _ _ => rfl
  have h3 := Gam_symm P hU hs hx
  unfold ricci
  simp only [h1, h2, Rm, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [h3 d b c, h3 d b a]

include hU hg hs hd in
lemma Qm_eq {x : Pt m} (hx : x ∈ U) (f c : Fin 4) : Qm P g f c x = ∑ e, (g x)⁻¹ f e * ricci P g x e c := by
  have h1 : ∀ d, Sm P g c d x f d = ∑ e, Rm P g d c x d e * (g x)⁻¹ e f := fun d => by
    have h2 := congrFun (congrFun (Sm_transpose P hU hg hs hd hx c d) d) f
    rw [Matrix.transpose_apply, Matrix.neg_apply] at h2
    rw [h2, ← Matrix.neg_apply, ← Sm_anti, Sm, Matrix.mul_apply]
  unfold Qm
  simp only [h1, ricci_eq P hU hs hx, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
  rw [(inv_isSymm (hs x hx)).apply f e]; ring

include hU hg hd in
lemma Qm_smooth (f c : Fin 4) : ContDiffOn ℝ ∞ (Qm P g f c) U :=
  ContDiffOn.sum fun d _ => contDiffOn_entry (Sm_smooth P hU hg hd c d) f d

include hU hg hs hd in
/-- **The contracted Bianchi identity**: `∂_c Q^c_e + Γ^c_{cf} Q^f_e - Γ^c_{ef} Q^f_c = ½ ∂_e Q^c_c`. -/
theorem contracted {x : Pt m} (hx : x ∈ U) (e : Fin 4) :
    ∑ c, pd P c (Qm P g c e) x + ∑ c, ∑ f, Gam P g c x c f * Qm P g f e x - ∑ c, ∑ f, Gam P g e x c f * Qm P g f c x
      = 1 / 2 * ∑ c, pd P e (Qm P g c c) x := by
  have hSs := fun c d => Sm_smooth P hU hg hd c d
  -- the symmetries of `S` at `x`
  have a1 : ∀ c d a b, Sm P g c d x a b = -Sm P g d c x a b := fun c d a b => by
    rw [Sm_anti P d c, Matrix.neg_apply]
  have a2 : ∀ c d a b, Sm P g c d x a b = -Sm P g c d x b a := fun c d a b => by
    have h2 := congrFun (congrFun (Sm_transpose P hU hg hs hd hx c d) b) a
    rwa [Matrix.transpose_apply, Matrix.neg_apply] at h2
  -- the symmetries of the derivative
  have b1 : ∀ e c d a b, pd P e (fun y => Sm P g c d y a b) x = -pd P e (fun y => Sm P g d c y a b) x := fun e c d a b => by
    have h1 := pd_const_mul P (a := e) (-1) (entry_diff hU (hSs d c) hx a b)
    simp only [neg_one_mul] at h1
    rw [← h1]
    exact congrArg (fun F => pd P e F x) (funext fun y => by rw [Sm_anti P d c, Matrix.neg_apply])
  have b2 : ∀ e c d a b, pd P e (fun y => Sm P g c d y a b) x = -pd P e (fun y => Sm P g c d y b a) x := fun e c d a b => by
    have h1 := pd_const_mul P (a := e) (-1) (entry_diff hU (hSs c d) hx b a)
    simp only [neg_one_mul] at h1
    rw [← h1]
    refine pd_congr P ?_
    filter_upwards [hU.mem_nhds hx] with y hy
    have h2 := congrFun (congrFun (Sm_transpose P hU hg hs hd hy c d) b) a
    rwa [Matrix.transpose_apply, Matrix.neg_apply] at h2
  have hQ : ∀ e f c, pd P e (Qm P g f c) x = ∑ d, pd P e (fun y => Sm P g c d y f d) x := fun e f c =>
    pd_sum P _ fun d _ => entry_diff hU (hSs c d) hx f d
  have hG := Gam_symm P hU hs hx
  -- the nine terms
  have key : ∑ c, ∑ d, ((pdM P e (Sm P g c d) x + Gam P g e x * Sm P g c d x + Sm P g c d x * (Gam P g e x)ᵀ)
    + (pdM P c (Sm P g d e) x + Gam P g c x * Sm P g d e x + Sm P g d e x * (Gam P g c x)ᵀ)
    + (pdM P d (Sm P g e c) x + Gam P g d x * Sm P g e c x + Sm P g e c x * (Gam P g d x)ᵀ)) c d = 0 := by
    simp only [bianchi_second P hU hg hs hd hx, Matrix.zero_apply, Finset.sum_const_zero]
  simp only [Matrix.add_apply, Finset.sum_add_distrib, Matrix.mul_apply, Matrix.transpose_apply] at key
  have t1 : ∑ c, ∑ d, pdM P e (Sm P g c d) x c d = ∑ c, pd P e (Qm P g c c) x := by
    simp only [hQ]; rfl
  have t2 : ∑ c, ∑ d, ∑ f, Gam P g e x c f * Sm P g c d x f d = ∑ c, ∑ f, Gam P g e x c f * Qm P g f c x := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ => by rw [Qm, Finset.mul_sum]
  have t3 : ∑ c, ∑ d, ∑ f, Sm P g c d x c f * Gam P g e x d f = ∑ c, ∑ f, Gam P g e x c f * Qm P g f c x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Qm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [a1 c d, a2 d c]; ring
  have t4 : ∑ c, ∑ d, pdM P c (Sm P g d e) x c d = -∑ c, pd P c (Qm P g c e) x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hQ, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun d _ => b1 c d e c d
  have t5 : ∑ c, ∑ d, ∑ f, Gam P g c x c f * Sm P g d e x f d = -∑ c, ∑ f, Gam P g c x c f * Qm P g f e x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Qm, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun d _ => by rw [a1 d e]; ring
  have t6 : ∑ c, ∑ d, ∑ f, Sm P g d e x c f * Gam P g c x d f = 0 := by
    have h1 : ∑ c, ∑ d, ∑ f, Sm P g d e x c f * Gam P g c x d f = -∑ c, ∑ d, ∑ f, Sm P g d e x c f * Gam P g c x d f := by
      calc _ = ∑ d, ∑ c, ∑ f, Sm P g d e x c f * Gam P g c x d f := Finset.sum_comm
        _ = ∑ d, -∑ c, ∑ f, Sm P g d e x c f * Gam P g c x d f := by
            refine Finset.sum_congr rfl fun d _ => ?_
            conv_lhs => rw [Finset.sum_comm]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [a2 d e c f, hG d f c]; ring
        _ = _ := by rw [Finset.sum_neg_distrib, Finset.sum_comm]
    linarith
  have t7 : ∑ c, ∑ d, pdM P d (Sm P g e c) x c d = -∑ c, pd P c (Qm P g c e) x := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hQ, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => b2 d e c c d
  have t8 : ∑ c, ∑ d, ∑ f, Gam P g d x c f * Sm P g e c x f d = 0 := by
    have h1 : ∑ c, ∑ d, ∑ f, Gam P g d x c f * Sm P g e c x f d = -∑ c, ∑ d, ∑ f, Gam P g d x c f * Sm P g e c x f d := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [a2 e c f d, hG c f d]; ring
    linarith
  have t9 : ∑ c, ∑ d, ∑ f, Sm P g e c x c f * Gam P g d x d f = -∑ c, ∑ f, Gam P g c x c f * Qm P g f e x := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Qm, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [a2 e c c f]; ring
  rw [t1, t2, t3, t4, t5, t6, t7, t8, t9] at key
  linarith

/-! ## The divergence form -/

lemma christoffel_trace (y : Pt m) (c f : Fin 4) : christoffel P g y c c f = Gam P g c y c f := rfl

include hU hg hs hd in
/-- **`∂_c (√|g| G^c_e) = ½ √|g| G^{ab} ∂_e g_{ab}`** for smooth metrics, `G^c_e = G^{cb} g_{be}`. This is `∇_c G^c_e = 0`. -/
theorem einstein_divergence {x : Pt m} (hx : x ∈ U) (e : Fin 4) :
    ∑ c, pd P c (fun y => √|(g y).det| * ∑ b, einstein P g y c b * g y b e) x
      = √|(g x).det| * (1 / 2 * ∑ a, ∑ b, einstein P g x a b * pd P e (fun y => g y a b) x) := by
  have hev := hU.mem_nhds hx
  have hgd : DifferentiableAt ℝ g x := (hg.contDiffAt hev).differentiableAt (by simp)
  have hsq := fun c => Audit2.pd_sqrtDet P hgd (hs x hx) (hd x hx) c
  have hcon := fun c => Audit2.christoffel_contract P (g := g) (x := x)
    (by filter_upwards [hev] with y hy using hs y hy) c
  have hQs := fun f c => Qm_smooth P hU hg hd f c
  have hQd : ∀ f c, DifferentiableAt ℝ (Qm P g f c) x := fun f c =>
    ((hQs f c).contDiffAt hev).differentiableAt (by simp)
  -- `G^c_e = Q^c_e - ½ δ^c_e Q^d_d`
  have hE : ∀ y ∈ U, ∀ c e, ∑ b, einstein P g y c b * g y b e
      = Qm P g c e y - 1 / 2 * (if c = e then 1 else 0) * ∑ d, Qm P g d d y := fun y hy c e => by
    have hu := isUnit_iff_ne_zero.2 (hd y hy)
    have h1 : ∀ d, ∑ b, (g y)⁻¹ b d * g y b e = if d = e then 1 else 0 := fun d => by
      have h2 := congrFun (congrFun (Matrix.nonsing_inv_mul (g y) hu) d) e
      rw [Matrix.mul_apply, Matrix.one_apply] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun b _ => by rw [(inv_isSymm (hs y hy)).apply d b]
    have h3 : ∑ d, (g y)⁻¹ c d * g y d e = if c = e then 1 else 0 := by
      have h2 := congrFun (congrFun (Matrix.nonsing_inv_mul (g y) hu) c) e
      rwa [Matrix.mul_apply, Matrix.one_apply] at h2
    have h4 : ∑ b, einstein P g y c b * g y b e = ∑ d, (g y)⁻¹ c d * einsteinLow P g y d e := by
      simp only [einstein, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      calc ∑ q, ∑ b, (g y)⁻¹ c p * (g y)⁻¹ b q * einsteinLow P g y p q * g y b e
          = ∑ q, (g y)⁻¹ c p * einsteinLow P g y p q * ∑ b, (g y)⁻¹ b q * g y b e := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by ring
        _ = _ := by simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h5 : scalarCurv P g y = ∑ d, Qm P g d d y := by
      unfold scalarCurv
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Qm_eq P hU hg hs hd hy]
      exact Finset.sum_congr rfl fun b _ => by rw [(inv_isSymm (hs y hy)).apply a b]
    rw [h4]
    simp only [einsteinLow, mul_sub, Finset.sum_sub_distrib]
    rw [← Qm_eq P hU hg hs hd hy, h5]
    generalize ∑ d, Qm P g d d y = S
    congr 1
    calc ∑ d, (g y)⁻¹ c d * (1 / 2 * S * g y d e) = ∑ d, 1 / 2 * S * ((g y)⁻¹ c d * g y d e) :=
          Finset.sum_congr rfl fun d _ => by ring
      _ = 1 / 2 * S * ∑ d, (g y)⁻¹ c d * g y d e := (Finset.mul_sum _ _ _).symm
      _ = _ := by rw [h3]; ring
  set s := √|(g x).det| with hsdef
  set S := ∑ d, Qm P g d d x with hS
  have hSd : DifferentiableAt ℝ (fun y => ∑ d, Qm P g d d y) x := DifferentiableAt.fun_sum fun d _ => hQd d d
  have hSp : ∀ c, pd P c (fun y => ∑ d, Qm P g d d y) x = ∑ d, pd P c (Qm P g d d) x := fun c =>
    pd_sum P _ fun d _ => hQd d d
  have hEd : ∀ c, DifferentiableAt ℝ (fun y => Qm P g c e y - 1 / 2 * (if c = e then 1 else 0) * ∑ d, Qm P g d d y) x :=
    fun c => (hQd c e).sub (hSd.const_mul _)
  have hEp : ∀ c, pd P c (fun y => Qm P g c e y - 1 / 2 * (if c = e then 1 else 0) * ∑ d, Qm P g d d y) x
      = pd P c (Qm P g c e) x - 1 / 2 * (if c = e then 1 else 0) * ∑ d, pd P c (Qm P g d d) x := fun c => by
    rw [pd_sub P (hQd c e) (hSd.const_mul _), pd_const_mul P _ hSd, hSp]
  have hL : ∀ c, pd P c (fun y => √|(g y).det| * ∑ b, einstein P g y c b * g y b e) x
      = s * ((∑ f, Gam P g f x f c) * (Qm P g c e x - 1 / 2 * (if c = e then 1 else 0) * S)
        + (pd P c (Qm P g c e) x - 1 / 2 * (if c = e then 1 else 0) * ∑ d, pd P c (Qm P g d d) x)) := fun c => by
    have h1 : (fun y => √|(g y).det| * ∑ b, einstein P g y c b * g y b e) =ᶠ[𝓝 x]
        fun y => √|(g y).det| * (Qm P g c e y - 1 / 2 * (if c = e then 1 else 0) * ∑ d, Qm P g d d y) := by
      filter_upwards [hev] with y hy
      rw [hE y hy]
    rw [pd_congr P h1, pd_mul P (hsq c).1 (hEd c), (hsq c).2, hEp, ← hcon c]
    simp only [christoffel_trace]
    ring
  simp only [hL, ← Finset.mul_sum]
  congr 1
  -- the right side
  have hEs : ∀ a b, einstein P g x a b = einstein P g x b a := fun a b => by
    have h1 := energy_isSymm P ((hg.contDiffAt hev).of_le (WithTop.coe_le_coe.2 le_top))
      (by filter_upwards [hev] with y hy using hs y hy) (hd x hx)
    have h2 := h1.apply a b
    simp only [energy, Matrix.smul_apply, smul_eq_mul] at h2
    have h8 : ((8 * Real.pi)⁻¹ : ℝ) ≠ 0 := by positivity
    exact (mul_left_cancel₀ h8 h2).symm
  have hR : ∑ a, ∑ b, einstein P g x a b * pd P e (fun y => g y a b) x
      = 2 * ∑ c, ∑ f, Gam P g e x c f * (Qm P g f c x - 1 / 2 * (if f = c then 1 else 0) * S) := by
    have h1 : ∀ a b, pd P e (fun y => g y a b) x = ∑ c, Gam P g e x c a * g x c b + ∑ c, g x a c * Gam P g e x c b :=
      fun a b => by
        have h2 : pd P e (fun y => g y a b) x = ((Gam P g e x)ᵀ * g x + g x * Gam P g e x) a b :=
          congrFun (congrFun (compat P hU hs hd hx e) a) b
        rw [h2]
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have h3 : ∑ a, ∑ b, einstein P g x a b * ∑ c, Gam P g e x c a * g x c b
        = ∑ c, ∑ f, Gam P g e x c f * (Qm P g f c x - 1 / 2 * (if f = c then 1 else 0) * S) := by
      rw [Finset.sum_comm (f := fun c f => Gam P g e x c f * (Qm P g f c x - 1 / 2 * (if f = c then 1 else 0) * S))]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← hE x hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [(hs x hx).apply c b]; ring
    have h4 : ∑ a, ∑ b, einstein P g x a b * ∑ c, g x a c * Gam P g e x c b
        = ∑ a, ∑ b, einstein P g x a b * ∑ c, Gam P g e x c a * g x c b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rw [hEs a b]
      congr 1
      exact Finset.sum_congr rfl fun c _ => by rw [(hs x hx).apply c a]; ring
    simp only [h1, mul_add, Finset.sum_add_distrib]
    rw [h4, h3]; ring
  rw [hR]
  clear_value S
  have hC := contracted P hU hg hs hd hx e
  have e1 : ∑ c, ((∑ f, Gam P g f x f c) * (Qm P g c e x - 1 / 2 * (if c = e then 1 else 0) * S)
        + (pd P c (Qm P g c e) x - 1 / 2 * (if c = e then 1 else 0) * ∑ d, pd P c (Qm P g d d) x))
      = ∑ c, ∑ f, Gam P g c x c f * Qm P g f e x - 1 / 2 * S * ∑ f, Gam P g f x f e
        + (∑ c, pd P c (Qm P g c e) x - 1 / 2 * ∑ d, pd P e (Qm P g d d) x) := by
    simp only [Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ => by rw [Finset.sum_mul]
      · simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
    · congr 1
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e2 : ∑ c, ∑ f, Gam P g e x c f * (Qm P g f c x - 1 / 2 * (if f = c then 1 else 0) * S)
      = ∑ c, ∑ f, Gam P g e x c f * Qm P g f c x - 1 / 2 * S * ∑ f, Gam P g f x f e := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by rw [Gam_symm P hU hs hx f f e]; ring
  rw [e1, e2]
  linarith

end Bianchi
end Flexibility
