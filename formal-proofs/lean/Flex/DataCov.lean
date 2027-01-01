import Flex.BoundaryBianchi
import Flex.LocalRigid

/-!
# The Einstein tensor under `C²` maps

`einstein_pull`: `Ψ` is a `C²` map between open sets `A`, `B` of `ℝ⁴` whose matrix of first derivatives `Q = (∂_a Ψ^c)_{ca}` is
invertible, `g` is a `C²` metric on `B`, and the metric `Ψ^*g = Qᵀ (g∘Ψ) Q` is `C²` too (as for an isometry between `C²` metrics). Then
`G[Ψ^*g](x) = Q⁻¹ G[g](Ψ x) Q⁻ᵀ`. `Ψ` need not be injective.

The algebra is that of `RadCovEinstein.lean`, where the changes of coordinates are `C^∞` and have an inverse. It is repeated here because an isometry of `C²` metrics is only assumed to be `C²`. New is `LMap.upgrade`: `∂_c Q = Q Γ̃_c - H_c Q`, so `Q` is
`C²` and `Ψ` is `C³`.
-/

open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Data
namespace Cov
open Loc Bianchi

/-! ## Rules for the derivatives of matrices, at one point -/

/-- All entries of `F` are differentiable at `x`. -/
def DM (F : Pt 4 → Mat4) (x : Pt 4) : Prop := ∀ a b, DifferentiableAt ℝ (fun y => F y a b) x

section rules
variable {F H : Pt 4 → Mat4} {x : Pt 4}

lemma DM.mul (hF : DM F x) (hH : DM H x) : DM (fun y => F y * H y) x := fun a b => by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun c _ => (hF a c).mul (hH c b)

lemma DM.add (hF : DM F x) (hH : DM H x) : DM (fun y => F y + H y) x := fun a b => (hF a b).add (hH a b)

lemma DM.transpose (hF : DM F x) : DM (fun y => (F y)ᵀ) x := fun a b => hF b a

lemma pdM_mul' (hF : DM F x) (hH : DM H x) (e : Fin 4) :
    pdM std e (fun y => F y * H y) x = pdM std e F x * H x + F x * pdM std e H x := by
  ext a b
  have h1 : ∀ c, DifferentiableAt ℝ (fun y => F y a c * H y c b) x := fun c => (hF a c).mul (hH c b)
  have h2 : pdM std e (fun y => F y * H y) x a b = pd std e (fun y => ∑ c, F y a c * H y c b) x := rfl
  rw [h2, pd_sum std Finset.univ fun c _ => h1 c, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => pd_mul std (hF a c) (hH c b)

lemma pdM_add' (hF : DM F x) (hH : DM H x) (e : Fin 4) :
    pdM std e (fun y => F y + H y) x = pdM std e F x + pdM std e H x := by
  ext a b; exact pd_add std (hF a b) (hH a b)

lemma pdM_congr' (h : F =ᶠ[𝓝 x] H) (e : Fin 4) : pdM std e F x = pdM std e H x := by
  ext a b; exact pd_congr std (h.mono fun y hy => by simp only [hy])

/-- `∂_e F⁻¹ = -F⁻¹ (∂_e F) F⁻¹`. -/
lemma pdM_inv' (hF : DM F x) (hd : (F x).det ≠ 0) (e : Fin 4) :
    pdM std e (fun y => (F y)⁻¹) x = -((F x)⁻¹ * pdM std e F x * (F x)⁻¹) := by
  have hu := isUnit_iff_ne_zero.2 hd
  have hi : DM (fun y => (F y)⁻¹) x := B1_inv hF hd
  have h1 := pdM_mul' hi hF e
  have h2 : pdM std e (fun y => (F y)⁻¹ * F y) x = 0 := by
    ext a b
    have h3 : (fun y => ((F y)⁻¹ * F y) a b) =ᶠ[𝓝 x] fun _ => (1 : Mat4) a b := by
      filter_upwards [(B1_det hF).continuousAt.eventually_ne hd] with y hy
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hy)]
    exact (pd_congr std h3).trans (pd_const std e _ x)
  rw [h2] at h1
  have h4 := congrArg (· * (F x)⁻¹) (eq_neg_of_add_eq_zero_left h1.symm)
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, Matrix.neg_mul] using h4

end rules

/-! ## The Christoffel symbols -/

/-- **Uniqueness of the Christoffel symbols.** Matrices `N_c` with `(N_c)^a_b = (N_b)^a_c` and `∂_c g = N_cᵀ g + g N_c`. -/
lemma gam_unique {g : Pt 4 → Mat4} {x : Pt 4} (hd : (g x).det ≠ 0) (hs : (g x).IsSymm) {N : Fin 4 → Mat4}
    (hN : ∀ c a b, N c a b = N b a c) (hc : ∀ c, pdM std c g x = (N c)ᵀ * g x + g x * N c) (c : Fin 4) : Gam std g c x = N c := by
  set L : Fin 4 → Mat4 := fun c => g x * N c with hL
  have hLs : ∀ c a b, L c a b = L b a c := fun c a b => by
    simp only [hL, Matrix.mul_apply]; exact Finset.sum_congr rfl fun d _ => by rw [hN c d b]
  have h1 : ∀ c a b, pd std c (fun z => g z a b) x = L c b a + L c a b := fun c a b => by
    have h2 := congrFun (congrFun (hc c) a) b
    have h3 : (N c)ᵀ * g x = (L c)ᵀ := by simp only [hL]; rw [Matrix.transpose_mul, hs.eq]
    rw [h3] at h2
    exact h2
  have h4 : Low std g c x = (2 : ℝ) • L c := by
    ext a b
    simp only [Low, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, h1]
    rw [hLs b a c, hLs b c a, hLs a b c, hLs a c b, hLs c b a]; ring
  rw [Gam_eq, h4, Matrix.mul_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  simp only [hL]
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd), Matrix.one_mul]
/-! ## The change of coordinates -/

/-- A `C²` map `Ψ : A → B` between open sets with invertible first derivative. -/
structure LMap (A B : Set (Pt 4)) (Ψ : Pt 4 → Pt 4) : Prop where
  isOpen_A : IsOpen A
  isOpen_B : IsOpen B
  smooth : ContDiffOn ℝ 2 Ψ A
  maps : ∀ x ∈ A, Ψ x ∈ B
  det_ne : ∀ x ∈ A, (dM Ψ x).det ≠ 0

/-- The metric `Ψ^*g`: `(Ψ^*g)_{ab} = ∂_a Ψ^c ∂_b Ψ^d g_{cd}∘Ψ`. -/
def pull (Ψ : Pt 4 → Pt 4) (g : Pt 4 → Mat4) (x : Pt 4) : Mat4 := (dM Ψ x)ᵀ * g (Ψ x) * dM Ψ x

section chart
variable {A B : Set (Pt 4)} {Ψ : Pt 4 → Pt 4}

lemma LMap.diff (h : LMap A B Ψ) {x : Pt 4} (hx : x ∈ A) : DifferentiableAt ℝ Ψ x :=
  (h.smooth.contDiffAt (h.isOpen_A.mem_nhds hx)).differentiableAt (by norm_num)

lemma LMap.inv_mul (h : LMap A B Ψ) {x : Pt 4} (hx : x ∈ A) : (dM Ψ x)⁻¹ * dM Ψ x = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (h.det_ne x hx))

lemma LMap.mul_inv (h : LMap A B Ψ) {x : Pt 4} (hx : x ∈ A) : dM Ψ x * (dM Ψ x)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (h.det_ne x hx))

lemma LMap.dM_C1 (h : LMap A B Ψ) (a b : Fin 4) : ContDiffOn ℝ 1 (fun y => dM Ψ y a b) A :=
  contDiffOn_pd_one h.isOpen_A (contDiffOn_pi.1 h.smooth a) b

lemma LMap.dM_DM (h : LMap A B Ψ) {x : Pt 4} (hx : x ∈ A) : DM (dM Ψ) x := fun a b =>
  ((h.dM_C1 a b).contDiffAt (h.isOpen_A.mem_nhds hx)).differentiableAt (by norm_num)

/-- The second derivatives of `Ψ` commute: `∂_c Q_{db} = ∂_b Q_{dc}`. -/
lemma LMap.dM_comm (h : LMap A B Ψ) {x : Pt 4} (hx : x ∈ A) (c d b : Fin 4) :
    pdM std c (dM Ψ) x d b = pdM std b (dM Ψ) x d c :=
  pd_comm std ((contDiffOn_pi.1 h.smooth d).contDiffAt (h.isOpen_A.mem_nhds hx))

/-- The chain rule for a matrix. -/
lemma LMap.pdM_comp (h : LMap A B Ψ) {x : Pt 4} (hx : x ∈ A) {F : Pt 4 → Mat4} (hF : DM F (Ψ x)) (c : Fin 4) :
    pdM std c (fun y => F (Ψ y)) x = ∑ e, dM Ψ x e c • pdM std e F (Ψ x) := by
  ext a b
  rw [Matrix.sum_apply]
  refine (pd_comp_std (F := fun y => F y a b) (hF a b) (h.diff hx) c).trans (Finset.sum_congr rfl fun e _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, mul_comm]; rfl

lemma LMap.DM_comp (h : LMap A B Ψ) {x : Pt 4} (hx : x ∈ A) {F : Pt 4 → Mat4} (hF : DM F (Ψ x)) : DM (fun y => F (Ψ y)) x :=
  fun a b => DifferentiableAt.comp x (g := fun y => F y a b) (hF a b) (h.diff hx)

/-- `H_c = ∑_e Q_{ec} Γ_e∘Ψ`. -/
def Hm (Ψ : Pt 4 → Pt 4) (g : Pt 4 → Mat4) (c : Fin 4) (y : Pt 4) : Mat4 := ∑ e, dM Ψ y e c • Gam std g e (Ψ y)

variable {g : Pt 4 → Mat4} (hg : ∀ y ∈ B, (g y).IsSymm ∧ (g y).det ≠ 0) (hD : ∀ a b, DifferentiableOn ℝ (fun y => g y a b) B)

lemma pullG_symm {y : Pt 4} (h : (g (Ψ y)).IsSymm) : (pull Ψ g y).IsSymm := by
  unfold Matrix.IsSymm pull
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h.eq, Matrix.mul_assoc]

lemma pullG_det {y : Pt 4} : (pull Ψ g y).det = (dM Ψ y).det ^ 2 * (g (Ψ y)).det := by
  unfold pull; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring

include hg hD in
/-- **The Christoffel symbols in the new coordinates.** -/
lemma gam_pull (h : LMap A B Ψ) {x : Pt 4} (hx : x ∈ A) (c : Fin 4) :
    Gam std (pull Ψ g) c x = (dM Ψ x)⁻¹ * (pdM std c (dM Ψ) x + Hm Ψ g c x * dM Ψ x) := by
  have hB := h.maps x hx
  have hgd : DM g (Ψ x) := fun a b => (hD a b).differentiableAt (h.isOpen_B.mem_nhds hB)
  have hQ := h.dM_DM hx
  have hdet : (pull Ψ g x).det ≠ 0 := by
    rw [pullG_det]; exact mul_ne_zero (pow_ne_zero 2 (h.det_ne x hx)) (hg _ hB).2
  have hsG : ∀ e a b, Gam std g e (Ψ x) a b = Gam std g b (Ψ x) a e := fun e a b =>
    Gam_symm std h.isOpen_B (fun y hy => (hg y hy).1) hB a b e
  set Q := dM Ψ x with hQdef
  refine gam_unique hdet (pullG_symm (hg _ hB).1) (N := fun c => Q⁻¹ * (pdM std c (dM Ψ) x + Hm Ψ g c x * Q))
    (fun c a b => ?_) (fun c => ?_) c
  · -- no torsion
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    rw [Matrix.add_apply, Matrix.add_apply, h.dM_comm hx c d b]
    congr 1
    simp only [Hm, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [hsG e d f]; ring
  · -- compatible with the metric
    have h1 : pdM std c (fun y => g (Ψ y)) x = (Hm Ψ g c x)ᵀ * g (Ψ x) + g (Ψ x) * Hm Ψ g c x := by
      rw [h.pdM_comp hx hgd]
      simp only [compat std h.isOpen_B (fun y hy => (hg y hy).1) (fun y hy => (hg y hy).2) hB, Hm, Matrix.transpose_sum,
        Matrix.sum_mul, Matrix.mul_sum, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add, Finset.sum_add_distrib]
    have h2 : pdM std c (pull Ψ g) x = ((pdM std c (dM Ψ) x)ᵀ * g (Ψ x) + Qᵀ * ((Hm Ψ g c x)ᵀ * g (Ψ x) + g (Ψ x) * Hm Ψ g c x)) * Q
        + Qᵀ * g (Ψ x) * pdM std c (dM Ψ) x := by
      rw [← h1, ← pdM_transpose, ← pdM_mul' hQ.transpose (h.DM_comp hx hgd) c]
      exact pdM_mul' (hQ.transpose.mul (h.DM_comp hx hgd)) hQ c
    have h3 : pull Ψ g x * (Q⁻¹ * (pdM std c (dM Ψ) x + Hm Ψ g c x * Q)) = Qᵀ * g (Ψ x) * (pdM std c (dM Ψ) x + Hm Ψ g c x * Q) := by
      show Qᵀ * g (Ψ x) * Q * (Q⁻¹ * _) = _
      rw [Matrix.mul_assoc _ Q, ← Matrix.mul_assoc Q, h.mul_inv hx, Matrix.one_mul]
    have h4 : (Q⁻¹ * (pdM std c (dM Ψ) x + Hm Ψ g c x * Q))ᵀ * pull Ψ g x
        = (Qᵀ * g (Ψ x) * (pdM std c (dM Ψ) x + Hm Ψ g c x * Q))ᵀ := by
      rw [← h3, Matrix.transpose_mul (pull Ψ g x), (pullG_symm (hg _ hB).1).eq]
    rw [h2, h3, h4]
    simp only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_transpose, (hg _ hB).1.eq]
    noncomm_ring
/-! ## An isometry of `C²` metrics is `C³` -/

/-- A differentiable function whose partial derivatives are `C¹` is `C²`. -/
lemma contDiffOn_two {F : Pt 4 → ℝ} (hA : IsOpen A) (hF : DifferentiableOn ℝ F A)
    (h : ∀ c, ContDiffOn ℝ 1 (pd std c F) A) : ContDiffOn ℝ 2 F A := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hA]
  refine ⟨hF, by simp, ?_⟩
  have h1 : ContDiffOn ℝ 1 (fun x => ∑ c, pd std c F x • (ContinuousLinearMap.proj c : Pt 4 →L[ℝ] ℝ)) A :=
    ContDiffOn.sum fun c _ => (h c).smul contDiffOn_const
  refine h1.congr fun x _ => ?_
  ext v
  rw [fderiv_eq_sum, _root_.sum_apply]
  exact Finset.sum_congr rfl fun c _ => by simp [mul_comm]

/-- The Christoffel symbols of a `C²` metric are `C¹`. -/
lemma Gam_C1 {U : Set (Pt 4)} (hU : IsOpen U) {g : Pt 4 → Mat4} (hg : ContDiffOn ℝ 2 g U) (hd : ∀ y ∈ U, (g y).det ≠ 0) (c : Fin 4) :
    ContDiffOn ℝ 1 (Gam std g c) U := by
  refine contDiffOn_mat.2 fun a b => ?_
  have hp : ∀ e a b, ContDiffOn ℝ 1 (pd std e fun z => g z a b) U := fun e a b => contDiffOn_pd_one hU (contDiffOn_entry hg a b) e
  exact contDiffOn_const.mul (ContDiffOn.sum fun d _ => (contDiffOn_entry (contDiffOn_inv (hg.of_le (by norm_num)) hd) a d).mul
    (((hp c d b).add (hp b d c)).sub (hp d c b)))

lemma Gam_congr {g g' : Pt 4 → Mat4} {x : Pt 4} (h : g =ᶠ[𝓝 x] g') (c : Fin 4) : Gam std g c x = Gam std g' c x := by
  have h1 : ∀ e a b, pd std e (fun y => g y a b) x = pd std e (fun y => g' y a b) x := fun e a b =>
    pd_congr std (h.mono fun y hy => by simp only [hy])
  ext a b
  simp only [Gam, christoffel, Matrix.of_apply, h1, h.self_of_nhds]

include hg in
/-- `Q` is `C²`: `∂_c Q = Q Γ̃_c - H_c Q`. -/
lemma LMap.upgrade (h : LMap A B Ψ) (hg2 : ContDiffOn ℝ 2 g B) {g₁ : Pt 4 → Mat4} (hg1 : ContDiffOn ℝ 2 g₁ A)
    (hp : ∀ x ∈ A, pull Ψ g x = g₁ x) (a b : Fin 4) : ContDiffOn ℝ 2 (fun y => dM Ψ y a b) A := by
  have hD : ∀ a b, DifferentiableOn ℝ (fun y => g y a b) B := fun a b => (contDiffOn_entry hg2 a b).differentiableOn (by norm_num)
  have hd1 : ∀ y ∈ A, (g₁ y).det ≠ 0 := fun y hy => by
    rw [← hp y hy, pullG_det]; exact mul_ne_zero (pow_ne_zero 2 (h.det_ne y hy)) (hg _ (h.maps y hy)).2
  have hQ : ContDiffOn ℝ 1 (dM Ψ) A := contDiffOn_mat.2 h.dM_C1
  have hΨ : ContDiffOn ℝ 1 Ψ A := h.smooth.of_le (by norm_num)
  have hH : ∀ c, ContDiffOn ℝ 1 (Hm Ψ g c) A := fun c => ContDiffOn.sum fun e _ =>
    (h.dM_C1 e c).smul ((Gam_C1 h.isOpen_B hg2 (fun y hy => (hg y hy).2) e).comp hΨ h.maps)
  refine contDiffOn_two h.isOpen_A ((h.dM_C1 a b).differentiableOn (by norm_num)) fun c => ?_
  have h1 : ContDiffOn ℝ 1 (fun y => dM Ψ y * Gam std g₁ c y - Hm Ψ g c y * dM Ψ y) A :=
    (contDiffOn_matMul hQ (Gam_C1 h.isOpen_A hg1 hd1 c)).sub (contDiffOn_matMul (hH c) hQ)
  refine (contDiffOn_entry h1 a b).congr fun y hy => ?_
  have h2 : Gam std (pull Ψ g) c y = Gam std g₁ c y :=
    Gam_congr (by filter_upwards [h.isOpen_A.mem_nhds hy] with z hz using hp z hz) c
  have h3 : dM Ψ y * Gam std g₁ c y - Hm Ψ g c y * dM Ψ y = pdM std c (dM Ψ) y := by
    rw [← h2, gam_pull hg hD h hy c, ← Matrix.mul_assoc, h.mul_inv hy, Matrix.one_mul, add_sub_cancel_right]
  show pd std c (fun y => dM Ψ y a b) y = _
  rw [h3]; rfl

/-! ## The curvature -/

/-- The gauge transformation of the curvature, as an identity in the ring of matrices. -/
lemma rm_alg {W Q : Mat4} (hQW : Q * W = 1) (Uc Ud Hc Hd dU dcd ddc : Mat4) :
    (-(W * Uc * W) * (Ud + Hd * Q) + W * (dU + (dcd * Q + Hd * Uc)))
      - (-(W * Ud * W) * (Uc + Hc * Q) + W * (dU + (ddc * Q + Hc * Ud)))
      + W * (Uc + Hc * Q) * (W * (Ud + Hd * Q)) - W * (Ud + Hd * Q) * (W * (Uc + Hc * Q))
      = W * (dcd - ddc + Hc * Hd - Hd * Hc) * Q := by
  have h1 : ∀ Uc Hc Z : Mat4, W * (Uc + Hc * Q) * (W * Z) = W * Uc * W * Z + W * Hc * Z := fun Uc Hc Z => by
    calc W * (Uc + Hc * Q) * (W * Z) = W * Uc * W * Z + W * Hc * (Q * W) * Z := by noncomm_ring
      _ = _ := by rw [hQW, Matrix.mul_one]
  rw [h1, h1]
  noncomm_ring

variable {x : Pt 4} (hG : ∀ e, DM (Gam std g e) (Ψ x))

include hG in
lemma Hm_DM (h : LMap A B Ψ) (hx : x ∈ A) (c : Fin 4) : DM (Hm Ψ g c) x := fun a b => by
  simp only [Hm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact DifferentiableAt.fun_sum fun e _ => (h.dM_DM hx e c).mul (h.DM_comp hx (hG e) a b)

include hG in
/-- The curvature of `H`. -/
lemma Hm_curv (h : LMap A B Ψ) (hx : x ∈ A) (c d : Fin 4) :
    pdM std c (Hm Ψ g d) x - pdM std d (Hm Ψ g c) x + Hm Ψ g c x * Hm Ψ g d x - Hm Ψ g d x * Hm Ψ g c x
      = ∑ e, ∑ f, (dM Ψ x e c * dM Ψ x f d) • Rm std g e f (Ψ x) := by
  have h1 : ∀ c d, pdM std c (Hm Ψ g d) x = ∑ f, pdM std c (dM Ψ) x f d • Gam std g f (Ψ x)
      + ∑ e, ∑ f, (dM Ψ x e c * dM Ψ x f d) • pdM std e (Gam std g f) (Ψ x) := fun c d => by
    ext a b
    have e1 : pdM std c (Hm Ψ g d) x a b = pd std c (fun y => ∑ f, dM Ψ y f d * Gam std g f (Ψ y) a b) x := by
      refine congrArg (fun F => pd std c F x) (funext fun y => ?_)
      simp only [Hm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have e2 := pd_sum std (a := c) (x := x) Finset.univ (F := fun f y => dM Ψ y f d * Gam std g f (Ψ y) a b)
      fun f _ => (h.dM_DM hx f d).mul (h.DM_comp hx (hG f) a b)
    rw [e1, e2, Finset.sum_comm (f := fun e f =>
      (dM Ψ x e c * dM Ψ x f d) • pdM std e (Gam std g f) (Ψ x)), ← Finset.sum_add_distrib, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [pd_mul std (h.dM_DM hx f d) (h.DM_comp hx (hG f) a b), pd_comp_std (F := fun y => Gam std g f y a b) (hG f a b) (h.diff hx) c,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    simp only [pdM, dM, Matrix.of_apply]; ring
  have h2 : ∀ c d, Hm Ψ g c x * Hm Ψ g d x
      = ∑ e, ∑ f, (dM Ψ x e c * dM Ψ x f d) • (Gam std g e (Ψ x) * Gam std g f (Ψ x)) := fun c d => by
    simp only [Hm, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun f _ => by rw [smul_smul, mul_comm]
  have h3 : ∑ f, pdM std c (dM Ψ) x f d • Gam std g f (Ψ x) = ∑ f, pdM std d (dM Ψ) x f c • Gam std g f (Ψ x) :=
    Finset.sum_congr rfl fun f _ => by rw [h.dM_comm hx c f d]
  have h4 : ∀ T : Fin 4 → Fin 4 → Mat4, ∑ e, ∑ f, (dM Ψ x e d * dM Ψ x f c) • T e f
      = ∑ e, ∑ f, (dM Ψ x e c * dM Ψ x f d) • T f e := fun T => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by rw [mul_comm]
  rw [h1 c d, h1 d c, h2 c d, h2 d c, h3, h4, h4, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← smul_sub, ← smul_add, ← smul_sub]; rfl

variable (h3 : ∀ a b, ContDiffOn ℝ 2 (fun y => dM Ψ y a b) A)

include hg hD hG h3 in
/-- **The curvature in the new coordinates.** -/
lemma rm_pull (h : LMap A B Ψ) (hx : x ∈ A) (c d : Fin 4) :
    Rm std (pull Ψ g) c d x = (dM Ψ x)⁻¹ * (∑ e, ∑ f, (dM Ψ x e c * dM Ψ x f d) • Rm std g e f (Ψ x)) * dM Ψ x := by
  have hQ := h.dM_DM hx
  have hW : DM (fun y => (dM Ψ y)⁻¹) x := B1_inv hQ (h.det_ne x hx)
  have hU : ∀ c, DM (pdM std c (dM Ψ)) x := fun c a b =>
    ((contDiffOn_pd_one h.isOpen_A (h3 a b) c).contDiffAt (h.isOpen_A.mem_nhds hx)).differentiableAt (by norm_num)
  have hH := Hm_DM hG h hx
  have hp : ∀ c d, pdM std c (Gam std (pull Ψ g) d) x
      = -((dM Ψ x)⁻¹ * pdM std c (dM Ψ) x * (dM Ψ x)⁻¹) * (pdM std d (dM Ψ) x + Hm Ψ g d x * dM Ψ x)
        + (dM Ψ x)⁻¹ * (pdM std c (pdM std d (dM Ψ)) x + (pdM std c (Hm Ψ g d) x * dM Ψ x + Hm Ψ g d x * pdM std c (dM Ψ) x)) :=
    fun c d => by
    have e1 : Gam std (pull Ψ g) d =ᶠ[𝓝 x] fun y => (dM Ψ y)⁻¹ * (pdM std d (dM Ψ) y + Hm Ψ g d y * dM Ψ y) := by
      filter_upwards [h.isOpen_A.mem_nhds hx] with y hy using gam_pull hg hD h hy d
    rw [pdM_congr' e1, pdM_mul' hW ((hU d).add ((hH d).mul hQ)), pdM_inv' hQ (h.det_ne x hx),
      pdM_add' (hU d) ((hH d).mul hQ), pdM_mul' (hH d) hQ]
  have hcomm : pdM std d (pdM std c (dM Ψ)) x = pdM std c (pdM std d (dM Ψ)) x := by
    ext a b
    exact pd_comm std ((h3 a b).contDiffAt (h.isOpen_A.mem_nhds hx))
  unfold Rm
  rw [hp c d, hp d c, hcomm, gam_pull hg hD h hx c, gam_pull hg hD h hx d, rm_alg (h.mul_inv hx), Hm_curv hG h hx]
  rfl

/-- The Ricci tensor as a matrix. -/
def ricM (g : Pt 4 → Mat4) (y : Pt 4) : Mat4 := Matrix.of fun b c => ricci std g y b c

include hg hD hG h3 in
/-- **The Ricci tensor in the new coordinates.** -/
lemma ricci_pull (h : LMap A B Ψ) (hx : x ∈ A) : ricM (pull Ψ g) x = (dM Ψ x)ᵀ * ricM g (Ψ x) * dM Ψ x := by
  have hB := h.maps x hx
  have hs : ∀ y ∈ A, (pull Ψ g y).IsSymm := fun y hy => pullG_symm (hg _ (h.maps y hy)).1
  set Q := dM Ψ x with hQdef
  ext b c
  have e1 : ∀ a, Rm std (pull Ψ g) a c x a b
      = ∑ e, ∑ f, Q f c * (Q e a * (Q⁻¹ * (Rm std g e f (Ψ x) * Q)) a b) := fun a => by
    rw [rm_pull hg hD hG h3 h hx]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_assoc]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  have e2 : ∀ e f, ∑ a, Q e a * (Q⁻¹ * (Rm std g e f (Ψ x) * Q)) a b = (Rm std g e f (Ψ x) * Q) e b := fun e f => by
    rw [← Matrix.mul_apply, ← Matrix.mul_assoc, h.mul_inv hx, Matrix.one_mul]
  have e3 : ricM (pull Ψ g) x b c = ∑ f, Q f c * ∑ e, (Rm std g e f (Ψ x) * Q) e b := by
    show ricci std (pull Ψ g) x b c = _
    rw [ricci_eq std h.isOpen_A hs hx]
    simp only [e1]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))) (t := (Finset.univ : Finset (Fin 4)))
      (f := fun (a f : Fin 4) => Q f c * (Q _ a * _)), ← Finset.mul_sum, e2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ => by rw [Finset.mul_sum]
  rw [e3, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [mul_comm]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ricM, Matrix.of_apply, ricci_eq std h.isOpen_B (fun y hy => (hg y hy).1) hB,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by ring

end chart

/-! ## The Einstein tensor -/

/-- The Einstein tensor in the notation of matrices. -/
lemma einstein_mat (g : Pt 4 → Mat4) (x : Pt 4) : einstein std g x
    = (g x)⁻¹ * (ricM g x - (1 / 2 * (((g x)⁻¹)ᵀ * ricM g x).trace) • g x) * ((g x)⁻¹)ᵀ := by
  have h1 : scalarCurv std g x = (((g x)⁻¹)ᵀ * ricM g x).trace := by
    simp only [scalarCurv, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ricM, Matrix.of_apply]
    rw [Finset.sum_comm]
  ext a b
  rw [← h1]
  simp only [einstein, einsteinLow, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, ricM, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
/-- **The Einstein tensor under a `C²` map** for which `g` and `Ψ^*g` are `C²` metrics. -/
theorem einstein_pull {A B : Set (Pt 4)} {Ψ : Pt 4 → Pt 4} (h : LMap A B Ψ) {g g₁ : Pt 4 → Mat4}
    (hg : ∀ y ∈ B, (g y).IsSymm ∧ (g y).det ≠ 0) (hg2 : ContDiffOn ℝ 2 g B) (hg1 : ContDiffOn ℝ 2 g₁ A)
    (hp : ∀ x ∈ A, pull Ψ g x = g₁ x) {x : Pt 4} (hx : x ∈ A) :
    einstein std (pull Ψ g) x = (dM Ψ x)⁻¹ * einstein std g (Ψ x) * ((dM Ψ x)⁻¹)ᵀ := by
  have hD : ∀ a b, DifferentiableOn ℝ (fun y => g y a b) B := fun a b => (contDiffOn_entry hg2 a b).differentiableOn (by norm_num)
  have hG : ∀ e, DM (Gam std g e) (Ψ x) := fun e a b =>
    ((contDiffOn_entry (Gam_C1 h.isOpen_B hg2 (fun y hy => (hg y hy).2) e) a b).contDiffAt
      (h.isOpen_B.mem_nhds (h.maps x hx))).differentiableAt (by norm_num)
  have hR := ricci_pull hg hD hG (h.upgrade hg hg2 hg1 hp) h hx
  have hQW := h.mul_inv hx
  have hWQ := h.inv_mul hx
  set Q := dM Ψ x with hQdef
  set W := Q⁻¹ with hW
  set G := g (Ψ x) with hGdef
  set R := ricM g (Ψ x) with hRdef
  have hWQt : Wᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQW, Matrix.transpose_one]
  have hinv : (pull Ψ g x)⁻¹ = W * G⁻¹ * Wᵀ := by
    show (Qᵀ * G * Q)⁻¹ = _
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  have htr : (((pull Ψ g x)⁻¹)ᵀ * ricM (pull Ψ g) x).trace = ((G⁻¹)ᵀ * R).trace := by
    rw [hinv, hR]
    have h1 : (W * G⁻¹ * Wᵀ)ᵀ * (Qᵀ * R * Q) = W * ((G⁻¹)ᵀ * R * Q) := by
      calc (W * G⁻¹ * Wᵀ)ᵀ * (Qᵀ * R * Q) = W * (G⁻¹)ᵀ * (Wᵀ * Qᵀ) * R * Q := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = _ := by rw [hWQt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm, Matrix.mul_assoc _ Q W, hQW, Matrix.mul_one]
  rw [einstein_mat, einstein_mat, htr, hR, hinv]
  set s := 1 / 2 * ((G⁻¹)ᵀ * R).trace
  show W * G⁻¹ * Wᵀ * (Qᵀ * R * Q - s • (Qᵀ * G * Q)) * (W * G⁻¹ * Wᵀ)ᵀ = W * (G⁻¹ * (R - s • G) * (G⁻¹)ᵀ) * Wᵀ
  have h2 : Qᵀ * R * Q - s • (Qᵀ * G * Q) = Qᵀ * (R - s • G) * Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [h2]
  calc W * G⁻¹ * Wᵀ * (Qᵀ * (R - s • G) * Q) * (W * G⁻¹ * Wᵀ)ᵀ
      = W * G⁻¹ * (Wᵀ * Qᵀ) * (R - s • G) * (Q * W) * (G⁻¹)ᵀ * Wᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = _ := by rw [hWQt, hQW, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]

end Cov
end Data
end Flexibility
