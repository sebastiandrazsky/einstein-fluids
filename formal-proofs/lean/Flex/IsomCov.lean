import Flex.BoundaryBianchi
import Flex.LocalRigid
import Flex.ShockGas

/-!
# The Einstein tensor under isometries that are only `C²`

`C2Iso A B ψ g₁ g₂`: `ψ : A → B` is `C²` and `ψ^* g₂ = g₁`; the metrics are symmetric, not degenerate and differentiable. No inverse map
and no third derivative of `ψ` is assumed. With `Q = (∂_a ψ^c)_{ca}`, `(Γ_c)^a_b = Γ^a_{cb}` and `H_c = ∑_e Q_{ec} Γ_e[g₂]∘ψ`:

1. `∂_c Q = Q Γ_c[g₁] - H_c Q` (`C2Iso.dQ`). So `Q` is as regular as the Christoffel symbols: `ψ` is `C³` where the metrics are `C²`.
2. `∂_c ∂_d Q = ∂_d ∂_c Q` at a point where the `Γ` are differentiable. This is `Q R_{cd}[g₁] = (∑ Q_{ec} Q_{fd} R_{ef}[g₂]∘ψ) Q` (`C2Iso.rm`).
3. The contraction gives the Ricci tensor (`C2Iso.ricci`) and the Einstein tensor (`C2Iso.einstein`).

The matrix calculus is the one of `BoundaryBianchi.lean`. `RadCovEinstein.lean` has the same theorem for `C^∞` changes of coordinates;
some steps of the proof there are used again here.
-/

open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Isom
open Loc Bianchi Shock

/-! ## Rules for derivatives at one point -/

/-- All entries of `F` are differentiable at `x`. -/
def DM (F : Pt 4 → Mat4) (x : Pt 4) : Prop := ∀ a b, DifferentiableAt ℝ (fun y => F y a b) x

section rules
variable {F H : Pt 4 → Mat4} {x : Pt 4}

lemma DM.mul (hF : DM F x) (hH : DM H x) : DM (fun y => F y * H y) x := fun a b => by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun c _ => (hF a c).mul (hH c b)

lemma DM.sub (hF : DM F x) (hH : DM H x) : DM (fun y => F y - H y) x := fun a b => (hF a b).sub (hH a b)

lemma DM.transpose (hF : DM F x) : DM (fun y => (F y)ᵀ) x := fun a b => hF b a

lemma DM.congr (hF : DM F x) (h : H =ᶠ[𝓝 x] F) : DM H x := fun a b =>
  (hF a b).congr_of_eventuallyEq (h.mono fun y hy => by simp only [hy])

lemma pdM_mul' (hF : DM F x) (hH : DM H x) (e : Fin 4) :
    pdM std e (fun y => F y * H y) x = pdM std e F x * H x + F x * pdM std e H x := by
  ext a b
  have h1 : ∀ c, DifferentiableAt ℝ (fun y => F y a c * H y c b) x := fun c => (hF a c).mul (hH c b)
  have h2 : pdM std e (fun y => F y * H y) x a b = pd std e (fun y => ∑ c, F y a c * H y c b) x := rfl
  rw [h2, pd_sum std Finset.univ fun c _ => h1 c, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => pd_mul std (hF a c) (hH c b)

lemma pdM_sub' (hF : DM F x) (hH : DM H x) (e : Fin 4) :
    pdM std e (fun y => F y - H y) x = pdM std e F x - pdM std e H x := by
  ext a b; exact Flexibility.pd_sub std (hF a b) (hH a b)

lemma pdM_congr' (h : F =ᶠ[𝓝 x] H) (e : Fin 4) : pdM std e F x = pdM std e H x := by
  ext a b; exact pd_congr std (h.mono fun y hy => by simp only [hy])

end rules

/-- **Second derivatives commute** at a point where the first derivatives are differentiable. -/
lemma pd_comm_of_diff {f : Pt 4 → ℝ} {x : Pt 4} (h1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (h2 : ∀ c, DifferentiableAt ℝ (pd std c f) x) (c d : Fin 4) :
    pd std c (pd std d f) x = pd std d (pd std c f) x := by
  have h3 : fderiv ℝ f = fun y => ∑ a, pd std a f y • (ContinuousLinearMap.proj a : Pt 4 →L[ℝ] ℝ) := by
    funext y; ext v
    rw [fderiv_eq_sum, _root_.sum_apply]
    exact Finset.sum_congr rfl fun a _ => by
      rw [_root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
  have h4 : DifferentiableAt ℝ (fderiv ℝ f) x := by
    rw [h3]; exact DifferentiableAt.fun_sum fun a _ => (h2 a).smul_const _
  have h5 : ∀ c d, pd std c (pd std d f) x = fderiv ℝ (fderiv ℝ f) x (std c) (std d) := fun c d => by
    have h6 : HasFDerivAt (pd std d f) ((ContinuousLinearMap.apply ℝ ℝ (std d)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (std d)).hasFDerivAt.comp x h4.hasFDerivAt
    rw [pd, h6.fderiv]; rfl
  rw [h5, h5]
  exact second_derivative_symmetric_of_eventually (h1.mono fun y hy => hy.hasFDerivAt) h4.hasFDerivAt _ _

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

/-! ## Isometries -/

/-- `ψ : A → B` is a `C²` map with `ψ^* g₂ = g₁`; the metrics are symmetric and not degenerate, `g₂` is differentiable. -/
structure C2Iso (A B : Set (Pt 4)) (ψ : Pt 4 → Pt 4) (g₁ g₂ : Pt 4 → Mat4) : Prop where
  isOpen_A : IsOpen A
  isOpen_B : IsOpen B
  smooth : ContDiffOn ℝ 2 ψ A
  maps : ∀ x ∈ A, ψ x ∈ B
  pull : ∀ x ∈ A, g₁ x = (dM ψ x)ᵀ * g₂ (ψ x) * dM ψ x
  nd₁ : ∀ x ∈ A, (g₁ x).IsSymm ∧ (g₁ x).det ≠ 0
  nd₂ : ∀ y ∈ B, (g₂ y).IsSymm ∧ (g₂ y).det ≠ 0
  diff₂ : ∀ a b, DifferentiableOn ℝ (fun y => g₂ y a b) B

/-- `H_c = ∑_e Q_{ec} Γ_e∘ψ`. -/
def Hm (ψ : Pt 4 → Pt 4) (g : Pt 4 → Mat4) (c : Fin 4) (y : Pt 4) : Mat4 := ∑ e, dM ψ y e c • Gam std g e (ψ y)

namespace C2Iso
variable {A B : Set (Pt 4)} {ψ : Pt 4 → Pt 4} {g₁ g₂ : Pt 4 → Mat4} (h : C2Iso A B ψ g₁ g₂) {x : Pt 4} (hx : x ∈ A)
include h hx

lemma diff : DifferentiableAt ℝ ψ x :=
  (h.smooth.contDiffAt (h.isOpen_A.mem_nhds hx)).differentiableAt (by norm_num)

lemma det_ne : (dM ψ x).det ≠ 0 := fun h0 => (h.nd₁ x hx).2 (by
  rw [h.pull x hx, Matrix.det_mul, h0, mul_zero])

lemma mul_inv : dM ψ x * (dM ψ x)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (h.det_ne hx))
lemma inv_mul : (dM ψ x)⁻¹ * dM ψ x = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (h.det_ne hx))

lemma dM_DM : DM (dM ψ) x := fun a b =>
  ((contDiffOn_pd_one h.isOpen_A (contDiffOn_pi.1 h.smooth a) b).contDiffAt (h.isOpen_A.mem_nhds hx)).differentiableAt (by norm_num)

/-- The second derivatives of `ψ` commute: `∂_c Q_{db} = ∂_b Q_{dc}`. -/
lemma dM_comm (c d b : Fin 4) : pdM std c (dM ψ) x d b = pdM std b (dM ψ) x d c :=
  pd_comm std ((contDiffOn_pi.1 h.smooth d).contDiffAt (h.isOpen_A.mem_nhds hx))

/-- The chain rule for a matrix. -/
lemma pdM_comp {F : Pt 4 → Mat4} (hF : DM F (ψ x)) (c : Fin 4) :
    pdM std c (fun y => F (ψ y)) x = ∑ e, dM ψ x e c • pdM std e F (ψ x) := by
  ext a b
  rw [Matrix.sum_apply]
  refine (pd_comp_std (F := fun y => F y a b) (hF a b) (h.diff hx) c).trans (Finset.sum_congr rfl fun e _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, mul_comm]; rfl

lemma DM_comp {F : Pt 4 → Mat4} (hF : DM F (ψ x)) : DM (fun y => F (ψ y)) x := fun a b =>
  DifferentiableAt.comp x (g := fun y => F y a b) (hF a b) (h.diff hx)

/-- **The first derivatives of `Q`.** `∂_c Q = Q Γ_c[g₁] - H_c Q`; in coordinates `∂_c∂_bψ^a = ∂_dψ^a Γ^d_{cb} - Γ'^a_{ef}(ψ) ∂_cψ^e ∂_bψ^f`. -/
theorem dQ (c : Fin 4) : pdM std c (dM ψ) x = dM ψ x * Gam std g₁ c x - Hm ψ g₂ c x * dM ψ x := by
  have hB := h.maps x hx
  have hgd : DM g₂ (ψ x) := fun a b => (h.diff₂ a b).differentiableAt (h.isOpen_B.mem_nhds hB)
  have hQ := h.dM_DM hx
  have hsG : ∀ e a b, Gam std g₂ e (ψ x) a b = Gam std g₂ b (ψ x) a e := fun e a b =>
    Gam_symm std h.isOpen_B (fun y hy => (h.nd₂ y hy).1) hB a b e
  set Q := dM ψ x with hQdef
  have key : Gam std g₁ c x = Q⁻¹ * (pdM std c (dM ψ) x + Hm ψ g₂ c x * Q) := by
    refine gam_unique (h.nd₁ x hx).2 (h.nd₁ x hx).1 (N := fun c => Q⁻¹ * (pdM std c (dM ψ) x + Hm ψ g₂ c x * Q))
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
      have h1 : pdM std c (fun y => g₂ (ψ y)) x = (Hm ψ g₂ c x)ᵀ * g₂ (ψ x) + g₂ (ψ x) * Hm ψ g₂ c x := by
        rw [h.pdM_comp hx hgd]
        simp only [compat std h.isOpen_B (fun y hy => (h.nd₂ y hy).1) (fun y hy => (h.nd₂ y hy).2) hB, Hm, Matrix.transpose_sum,
          Matrix.sum_mul, Matrix.mul_sum, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add, Finset.sum_add_distrib]
      have h2 : pdM std c g₁ x = ((pdM std c (dM ψ) x)ᵀ * g₂ (ψ x) + Qᵀ * ((Hm ψ g₂ c x)ᵀ * g₂ (ψ x) + g₂ (ψ x) * Hm ψ g₂ c x)) * Q
          + Qᵀ * g₂ (ψ x) * pdM std c (dM ψ) x := by
        rw [pdM_congr' (H := fun y => (dM ψ y)ᵀ * g₂ (ψ y) * dM ψ y) (by
          filter_upwards [h.isOpen_A.mem_nhds hx] with y hy using h.pull y hy), ← h1, ← pdM_transpose,
          ← pdM_mul' hQ.transpose (h.DM_comp hx hgd) c]
        exact pdM_mul' (hQ.transpose.mul (h.DM_comp hx hgd)) hQ c
      have h3 : g₁ x * (Q⁻¹ * (pdM std c (dM ψ) x + Hm ψ g₂ c x * Q)) = Qᵀ * g₂ (ψ x) * (pdM std c (dM ψ) x + Hm ψ g₂ c x * Q) := by
        rw [h.pull x hx, Matrix.mul_assoc _ Q, ← Matrix.mul_assoc Q, h.mul_inv hx, Matrix.one_mul]
      have h4 : (Q⁻¹ * (pdM std c (dM ψ) x + Hm ψ g₂ c x * Q))ᵀ * g₁ x
          = (Qᵀ * g₂ (ψ x) * (pdM std c (dM ψ) x + Hm ψ g₂ c x * Q))ᵀ := by
        rw [← h3, Matrix.transpose_mul (g₁ x), (h.nd₁ x hx).1.eq]
      rw [h2, h3, h4]
      simp only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_transpose, (h.nd₂ _ hB).1.eq]
      noncomm_ring
  rw [key, ← Matrix.mul_assoc, h.mul_inv hx, Matrix.one_mul, add_sub_cancel_right]

/-! ## The curvature -/

variable (hG₂ : ∀ e, DM (Gam std g₂ e) (ψ x))
include hG₂

lemma Hm_DM (c : Fin 4) : DM (Hm ψ g₂ c) x := fun a b => by
  simp only [Hm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact DifferentiableAt.fun_sum fun e _ => (h.dM_DM hx e c).mul (h.DM_comp hx (hG₂ e) a b)

/-- The curvature of `H`. -/
lemma Hm_curv (c d : Fin 4) :
    pdM std c (Hm ψ g₂ d) x - pdM std d (Hm ψ g₂ c) x + Hm ψ g₂ c x * Hm ψ g₂ d x - Hm ψ g₂ d x * Hm ψ g₂ c x
      = ∑ e, ∑ f, (dM ψ x e c * dM ψ x f d) • Rm std g₂ e f (ψ x) := by
  have h1 : ∀ c d, pdM std c (Hm ψ g₂ d) x = ∑ f, pdM std c (dM ψ) x f d • Gam std g₂ f (ψ x)
      + ∑ e, ∑ f, (dM ψ x e c * dM ψ x f d) • pdM std e (Gam std g₂ f) (ψ x) := fun c d => by
    ext a b
    have e1 : pdM std c (Hm ψ g₂ d) x a b = pd std c (fun y => ∑ f, dM ψ y f d * Gam std g₂ f (ψ y) a b) x := by
      refine congrArg (fun F => pd std c F x) (funext fun y => ?_)
      simp only [Hm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have e2 := pd_sum std (a := c) (x := x) Finset.univ (F := fun f y => dM ψ y f d * Gam std g₂ f (ψ y) a b)
      fun f _ => (h.dM_DM hx f d).mul (h.DM_comp hx (hG₂ f) a b)
    rw [e1, e2, Finset.sum_comm (f := fun e f =>
      (dM ψ x e c * dM ψ x f d) • pdM std e (Gam std g₂ f) (ψ x)), ← Finset.sum_add_distrib, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [pd_mul std (h.dM_DM hx f d) (h.DM_comp hx (hG₂ f) a b), pd_comp_std (F := fun y => Gam std g₂ f y a b) (hG₂ f a b) (h.diff hx) c,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    simp only [pdM, dM, Matrix.of_apply]; ring
  have h2 : ∀ c d, Hm ψ g₂ c x * Hm ψ g₂ d x
      = ∑ e, ∑ f, (dM ψ x e c * dM ψ x f d) • (Gam std g₂ e (ψ x) * Gam std g₂ f (ψ x)) := fun c d => by
    simp only [Hm, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun f _ => by rw [smul_smul, mul_comm]
  have h3 : ∑ f, pdM std c (dM ψ) x f d • Gam std g₂ f (ψ x) = ∑ f, pdM std d (dM ψ) x f c • Gam std g₂ f (ψ x) :=
    Finset.sum_congr rfl fun f _ => by rw [h.dM_comm hx c f d]
  have h4 : ∀ T : Fin 4 → Fin 4 → Mat4, ∑ e, ∑ f, (dM ψ x e d * dM ψ x f c) • T e f
      = ∑ e, ∑ f, (dM ψ x e c * dM ψ x f d) • T f e := fun T => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by rw [mul_comm]
  rw [h1 c d, h1 d c, h2 c d, h2 d c, h3, h4, h4, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← smul_sub, ← smul_add, ← smul_sub]; rfl

variable (hG₁ : ∀ e, DM (Gam std g₁ e) x)
include hG₁

/-- **The curvature.** `R_{cd}[g₁] = Q⁻¹ (∑ Q_{ec} Q_{fd} R_{ef}[g₂]∘ψ) Q`. The third derivatives of `ψ` exist by `dQ`, and they commute. -/
theorem rm (c d : Fin 4) :
    Rm std g₁ c d x = (dM ψ x)⁻¹ * (∑ e, ∑ f, (dM ψ x e c * dM ψ x f d) • Rm std g₂ e f (ψ x)) * dM ψ x := by
  have hQ := h.dM_DM hx
  have hH := h.Hm_DM hx hG₂
  have e0 : ∀ d, pdM std d (dM ψ) =ᶠ[𝓝 x] fun y => dM ψ y * Gam std g₁ d y - Hm ψ g₂ d y * dM ψ y := fun d => by
    filter_upwards [h.isOpen_A.mem_nhds hx] with y hy using h.dQ hy d
  have hr : ∀ d, DM (fun y => dM ψ y * Gam std g₁ d y - Hm ψ g₂ d y * dM ψ y) x := fun d =>
    (hQ.mul (hG₁ d)).sub ((hH d).mul hQ)
  have hU : ∀ d, DM (pdM std d (dM ψ)) x := fun d => (hr d).congr (e0 d)
  have hcomm : pdM std c (pdM std d (dM ψ)) x = pdM std d (pdM std c (dM ψ)) x := by
    ext a b
    exact pd_comm_of_diff (f := fun y => dM ψ y a b) (by
      filter_upwards [h.isOpen_A.mem_nhds hx] with y hy using h.dM_DM hy a b) (fun e => hU e a b) c d
  have hp : ∀ c d, pdM std c (pdM std d (dM ψ)) x
      = (dM ψ x * Gam std g₁ c x - Hm ψ g₂ c x * dM ψ x) * Gam std g₁ d x + dM ψ x * pdM std c (Gam std g₁ d) x
        - (pdM std c (Hm ψ g₂ d) x * dM ψ x + Hm ψ g₂ d x * (dM ψ x * Gam std g₁ c x - Hm ψ g₂ c x * dM ψ x)) := fun c d => by
    rw [pdM_congr' (e0 d), pdM_sub' (hQ.mul (hG₁ d)) ((hH d).mul hQ), pdM_mul' hQ (hG₁ d), pdM_mul' (hH d) hQ, h.dQ hx c]
  rw [hp c d, hp d c] at hcomm
  have h1 : dM ψ x * Rm std g₁ c d x = (pdM std c (Hm ψ g₂ d) x - pdM std d (Hm ψ g₂ c) x + Hm ψ g₂ c x * Hm ψ g₂ d x
      - Hm ψ g₂ d x * Hm ψ g₂ c x) * dM ψ x := by
    rw [← sub_eq_zero] at hcomm ⊢
    rw [← hcomm]; unfold Rm; noncomm_ring
  rw [← h.Hm_curv hx hG₂ c d, Matrix.mul_assoc, ← h1, ← Matrix.mul_assoc, h.inv_mul hx, Matrix.one_mul]

/-- The Ricci tensor as a matrix. -/
def _root_.Flexibility.Isom.ricM (g : Pt 4 → Mat4) (y : Pt 4) : Mat4 := Matrix.of fun b c => ricci std g y b c

/-- **The Ricci tensor is natural.** -/
theorem ricci : ricM g₁ x = (dM ψ x)ᵀ * ricM g₂ (ψ x) * dM ψ x := by
  have hB := h.maps x hx
  set Q := dM ψ x with hQdef
  ext b c
  have e1 : ∀ a, Rm std g₁ a c x a b
      = ∑ e, ∑ f, Q f c * (Q e a * (Q⁻¹ * (Rm std g₂ e f (ψ x) * Q)) a b) := fun a => by
    rw [h.rm hx hG₂ hG₁]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_assoc]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  have e2 : ∀ e f, ∑ a, Q e a * (Q⁻¹ * (Rm std g₂ e f (ψ x) * Q)) a b = (Rm std g₂ e f (ψ x) * Q) e b := fun e f => by
    rw [← Matrix.mul_apply, ← Matrix.mul_assoc, h.mul_inv hx, Matrix.one_mul]
  have e3 : ricM g₁ x b c = ∑ f, Q f c * ∑ e, (Rm std g₂ e f (ψ x) * Q) e b := by
    show Flexibility.ricci std g₁ x b c = _
    rw [ricci_eq std h.isOpen_A (fun y hy => (h.nd₁ y hy).1) hx]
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
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ricM, Matrix.of_apply, ricci_eq std h.isOpen_B (fun y hy => (h.nd₂ y hy).1) hB,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by ring

end C2Iso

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

/-- `g` is **twice differentiable at the point `x`**. -/
def D2At (g : Pt 4 → Mat4) (x : Pt 4) : Prop :=
  ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x ∧ DifferentiableAt ℝ (fderiv ℝ fun y => g y a b) x

lemma D2At.of_contDiffAt {g : Pt 4 → Mat4} {x : Pt 4} (h : ContDiffAt ℝ 2 g x) : D2At g x := fun a b => by
  obtain ⟨U, hU, hg⟩ := h.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 (by simpa using hU : U ∈ 𝓝 x)
  have h1 := contDiffOn_entry (hg.mono hVU) a b
  have h2 := h1.contDiffAt (hVo.mem_nhds hxV)
  exact ⟨h2.differentiableAt (by norm_num), (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)⟩

/-- The Christoffel symbols are differentiable where the metric is twice differentiable. -/
lemma D2At.gam {g : Pt 4 → Mat4} {x : Pt 4} (h : D2At g x) (hd : (g x).det ≠ 0) (e : Fin 4) : DM (Gam std g e) x := fun a b => by
  have hp : ∀ f a b, DifferentiableAt ℝ (pd std f fun y => g y a b) x := fun f a b =>
    (h a b).2.clm_apply (differentiableAt_const _)
  have h1 := B1_inv (fun a b => (h a b).1) hd
  show DifferentiableAt ℝ (fun y => christoffel std g y a e b) x
  unfold christoffel
  exact (DifferentiableAt.fun_sum fun d _ => (h1 a d).fun_mul (((hp _ _ _).fun_add (hp _ _ _)).fun_sub (hp _ _ _))).const_mul _

section
variable {A B : Set (Pt 4)} {ψ : Pt 4 → Pt 4} {g₁ g₂ : Pt 4 → Mat4} (h : C2Iso A B ψ g₁ g₂) {x : Pt 4} (hx : x ∈ A)
  (h₁ : D2At g₁ x) (h₂ : D2At g₂ (ψ x))
include h hx h₁ h₂

/-- **The Einstein tensor is natural under `C²` isometries**: `G[g₁](x) = Q⁻¹ G[g₂](ψ x) Q⁻ᵀ`, `Q = Dψ(x)`, at every point where the two
metrics are twice differentiable. -/
theorem C2Iso.einstein : einstein std g₁ x = (dM ψ x)⁻¹ * einstein std g₂ (ψ x) * ((dM ψ x)⁻¹)ᵀ := by
  have hB := h.maps x hx
  have hR := h.ricci hx (h₂.gam (h.nd₂ _ hB).2) (h₁.gam (h.nd₁ x hx).2)
  have hP := h.pull x hx
  have hQW := h.mul_inv hx
  set Q := dM ψ x with hQdef
  set W := Q⁻¹ with hW
  set G := g₂ (ψ x) with hGdef
  set R := ricM g₂ (ψ x) with hRdef
  have hWQt : Wᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQW, Matrix.transpose_one]
  have hinv : (g₁ x)⁻¹ = W * G⁻¹ * Wᵀ := by
    rw [hP, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  have htr : (((g₁ x)⁻¹)ᵀ * ricM g₁ x).trace = ((G⁻¹)ᵀ * R).trace := by
    rw [hinv, hR]
    have h1 : (W * G⁻¹ * Wᵀ)ᵀ * (Qᵀ * R * Q) = W * ((G⁻¹)ᵀ * R * Q) := by
      calc (W * G⁻¹ * Wᵀ)ᵀ * (Qᵀ * R * Q) = W * (G⁻¹)ᵀ * (Wᵀ * Qᵀ) * R * Q := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = _ := by rw [hWQt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm, Matrix.mul_assoc _ Q W, hQW, Matrix.mul_one]
  rw [einstein_mat, einstein_mat, htr, hR, hinv, hP]
  set s := 1 / 2 * ((G⁻¹)ᵀ * R).trace
  show _ = W * (G⁻¹ * (R - s • G) * (G⁻¹)ᵀ) * Wᵀ
  have h2 : Qᵀ * R * Q - s • (Qᵀ * G * Q) = Qᵀ * (R - s • G) * Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [h2]
  calc W * G⁻¹ * Wᵀ * (Qᵀ * (R - s • G) * Q) * (W * G⁻¹ * Wᵀ)ᵀ
      = W * G⁻¹ * (Wᵀ * Qᵀ) * (R - s • G) * (Q * W) * (G⁻¹)ᵀ * Wᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = _ := by rw [hWQt, hQW, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- **Energy density and pressure are invariant.** If the energy tensors that the two metrics define are those of perfect fluids at `x` and at
`ψ(x)`, the fluids have the same energy density and pressure there. Nothing is assumed about the relation of the fluids. -/
theorem C2Iso.fluid (hl : IsLorentzian (g₁ x)) {ε p ε' p' : ℝ} {u u' : Vec4}
    (e₁ : energy std g₁ x = fluidT (g₁ x) ε p u) (e₂ : energy std g₂ (ψ x) = fluidT (g₂ (ψ x)) ε' p' u')
    (hu : ip (g₁ x) u u = -1) (hu' : ip (g₂ (ψ x)) u' u' = -1) : ε = ε' ∧ p = p' := by
  have hE := h.einstein hx h₁ h₂
  have hP := h.pull x hx
  have hQW := h.mul_inv hx
  set Q := dM ψ x with hQdef
  set W := Q⁻¹ with hW
  have h1 : energy std g₁ x = W * energy std g₂ (ψ x) * Wᵀ := by
    rw [energy, energy, hE, Matrix.mul_smul, Matrix.smul_mul]
  have hinv : (g₁ x)⁻¹ = W * (g₂ (ψ x))⁻¹ * Wᵀ := by
    rw [hP, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  have hdy : dyad (W *ᵥ u') = W * dyad u' * Wᵀ := by
    ext a b
    simp only [dyad_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hW' : Q *ᵥ (W *ᵥ u') = u' := by rw [Matrix.mulVec_mulVec, hQW, Matrix.one_mulVec]
  have hun : ip (g₁ x) (W *ᵥ u') (W *ᵥ u') = -1 := by
    rw [← hu', hP, ip, ip, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hW', Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hW']
  refine fluidT_inj hl hu hun (e₁.symm.trans ?_)
  rw [h1, e₂, fluidT, fluidT, hdy, hinv]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
end

end Isom
end Flexibility
