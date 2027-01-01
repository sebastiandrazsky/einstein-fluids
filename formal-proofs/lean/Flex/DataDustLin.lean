import Flex.Jet

/-!
# Package 1 (Dust), part 2: a constant linear change of coordinates

The operators `∂_a` belong to directions `Q a`. Other directions `P m` with `Q a = ∑_m L_{ma} P_m` are the coordinate directions of the
coordinates `x'^m = L_{ma} x^a`. If `g = Lᵀ D L`, that is `g_{ab} = L_{ma} L_{nb} D_{mn}`, and `M = L⁻¹`, then all the
objects transform as tensors (the Christoffel symbols too, because `L` is constant). Result: `einstein_linear`,
`G_Q[Lᵀ D L] = M G_P[D] Mᵀ`.
-/

open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Data
namespace Dust

variable {m : ℕ} {P Q : Fin 4 → Pt m} {L M : Mat4} {D : Pt m → Mat4} {x : Pt m}

/-- The Christoffel symbols of a `C²` metric are differentiable. -/
lemma differentiableAt_christoffel (P : Fin 4 → Pt m) {g : Pt m → Mat4} (hg : ContDiffAt ℝ 2 g x) (hd : (g x).det ≠ 0)
    (a b c : Fin 4) : DifferentiableAt ℝ (fun y => christoffel P g y a b c) x := by
  have h1 := B1_inv (B1_entry (hg.differentiableAt two_ne_zero)) hd
  have h2 : ∀ f a b, DifferentiableAt ℝ (pd P f fun y => g y a b) x := fun f a b =>
    B1_pd_differentiableAt P (B1_entry2 hg a b) f
  unfold christoffel
  exact (DifferentiableAt.fun_sum fun d _ => (h1 a d).fun_mul
    (((h2 _ _ _).fun_add (h2 _ _ _)).fun_sub (h2 _ _ _))).const_mul _

lemma pd_lin (hP : ∀ a, Q a = ∑ i, L i a • P i) (F : Pt m → ℝ) (x : Pt m) (a : Fin 4) :
    pd Q a F x = ∑ i, L i a * pd P i F x := by
  simp only [pd, hP a, map_sum, map_smul, smul_eq_mul]

/-- `g = Lᵀ D L`. -/
def conj (L : Mat4) (D : Pt m → Mat4) (y : Pt m) : Mat4 := Lᵀ * D y * L

lemma conj_apply (y : Pt m) (a b : Fin 4) : conj L D y a b = ∑ i, ∑ j, L i a * L j b * D y i j := by
  simp only [conj, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma conj_inv (h : L * M = 1) (y : Pt m) : (conj L D y)⁻¹ = M * (D y)⁻¹ * Mᵀ := by
  have h1 : L⁻¹ = M := Matrix.inv_eq_right_inv h
  have h2 : Lᵀ⁻¹ = Mᵀ := by rw [← Matrix.transpose_nonsing_inv, h1]
  rw [conj, Matrix.mul_inv_rev, Matrix.mul_inv_rev, h1, h2, Matrix.mul_assoc]

lemma pd_conj (hP : ∀ a, Q a = ∑ i, L i a • P i) (hD : ∀ i j, DifferentiableAt ℝ (fun y => D y i j) x) (c a b : Fin 4) :
    pd Q c (fun y => conj L D y a b) x = ∑ k, ∑ i, ∑ j, L k c * L i a * L j b * pd P k (fun y => D y i j) x := by
  rw [pd_lin hP]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [conj_apply]
  rw [pd_sum P _ fun i _ => DifferentiableAt.fun_sum fun j _ => (hD i j).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_sum P _ fun j _ => (hD i j).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pd_const_mul P _ (hD i j)]; ring

/-- `Γ_b` as a matrix, `(Γ_b)^a_c = Γ^a_{bc}`. -/
def chrM (P : Fin 4 → Pt m) (g : Pt m → Mat4) (y : Pt m) (b : Fin 4) : Mat4 := Matrix.of fun a c => christoffel P g y a b c

/-- **The Christoffel symbols** transform as a tensor. -/
lemma christoffel_conj (hP : ∀ a, Q a = ∑ i, L i a • P i) (h : L * M = 1)
    (hD : ∀ i j, DifferentiableAt ℝ (fun y => D y i j) x) (a b c : Fin 4) :
    christoffel Q (conj L D) x a b c = ∑ i, ∑ j, ∑ k, M a i * L j b * L k c * christoffel P D x i j k := by
  set W : Vec4 := fun i => ∑ j, ∑ k, L j b * L k c * (pd P j (fun y => D y i k) x + pd P k (fun y => D y i j) x
    - pd P i (fun y => D y j k) x) with hW
  have hV : ∀ d, pd Q b (fun y => conj L D y d c) x + pd Q c (fun y => conj L D y d b) x
      - pd Q d (fun y => conj L D y b c) x = (Lᵀ *ᵥ W) d := by
    intro d
    simp only [pd_conj hP hD, Matrix.mulVec, dotProduct, Matrix.transpose_apply, hW, Finset.mul_sum]
    have e1 : ∑ k, ∑ i, ∑ j, L k b * L i d * L j c * pd P k (fun y => D y i j) x
        = ∑ i, ∑ k, ∑ j, L k b * L i d * L j c * pd P k (fun y => D y i j) x := Finset.sum_comm
    have e2 : ∑ k, ∑ i, ∑ j, L k c * L i d * L j b * pd P k (fun y => D y i j) x
        = ∑ i, ∑ j, ∑ k, L k c * L i d * L j b * pd P k (fun y => D y i j) x := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [e1, e2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hL : christoffel Q (conj L D) x a b c = 1 / 2 * ((M * (D x)⁻¹ * Mᵀ) *ᵥ (Lᵀ *ᵥ W)) a := by
    unfold christoffel
    simp only [hV, conj_inv h]
    rfl
  have h2 : Mᵀ * Lᵀ = 1 := by rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  rw [hL, Matrix.mulVec_mulVec, Matrix.mul_assoc, h2, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, christoffel, hW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma mul3_apply (A B C : Mat4) (a c : Fin 4) : (A * B * C) a c = ∑ i, ∑ k, A a i * B i k * C k c := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma chrM_conj (hP : ∀ a, Q a = ∑ i, L i a • P i) (h : L * M = 1)
    (hD : ∀ i j, DifferentiableAt ℝ (fun y => D y i j) x) (b : Fin 4) :
    chrM Q (conj L D) x b = M * (∑ j, L j b • chrM P D x j) * L := by
  ext a c
  rw [chrM, Matrix.of_apply, christoffel_conj hP h hD, mul3_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, chrM, Matrix.of_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `L M = 1`, applied inside a sum. -/
lemma contract (h : L * M = 1) (U : Fin 4 → Fin 4 → ℝ) : ∑ a, ∑ f, ∑ i, L f a * M a i * U f i = ∑ i, U i i := by
  have h1 : ∀ f i, ∑ a, L f a * M a i = if f = i then 1 else 0 := fun f i => by
    rw [← Matrix.mul_apply, h, Matrix.one_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h1]
  simp

lemma pd_christoffel_conj (hP : ∀ a, Q a = ∑ i, L i a • P i) (h : L * M = 1) (hD : ContDiffAt ℝ 2 D x) (hd : (D x).det ≠ 0)
    (e a b c : Fin 4) : pd Q e (fun y => christoffel Q (conj L D) y a b c) x
      = ∑ f, ∑ i, ∑ j, ∑ k, L f e * (M a i * L j b * L k c * pd P f (fun y => christoffel P D y i j k) x) := by
  have hev : ∀ᶠ y in 𝓝 x, ∀ i j, DifferentiableAt ℝ (fun y => D y i j) y := by
    filter_upwards [hD.eventually (by simp)] with y hy
    exact B1_entry (hy.differentiableAt two_ne_zero)
  have hΓ := differentiableAt_christoffel P hD hd
  rw [pd_congr Q (hev.mono fun y hy => christoffel_conj hP h hy a b c), pd_lin hP]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [pd_sum P _ fun i _ => DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun k _ => (hΓ i j k).const_mul _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_sum P _ fun j _ => DifferentiableAt.fun_sum fun k _ => (hΓ i j k).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pd_sum P _ fun k _ => (hΓ i j k).const_mul _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [pd_const_mul P _ (hΓ i j k)]

/-- The Ricci tensor as a matrix. -/
def ricM (P : Fin 4 → Pt m) (g : Pt m → Mat4) (y : Pt m) : Mat4 := Matrix.of (ricci P g y)

/-- **The Ricci tensor** transforms as a tensor. -/
lemma ricci_conj (hP : ∀ a, Q a = ∑ i, L i a • P i) (h : L * M = 1) (hD : ContDiffAt ℝ 2 D x) (hd : (D x).det ≠ 0)
    (b c : Fin 4) : ricci Q (conj L D) x b c = ∑ j, ∑ k, L j b * L k c * ricci P D x j k := by
  have hD1 := B1_entry (hD.differentiableAt two_ne_zero)
  set dΓ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun f i j k => pd P f (fun y => christoffel P D y i j k) x
  have e0 : ∀ f i j k, pd P f (fun y => christoffel P D y i j k) x = dΓ f i j k := fun _ _ _ _ => rfl
  set Γ := christoffel P D x with hΓ
  have t1 : ∑ a, pd Q a (fun y => christoffel Q (conj L D) y a b c) x = ∑ j, ∑ k, L j b * L k c * ∑ i, dΓ i i j k := by
    simp only [pd_christoffel_conj hP h hD hd]
    have e : ∀ a f i, ∑ j, ∑ k, L f a * (M a i * L j b * L k c * dΓ f i j k)
        = L f a * M a i * ∑ j, ∑ k, L j b * L k c * dΓ f i j k := fun a f i => by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    simp only [e0, e]
    rw [contract h fun f i => ∑ j, ∑ k, L j b * L k c * dΓ f i j k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  have t2 : ∑ a, pd Q c (fun y => christoffel Q (conj L D) y a b a) x = ∑ j, ∑ k, L j b * L k c * ∑ i, dΓ k i j i := by
    simp only [pd_christoffel_conj hP h hD hd]
    have e : ∀ a, ∑ f, ∑ i, ∑ j, ∑ k, L f c * (M a i * L j b * L k a * dΓ f i j k)
        = ∑ k, ∑ i, L k a * M a i * ∑ j, ∑ f, L j b * L f c * dΓ f i j k := fun a => by
      simp only [Finset.mul_sum]
      calc _ = ∑ i, ∑ f, ∑ j, ∑ k, L f c * (M a i * L j b * L k a * dΓ f i j k) := Finset.sum_comm
        _ = ∑ i, ∑ k, ∑ j, ∑ f, L k a * M a i * (L j b * L f c * dΓ f i j k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          calc _ = ∑ f, ∑ k, ∑ j, L f c * (M a i * L j b * L k a * dΓ f i j k) :=
                Finset.sum_congr rfl fun f _ => Finset.sum_comm
            _ = ∑ k, ∑ f, ∑ j, L f c * (M a i * L j b * L k a * dΓ f i j k) := Finset.sum_comm
            _ = _ := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun f _ => by ring
        _ = _ := Finset.sum_comm
    simp only [e0, e]
    rw [contract h fun k i => ∑ j, ∑ f, L j b * L f c * dΓ f i j k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  have hC := chrM_conj hP h hD1
  -- the trace `Γ^a_{ad}`
  have t3 : ∑ a, ∑ d, christoffel Q (conj L D) x a a d * christoffel Q (conj L D) x d b c
      = ∑ j, ∑ k, L j b * L k c * ∑ i, ∑ d, Γ i i d * Γ d j k := by
    have e1 : ∀ d, ∑ a, christoffel Q (conj L D) x a a d = ∑ k, L k d * ∑ i, Γ i i k := fun d => by
      simp only [christoffel_conj hP h hD1]
      have e : ∀ a, ∑ i, ∑ j, ∑ k, M a i * L j a * L k d * Γ i j k = ∑ j, ∑ i, L j a * M a i * ∑ k, L k d * Γ i j k := by
        intro a
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      simp only [← hΓ, e]
      rw [contract h fun j i => ∑ k, L k d * Γ i j k, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, e1]
    have e : ∀ d, (∑ k, L k d * ∑ i, Γ i i k) * christoffel Q (conj L D) x d b c
        = ∑ k, ∑ i, L k d * M d i * ((∑ l, Γ l l k) * ∑ j, ∑ n, L j b * L n c * Γ i j n) := fun d => by
      rw [christoffel_conj hP h hD1, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      have : ∑ j, ∑ n, M d i * L j b * L n c * Γ i j n = M d i * ∑ j, ∑ n, L j b * L n c * Γ i j n := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => by ring
      rw [← hΓ, this]; ring
    simp only [e]
    rw [contract h fun k i => (∑ l, Γ l l k) * ∑ j, ∑ n, L j b * L n c * Γ i j n]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => by ring
  have t4 : ∑ a, ∑ d, christoffel Q (conj L D) x a c d * christoffel Q (conj L D) x d b a
      = ∑ j, ∑ k, L j b * L k c * ∑ i, ∑ d, Γ i k d * Γ d j i := by
    have e1 : ∑ a, ∑ d, christoffel Q (conj L D) x a c d * christoffel Q (conj L D) x d b a
        = (chrM Q (conj L D) x c * chrM Q (conj L D) x b).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, chrM, Matrix.of_apply]
    have e2 : (M * (∑ k, L k c • chrM P D x k) * L) * (M * (∑ j, L j b • chrM P D x j) * L)
        = M * ((∑ k, L k c • chrM P D x k) * (∑ j, L j b • chrM P D x j)) * L := by
      calc _ = M * (∑ k, L k c • chrM P D x k) * (L * M) * (∑ j, L j b • chrM P D x j) * L := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e1, hC, hC, e2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul, Finset.sum_mul_sum, Finset.sum_comm,
      Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, chrM, Matrix.of_apply, smul_eq_mul, ← hΓ]
    ring
  have t : ∑ a, ∑ d, (christoffel Q (conj L D) x a a d * christoffel Q (conj L D) x d b c
      - christoffel Q (conj L D) x a c d * christoffel Q (conj L D) x d b a)
      = ∑ j, ∑ k, L j b * L k c * ∑ i, ∑ d, (Γ i i d * Γ d j k - Γ i k d * Γ d j i) := by
    simp only [Finset.sum_sub_distrib, mul_sub]
    rw [t3, t4]
  unfold ricci
  rw [t1, t2, t, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma ricM_conj (hP : ∀ a, Q a = ∑ i, L i a • P i) (h : L * M = 1) (hD : ContDiffAt ℝ 2 D x) (hd : (D x).det ≠ 0) :
    ricM Q (conj L D) x = Lᵀ * ricM P D x * L := by
  ext b c
  rw [ricM, Matrix.of_apply, ricci_conj hP h hD hd, mul3_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    simp only [Matrix.transpose_apply, ricM, Matrix.of_apply]; ring

/-- The scalar curvature is a trace. -/
lemma scalarCurv_eq_trace (P : Fin 4 → Pt m) (g : Pt m → Mat4) (x : Pt m) :
    scalarCurv P g x = ((g x)⁻¹ * (ricM P g x)ᵀ).trace := by
  simp only [scalarCurv, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ricM, Matrix.of_apply]

/-- The Einstein tensor as a product of matrices. -/
lemma einstein_eq_mul (P : Fin 4 → Pt m) (g : Pt m → Mat4) (x : Pt m) :
    einstein P g x = (g x)⁻¹ * (ricM P g x - (1 / 2 * scalarCurv P g x) • g x) * (g x)⁻¹ᵀ := by
  ext a b
  rw [mul3_apply]
  simp only [einstein, einsteinLow, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ricM,
    Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

lemma scalarCurv_conj (hP : ∀ a, Q a = ∑ i, L i a • P i) (h : L * M = 1) (hD : ContDiffAt ℝ 2 D x) (hd : (D x).det ≠ 0) :
    scalarCurv Q (conj L D) x = scalarCurv P D x := by
  have h2 : Mᵀ * Lᵀ = 1 := by rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  rw [scalarCurv_eq_trace, scalarCurv_eq_trace, ricM_conj hP h hD hd, conj_inv h, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  calc _ = (M * (D x)⁻¹ * (Mᵀ * Lᵀ) * (ricM P D x)ᵀ * L).trace := by simp only [Matrix.mul_assoc]
    _ = (M * ((D x)⁻¹ * (ricM P D x)ᵀ * L)).trace := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc, h, Matrix.mul_one]

/-- **The Einstein tensor under a constant linear change of coordinates**: `G_Q[Lᵀ D L] = M G_P[D] Mᵀ`, `M = L⁻¹`. -/
theorem einstein_linear (hP : ∀ a, Q a = ∑ i, L i a • P i) (h : L * M = 1) (hD : ContDiffAt ℝ 2 D x) (hd : (D x).det ≠ 0) :
    einstein Q (conj L D) x = M * einstein P D x * Mᵀ := by
  have h2 : Mᵀ * Lᵀ = 1 := by rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  have e : ricM Q (conj L D) x - (1 / 2 * scalarCurv Q (conj L D) x) • conj L D x
      = Lᵀ * (ricM P D x - (1 / 2 * scalarCurv P D x) • D x) * L := by
    rw [ricM_conj hP h hD hd, scalarCurv_conj hP h hD hd, conj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [einstein_eq_mul, einstein_eq_mul, e, conj_inv h, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  set E := ricM P D x - (1 / 2 * scalarCurv P D x) • D x
  calc _ = M * (D x)⁻¹ * (Mᵀ * Lᵀ) * E * (L * M) * (D x)⁻¹ᵀ * Mᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h2, h, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]

end Dust
end Data
end Flexibility
