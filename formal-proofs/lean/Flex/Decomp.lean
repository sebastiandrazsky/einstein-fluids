import Flex.Point

/-!
# Group G: decomposition into rank-one terms (Lemma 5.1, (5.11) to (5.14))

`resid τ' = T - (p + τ') g⁻¹ - κ_{τ'} J J`, `κ_{τ'} = (w + τ')/n²` (the paper has another `κ_τ`, see (5.2)), has to be written as `b ∑ C_l f_l f_l`, `b = κ_{τ'}`.

* far from a fluid (first step): locally constant vectors, Lemma 5.1;
* near a fluid with small `τ`: 12 vectors `f_l` with `|g(J,f_l)| ≤ K √τ`, in a global smooth frame.
-/

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology
noncomputable section
namespace Flexibility

/-! ## G1. Identities for `resid` -/

namespace Law
variable (L : Law)

/-! Helper lemmas for G1. -/

lemma G1_bfun (τ t : ℝ) : L.bfun τ t = L.κ t + τ * ((L.n t) ^ 2)⁻¹ := by
  unfold Law.bfun Law.κ; rw [add_div, div_eq_mul_inv τ]

/-- `resid τ' = T - (p + τ') g⁻¹ - κ_{τ'} J J`. -/
theorem resid_eq (τ : ℝ) (g T : Mat4) (J : Vec4) :
    L.resid τ g T J = T - (L.p (gtr g T) + τ) • g⁻¹ - L.bfun τ (gtr g T) • dyad J := by
  rw [G1_bfun]
  ext a b
  simp only [Law.resid, Law.A, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Change of `τ`: `resid τ' = resid τ + (τ - τ')(g⁻¹ + n⁻² J J)`. -/
theorem resid_sub (τ τ' : ℝ) (g T : Mat4) (J : Vec4) :
    L.resid τ' g T J = L.resid τ g T J + (τ - τ') • (g⁻¹ + ((L.n (gtr g T)) ^ 2)⁻¹ • dyad J) := by
  ext a b
  simp only [Law.resid, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Trace: `tr (resid τ) = κ_τ |J|² - (w + 4τ)`. (Uses `w = 4p - t`.) -/
theorem gtr_resid (τ : ℝ) {g T : Mat4} (J : Vec4) (hg : IsLorentzian g) (ht : gtr g T ∈ L.I) :
    gtr g (L.resid τ g T J) = -(L.bfun τ (gtr g T) * ip g J J) - (L.w (gtr g T) + 4 * τ) := by
  rw [resid_eq, gtr_sub, gtr_sub, gtr_smul, gtr_smul, gtr_dyad, gtr_inv hg, L.w_eq ht]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  ring

end Law

/-! ## G2. Frame and twelve vectors -/

/-! Helper lemmas for G2a. -/

/-! ### Smoothness at a point -/

section smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {x : E} {g : E → Mat4} {u v : E → Vec4}

lemma G2a_ip (hg : ContDiffAt ℝ n g x) (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y => ip (g y) (u y) (v y)) x := by
  simp only [ip_eq_sum]
  exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
    (contDiffAt_pi.1 (contDiffAt_pi.1 hg a) b).mul ((contDiffAt_pi.1 hu a).mul (contDiffAt_pi.1 hv b))

lemma G2a_mulVec (hg : ContDiffAt ℝ n g x) (hu : ContDiffAt ℝ n u x) : ContDiffAt ℝ n (fun y => g y *ᵥ u y) x := by
  refine contDiffAt_pi.2 fun a => ?_
  simp only [mulVec, dotProduct]
  exact ContDiffAt.sum fun b _ => (contDiffAt_pi.1 (contDiffAt_pi.1 hg a) b).mul (contDiffAt_pi.1 hu b)

end smooth

/-! ### The three independent vectors that annihilate a covector -/

/-- Left multiplication of the quaternion `ξ` by `i, j, k`. -/
def G2a_quat (ξ : Vec4) : Fin 3 → Vec4 :=
  ![![-ξ 1, ξ 0, -ξ 3, ξ 2], ![-ξ 2, ξ 3, ξ 0, -ξ 1], ![-ξ 3, -ξ 2, ξ 1, ξ 0]]

lemma G2a_quat_dot (ξ : Vec4) (i : Fin 3) : ξ ⬝ᵥ G2a_quat ξ i = 0 := by
  fin_cases i <;> simp [G2a_quat, dotProduct, Fin.sum_univ_four] <;> ring

lemma G2a_quat_smooth (i : Fin 3) : ContDiff ℝ ∞ fun ξ : Vec4 => G2a_quat ξ i := by
  have h : ∀ a : Fin 4, ContDiff ℝ ∞ fun ξ : Vec4 => ξ a := fun a => contDiff_pi.1 contDiff_id a
  refine contDiff_pi.2 fun b => ?_
  fin_cases i <;> fin_cases b <;> simp [G2a_quat] <;> first | exact h _ | exact (h _).neg

/-- The vectors are independent: `|a E₁ + b E₂ + c E₃|² = (a² + b² + c²)|ξ|²`. -/
lemma G2a_quat_indep {ξ : Vec4} (hξ : ξ ≠ 0) {a b c : ℝ}
    (h : a • G2a_quat ξ 0 + b • G2a_quat ξ 1 + c • G2a_quat ξ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [G2a_quat] at h0 h1 h2 h3
  have hs : (a ^ 2 + b ^ 2 + c ^ 2) * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 + ξ 3 ^ 2) = 0 := by
    have e : (a ^ 2 + b ^ 2 + c ^ 2) * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 + ξ 3 ^ 2)
      = (-(a * ξ 1) + -(b * ξ 2) + -(c * ξ 3)) ^ 2 + (a * ξ 0 + b * ξ 3 + -(c * ξ 2)) ^ 2
        + (-(a * ξ 3) + b * ξ 0 + c * ξ 1) ^ 2 + (a * ξ 2 + -(b * ξ 1) + c * ξ 0) ^ 2 := by ring
    rw [e, h0, h1, h2, h3]; ring
  have hp : ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 + ξ 3 ^ 2 ≠ 0 := by
    intro h4
    refine hξ (funext fun i => ?_)
    have : ξ i ^ 2 = 0 := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2), sq_nonneg (ξ 3)]
    simpa using this
  have h5 := (mul_eq_zero.1 hs).resolve_right hp
  refine ⟨?_, ?_, ?_⟩ <;> refine pow_eq_zero_iff two_ne_zero |>.1 ?_ <;>
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]

/-! ### Gram-Schmidt -/

/-- `v` divided by its length. -/
def G2a_nrm (g : Mat4) (v : Vec4) : Vec4 := (√(ip g v v))⁻¹ • v

lemma G2a_nrm_self {g : Mat4} {v : Vec4} (h : 0 < ip g v v) : ip g (G2a_nrm g v) (G2a_nrm g v) = 1 := by
  have h1 : √(ip g v v) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  rw [G2a_nrm, ip_smul_left, ip_smul_right]
  nth_rewrite 3 [← Real.mul_self_sqrt h.le]
  field_simp

lemma G2a_nrm_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {x : E} {g : E → Mat4}
    {v : E → Vec4} (hg : ContDiffAt ℝ n g x) (hv : ContDiffAt ℝ n v x) (h : 0 < ip (g x) (v x) (v x)) :
    ContDiffAt ℝ n (fun y => G2a_nrm (g y) (v y)) x :=
  (((G2a_ip hg hv hv).sqrt h.ne').inv (Real.sqrt_pos.2 h).ne').smul hv

def G2a_e1 (q : Mat4 × Vec4) : Vec4 := G2a_nrm q.1 (G2a_quat (q.1 *ᵥ q.2) 0)
def G2a_v2 (q : Mat4 × Vec4) : Vec4 :=
  G2a_quat (q.1 *ᵥ q.2) 1 - ip q.1 (G2a_e1 q) (G2a_quat (q.1 *ᵥ q.2) 1) • G2a_e1 q
def G2a_e2 (q : Mat4 × Vec4) : Vec4 := G2a_nrm q.1 (G2a_v2 q)
def G2a_v3 (q : Mat4 × Vec4) : Vec4 :=
  G2a_quat (q.1 *ᵥ q.2) 2 - ip q.1 (G2a_e1 q) (G2a_quat (q.1 *ᵥ q.2) 2) • G2a_e1 q
    - ip q.1 (G2a_e2 q) (G2a_quat (q.1 *ᵥ q.2) 2) • G2a_e2 q
def G2a_e3 (q : Mat4 × Vec4) : Vec4 := G2a_nrm q.1 (G2a_v3 q)

/-- **G2a. A global smooth frame of `J^⊥`.** Proof: with `ξ = g J ≠ 0` the vectors
`E₁ = (-ξ₁, ξ₀, -ξ₃, ξ₂)`, `E₂ = (-ξ₂, ξ₃, ξ₀, -ξ₁)`, `E₃ = (-ξ₃, -ξ₂, ξ₁, ξ₀)` (quaternions) are independent and
annihilate `ξ`, so `g(J, E_i) = 0`. `g` is positive definite on `J^⊥`; apply the Gram-Schmidt process. Every
step is a formula with quotients and roots of positive numbers. -/
theorem exists_frame : ∃ e : Fin 3 → Mat4 × Vec4 → Vec4, ∀ (g : Mat4) (J : Vec4), IsLorentzian g → ip g J J < 0 →
    (∀ i, ContDiffAt ℝ ∞ (e i) (g, J)) ∧ (∀ i, ip g J (e i (g, J)) = 0) ∧
    ∀ i j, ip g (e i (g, J)) (e j (g, J)) = if i = j then 1 else 0 := by
  refine ⟨![G2a_e1, G2a_e2, G2a_e3], fun g J hg hJ => ?_⟩
  have hc := ip_comm hg.symm
  have hξ : g *ᵥ J ≠ 0 := fun h => by simp [ip, h] at hJ
  -- the three vectors are orthogonal to `J`
  have hE : ∀ i, ip g J (G2a_quat (g *ᵥ J) i) = 0 := fun i => by
    rw [hc, ip, dotProduct_comm]; exact G2a_quat_dot _ i
  -- first vector
  have p1 : 0 < ip g (G2a_quat (g *ᵥ J) 0) (G2a_quat (g *ᵥ J) 0) := by
    refine hg.pos_of_orthogonal hJ (hE 0) fun h => ?_
    have := (G2a_quat_indep hξ (a := 1) (b := 0) (c := 0) (by simp [h])).1
    exact one_ne_zero this
  have n1 : ip g (G2a_e1 (g, J)) (G2a_e1 (g, J)) = 1 := G2a_nrm_self p1
  have o1 : ip g J (G2a_e1 (g, J)) = 0 := by
    change ip g J (G2a_nrm g _) = 0
    rw [G2a_nrm, ip_smul_right, hE, mul_zero]
  obtain ⟨r1, hr1⟩ : ∃ r : ℝ, G2a_e1 (g, J) = r • G2a_quat (g *ᵥ J) 0 := ⟨_, rfl⟩
  -- second vector
  have o2' : ip g J (G2a_v2 (g, J)) = 0 := by
    change ip g J (G2a_quat (g *ᵥ J) 1 - ip g (G2a_e1 (g, J)) (G2a_quat (g *ᵥ J) 1) • G2a_e1 (g, J)) = 0
    rw [ip_sub_right, ip_smul_right, hE, o1]; ring
  have q12' : ip g (G2a_e1 (g, J)) (G2a_v2 (g, J)) = 0 := by
    change ip g (G2a_e1 (g, J)) (G2a_quat (g *ᵥ J) 1 - ip g (G2a_e1 (g, J)) (G2a_quat (g *ᵥ J) 1) • G2a_e1 (g, J)) = 0
    rw [ip_sub_right, ip_smul_right, n1]; ring
  obtain ⟨r2, hr2⟩ : ∃ r : ℝ, G2a_v2 (g, J) = G2a_quat (g *ᵥ J) 1 - r • G2a_quat (g *ᵥ J) 0 :=
    ⟨ip g (G2a_e1 (g, J)) (G2a_quat (g *ᵥ J) 1) * r1, by rw [mul_smul, ← hr1]; rfl⟩
  have p2 : 0 < ip g (G2a_v2 (g, J)) (G2a_v2 (g, J)) := by
    refine hg.pos_of_orthogonal hJ o2' fun h => ?_
    rw [hr2] at h
    have := (G2a_quat_indep hξ (a := -r2) (b := 1) (c := 0) (by rw [← h]; module)).2.1
    exact one_ne_zero this
  have n2 : ip g (G2a_e2 (g, J)) (G2a_e2 (g, J)) = 1 := G2a_nrm_self p2
  have o2 : ip g J (G2a_e2 (g, J)) = 0 := by
    change ip g J (G2a_nrm g _) = 0
    rw [G2a_nrm, ip_smul_right, o2', mul_zero]
  have q12 : ip g (G2a_e1 (g, J)) (G2a_e2 (g, J)) = 0 := by
    change ip g _ (G2a_nrm g _) = 0
    rw [G2a_nrm, ip_smul_right, q12', mul_zero]
  have q21 : ip g (G2a_e2 (g, J)) (G2a_e1 (g, J)) = 0 := by rw [hc, q12]
  obtain ⟨r3, hr3⟩ : ∃ r : ℝ, G2a_e2 (g, J) = r • G2a_v2 (g, J) := ⟨_, rfl⟩
  -- third vector
  have v3 : G2a_v3 (g, J) = G2a_quat (g *ᵥ J) 2 - ip g (G2a_e1 (g, J)) (G2a_quat (g *ᵥ J) 2) • G2a_e1 (g, J)
    - ip g (G2a_e2 (g, J)) (G2a_quat (g *ᵥ J) 2) • G2a_e2 (g, J) := rfl
  have o3' : ip g J (G2a_v3 (g, J)) = 0 := by
    rw [v3, ip_sub_right, ip_sub_right, ip_smul_right, ip_smul_right, hE, o1, o2]; ring
  have q13' : ip g (G2a_e1 (g, J)) (G2a_v3 (g, J)) = 0 := by
    rw [v3, ip_sub_right, ip_sub_right, ip_smul_right, ip_smul_right, n1, q12]; ring
  have q23' : ip g (G2a_e2 (g, J)) (G2a_v3 (g, J)) = 0 := by
    rw [v3, ip_sub_right, ip_sub_right, ip_smul_right, ip_smul_right, n2, q21]; ring
  have p3 : 0 < ip g (G2a_v3 (g, J)) (G2a_v3 (g, J)) := by
    refine hg.pos_of_orthogonal hJ o3' fun h => ?_
    rw [v3, hr3, hr2, hr1] at h
    generalize ip g (r1 • G2a_quat (g *ᵥ J) 0) (G2a_quat (g *ᵥ J) 2) = s1 at h
    generalize ip g (r3 • (G2a_quat (g *ᵥ J) 1 - r2 • G2a_quat (g *ᵥ J) 0)) (G2a_quat (g *ᵥ J) 2) = s2 at h
    have := (G2a_quat_indep hξ (a := -(s1 * r1) + s2 * r3 * r2) (b := -(s2 * r3)) (c := 1)
      (by rw [← h]; module)).2.2
    exact one_ne_zero this
  have n3 : ip g (G2a_e3 (g, J)) (G2a_e3 (g, J)) = 1 := G2a_nrm_self p3
  have o3 : ip g J (G2a_e3 (g, J)) = 0 := by
    change ip g J (G2a_nrm g _) = 0
    rw [G2a_nrm, ip_smul_right, o3', mul_zero]
  have q13 : ip g (G2a_e1 (g, J)) (G2a_e3 (g, J)) = 0 := by
    change ip g _ (G2a_nrm g _) = 0
    rw [G2a_nrm, ip_smul_right, q13', mul_zero]
  have q23 : ip g (G2a_e2 (g, J)) (G2a_e3 (g, J)) = 0 := by
    change ip g _ (G2a_nrm g _) = 0
    rw [G2a_nrm, ip_smul_right, q23', mul_zero]
  have q31 : ip g (G2a_e3 (g, J)) (G2a_e1 (g, J)) = 0 := by rw [hc, q13]
  have q32 : ip g (G2a_e3 (g, J)) (G2a_e2 (g, J)) = 0 := by rw [hc, q23]
  -- smoothness
  have sg : ContDiffAt ℝ ∞ (fun q : Mat4 × Vec4 => q.1) (g, J) := contDiffAt_fst
  have sE : ∀ i, ContDiffAt ℝ ∞ (fun q : Mat4 × Vec4 => G2a_quat (q.1 *ᵥ q.2) i) (g, J) := fun i =>
    (G2a_quat_smooth i).contDiffAt.comp (g, J) (G2a_mulVec sg contDiffAt_snd)
  have s1 : ContDiffAt ℝ ∞ G2a_e1 (g, J) := G2a_nrm_smooth sg (sE 0) p1
  have s2 : ContDiffAt ℝ ∞ G2a_e2 (g, J) :=
    G2a_nrm_smooth sg ((sE 1).sub ((G2a_ip sg s1 (sE 1)).smul s1)) p2
  have s3 : ContDiffAt ℝ ∞ G2a_e3 (g, J) :=
    G2a_nrm_smooth sg (((sE 2).sub ((G2a_ip sg s1 (sE 2)).smul s1)).sub ((G2a_ip sg s2 (sE 2)).smul s2)) p3
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · fin_cases i
    exacts [s1, s2, s3]
  · fin_cases i
    exacts [o1, o2, o3]
  · fin_cases i <;> fin_cases j
    exacts [n1, q12, q13, q21, n2, q23, q31, q32, n3]

/-- **G2b. Completeness:** `g⁻¹ = ∑ e_i e_i - û û` for a frame as above, `û û = J J/|J|²`. -/
theorem frame_complete {g : Mat4} {J : Vec4} (hg : IsLorentzian g) (hJ : ip g J J < 0) {e : Fin 3 → Vec4}
    (h0 : ∀ i, ip g J (e i) = 0) (h1 : ∀ i j, ip g (e i) (e j) = if i = j then 1 else 0) :
    g⁻¹ = ∑ i, dyad (e i) + (ip g J J)⁻¹ • dyad J := by
  have h0' : ∀ i, ip g (e i) J = 0 := fun i => by rw [ip_comm hg.symm]; exact h0 i
  let F : Mat4 := Matrix.of (Fin.cons J e : Fin 4 → Vec4)
  let d : Fin 4 → ℝ := Fin.cons (ip g J J)⁻¹ fun _ => 1
  -- `F g Fᵀ D = 1`
  have hF : F * (g * (Fᵀ * diagonal d)) = 1 := by
    ext a b
    have h2 : (F * (g * (Fᵀ * diagonal d))) a b = ip g (F a) (F b) * d b := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_diagonal, Matrix.mul_assoc]
      rfl
    rw [h2]
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · change ip g J J * (ip g J J)⁻¹ = _
      rw [mul_inv_cancel₀ hJ.ne, Matrix.one_apply_eq]
    · change ip g J (e j) * 1 = _
      rw [h0, zero_mul, Matrix.one_apply_ne (Fin.succ_ne_zero j).symm]
    · change ip g (e i) J * _ = _
      rw [h0', zero_mul, Matrix.one_apply_ne (Fin.succ_ne_zero i)]
    · change ip g (e i) (e j) * 1 = _
      rw [h1, mul_one, Matrix.one_apply]
      simp only [Fin.succ_inj]
  have hG : g * (Fᵀ * diagonal d * F) = 1 := by
    rw [← Matrix.mul_assoc]; exact mul_eq_one_comm.1 hF
  rw [Matrix.inv_eq_right_inv hG]
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, add_comm]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    change e i a * 1 * e i b = e i a * e i b
    ring
  · change J a * (ip g J J)⁻¹ * J b = (ip g J J)⁻¹ * (J a * J b)
    ring

/-- Index set of the twelve vectors `e_i ± e_j`, `i < j`. -/
abbrev Idx12 := {p : Fin 4 × Fin 4 // p.1 < p.2} × Bool

/-- `e_i + e_j` or `e_i - e_j`. -/
def vec12 (l : Idx12) : Vec4 := Pi.single l.1.1.1 1 + (if l.2 then 1 else -1) • Pi.single l.1.1.2 1
/-- `½ (s_ij ± A_ij)`, `s_ij = ½(A_ii + A_jj) - (1/6) ∑_a A_aa`. At `A = 1` all values are `1/6`. -/
def coef12 (l : Idx12) (A : Mat4) : ℝ :=
  ((A l.1.1.1 l.1.1.1 + A l.1.1.2 l.1.1.2) / 2 - (∑ a, A a a) / 6 + (if l.2 then 1 else -1) * A l.1.1.1 l.1.1.2) / 2

/-! Helper lemmas for G2c. -/

/-- The sum over the twelve indices as a sum over ordered pairs. -/
lemma G2c_sum (f : Fin 4 × Fin 4 → Bool → ℝ) :
    ∑ l : Idx12, f l.1.1 l.2 = (f (0, 1) true + f (0, 1) false) + (f (0, 2) true + f (0, 2) false)
      + (f (0, 3) true + f (0, 3) false) + (f (1, 2) true + f (1, 2) false) + (f (1, 3) true + f (1, 3) false)
      + (f (2, 3) true + f (2, 3) false) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2) (by simp)
    (fun p => f p true + f p false)]
  have h : (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2)
      = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  rw [h]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- The entries of `vec12`, with real signs. -/
lemma G2c_vec (l : Idx12) (i : Fin 4) :
    vec12 l i = (if i = l.1.1.1 then 1 else 0) + (if l.2 then 1 else -1) * (if i = l.1.1.2 then 1 else 0) := by
  obtain ⟨p, s⟩ := l
  cases s <;> simp only [vec12, Pi.add_apply, Pi.smul_apply, Pi.single_apply] <;> split_ifs <;> simp_all

/-- **G2c.** Every symmetric matrix is `∑_l coef12 l A • v_l v_l`. -/
theorem twelve {A : Mat4} (hA : A.IsSymm) : A = ∑ l : Idx12, coef12 l A • dyad (vec12 l) := by
  have h10 := hA.apply 0 1
  have h20 := hA.apply 0 2
  have h30 := hA.apply 0 3
  have h21 := hA.apply 1 2
  have h31 := hA.apply 1 3
  have h32 := hA.apply 2 3
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, dyad_apply, smul_eq_mul, G2c_vec, coef12]
  refine Eq.trans ?_ (G2c_sum fun p s =>
    ((A p.1 p.1 + A p.2 p.2) / 2 - (∑ a, A a a) / 6 + (if s then 1 else -1) * A p.1 p.2) / 2 *
      (((if i = p.1 then 1 else 0) + (if s then 1 else -1) * (if i = p.2 then 1 else 0)) *
       ((if j = p.1 then 1 else 0) + (if s then 1 else -1) * (if j = p.2 then 1 else 0)))).symm
  simp only [Fin.sum_univ_four, ite_true, Bool.false_eq_true, ite_false]
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-! Helper lemmas for G3a. -/

/-- The matrix with columns `F A`. -/
def G3a_col (F : Fin 4 → Vec4) : Mat4 := Matrix.of fun a A => F A a

theorem G3a_sum (F : Fin 4 → Vec4) (X : Mat4) :
    ∑ A, ∑ B, X A B • (Matrix.of fun a b => F A a * F B b : Mat4) = G3a_col F * X * (G3a_col F)ᵀ := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.mul_apply, G3a_col,
    Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

/-- `∑ s_A F_A F_A = F S Fᵀ`. -/
theorem G3a_diag (F : Fin 4 → Vec4) (s : Fin 4 → ℝ) :
    ∑ A, s A • dyad (F A) = G3a_col F * Matrix.diagonal s * (G3a_col F)ᵀ := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, dyad_apply, smul_eq_mul, G3a_col,
    Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.of_apply]
  exact Finset.sum_congr rfl fun A _ => by ring

/-- The components `E(gF_A, gF_B)` as a matrix product. -/
theorem G3a_comp {g : Mat4} (hg : g.IsSymm) (F : Fin 4 → Vec4) (E : Mat4) (A B : Fin 4) :
    (g *ᵥ F A) ⬝ᵥ (E *ᵥ (g *ᵥ F B)) = ((G3a_col F)ᵀ * g * E * g * G3a_col F) A B := by
  have h1 : ∀ B, (fun c => (g * G3a_col F) c B) = g *ᵥ F B := fun B => by
    ext c; simp [Matrix.mul_apply, G3a_col, Matrix.mulVec, dotProduct]
  have h2 : (G3a_col F)ᵀ * g * E * g * G3a_col F = (g * G3a_col F)ᵀ * (E * (g * G3a_col F)) := by
    rw [Matrix.transpose_mul, hg]; simp only [Matrix.mul_assoc]
  rw [h2, Matrix.mul_apply, ← h1 A, ← h1 B]
  simp only [dotProduct, Matrix.transpose_apply, Matrix.mulVec]
  rfl

/-- **G3a. Components in the frame** `F_0 = √z û`, `F_i = e_i`: every tensor is
`E = ∑ s_A s_B E(gF_A, gF_B) F_A F_B`, `s_0 = -1/z`, `s_i = 1`. Proof: G2b gives `∑ s_A F_A (g F_A)ᵀ = 1`. -/
theorem frame_expand {g : Mat4} {J : Vec4} (hg : IsLorentzian g) (hJ : ip g J J < 0) {e : Fin 3 → Vec4}
    (h0 : ∀ i, ip g J (e i) = 0) (h1 : ∀ i j, ip g (e i) (e j) = if i = j then 1 else 0) {z : ℝ} (hz : 0 < z)
    (E : Mat4) :
    let F : Fin 4 → Vec4 := Fin.cons ((√z / √(-ip g J J)) • J) e
    let s : Fin 4 → ℝ := Fin.cons (-z⁻¹) fun _ => 1
    E = ∑ A, ∑ B, (s A * s B * ((g *ᵥ F A) ⬝ᵥ (E *ᵥ (g *ᵥ F B)))) • Matrix.of fun a b => F A a * F B b := by
  intro F s
  have hu := hg.isUnit_det
  have hinv : g⁻¹ = G3a_col F * Matrix.diagonal s * (G3a_col F)ᵀ := by
    rw [← G3a_diag, Fin.sum_univ_succ, frame_complete hg hJ h0 h1, add_comm]
    congr 1
    · simp only [F, s, Fin.cons_zero]
      rw [dyad_smul, smul_smul]
      congr 1
      rw [div_pow, Real.sq_sqrt hz.le, Real.sq_sqrt (by linarith)]
      have := hJ.ne
      field_simp
    · simp [F, s, Fin.cons_succ]
  have hN : ∀ A B, s A * s B * ((g *ᵥ F A) ⬝ᵥ (E *ᵥ (g *ᵥ F B)))
      = (Matrix.diagonal s * ((G3a_col F)ᵀ * g * E * g * G3a_col F) * Matrix.diagonal s) A B := fun A B => by
    rw [G3a_comp hg.symm, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  simp only [hN]
  rw [G3a_sum]
  calc E = (g⁻¹ * g) * E * (g * g⁻¹) := by
        rw [Matrix.nonsing_inv_mul g hu, Matrix.mul_nonsing_inv g hu, Matrix.one_mul, Matrix.mul_one]
    _ = (G3a_col F * Matrix.diagonal s * (G3a_col F)ᵀ * g) * E * (g * (G3a_col F * Matrix.diagonal s * (G3a_col F)ᵀ)) := by
        rw [← hinv]
    _ = _ := by simp only [Matrix.mul_assoc]

/-! Helper lemmas for G3. -/

/-! ### Matrix identities -/

/-- The matrix with columns `F A`. -/
def G3_col (F : Fin 4 → Vec4) : Mat4 := Matrix.of fun a A => F A a

theorem G3_sum (F : Fin 4 → Vec4) (X : Mat4) :
    ∑ A, ∑ B, X A B • (Matrix.of fun a b => F A a * F B b : Mat4) = G3_col F * X * (G3_col F)ᵀ := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.mul_apply, G3_col,
    Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

theorem G3_one (F : Fin 4 → Vec4) : ∑ A, dyad (F A) = G3_col F * 1 * (G3_col F)ᵀ := by
  ext a b
  rw [Matrix.mul_one, Matrix.mul_apply]
  simp only [Matrix.sum_apply, dyad_apply, G3_col, Matrix.transpose_apply, Matrix.of_apply]

theorem G3_dyad (B : Mat4) (v : Vec4) : B * dyad v * Bᵀ = dyad (B *ᵥ v) := by
  have h : ∀ w : Vec4, dyad w = Matrix.vecMulVec w w := fun w => rfl
  rw [h, h, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- The frame `√z û, e_1, e_2, e_3`. -/
def G3_F (z : ℝ) (g : Mat4) (J : Vec4) (e : Fin 3 → Vec4) : Fin 4 → Vec4 :=
  Fin.cons ((√z / √(-ip g J J)) • J) e

/-- The signs and weights of `g⁻¹` in this frame. -/
def G3_s (z : ℝ) : Fin 4 → ℝ := Fin.cons (-z⁻¹) fun _ => 1

/-- The matrix `1 + E/σ` in the frame. -/
def G3_X (σ z : ℝ) (g E : Mat4) (J : Vec4) (e : Fin 3 → Vec4) : Mat4 := Matrix.of fun A B =>
  (if A = B then 1 else 0) + σ⁻¹ * (G3_s z A * G3_s z B * ((g *ᵥ G3_F z g J e A) ⬝ᵥ (E *ᵥ (g *ᵥ G3_F z g J e B))))

theorem G3_X_symm {σ z : ℝ} {g E : Mat4} {J : Vec4} {e : Fin 3 → Vec4} (hE : E.IsSymm) :
    (G3_X σ z g E J e).IsSymm := by
  refine Matrix.IsSymm.ext fun A B => ?_
  have h := ip_comm hE (g *ᵥ G3_F z g J e A) (g *ᵥ G3_F z g J e B)
  unfold ip at h
  simp only [G3_X, Matrix.of_apply, h, eq_comm (a := A) (b := B)]
  ring

theorem G3_rank (Y : Mat4) (hY : Y.IsSymm) (B : Mat4) :
    B * Y * Bᵀ = ∑ l : Idx12, coef12 l Y • dyad (B *ᵥ vec12 l) := by
  conv_lhs => rw [twelve hY]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [Matrix.mul_smul, Matrix.smul_mul, G3_dyad]

/-- The identity of G3 at one point. -/
theorem G3_identity (L : Law) {g T : Mat4} {J : Vec4} (hg : IsLorentzian g) (hJ : ip g J J < 0) (hT : T.IsSymm)
    {e : Fin 3 → Vec4} (h0 : ∀ i, ip g J (e i) = 0) (h1 : ∀ i j, ip g (e i) (e j) = if i = j then 1 else 0)
    {τ τ' z : ℝ} (hz : 0 < z) (hσ : 0 < τ - τ') (hn : 0 < L.n (gtr g T))
    (hzd : -ip g J J = L.n (gtr g T) ^ 2 * (1 + z)) (hb : 0 < L.bfun τ' (gtr g T)) :
    L.resid τ' g T J = L.bfun τ' (gtr g T) • ∑ l : Idx12,
      ((τ - τ') * coef12 l (G3_X (τ - τ') z g (L.resid τ g T J) J e) / L.bfun τ' (gtr g T)) •
        dyad (G3_col (G3_F z g J e) *ᵥ vec12 l) := by
  set E := L.resid τ g T J with hEdef
  set F := G3_F z g J e with hF
  have hEs : E.IsSymm := by
    rw [hEdef, L.resid_eq]
    exact (hT.sub ((inv_isSymm hg.symm).smul _)).sub ((dyad_isSymm J).smul _)
  have hsum : g⁻¹ + ((L.n (gtr g T)) ^ 2)⁻¹ • dyad J = ∑ A, dyad (F A) := by
    rw [Fin.sum_univ_succ, frame_complete hg hJ h0 h1]
    simp only [hF, G3_F, Fin.cons_zero, Fin.cons_succ]
    rw [dyad_smul, add_assoc, ← add_smul, add_comm]
    congr 2
    rw [div_pow, Real.sq_sqrt hz.le, Real.sq_sqrt (by linarith), hzd]
    have h2 : ip g J J = -(L.n (gtr g T) ^ 2 * (1 + z)) := by linarith
    rw [h2]
    have h3 : (1 + z) ≠ 0 := by positivity
    field_simp
    ring
  have hexp := frame_expand hg hJ h0 h1 hz E
  have hX : L.resid τ' g T J = (τ - τ') • (G3_col F * G3_X (τ - τ') z g E J e * (G3_col F)ᵀ) := by
    rw [L.resid_sub τ τ', hsum, ← hEdef, ← G3_sum, G3_one, ← G3_sum]
    conv_lhs => rw [hexp]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [smul_smul, smul_smul]
    change _ • (Matrix.of fun a b => F A a * F B b : Mat4) + _ = _
    rw [← add_smul]
    congr 1
    simp only [G3_X, Matrix.of_apply, Matrix.one_apply]
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul, add_comm]
    rfl
  rw [hX, G3_rank _ (G3_X_symm hEs), Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_smul, smul_smul, mul_div_cancel₀ _ hb.ne']

/-! ### Estimates at one point -/

/-- `z = (3τ + tr E)/(w + τ)`, between `τ/M` and `4Mτ`. -/
theorem G3_z_bounds (L : Law) {g T : Mat4} {J : Vec4} (hg : IsLorentzian g) {M τ : ℝ} (hM : 1 ≤ M) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hv : L.Val M g J (gtr g T)) (htr : |gtr g (L.resid τ g T J)| ≤ τ) :
    τ / M ≤ -ip g J J / L.n (gtr g T) ^ 2 - 1 ∧ -ip g J J / L.n (gtr g T) ^ 2 - 1 ≤ 4 * M * τ := by
  have hM0 : 0 < M := by linarith
  have hn := L.n_pos _ hv.mem
  have hw := L.w_pos hv.mem
  have h1 := L.gtr_resid τ J hg hv.mem
  have h2 := abs_le.1 htr
  have hw1 := hv.w_ge
  have hw2 := hv.w_le
  set z := -ip g J J / L.n (gtr g T) ^ 2 - 1 with hz
  have h3 : z * (L.w (gtr g T) + τ) = 3 * τ + gtr g (L.resid τ g T J) := by
    rw [h1, hz, Law.bfun]; field_simp; ring
  have hwτ : 0 < L.w (gtr g T) + τ := by linarith
  constructor
  · have h4 : z = (3 * τ + gtr g (L.resid τ g T J)) / (L.w (gtr g T) + τ) := by
      rw [eq_div_iff hwτ.ne', h3]
    rw [h4, div_le_div_iff₀ hM0 hwτ]
    nlinarith [mul_le_mul_of_nonneg_left hw2 hτ.le, mul_le_mul_of_nonneg_left hτ1 hτ.le,
      mul_le_mul_of_nonneg_left hM hτ.le, mul_le_mul_of_nonneg_right h2.1 hM0.le]
  · have h4 : z = (3 * τ + gtr g (L.resid τ g T J)) / (L.w (gtr g T) + τ) := by
      rw [eq_div_iff hwτ.ne', h3]
    rw [h4, div_le_iff₀ hwτ]
    have h5 : 1 ≤ M * L.w (gtr g T) := by
      calc (1:ℝ) = M * M⁻¹ := (mul_inv_cancel₀ hM0.ne').symm
        _ ≤ _ := by gcongr
    have h6 : 0 ≤ 4 * M * τ * τ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h5 hτ.le]

/-- Bound of the frame. -/
theorem G3_frame_bound {g : Mat4} {J : Vec4} (hg : IsLorentzian g) {M z : ℝ} (hM : 1 ≤ M) (hgi : MLe g⁻¹ M)
    (hJM : VLe J M) (hj : (M ^ 2)⁻¹ ≤ -ip g J J) (hz : 0 < z) (hz1 : z ≤ 1)
    {e : Fin 3 → Vec4} (h0 : ∀ i, ip g J (e i) = 0) (h1 : ∀ i j, ip g (e i) (e j) = if i = j then 1 else 0)
    (A : Fin 4) : VLe (G3_F z g J e A) (2 * M ^ 2) := by
  have hM0 : 0 < M := by linarith
  have hj0 : 0 < -ip g J J := (by positivity : (0:ℝ) < (M ^ 2)⁻¹).trans_le hj
  have hJ : ip g J J < 0 := by linarith
  have hM4 : M ≤ M ^ 4 := by simpa using pow_le_pow_right₀ hM (show 1 ≤ 4 by norm_num)
  have hq : ∀ a, (J a) ^ 2 / (-ip g J J) ≤ M ^ 4 := fun a => by
    rw [div_le_iff₀ hj0]
    have h2 : (J a) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hJM a) 2
    calc (J a) ^ 2 ≤ M ^ 2 := h2
      _ = M ^ 4 * (M ^ 2)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  intro a
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have hE : (2 * M ^ 2) ^ 2 = 4 * M ^ 4 := by ring
  rw [hE]
  refine Fin.cases ?_ (fun i => ?_) A
  · simp only [G3_F, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
    rw [mul_pow, div_pow, Real.sq_sqrt hz.le, Real.sq_sqrt hj0.le]
    have h2 : z / -ip g J J * J a ^ 2 = z * (J a ^ 2 / -ip g J J) := by ring
    rw [h2]
    have h3 : 0 ≤ J a ^ 2 / -ip g J J := by positivity
    have := hq a
    nlinarith [pow_pos hM0 4]
  · simp only [G3_F, Fin.cons_succ]
    have h2 := congrFun (congrFun (frame_complete hg hJ h0 h1) a) a
    simp only [Matrix.add_apply, Matrix.sum_apply, dyad_apply, Matrix.smul_apply, smul_eq_mul] at h2
    have h3 : e i a * e i a ≤ ∑ i, e i a * e i a :=
      Finset.single_le_sum (f := fun i => e i a * e i a) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    have h4 : (ip g J J)⁻¹ * (J a * J a) = -(J a ^ 2 / -ip g J J) := by
      rw [div_neg, neg_neg]; ring
    have h5 := (abs_le.1 (hgi a a)).2
    have := hq a
    rw [h4] at h2
    nlinarith

/-- `|X - 1| ≤ 1/8`. -/
theorem G3_X_bound {g E : Mat4} {J : Vec4} {M z τ σ : ℝ} (hM : 1 ≤ M) (hgM : MLe g M) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hσ : τ / 2 ≤ σ) (hz : τ / M ≤ z) {e : Fin 3 → Vec4} (hF : ∀ A, VLe (G3_F z g J e A) (2 * M ^ 2))
    (hE : MLe E (τ ^ 3 / (16384 * M ^ 8))) (A B : Fin 4) :
    |G3_X σ z g E J e A B - if A = B then 1 else 0| ≤ 1 / 8 := by
  have hM0 : 0 < M := by linarith
  have hτM : 0 < τ / M := by positivity
  have hs : ∀ A, |G3_s z A| ≤ M / τ := fun A => by
    refine Fin.cases ?_ (fun i => ?_) A
    · simp only [G3_s, Fin.cons_zero, abs_neg]
      rw [abs_of_nonneg (inv_nonneg.2 (hτM.le.trans hz)), show M / τ = (τ / M)⁻¹ by rw [inv_div]]
      exact inv_anti₀ hτM hz
    · simp only [G3_s, Fin.cons_succ, abs_one]
      rw [one_le_div hτ]; linarith
  have h1 := (hgM.mulVec (hF A)).dot (hE.mulVec (hgM.mulVec (hF B)))
  simp only [G3_X, Matrix.of_apply, add_sub_cancel_left]
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 (by linarith : (0:ℝ) < σ))]
  have h2 : σ⁻¹ ≤ (τ / 2)⁻¹ := inv_anti₀ (by positivity) hσ
  calc _ ≤ (τ / 2)⁻¹ * (M / τ * (M / τ) * (4 * (4 * (M * (2 * M ^ 2)) *
        (4 * (τ ^ 3 / (16384 * M ^ 8) * (4 * (M * (2 * M ^ 2)))))))) := by
        gcongr
        · exact hs A
        · exact hs B
    _ = 1 / 8 := by field_simp; ring

theorem G3_coef {X : Mat4} (hX : ∀ A B, |X A B - if A = B then 1 else 0| ≤ 1 / 8) (l : Idx12) :
    0 ≤ coef12 l X ∧ coef12 l X ≤ 1 / 3 := by
  obtain ⟨⟨⟨i, j⟩, hij⟩, b⟩ := l
  have hne : i ≠ j := ne_of_lt hij
  have h1 := abs_le.1 (hX i i)
  have h2 := abs_le.1 (hX j j)
  have h3 := abs_le.1 (hX i j)
  have d : ∀ a, 7 / 8 ≤ X a a ∧ X a a ≤ 9 / 8 := fun a => by
    have := abs_le.1 (hX a a); simp only [ite_true] at this
    constructor <;> linarith [this.1, this.2]
  simp only [ite_true] at h1 h2
  rw [ite_eq_right hne] at h3
  have h4 : ∑ a, X a a ≤ 9 / 2 ∧ 7 / 2 ≤ ∑ a, X a a := by
    rw [Fin.sum_univ_four]
    constructor <;> linarith [(d 0).1, (d 1).1, (d 2).1, (d 3).1, (d 0).2, (d 1).2, (d 2).2, (d 3).2]
  simp only [coef12]
  cases b <;> constructor <;>
    simp only [ite_true, Bool.false_eq_true, ite_false] <;>
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- `f_l = F_i ± F_j`. -/
theorem G3_col_vec (F : Fin 4 → Vec4) (l : Idx12) :
    G3_col F *ᵥ vec12 l = F l.1.1.1 + (if l.2 then (1:ℝ) else -1) • F l.1.1.2 := by
  have h : ∀ A, G3_col F *ᵥ Pi.single A 1 = F A := fun A => by
    ext a; simp [G3_col, Matrix.mulVec_single]
  obtain ⟨⟨⟨i, j⟩, hij⟩, b⟩ := l
  cases b
  · have h2 : vec12 (⟨(i, j), hij⟩, false) = Pi.single i 1 - Pi.single j 1 := by
      ext a; simp [vec12, sub_eq_add_neg]
    rw [h2, Matrix.mulVec_sub, h, h]
    ext a; simp [sub_eq_add_neg]
  · have h2 : vec12 (⟨(i, j), hij⟩, true) = Pi.single i 1 + Pi.single j 1 := by
      ext a; simp [vec12]
    rw [h2, Matrix.mulVec_add, h, h]
    ext a; simp

/-- Products of the frame vectors. -/
theorem G3_ip {g : Mat4} {J : Vec4} (hg : IsLorentzian g) (hJ : ip g J J < 0) {z : ℝ} (hz : 0 < z)
    {e : Fin 3 → Vec4} (h0 : ∀ i, ip g J (e i) = 0) (h1 : ∀ i j, ip g (e i) (e j) = if i = j then 1 else 0)
    {i j : Fin 4} (hij : i < j) {c : ℝ} (hc : c ^ 2 = 1) :
    1 - z ≤ ip g (G3_F z g J e i + c • G3_F z g J e j) (G3_F z g J e i + c • G3_F z g J e j) ∧
    |ip g J (G3_F z g J e i + c • G3_F z g J e j)| ≤ √(z * -ip g J J) := by
  have hj0 : 0 < -ip g J J := by linarith
  have hcm := ip_comm hg.symm
  obtain ⟨k, rfl⟩ : ∃ k : Fin 3, j = k.succ := ⟨j.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)), by simp⟩
  have hkk : ip g (e k) (e k) = 1 := by simp [h1]
  have hF : G3_F z g J e k.succ = e k := by simp [G3_F]
  rw [hF]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · have hF0 : G3_F z g J e 0 = (√z / √(-ip g J J)) • J := by simp [G3_F]
    rw [hF0]
    have h2 : (√z / √(-ip g J J)) ^ 2 * ip g J J = -z := by
      rw [div_pow, Real.sq_sqrt hz.le, Real.sq_sqrt hj0.le]
      have := hJ.ne
      field_simp
    constructor
    · simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, h0, hcm (e k) J, hkk]
      nlinarith
    · simp only [ip_add_right, ip_smul_right, h0, mul_zero, add_zero]
      refine Real.abs_le_sqrt ?_
      rw [mul_pow]
      have h3 : (√z / √(-ip g J J)) ^ 2 * ip g J J ^ 2 = ((√z / √(-ip g J J)) ^ 2 * ip g J J) * ip g J J := by ring
      rw [h3, h2]; linarith
  · have hF' : G3_F z g J e i'.succ = e i' := by simp [G3_F]
    rw [hF']
    have hne : i' ≠ k := fun h => by subst h; exact lt_irrefl _ hij
    constructor
    · simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, h1, ite_eq_right hne, ite_eq_right hne.symm, ite_true]
      nlinarith
    · simp only [ip_add_right, ip_smul_right, h0, mul_zero, add_zero, abs_zero]
      exact Real.sqrt_nonneg _

/-- `z = |J|²/n² - 1`. -/
def G3_z (L : Law) (g T : Mat4) (J : Vec4) : ℝ := -ip g J J / L.n (gtr g T) ^ 2 - 1

/-- The coefficients of G3. -/
def G3_C (L : Law) (τ τ' : ℝ) (g T : Mat4) (J : Vec4) (e : Fin 3 → Vec4) (l : Idx12) : ℝ :=
  (τ - τ') * coef12 l (G3_X (τ - τ') (G3_z L g T J) g (L.resid τ g T J) J e) / L.bfun τ' (gtr g T)

/-- The vectors of G3. -/
def G3_f (L : Law) (g T : Mat4) (J : Vec4) (e : Fin 3 → Vec4) (l : Idx12) : Vec4 :=
  G3_col (G3_F (G3_z L g T J) g J e) *ᵥ vec12 l

/-- **G3 at one point.** -/
theorem G3_point (L : Law) {g T : Mat4} {J : Vec4} (hg : IsLorentzian g) (hJ : ip g J J < 0) (hT : T.IsSymm)
    {e : Fin 3 → Vec4} (h0 : ∀ i, ip g J (e i) = 0) (h1 : ∀ i j, ip g (e i) (e j) = if i = j then 1 else 0)
    {M τ τ' : ℝ} (hM : 1 ≤ M) (hτ : 0 < τ) (hsm : 8 * M ^ 2 * √τ ≤ 1) (hv : L.Val M g J (gtr g T))
    (hE : MLe (L.resid τ g T J) (τ ^ 3 / (16384 * M ^ 8))) (hτ' : 0 < τ') (hττ : τ' ≤ τ / 2) :
    0 < G3_z L g T J ∧ L.resid τ' g T J
        = L.bfun τ' (gtr g T) • ∑ l, G3_C L τ τ' g T J e l • dyad (G3_f L g T J e l) ∧
      ∀ l, 0 ≤ G3_C L τ τ' g T J e l ∧ VLe (G3_f L g T J e l) (8 * M ^ 2) ∧
        (8 * M ^ 2)⁻¹ ≤ ip g (G3_f L g T J e l) (G3_f L g T J e l) ∧
        |ip g J (G3_f L g T J e l)| + √(G3_C L τ τ' g T J e l) ≤ 8 * M ^ 2 * √τ := by
  have hM0 : 0 < M := by linarith
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hMM2 : M ≤ M ^ 2 := by nlinarith
  have hs0 := Real.sqrt_nonneg τ
  have hsq : √τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hτs : 64 * M ^ 4 * τ ≤ 1 := by
    have h2 : (8 * M ^ 2 * √τ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hsm
    have h3 : (8 * M ^ 2 * √τ) ^ 2 = 64 * M ^ 4 * τ := by rw [mul_pow, hsq]; ring
    linarith
  have hM4 : M ≤ M ^ 4 := by simpa using pow_le_pow_right₀ hM (show 1 ≤ 4 by norm_num)
  have hMτ : 8 * M * τ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hM4 hτ.le]
  have hτ1 : τ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hM hτ.le]
  have hn := L.n_pos _ hv.mem
  have hw := L.w_pos hv.mem
  have hn2 : (M ^ 2)⁻¹ ≤ L.n (gtr g T) ^ 2 := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hv.n_ge 2
  have hn3 : L.n (gtr g T) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hn.le hv.n_le 2
  -- the trace of the error
  have htr : |gtr g (L.resid τ g T J)| ≤ τ := by
    refine (hv.g_le.gtr hE).trans ?_
    have h2 : 16 * (M * (τ ^ 3 / (16384 * M ^ 8))) = τ * (τ ^ 2 / (1024 * M ^ 7)) := by field_simp; ring
    rw [h2]
    have h3 : τ ^ 2 / (1024 * M ^ 7) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h4 : (1:ℝ) ≤ M ^ 7 := one_le_pow₀ hM
      have h5 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le hτ1
      linarith
    nlinarith
  obtain ⟨z1, z2⟩ := G3_z_bounds L hg hM hτ hτ1 hv htr
  change τ / M ≤ G3_z L g T J at z1
  change G3_z L g T J ≤ 4 * M * τ at z2
  set z := G3_z L g T J with hzdef
  have hz0 : 0 < z := (by positivity : 0 < τ / M).trans_le z1
  have hz2 : z ≤ 1 / 2 := by linarith
  have hzd : -ip g J J = L.n (gtr g T) ^ 2 * (1 + z) := by
    rw [hzdef, G3_z]; field_simp; ring
  have hj : (M ^ 2)⁻¹ ≤ -ip g J J := by rw [hzd]; nlinarith [sq_nonneg (L.n (gtr g T))]
  have hb1 : (M ^ 3)⁻¹ ≤ L.bfun τ' (gtr g T) := by
    rw [Law.bfun, le_div_iff₀ (by positivity)]
    calc (M ^ 3)⁻¹ * L.n (gtr g T) ^ 2 ≤ (M ^ 3)⁻¹ * M ^ 2 := by gcongr
      _ = M⁻¹ := by field_simp
      _ ≤ _ := by linarith [hv.w_ge]
  have hb0 : 0 < L.bfun τ' (gtr g T) := (by positivity : (0:ℝ) < (M ^ 3)⁻¹).trans_le hb1
  have hσ : 0 < τ - τ' := by linarith
  have hF := G3_frame_bound hg hM hv.inv_le hv.J_le hj hz0 (by linarith) h0 h1
  have hX := G3_X_bound (σ := τ - τ') hM hv.g_le hτ hτ1 (by linarith) z1 hF hE
  refine ⟨hz0, G3_identity L hg hJ hT h0 h1 hz0 hσ hn hzd hb0, fun l => ?_⟩
  obtain ⟨c1, c2⟩ := G3_coef hX l
  have hC0 : 0 ≤ G3_C L τ τ' g T J e l := div_nonneg (mul_nonneg hσ.le c1) hb0.le
  have hC1 : G3_C L τ τ' g T J e l ≤ M ^ 4 * τ := by
    rw [G3_C, div_le_iff₀ hb0]
    have h2 : (τ - τ') * coef12 l (G3_X (τ - τ') z g (L.resid τ g T J) J e) ≤ τ * 1 := by
      apply mul_le_mul (by linarith) (by linarith) c1 hτ.le
    have h3 : τ * 1 ≤ M ^ 4 * τ * (M ^ 3)⁻¹ := by
      have : M ^ 4 * τ * (M ^ 3)⁻¹ = M * τ := by field_simp
      rw [this]; nlinarith
    have h4 : M ^ 4 * τ * (M ^ 3)⁻¹ ≤ M ^ 4 * τ * L.bfun τ' (gtr g T) := by gcongr
    exact h2.trans (h3.trans h4)
  have hf : G3_f L g T J e l = G3_F z g J e l.1.1.1 + (if l.2 then (1:ℝ) else -1) • G3_F z g J e l.1.1.2 :=
    G3_col_vec _ l
  have hc : (if l.2 then (1:ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  have hc' : |(if l.2 then (1:ℝ) else -1)| = 1 := by split_ifs <;> norm_num
  obtain ⟨p1, p2⟩ := G3_ip hg hJ hz0 h0 h1 l.1.2 hc
  rw [hf]
  refine ⟨hC0, ?_, ?_, ?_⟩
  · refine ((hF _).add ((hF _).smul _)).mono ?_
    rw [hc']; nlinarith
  · refine le_trans ?_ p1
    calc (8 * M ^ 2)⁻¹ ≤ (2:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ ≤ 1 - z := by linarith
  · have h2 : √(z * -ip g J J) ≤ 3 * M ^ 2 * √τ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h3 : (3 * M ^ 2 * √τ) ^ 2 = 9 * M ^ 4 * τ := by rw [mul_pow, hsq]; ring
      rw [h3]
      have h4 : -ip g J J ≤ 2 * M ^ 2 := by rw [hzd]; nlinarith [sq_nonneg (L.n (gtr g T))]
      have h5 : 0 ≤ -ip g J J := by linarith
      calc z * -ip g J J ≤ (4 * M * τ) * (2 * M ^ 2) := by gcongr
        _ = 8 * M ^ 3 * τ := by ring
        _ ≤ 9 * M ^ 4 * τ := by
          have : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
          gcongr
          norm_num
    have h6 : √(G3_C L τ τ' g T J e l) ≤ M ^ 2 * √τ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, hsq]
      calc _ ≤ M ^ 4 * τ := hC1
        _ = (M ^ 2) ^ 2 * τ := by ring
    have h7 := p2.trans h2
    have h8 : 0 ≤ M ^ 2 * √τ := by positivity
    linarith

/-! ### Smoothness -/

section smooth
variable {m : ℕ} {U : Set (Pt m)} {g T : Pt m → Mat4} {J : Pt m → Vec4} {e : Fin 3 → Pt m → Vec4}

theorem G3_law_smooth (L : Law) (hU : ContDiffOn ℝ ∞ (fun x => gtr (g x) (T x)) U)
    (hI : ∀ x ∈ U, gtr (g x) (T x) ∈ L.I) :
    ContDiffOn ℝ ∞ (fun x => L.p (gtr (g x) (T x))) U ∧ ContDiffOn ℝ ∞ (fun x => L.n (gtr (g x) (T x))) U ∧
      ContDiffOn ℝ ∞ (fun x => L.w (gtr (g x) (T x))) U := by
  have hp := L.smooth_p.comp hU hI
  exact ⟨hp, L.smooth_n.comp hU hI, (L.smooth_ε.comp hU hI).add hp⟩

theorem G3_smooth (L : Law) (hg : ContDiffOn ℝ ∞ g U) (hT : ContDiffOn ℝ ∞ T U) (hJ : ContDiffOn ℝ ∞ J U)
    (he : ∀ i, ContDiffOn ℝ ∞ (e i) U) (hl : ∀ x ∈ U, IsLorentzian (g x)) (hj : ∀ x ∈ U, ip (g x) (J x) (J x) < 0)
    (hI : ∀ x ∈ U, gtr (g x) (T x) ∈ L.I) (hz : ∀ x ∈ U, 0 < G3_z L (g x) (T x) (J x)) {τ τ' : ℝ} (hτ' : 0 < τ')
    (l : Idx12) :
    ContDiffOn ℝ ∞ (fun x => G3_f L (g x) (T x) (J x) (fun i => e i x) l) U ∧
    ContDiffOn ℝ ∞ (fun x => G3_C L τ τ' (g x) (T x) (J x) (fun i => e i x) l) U := by
  have ht := contDiffOn_gtr hg hT
  obtain ⟨hp, hn, hw⟩ := G3_law_smooth L ht hI
  have hn0 : ∀ x ∈ U, L.n (gtr (g x) (T x)) ^ 2 ≠ 0 := fun x hx => (pow_pos (L.n_pos _ (hI x hx)) 2).ne'
  have hjj := (contDiffOn_ip hg hJ hJ).neg
  have hzs : ContDiffOn ℝ ∞ (fun x => G3_z L (g x) (T x) (J x)) U :=
    (hjj.div (hn.pow 2) hn0).sub contDiffOn_const
  have hinv := contDiffOn_inv hg fun x hx => (hl x hx).isUnit_det.ne_zero
  have hb : ContDiffOn ℝ ∞ (fun x => L.bfun τ' (gtr (g x) (T x))) U :=
    (hw.add contDiffOn_const).div (hn.pow 2) hn0
  have hbτ : ContDiffOn ℝ ∞ (fun x => L.bfun τ (gtr (g x) (T x))) U :=
    (hw.add contDiffOn_const).div (hn.pow 2) hn0
  have hb0 : ∀ x ∈ U, L.bfun τ' (gtr (g x) (T x)) ≠ 0 := fun x hx =>
    (div_pos (by have := L.w_pos (hI x hx); linarith) (pow_pos (L.n_pos _ (hI x hx)) 2)).ne'
  have hE : ContDiffOn ℝ ∞ (fun x => L.resid τ (g x) (T x) (J x)) U := by
    refine contDiffOn_mat.2 fun a b => ?_
    simp only [L.resid_eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((contDiffOn_mat.1 hT a b).sub ((hp.add contDiffOn_const).mul (contDiffOn_mat.1 hinv a b))).sub
      (hbτ.mul (contDiffOn_mat.1 (contDiffOn_dyad hJ) a b))
  have hF : ∀ A, ContDiffOn ℝ ∞ (fun x => G3_F (G3_z L (g x) (T x) (J x)) (g x) (J x) (fun i => e i x) A) U := by
    intro A
    refine Fin.cases ?_ (fun i => ?_) A
    · simp only [G3_F, Fin.cons_zero]
      have h1 : ContDiffOn ℝ ∞ (fun x => √(G3_z L (g x) (T x) (J x))) U := hzs.sqrt fun x hx => (hz x hx).ne'
      have h2 : ContDiffOn ℝ ∞ (fun x => √(-ip (g x) (J x) (J x))) U :=
        hjj.sqrt fun x hx => by have := hj x hx; linarith
      exact (h1.div h2 fun x hx => (Real.sqrt_pos.2 (by have := hj x hx; linarith)).ne').smul hJ
    · simp only [G3_F, Fin.cons_succ]; exact he i
  have hs : ∀ A, ContDiffOn ℝ ∞ (fun x => G3_s (G3_z L (g x) (T x) (J x)) A) U := by
    intro A
    refine Fin.cases ?_ (fun i => ?_) A
    · simp only [G3_s, Fin.cons_zero]; exact (hzs.inv fun x hx => (hz x hx).ne').neg
    · simp only [G3_s, Fin.cons_succ]; exact contDiffOn_const
  have hX : ∀ A B, ContDiffOn ℝ ∞ (fun x => G3_X (τ - τ') (G3_z L (g x) (T x) (J x)) (g x)
      (L.resid τ (g x) (T x) (J x)) (J x) (fun i => e i x) A B) U := by
    intro A B
    simp only [G3_X, Matrix.of_apply]
    exact contDiffOn_const.add (contDiffOn_const.mul (((hs A).mul (hs B)).mul
      (contDiffOn_dotProduct (contDiffOn_mulVec hg (hF A)) (contDiffOn_mulVec hE (contDiffOn_mulVec hg (hF B))))))
  constructor
  · unfold G3_f
    refine contDiffOn_mulVec (contDiffOn_mat.2 fun a A => ?_) contDiffOn_const
    simp only [G3_col, Matrix.of_apply]
    exact contDiffOn_vec.1 (hF A) a
  · unfold G3_C coef12
    exact (contDiffOn_const.mul (((((hX _ _).add (hX _ _)).div_const _).sub
      ((ContDiffOn.sum fun a _ => hX a a).div_const _)).add (contDiffOn_const.mul (hX _ _)) |>.div_const _)).div hb hb0

end smooth

/-- **G3. Decomposition near a fluid.** If `T` is the near-fluid tensor with parameter `τ` up to an error
`≤ om(M,τ)`, then for `0 < τ' ≤ τ/2` the tensor `resid τ'` is `κ_{τ'} ∑ C_l f_l f_l` with twelve smooth terms and
`|g(J,f_l)| + √C_l ≤ K(M) √τ`.
Proof: `resid τ' = E + (τ-τ')(∑ e_i e_i + z û û)`, `z = |J|²/n² - 1 = (3τ + tr E)/(w + τ)` by G1. In the frame
`(√z û, e_1, e_2, e_3)` the matrix of `resid τ'/(τ-τ')` is `1 + O(|E|/(τ z))` (G3a); G2c; `f_l = v_l⁰ √z û + v_l^i e_i`,
`C_l = (τ-τ') coef12_l/κ_{τ'}`, `g(f_l,f_l) ≥ 1 - z ≥ ½`. -/
theorem near_decomp (L : Law) : ∃ (om : ℝ → ℝ → ℝ) (K : ℝ → ℝ), IsConst K ∧ (∀ M τ, 1 ≤ M → 0 < τ → 0 < om M τ) ∧
    ∀ (m : ℕ) (U : Set (Pt m)) (g T : Pt m → Mat4) (J : Pt m → Vec4) (M τ τ' : ℝ), IsOpen U →
    ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ T U → ContDiffOn ℝ ∞ J U →
    (∀ x ∈ U, IsLorentzian (g x) ∧ ip (g x) (J x) (J x) < 0 ∧ (T x).IsSymm) → 1 ≤ M → 0 < τ → K M * √τ ≤ 1 →
    (∀ x ∈ U, L.Val M (g x) (J x) (gtr (g x) (T x)) ∧ MLe (L.resid τ (g x) (T x) (J x)) (om M τ)) →
    0 < τ' → τ' ≤ τ / 2 →
    ∃ (f : Idx12 → Pt m → Vec4) (C : Idx12 → Pt m → ℝ), (∀ l, ContDiffOn ℝ ∞ (f l) U ∧ ContDiffOn ℝ ∞ (C l) U) ∧
      ∀ x ∈ U, L.resid τ' (g x) (T x) (J x)
          = L.bfun τ' (gtr (g x) (T x)) • ∑ l, C l x • dyad (f l x) ∧
        ∀ l, 0 ≤ C l x ∧ VLe (f l x) (K M) ∧ (K M)⁻¹ ≤ ip (g x) (f l x) (f l x) ∧
          |ip (g x) (J x) (f l x)| + √(C l x) ≤ K M * √τ := by
  obtain ⟨e, he⟩ := exists_frame
  refine ⟨fun M τ => τ ^ 3 / (16384 * M ^ 8), fun M => 8 * (max M 1) ^ 2, ⟨fun M M' h => ?_, fun M => ?_⟩,
    fun M τ hM hτ => ?_, ?_⟩
  · have h1 := max_le_max_right (1:ℝ) h
    show 8 * (max M 1) ^ 2 ≤ 8 * (max M' 1) ^ 2
    gcongr
  · have h1 : (1:ℝ) ≤ (max M 1) ^ 2 := one_le_pow₀ (le_max_right _ _)
    show 1 ≤ 8 * (max M 1) ^ 2
    linarith
  · have : 0 < M := by linarith
    show 0 < τ ^ 3 / (16384 * M ^ 8)
    positivity
  intro m U g T J M τ τ' _ hg hT hJ hx hM hτ hsm hv hτ' hττ
  simp only [max_eq_left hM] at hsm hv ⊢
  have hfr := fun x hxU => he (g x) (J x) (hx x hxU).1 (hx x hxU).2.1
  have hpt := fun x hxU => G3_point L (hx x hxU).1 (hx x hxU).2.1 (hx x hxU).2.2 (hfr x hxU).2.1 (hfr x hxU).2.2
    hM hτ hsm (hv x hxU).1 (hv x hxU).2 hτ' hττ
  have hes : ∀ i, ContDiffOn ℝ ∞ (fun x => e i (g x, J x)) U := fun i x hxU =>
    ((hfr x hxU).1 i).comp_contDiffWithinAt x ((hg x hxU).prodMk (hJ x hxU))
  exact ⟨fun l x => G3_f L (g x) (T x) (J x) (fun i => e i (g x, J x)) l,
    fun l x => G3_C L τ τ' (g x) (T x) (J x) (fun i => e i (g x, J x)) l,
    fun l => G3_smooth L hg hT hJ hes (fun x hxU => (hx x hxU).1) (fun x hxU => (hx x hxU).2.1)
      (fun x hxU => (hv x hxU).1.mem) (fun x hxU => (hpt x hxU).1) hτ' l,
    fun x hxU => (hpt x hxU).2⟩

/-! ## G4. Decomposition of a strict subsolution -/

/-! Helper lemmas for G4a. -/

section G4aDecomposition
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

lemma G4a_gtr_sum (g : Matrix ι ι ℝ) {κ : Type*} (s : Finset κ) (A : κ → Matrix ι ι ℝ) :
    gtr g (∑ i ∈ s, A i) = ∑ i ∈ s, gtr g (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gtr]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gtr_add, ih]

lemma G4a_ip_continuous (g : Matrix ι ι ℝ) : Continuous fun x : ι → ℝ => ip g x x := by
  simp only [ip_eq_sum]; fun_prop

/-- One rotation: if two of the values `g(v_i,v_i)` lie on different sides of `m`, a rotation in the plane
of `v_i, v_j` gives one of them the value `m` and does not change `∑ v_i v_i`. -/
lemma G4a_rotate_step (g : Matrix ι ι ℝ) (v : κ → ι → ℝ) (m : ℝ) {i j : κ} (hi : ip g (v i) (v i) < m)
    (hj : m < ip g (v j) (v j)) :
    ∃ v' : κ → ι → ℝ, ∑ l, dyad (v' l) = ∑ l, dyad (v l) ∧ ip g (v' i) (v' i) = m ∧
      ∀ l, l ≠ i → l ≠ j → v' l = v l := by
  have hij : i ≠ j := by rintro rfl; linarith
  have hcont : Continuous fun θ : ℝ => ip g (Real.cos θ • v i + Real.sin θ • v j)
      (Real.cos θ • v i + Real.sin θ • v j) := (G4a_ip_continuous g).comp (by fun_prop)
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc (a := 0) (b := Real.pi / 2) (by positivity)
    hcont.continuousOn (show m ∈ Set.Icc _ _ by simp; exact ⟨hi.le, hj.le⟩)
  simp only at hθ
  refine ⟨fun l => if l = i then Real.cos θ • v i + Real.sin θ • v j else
    if l = j then -Real.sin θ • v i + Real.cos θ • v j else v l, ?_, by simp [hθ], ?_⟩
  · rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_add_of_mem i j (Finset.mem_univ _)
      (Finset.mem_univ _) hij]
    · ext a b
      simp only [ite_true, ite_eq_right hij.symm, Matrix.add_apply, Matrix.sub_apply, dyad_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.zero_apply]
      linear_combination (v i a * v i b + v j a * v j b) * Real.sin_sq_add_cos_sq θ
    · rintro l - ⟨h1, h2⟩; simp [h1, h2]
  · intro l h1 h2; simp [h1, h2]

/-- **Schur-Horn for an equal diagonal, vector form.** For finitely many vectors `v_i` there are as many
vectors `f_i` with `∑ f_i f_i = ∑ v_i v_i` and all `g(f_i,f_i)` equal. -/
theorem G4a_equal_squares [Nonempty κ] (g : Matrix ι ι ℝ) (v : κ → ι → ℝ) :
    ∃ f : κ → ι → ℝ, ∑ i, dyad (f i) = ∑ i, dyad (v i) ∧
      ∀ i, ip g (f i) (f i) = gtr g (∑ i, dyad (v i)) / Fintype.card κ := by
  set m := gtr g (∑ i, dyad (v i)) / Fintype.card κ with hm
  suffices H : ∀ N : ℕ, ∀ w : κ → ι → ℝ, ∑ i, dyad (w i) = ∑ i, dyad (v i) →
      (Finset.univ.filter fun i => ip g (w i) (w i) ≠ m).card ≤ N →
      ∃ f : κ → ι → ℝ, ∑ i, dyad (f i) = ∑ i, dyad (v i) ∧ ∀ i, ip g (f i) (f i) = m from
    H _ v rfl le_rfl
  intro N
  induction N with
  | zero =>
    intro w hw hN
    refine ⟨w, hw, fun i => ?_⟩
    by_contra hne
    have : i ∈ Finset.univ.filter fun i => ip g (w i) (w i) ≠ m := by simp [hne]
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hN)] at this
    simp at this
  | succ N ih =>
    intro w hw hN
    by_cases hall : ∀ i, ip g (w i) (w i) = m
    · exact ⟨w, hw, hall⟩
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hcard : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
    have hsum : ∑ i, (ip g (w i) (w i) - m) = 0 := by
      have h1 : ∑ i, ip g (w i) (w i) = gtr g (∑ i, dyad (v i)) := by
        rw [← hw, G4a_gtr_sum]; exact Finset.sum_congr rfl fun i _ => (gtr_dyad g (w i)).symm
      rw [Finset.sum_sub_distrib, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm]
      field_simp; ring
    obtain ⟨j, -, hj⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero _ hsum
      ⟨i₀, Finset.mem_univ _, sub_ne_zero.2 hi₀⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero
      (fun i => -(ip g (w i) (w i) - m)) (by rw [Finset.sum_neg_distrib, hsum, neg_zero])
      ⟨i₀, Finset.mem_univ _, neg_ne_zero.2 (sub_ne_zero.2 hi₀)⟩
    obtain ⟨w', h1, h2, h3⟩ := G4a_rotate_step g w m (i := i) (j := j) (by linarith) (by linarith)
    refine ih w' (h1.trans hw) (Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hN))
    refine Finset.ssubset_iff_of_subset (fun l hl => ?_) |>.2 ⟨i, by simp; linarith, by simp [h2]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    by_cases hli : l = i
    · rw [hli]; linarith
    by_cases hlj : l = j
    · rw [hlj]; linarith
    · rwa [h3 l hli hlj] at hl

end G4aDecomposition

section G4aCone
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every positive definite `A` is `∑_{i ≤ n} f_i f_i` with `g(f_i,f_i) = tr A / n` for all `i`. -/
theorem G4a_four_squares [Nonempty ι] (g : Matrix ι ι ℝ) {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ f : ι → ι → ℝ, A = ∑ i, dyad (f i) ∧ ∀ i, ip g (f i) (f i) = gtr g A / Fintype.card ι := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix ι ι ℝ, A = Bᴴ * B := by
    open scoped MatrixOrder in
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  have hv : A = ∑ i, dyad (B i) := by
    rw [hB]; ext a b
    simp [Matrix.mul_apply, Matrix.sum_apply]
  obtain ⟨f, h1, h2⟩ := G4a_equal_squares g (fun i => B i)
  rw [← hv] at h1 h2
  exact ⟨f, h1.symm, h2⟩

omit [DecidableEq ι] in
/-- Positive definiteness is an open condition on symmetric matrices. -/
lemma G4a_posDef_eventually {A₀ : Matrix ι ι ℝ} (h : A₀.PosDef) : ∀ᶠ A in 𝓝 A₀, A.IsSymm → A.PosDef := by
  have hK : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere _ _
  have hcont : Continuous fun z : Matrix ι ι ℝ × (ι → ℝ) => z.2 ⬝ᵥ z.1 *ᵥ z.2 := by
    simp only [dotProduct, mulVec]; fun_prop
  have h1 : ∀ᶠ A in 𝓝 A₀, ∀ x ∈ Metric.sphere (0 : ι → ℝ) 1, 0 < x ⬝ᵥ A *ᵥ x := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    refine hcont.continuousAt.eventually (lt_mem_nhds ?_)
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    simpa using h.dotProduct_mulVec_pos hx0
  filter_upwards [h1] with A hA hsymm
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsymm, ?_⟩
  intro x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 := hA (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h2
  rw [star_trivial]
  have h3 := inv_pos.2 hn
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h2 h3.le) h3.le

omit [DecidableEq ι] in
lemma G4a_gtr_continuous (g : Matrix ι ι ℝ) : Continuous (gtr g) := by unfold gtr; fun_prop

/-! ### The simplex -/

variable [LinearOrder ι]

/-- Index set of the components `A_{ab}`, `a ≤ b`, of a symmetric tensor (`n(n+1)/2` elements). -/
abbrev G4a_SymIdx (ι : Type*) [LinearOrder ι] := {p : ι × ι // p.1 ≤ p.2}

/-- The symmetric matrix with the entries `1` at `(a,b)` and `(b,a)`. -/
def G4a_symUnit (p : G4a_SymIdx ι) : Matrix ι ι ℝ :=
  Matrix.of fun a b => if (a = p.1.1 ∧ b = p.1.2) ∨ (a = p.1.2 ∧ b = p.1.1) then 1 else 0

omit [Fintype ι] in
lemma G4a_symUnit_isSymm (p : G4a_SymIdx ι) : (G4a_symUnit p).IsSymm := by
  ext a b
  simp only [G4a_symUnit, Matrix.transpose_apply, Matrix.of_apply]
  congr 1; apply propext; tauto

lemma G4a_symm_expand {X : Matrix ι ι ℝ} (hX : X.IsSymm) :
    X = ∑ p : G4a_SymIdx ι, X p.1.1 p.1.2 • G4a_symUnit p := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, G4a_symUnit, Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : G4a_SymIdx ι)]
  · rcases le_total a b with h | h
    · simp [h]
    · simp [h, hX.apply]
  · rintro ⟨⟨c, d⟩, hcd⟩ - hne
    simp only at hcd ⊢
    rw [ite_eq_right, mul_zero]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hne (by simp [hcd])
    · exact hne (by simp [hcd])
  · simp

/-- **Lemma 5.1, simplex version**, in dimension `n`. -/
theorem G4a_simplex [Nonempty ι] (g : Matrix ι ι ℝ) {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.PosDef) (htr : 0 < gtr g A₀) :
    ∃ (f : Option (G4a_SymIdx ι) × ι → ι → ℝ) (c : Option (G4a_SymIdx ι) × ι → (Matrix ι ι ℝ →ᵃ[ℝ] ℝ))
      (N : Set (Matrix ι ι ℝ)), IsOpen N ∧ A₀ ∈ N ∧ (∀ A ∈ N, ∀ l, 0 < c l A ∧ c l A ≤ 1) ∧
      (∀ A ∈ N, A.IsSymm → A = ∑ l, c l A • dyad (f l)) ∧
      ∀ l, gtr g A₀ / (2 * Fintype.card ι) ≤ ip g (f l) (f l) := by
  have hsymm₀ : A₀.IsSymm := by
    have := hA₀.isHermitian; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  -- the directions of the vertices
  let V : Option (G4a_SymIdx ι) → Matrix ι ι ℝ := fun j => j.elim (-∑ p, G4a_symUnit p) G4a_symUnit
  have hVsymm : ∀ j, (V j).IsSymm := by
    rintro (_ | p)
    · have : (∑ p : G4a_SymIdx ι, G4a_symUnit p)ᵀ = ∑ p : G4a_SymIdx ι, G4a_symUnit p := by
        rw [Matrix.transpose_sum]; exact Finset.sum_congr rfl fun p _ => G4a_symUnit_isSymm p
      change (-∑ p : G4a_SymIdx ι, G4a_symUnit p)ᵀ = _
      rw [Matrix.transpose_neg, this]; rfl
    · exact G4a_symUnit_isSymm p
  -- a size `ε` for which all vertices are good
  have hgood : ∀ᶠ A in 𝓝 A₀, A.IsSymm → A.PosDef ∧ gtr g A₀ / 2 < gtr g A := by
    filter_upwards [G4a_posDef_eventually hA₀,
      (G4a_gtr_continuous g).continuousAt.eventually (lt_mem_nhds (by linarith : gtr g A₀ / 2 < gtr g A₀))]
      with A h3 h5 h6
    exact ⟨h3 h6, h5⟩
  have hε : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ j, (A₀ + ε • V j).PosDef ∧ gtr g A₀ / 2 < gtr g (A₀ + ε • V j) := by
    rw [Filter.eventually_all]; intro j
    have h1 : Filter.Tendsto (fun ε : ℝ => A₀ + ε • V j) (𝓝[>] 0) (𝓝 A₀) := by
      have h0 : Continuous fun ε : ℝ => A₀ + ε • V j := by fun_prop
      have := h0.tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually hgood] with ε h2 using h2 (hsymm₀.add ((hVsymm j).smul ε))
  obtain ⟨ε, hεj, hε0⟩ := (hε.and self_mem_nhdsWithin).exists
  replace hε0 : 0 < ε := hε0
  -- barycentric coordinates
  set D : ℝ := (Fintype.card (G4a_SymIdx ι) : ℝ) + 1 with hD
  have hD0 : 0 < D := by positivity
  let L₀ : Matrix ι ι ℝ →ₗ[ℝ] ℝ := -((D * ε)⁻¹) • ∑ p : G4a_SymIdx ι, Matrix.entryLinearMap ℝ ℝ p.1.1 p.1.2
  let L : Option (G4a_SymIdx ι) → (Matrix ι ι ℝ →ₗ[ℝ] ℝ) :=
    fun j => j.elim L₀ fun p => L₀ + ε⁻¹ • Matrix.entryLinearMap ℝ ℝ p.1.1 p.1.2
  let μ : Option (G4a_SymIdx ι) → (Matrix ι ι ℝ →ᵃ[ℝ] ℝ) :=
    fun j => (L j).toAffineMap + AffineMap.const ℝ _ (D⁻¹ - L j A₀)
  have hL₀ : ∀ X, L₀ X = -(D * ε)⁻¹ * ∑ p : G4a_SymIdx ι, X p.1.1 p.1.2 := fun X => by
    simp [L₀, LinearMap.sum_apply]
  have hμ : ∀ j A, μ j A = D⁻¹ + L j (A - A₀) := fun j A => by
    simp only [μ, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap, AffineMap.const_apply, map_sub]
    ring
  have hμsum : ∀ A, ∑ j, μ j A = 1 := fun A => by
    simp only [hμ, Finset.sum_add_distrib, Fintype.sum_option]
    have h1 : ∑ p : G4a_SymIdx ι, L (some p) (A - A₀)
        = (Fintype.card (G4a_SymIdx ι) : ℝ) * L₀ (A - A₀) + ε⁻¹ * ∑ p : G4a_SymIdx ι, (A - A₀) p.1.1 p.1.2 := by
      simp only [L, Option.elim, LinearMap.add_apply, LinearMap.smul_apply, Finset.sum_add_distrib,
        Matrix.entryLinearMap_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change D⁻¹ + _ + (L₀ (A - A₀) + _) = 1
    have h2 : (Fintype.card (G4a_SymIdx ι) : ℝ) = D - 1 := by rw [hD]; ring
    rw [h2, hL₀]; field_simp; ring
  have hμA : ∀ A : Matrix ι ι ℝ, A.IsSymm → A = ∑ j, μ j A • (A₀ + ε • V j) := fun A hA => by
    have h1 : ∑ j, μ j A • (A₀ + ε • V j) = (∑ j, μ j A) • A₀ + ∑ j, (μ j A * ε) • V j := by
      rw [Finset.sum_smul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_add, smul_smul]
    have h2 : ∑ j, (μ j A * ε) • V j = A - A₀ := by
      rw [Fintype.sum_option]
      change (μ none A * ε) • (-∑ p, G4a_symUnit p) + ∑ p : G4a_SymIdx ι, (μ (some p) A * ε) • G4a_symUnit p = _
      rw [smul_neg, Finset.smul_sum, neg_add_eq_sub, ← Finset.sum_sub_distrib]
      conv_rhs => rw [G4a_symm_expand (hA.sub hsymm₀)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← sub_smul]; congr 1
      rw [hμ, hμ]
      change (D⁻¹ + (L₀ (A - A₀) + ε⁻¹ * (A - A₀) p.1.1 p.1.2)) * ε - (D⁻¹ + L₀ (A - A₀)) * ε = _
      field_simp; ring
    rw [h1, hμsum, one_smul, h2]; abel
  -- the squares of each vertex
  choose F hF1 hF2 using fun j => G4a_four_squares g (hεj j).1
  refine ⟨fun l => F l.1 l.2, fun l => μ l.1, {A | ∀ j, 0 < μ j A}, ?_, ?_, ?_, ?_, ?_⟩
  · have : {A : Matrix ι ι ℝ | ∀ j, 0 < μ j A} = ⋂ j, {A | 0 < μ j A} := by ext; simp
    rw [this]
    refine isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ?_
    have h1 : Continuous fun A => D⁻¹ + L j (A - A₀) :=
      continuous_const.add ((L j).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
    exact h1.congr fun A => (hμ j A).symm
  · intro j; rw [hμ, sub_self, map_zero, add_zero]; exact inv_pos.2 hD0
  · intro A hA l
    refine ⟨hA l.1, ?_⟩
    rw [← hμsum A]
    exact Finset.single_le_sum (f := fun j => μ j A) (fun j _ => (hA j).le) (Finset.mem_univ l.1)
  · intro A _ hsymm
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [hμA A hsymm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only
    rw [← Finset.smul_sum, ← hF1 j]
  · intro l
    simp only
    rw [hF2 l.1 l.2, mul_comm 2 (Fintype.card ι : ℝ), ← div_div, div_right_comm]
    exact div_le_div_of_nonneg_right (hεj l.1).2.le hcard.le

end G4aCone

/-- **Lemma 5.1 for spacetime**: `44` vectors. -/
theorem G4a_simplex44 {g A₀ : Mat4} (hA₀ : A₀.PosDef) (htr : 0 < gtr g A₀) :
    ∃ (f : Fin 44 → Vec4) (c : Fin 44 → (Mat4 →ᵃ[ℝ] ℝ)) (N : Set Mat4), IsOpen N ∧ A₀ ∈ N ∧
      (∀ A ∈ N, ∀ l, 0 < c l A ∧ c l A ≤ 1) ∧ (∀ A ∈ N, A.IsSymm → A = ∑ l, c l A • dyad (f l)) ∧
      ∀ l, gtr g A₀ / 8 ≤ ip g (f l) (f l) := by
  obtain ⟨f, c, N, h1, h2, h3, h4, h5⟩ := G4a_simplex g hA₀ htr
  have hcard : Fintype.card (Option (G4a_SymIdx (Fin 4)) × Fin 4) = 44 := by decide
  let φ : Fin 44 ≃ Option (G4a_SymIdx (Fin 4)) × Fin 4 := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun l => f (φ l), fun l => c (φ l), N, h1, h2, fun A hA l => h3 A hA _, fun A hA hs => ?_,
    fun l => ?_⟩
  · conv_lhs => rw [h4 A hA hs]
    exact (Equiv.sum_comp φ fun l => c l A • dyad (f l)).symm
  · have h6 := h5 (φ l)
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h6
    convert h6 using 2; norm_num

lemma G4a_ip_sub (g g₀ : Mat4) (v w : Vec4) : ip (g - g₀) v w = ip g v w - ip g₀ v w := by
  simp [ip, sub_mulVec, dotProduct_sub]

/-- **G4a. Lemma 5.1**, local form: `44` constant vectors and smooth (affine) coefficients near `(g₀, A₀)`. It
follows from `G4a_simplex44` and continuity in `g`. -/
theorem local_decomp {g₀ A₀ : Mat4} (hA : A₀.PosDef) (htr : 0 < gtr g₀ A₀) :
    ∃ (f : Fin 44 → Vec4) (c : Fin 44 → Mat4 → ℝ) (M r : ℝ), 1 ≤ M ∧ 0 < r ∧ (∀ l, ContDiff ℝ ∞ (c l)) ∧
      ∀ g A : Mat4, A.IsSymm → MLe (g - g₀) r → MLe (A - A₀) r →
        A = ∑ l, c l A • dyad (f l) ∧ ∀ l, 0 ≤ c l A ∧ c l A ≤ M ∧ VLe (f l) M ∧ M⁻¹ ≤ ip g (f l) (f l) := by
  obtain ⟨f, c, N, h1, h2, h3, h4, h5⟩ := G4a_simplex44 hA htr
  set t := gtr g₀ A₀ with ht
  -- a common bound of the vectors
  obtain ⟨F, hF1, hF⟩ : ∃ F : ℝ, 1 ≤ F ∧ ∀ l, VLe (f l) F := by
    refine ⟨1 + ∑ l, ∑ a, |f l a|, ?_, fun l a => ?_⟩
    · have : 0 ≤ ∑ l, ∑ a, |f l a| := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun a _ => abs_nonneg _
      linarith
    · have h6 : |f l a| ≤ ∑ a, |f l a| :=
        Finset.single_le_sum (f := fun a => |f l a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)
      have h7 : ∑ a, |f l a| ≤ ∑ l, ∑ a, |f l a| :=
        Finset.single_le_sum (f := fun l => ∑ a, |f l a|)
          (fun l _ => Finset.sum_nonneg fun a _ => abs_nonneg _) (Finset.mem_univ l)
      linarith
  have hF0 : 0 < F := by linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h1 A₀ h2
  refine ⟨f, fun l A => c l A, max F (16 / t), min (ε / 2) (t / (256 * F ^ 2)), hF1.trans (le_max_left _ _),
    by positivity, fun l => ?_, fun g A hs hg hA' => ?_⟩
  · have h6 : (fun A => c l A) = fun A => (LinearMap.toContinuousLinearMap (c l).linear) A + c l 0 := by
      funext A
      have h7 := congrFun (AffineMap.decomp (c l)) A
      simpa using h7
    show ContDiff ℝ ∞ fun A => c l A
    rw [h6]
    exact (ContinuousLinearMap.contDiff _).add contDiff_const
  · have hAN : A ∈ N := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have h6 := (mLe_iff (by positivity)).1 (hA'.mono (min_le_left _ _))
      linarith
    refine ⟨h4 A hAN hs, fun l => ⟨(h3 A hAN l).1.le, ((h3 A hAN l).2.trans hF1).trans (le_max_left _ _),
      (hF l).mono (le_max_left _ _), ?_⟩⟩
    have h6 := MLe.ip (hg.mono (min_le_right _ _)) (hF l) (hF l)
    have h7 : 16 * (t / (256 * F ^ 2) * (F * F)) = t / 16 := by field_simp; norm_num
    rw [h7, G4a_ip_sub] at h6
    have h8 := (abs_le.1 h6).1
    have h9 := h5 l
    have h10 : (max F (16 / t))⁻¹ ≤ t / 16 := by
      rw [show t / 16 = (16 / t)⁻¹ from (inv_div _ _).symm]
      exact inv_anti₀ (by positivity) (le_max_right _ _)
    linarith

variable {m : ℕ} (P : Fin 4 → Pt m)

/-! Helper lemmas for G4b. -/

/-- Finitely many continuous functions on a compact set have a common bound `≥ 1`. -/
lemma G4b_bound {X ι : Type*} [TopologicalSpace X] [Fintype ι] {S : Set X} (hS : IsCompact S) {F : ι → X → ℝ}
    (hF : ∀ i, ContinuousOn (F i) S) : ∃ B, 1 ≤ B ∧ ∀ x ∈ S, ∀ i, |F i x| ≤ B := by
  obtain ⟨B, h1, h2⟩ := exists_bound hS (F := fun x => ∑ i, |F i x|)
    (continuousOn_finsetSum _ fun i _ => (hF i).abs)
  refine ⟨B, h1, fun x hx i => ?_⟩
  exact ((Finset.single_le_sum (f := fun i => |F i x|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans
    (le_abs_self _)).trans (h2 x hx)

/-- Finitely many positive numbers have a common positive lower bound. -/
lemma G4b_min {ι : Type*} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i) : ∃ r₀ > 0, ∀ i, r₀ ≤ r i := by
  have h0 : 0 ≤ ∑ i, (r i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hr i)).le
  refine ⟨(1 + ∑ i, (r i)⁻¹)⁻¹, by positivity, fun i => inv_le_of_inv_le₀ (hr i) ?_⟩
  have := Finset.single_le_sum (f := fun i => (r i)⁻¹) (fun i _ => (inv_pos.2 (hr i)).le) (Finset.mem_univ i)
  linarith

/-- A finite smooth partition of unity on a compact set. -/
lemma G4b_partition {m : ℕ} {ι : Type} [Fintype ι] {S : Set (Pt m)} (hS : IsCompact S) (U : ι → Set (Pt m))
    (hU : ∀ i, IsOpen (U i)) (hSU : S ⊆ ⋃ i, U i) :
    ∃ χ : ι → Pt m → ℝ, (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i x, 0 ≤ χ i x) ∧ (∀ i, tsupport (χ i) ⊆ U i) ∧
      ∀ x ∈ S, ∑ i, χ i x = 1 := by
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ (Pt m)) hS.isClosed U hU hSU
  refine ⟨fun i x => f i x, fun i => (f i).contMDiff.contDiff, fun i x => f.nonneg i x, fun i => hf i,
    fun x hx => ?_⟩
  rw [← finsum_eq_sum_of_fintype]; exact f.sum_eq_one hx


/-- Smoothness of the pointwise expressions of a strict subsolution. -/
theorem G4b_smooth {L : Law} {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J : Pt m → Vec4}
    (h : StrictSub P L Ω g J) :
    ContDiffOn ℝ ∞ (fun x => L.A (g x) (energy P g x) (J x)) Ω ∧
    ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ + ((L.n (trT P g x)) ^ 2)⁻¹ • dyad (J x)) Ω ∧
    ∀ τ', ContDiffOn ℝ ∞ (fun x => L.resid τ' (g x) (energy P g x) (J x)) Ω ∧
      ContDiffOn ℝ ∞ (fun x => L.bfun τ' (trT P g x)) Ω := by
  have hd : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (h.lorentz x hx).isUnit_det.ne_zero
  obtain ⟨hE, ht⟩ := contDiffOn_energy P hΩ h.smooth_g hd
  have hI : Set.MapsTo (trT P g) Ω L.I := fun x hx => (h.strict x hx).mem
  have hn : ContDiffOn ℝ ∞ (fun x => L.n (trT P g x)) Ω := L.smooth_n.comp ht hI
  have hp : ContDiffOn ℝ ∞ (fun x => L.p (trT P g x)) Ω := L.smooth_p.comp ht hI
  have hε : ContDiffOn ℝ ∞ (fun x => L.ε (trT P g x)) Ω := L.smooth_ε.comp ht hI
  have hw : ContDiffOn ℝ ∞ (fun x => L.w (trT P g x)) Ω := hε.add hp
  have hn0 : ∀ x ∈ Ω, L.n (trT P g x) ^ 2 ≠ 0 := fun x hx => (pow_pos (L.n_pos _ (hI hx)) 2).ne'
  have hi := contDiffOn_inv h.smooth_g hd
  have hJ := contDiffOn_dyad h.smooth_J
  have hκ : ContDiffOn ℝ ∞ (fun x => L.κ (trT P g x)) Ω := hw.div (hn.pow 2) hn0
  have hA : ContDiffOn ℝ ∞ (fun x => L.A (g x) (energy P g x) (J x)) Ω := (hE.sub (hp.smul hi)).sub (hκ.smul hJ)
  have hD : ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ + ((L.n (trT P g x)) ^ 2)⁻¹ • dyad (J x)) Ω :=
    hi.add (((hn.pow 2).inv hn0).smul hJ)
  have hD' : ∀ τ' : ℝ, ContDiffOn ℝ ∞
      (fun x => τ' • ((g x)⁻¹ + ((L.n (trT P g x)) ^ 2)⁻¹ • dyad (J x))) Ω := fun τ' => hD.const_smul τ'
  exact ⟨hA, hD, fun τ' => ⟨hA.sub (hD' τ'), (hw.add contDiffOn_const).div (hn.pow 2) hn0⟩⟩

/-- Symmetry of `resid τ'`. -/
theorem G4b_symm {L : Law} {Ω : Set (Pt m)} {g : Pt m → Mat4} {J : Pt m → Vec4}
    (h : StrictSub P L Ω g J) (τ' : ℝ) {x : Pt m} (hx : x ∈ Ω) :
    (L.resid τ' (g x) (energy P g x) (J x)).IsSymm := by
  have s1 : (L.A (g x) (energy P g x) (J x)).IsSymm := by
    have := (h.strict x hx).posDef.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  exact s1.sub (((inv_isSymm (h.lorentz x hx).symm).add ((dyad_isSymm _).smul _)).smul _)

/-- The local decomposition near one point `x₀ ∈ Ω`, on a closed ball `K ⊆ Ω`. -/
theorem G4b_local {L : Law} {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J : Pt m → Vec4}
    (h : StrictSub P L Ω g J) {x₀ : Pt m} (hx₀ : x₀ ∈ Ω) :
    ∃ (f : Fin 44 → Vec4) (c : Fin 44 → Mat4 → ℝ) (M r : ℝ) (U K : Set (Pt m)), 1 ≤ M ∧ 0 < r ∧
      (∀ l, ContDiff ℝ ∞ (c l)) ∧ IsOpen U ∧ x₀ ∈ U ∧ U ⊆ K ∧ IsCompact K ∧ K ⊆ Ω ∧
      ∀ x ∈ K, ∀ A : Mat4, A.IsSymm → MLe (A - L.A (g x) (energy P g x) (J x)) r →
        A = ∑ l, c l A • dyad (f l) ∧
        ∀ l, 0 ≤ c l A ∧ c l A ≤ M ∧ VLe (f l) M ∧ M⁻¹ ≤ ip (g x) (f l) (f l) := by
  have hst := h.strict x₀ hx₀
  have htr : 0 < gtr (g x₀) (L.A (g x₀) (energy P g x₀) (J x₀)) :=
    (trace_stress_pos_iff L (h.lorentz x₀ hx₀) hst.timelike hst.mem).2 hst.flow
  obtain ⟨f, c, M, r, hM, hr, hc, hdec⟩ := local_decomp hst.posDef htr
  obtain ⟨sA, -, -⟩ := G4b_smooth P hΩ h
  have e1 : ∀ᶠ x in 𝓝 x₀, MLe (g x - g x₀) r := by
    simp only [MLe, Filter.eventually_all]
    intro a b
    have h1 := (contDiffOn_entry h.smooth_g a b).continuousOn.continuousAt (hΩ.mem_nhds hx₀)
    filter_upwards [Metric.tendsto_nhds.1 h1.tendsto r hr] with x hx
    rw [Real.dist_eq] at hx; exact hx.le
  have e2 : ∀ᶠ x in 𝓝 x₀, MLe (L.A (g x) (energy P g x) (J x) - L.A (g x₀) (energy P g x₀) (J x₀)) (r / 2) := by
    simp only [MLe, Filter.eventually_all]
    intro a b
    have h1 := (contDiffOn_entry sA a b).continuousOn.continuousAt (hΩ.mem_nhds hx₀)
    filter_upwards [Metric.tendsto_nhds.1 h1.tendsto (r / 2) (by positivity)] with x hx
    rw [Real.dist_eq] at hx; exact hx.le
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((e1.and e2).and (hΩ.mem_nhds hx₀))
  refine ⟨f, c, M, r / 2, Metric.ball x₀ ε, Metric.closedBall x₀ ε, hM, by positivity, hc, Metric.isOpen_ball,
    Metric.mem_ball_self hε, Metric.ball_subset_closedBall, isCompact_closedBall _ _, fun x hx => (hball hx).2,
    fun x hx A hA hAr => hdec (g x) A hA (hball hx).1.1 fun a b => ?_⟩
  have h2 := (hball hx).1.2 a b
  have h3 := hAr a b
  rw [Matrix.sub_apply] at h2 h3 ⊢
  calc |A a b - L.A (g x₀) (energy P g x₀) (J x₀) a b|
      = |(A a b - L.A (g x) (energy P g x) (J x) a b)
          + (L.A (g x) (energy P g x) (J x) a b - L.A (g x₀) (energy P g x₀) (J x₀) a b)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ r := by linarith

/-- **G4b. Decomposition of a strict subsolution on a compact set**, uniform in small `τ'`: finitely many constant
vectors, the number of terms and the bound do not depend on `τ'`. `q_l` are the (smooth, compactly supported)
coefficients with the partition of unity included.
Proof: G4a at every point of `S₁`, finite subcover, smooth partition of unity on `S₁`; `resid τ' → resid 0 = A`
uniformly on compact sets. -/
theorem far_decomp {L : Law} {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J : Pt m → Vec4}
    (h : StrictSub P L Ω g J) {S₁ : Set (Pt m)} (hS₁ : IsCompact S₁) (hS₁Ω : S₁ ⊆ Ω) :
    ∃ (N : ℕ) (S₂ : Set (Pt m)) (f : Fin N → Vec4) (M τ₀ : ℝ), IsCompact S₂ ∧ S₂ ⊆ Ω ∧ 1 ≤ M ∧ 0 < τ₀ ∧
      ∀ τ', 0 < τ' → τ' < τ₀ → ∃ C : Fin N → Pt m → ℝ, (∀ l, ContDiffOn ℝ ∞ (C l) Ω) ∧ (∀ l, tsupport (C l) ⊆ S₂) ∧
        (∀ x l, 0 ≤ C l x) ∧ (∀ x ∈ S₂, ∀ l, x ∈ tsupport (C l) → VLe (f l) M ∧ M⁻¹ ≤ ip (g x) (f l) (f l)) ∧
        ∀ x ∈ S₁, L.resid τ' (g x) (energy P g x) (J x)
          = L.bfun τ' (trT P g x) • ∑ l, C l x • dyad (f l) := by
  classical
  obtain ⟨-, sD, sR⟩ := G4b_smooth P hΩ h
  -- the local decompositions, a finite cover
  choose! f c M r U K hM hr hc hU hxU hUK hK hKΩ hdec using fun x₀ (hx₀ : x₀ ∈ Ω) => G4b_local P hΩ h hx₀
  obtain ⟨t, htS, htc⟩ := hS₁.elim_nhds_subcover U fun x hx => (hU x (hS₁Ω hx)).mem_nhds (hxU x (hS₁Ω hx))
  have htΩ : ∀ i : t, (i : Pt m) ∈ Ω := fun i => hS₁Ω (htS i i.2)
  obtain ⟨χ, χ1, χ2, χ3, χ4⟩ := G4b_partition (ι := t) hS₁ (fun i => U i) (fun i => hU i (htΩ i)) (by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (htc hx)
    exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  set S₂ : Set (Pt m) := ⋃ i : t, K i with hS₂
  have hS₂c : IsCompact S₂ := isCompact_iUnion fun i => hK i (htΩ i)
  have hS₂Ω : S₂ ⊆ Ω := Set.iUnion_subset fun i => hKΩ i (htΩ i)
  -- constants
  obtain ⟨B, hB1, hB⟩ := G4b_bound hS₂c
    (F := fun (i : Fin 4 × Fin 4) x => ((g x)⁻¹ + ((L.n (trT P g x)) ^ 2)⁻¹ • dyad (J x)) i.1 i.2)
    fun i => (contDiffOn_entry sD i.1 i.2).continuousOn.mono hS₂Ω
  have hB0 : 0 < B := by linarith
  obtain ⟨r₀, hr₀, hr₀'⟩ := G4b_min (fun i : t => r i) fun i => hr i (htΩ i)
  have hM0 : ∀ i : t, 0 ≤ M i := fun i => by have := hM i (htΩ i); linarith
  have hM' : ∀ i : t, M i ≤ 1 + ∑ i : t, M i := fun i => by
    have := Finset.single_le_sum (f := fun i : t => M i) (fun i _ => hM0 i) (Finset.mem_univ i)
    linarith
  -- the residual tensor is close to `A` on `S₂`
  have hclose : ∀ τ', 0 < τ' → τ' < r₀ / B → ∀ i : t, ∀ x ∈ K i,
      MLe (L.resid τ' (g x) (energy P g x) (J x) - L.A (g x) (energy P g x) (J x)) (r i) := by
    intro τ' h1 h2 i x hx a b
    have h3 := hB x (Set.mem_iUnion.2 ⟨i, hx⟩) (a, b)
    have h4 : (L.resid τ' (g x) (energy P g x) (J x) - L.A (g x) (energy P g x) (J x)) a b
        = -(τ' * ((g x)⁻¹ + ((L.n (trT P g x)) ^ 2)⁻¹ • dyad (J x)) a b) := by
      simp only [Law.resid, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [sub_sub_cancel_left]; rfl
    rw [h4, abs_neg, abs_mul, abs_of_pos h1]
    calc τ' * _ ≤ r₀ / B * B := by gcongr
      _ = r₀ := by field_simp
      _ ≤ r i := hr₀' i
  let φ : Fin (Fintype.card (t × Fin 44)) ≃ t × Fin 44 := (Fintype.equivFin _).symm
  refine ⟨Fintype.card (t × Fin 44), S₂, fun l => f (φ l).1 (φ l).2, 1 + ∑ i : t, M i, r₀ / B, hS₂c, hS₂Ω, ?_,
    by positivity, fun τ' h1 h2 => ?_⟩
  · have := Finset.sum_nonneg fun (i : t) (_ : i ∈ Finset.univ) => hM0 i
    linarith
  obtain ⟨sR1, sb⟩ := sR τ'
  have hb0 : ∀ x ∈ Ω, 0 < L.bfun τ' (trT P g x) := fun x hx => by
    have h3 := L.w_pos (h.strict x hx).mem
    have h4 := L.n_pos _ (h.strict x hx).mem
    exact div_pos (add_pos h3 h1) (pow_pos h4 2)
  have hdec' : ∀ i : t, ∀ x ∈ K i, _ := fun i x hx => hdec i (htΩ i) x hx
    (L.resid τ' (g x) (energy P g x) (J x)) (G4b_symm P h τ' (hKΩ i (htΩ i) hx)) (hclose τ' h1 h2 i x hx)
  let C₀ : t × Fin 44 → Pt m → ℝ := fun l x =>
    χ l.1 x * (c l.1 l.2 (L.resid τ' (g x) (energy P g x) (J x)) / L.bfun τ' (trT P g x))
  have hsupp : ∀ l, tsupport (C₀ l) ⊆ K l.1 := fun l => by
    refine (closure_mono fun y hy => ?_ : tsupport (C₀ l) ⊆ tsupport (χ l.1)).trans
      ((χ3 l.1).trans (hUK l.1 (htΩ l.1)))
    exact left_ne_zero_of_mul hy
  refine ⟨fun l => C₀ (φ l), fun l => ?_, fun l => (hsupp (φ l)).trans (Set.subset_iUnion (fun i : t => K i) (φ l).1),
    fun x l => ?_, fun x _ l hl => ?_, fun x hx => ?_⟩
  · exact (χ1 _).contDiffOn.mul (((hc _ (htΩ _) _).comp_contDiffOn sR1).div sb fun x hx => (hb0 x hx).ne')
  · by_cases hx : x ∈ tsupport (χ (φ l).1)
    · have hxK := hUK _ (htΩ _) (χ3 _ hx)
      exact mul_nonneg (χ2 _ x) (div_nonneg ((hdec' _ x hxK).2 (φ l).2).1 (hb0 x (hKΩ _ (htΩ _) hxK)).le)
    · show 0 ≤ C₀ (φ l) x
      simp only [C₀, image_eq_zero_of_notMem_tsupport hx, zero_mul, le_refl]
  · have h3 := (hdec' _ x (hsupp _ hl)).2 (φ l).2
    refine ⟨h3.2.2.1.mono (hM' _), le_trans ?_ h3.2.2.2⟩
    exact inv_anti₀ (by have := hM _ (htΩ (φ l).1); linarith) (hM' _)
  · have hxΩ := hS₁Ω hx
    have hb := (hb0 x hxΩ).ne'
    have h3 : ∑ l, C₀ (φ l) x • dyad (f (φ l).1 (φ l).2) = ∑ l : t × Fin 44, C₀ l x • dyad (f l.1 l.2) :=
      Equiv.sum_comp φ fun l : t × Fin 44 => C₀ l x • dyad (f l.1 l.2)
    rw [h3, Fintype.sum_prod_type]
    have h4 : ∀ i : t, ∑ l, C₀ (i, l) x • dyad (f i l)
        = (χ i x * (L.bfun τ' (trT P g x))⁻¹) • L.resid τ' (g x) (energy P g x) (J x) := by
      intro i
      by_cases hxi : x ∈ tsupport (χ i)
      · conv_rhs => rw [(hdec' i x (hUK _ (htΩ _) (χ3 _ hxi))).1]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [smul_smul]; congr 1
        simp only [C₀]; ring
      · simp [C₀, image_eq_zero_of_notMem_tsupport hxi]
    rw [Finset.sum_congr rfl fun i _ => h4 i, ← Finset.sum_smul, ← Finset.sum_mul, χ4 x hx, one_mul, smul_smul,
      mul_inv_cancel₀ hb, one_smul]

/-! Helper lemmas for G4c. -/

/-- Positive definiteness is an open condition on symmetric matrices. -/
lemma G4c_posDef_eventually {A₀ : Mat4} (h : A₀.PosDef) : ∀ᶠ A in 𝓝 A₀, A.IsSymm → A.PosDef := by
  have hK : IsCompact (Metric.sphere (0 : Vec4) 1) := isCompact_sphere _ _
  have hcont : Continuous fun z : Mat4 × Vec4 => z.2 ⬝ᵥ z.1 *ᵥ z.2 := by
    simp only [dotProduct, mulVec]; fun_prop
  have h1 : ∀ᶠ A in 𝓝 A₀, ∀ x ∈ Metric.sphere (0 : Vec4) 1, 0 < x ⬝ᵥ A *ᵥ x := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    refine hcont.continuousAt.eventually (lt_mem_nhds ?_)
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    simpa using h.dotProduct_mulVec_pos hx0
  filter_upwards [h1] with A hA hsymm
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsymm, ?_⟩
  intro x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 := hA (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h2
  rw [star_trivial]
  have h3 := inv_pos.2 hn
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h2 h3.le) h3.le

/-- Finitely many continuous functions on a compact set have a common bound `≥ 1`. -/
lemma G4c_bound {X ι : Type*} [TopologicalSpace X] [Fintype ι] {S : Set X} (hS : IsCompact S) {F : ι → X → ℝ}
    (hF : ∀ i, ContinuousOn (F i) S) : ∃ B, 1 ≤ B ∧ ∀ x ∈ S, ∀ i, |F i x| ≤ B := by
  obtain ⟨B, h1, h2⟩ := exists_bound hS (F := fun x => ∑ i, |F i x|)
    (continuousOn_finsetSum _ fun i _ => (hF i).abs)
  refine ⟨B, h1, fun x hx i => ?_⟩
  exact ((Finset.single_le_sum (f := fun i => |F i x|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans
    (le_abs_self _)).trans (h2 x hx)


/-- Smoothness of the pointwise expressions of a strict subsolution. -/
theorem G4c_smooth {L : Law} {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J : Pt m → Vec4}
    (h : StrictSub P L Ω g J) :
    ContDiffOn ℝ ∞ (fun x => L.A (g x) (energy P g x) (J x)) Ω ∧
    ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ + ((L.n (trT P g x)) ^ 2)⁻¹ • dyad (J x)) Ω ∧
    ContDiffOn ℝ ∞ (fun x => L.n (trT P g x)) Ω ∧ ContDiffOn ℝ ∞ (fun x => L.w (trT P g x)) Ω ∧
    ContDiffOn ℝ ∞ (fun x => (g x)⁻¹) Ω := by
  have hd : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (h.lorentz x hx).isUnit_det.ne_zero
  obtain ⟨hE, ht⟩ := contDiffOn_energy P hΩ h.smooth_g hd
  have hI : Set.MapsTo (trT P g) Ω L.I := fun x hx => (h.strict x hx).mem
  have hn : ContDiffOn ℝ ∞ (fun x => L.n (trT P g x)) Ω := L.smooth_n.comp ht hI
  have hp : ContDiffOn ℝ ∞ (fun x => L.p (trT P g x)) Ω := L.smooth_p.comp ht hI
  have hε : ContDiffOn ℝ ∞ (fun x => L.ε (trT P g x)) Ω := L.smooth_ε.comp ht hI
  have hw : ContDiffOn ℝ ∞ (fun x => L.w (trT P g x)) Ω := hε.add hp
  have hn0 : ∀ x ∈ Ω, L.n (trT P g x) ^ 2 ≠ 0 := fun x hx => (pow_pos (L.n_pos _ (hI hx)) 2).ne'
  have hi := contDiffOn_inv h.smooth_g hd
  have hJ := contDiffOn_dyad h.smooth_J
  have hκ : ContDiffOn ℝ ∞ (fun x => L.κ (trT P g x)) Ω := hw.div (hn.pow 2) hn0
  exact ⟨(hE.sub (hp.smul hi)).sub (hκ.smul hJ), hi.add (((hn.pow 2).inv hn0).smul hJ), hn, hw, hi⟩

/-- On compact sets `resid τ'` is positive semidefinite with nonnegative trace for small `τ'`, and the values are
bounded. -/
theorem compact_values {L : Law} {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J : Pt m → Vec4}
    (h : StrictSub P L Ω g J) {S : Set (Pt m)} (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    ∃ M τ₀ : ℝ, 1 ≤ M ∧ 0 < τ₀ ∧ ∀ x ∈ S, L.Val M (g x) (J x) (trT P g x) ∧
      ∀ τ', 0 < τ' → τ' < τ₀ → (L.resid τ' (g x) (energy P g x) (J x)).PosSemidef ∧
        0 ≤ gtr (g x) (L.resid τ' (g x) (energy P g x) (J x)) := by
  obtain ⟨sA, sD, sn, sw, si⟩ := G4c_smooth P hΩ h
  -- bounds
  obtain ⟨B₁, b1, hB₁⟩ := G4c_bound hS (F := fun (i : Fin 4 × Fin 4) x => g x i.1 i.2)
    fun i => (contDiffOn_entry h.smooth_g i.1 i.2).continuousOn.mono hSΩ
  obtain ⟨B₂, b2, hB₂⟩ := G4c_bound hS (F := fun (i : Fin 4 × Fin 4) x => (g x)⁻¹ i.1 i.2)
    fun i => (contDiffOn_entry si i.1 i.2).continuousOn.mono hSΩ
  obtain ⟨B₃, b3, hB₃⟩ := G4c_bound hS (F := fun (i : Fin 4) x => J x i)
    fun i => (contDiffOn_coord h.smooth_J i).continuousOn.mono hSΩ
  obtain ⟨B₄, b4, hB₄⟩ := exists_bound hS (sn.continuousOn.mono hSΩ)
  obtain ⟨B₅, b5, hB₅⟩ := exists_bound hS (sw.continuousOn.mono hSΩ)
  obtain ⟨c₄, c4, hc₄⟩ := exists_pos_lower hS (sn.continuousOn.mono hSΩ)
    fun x hx => L.n_pos _ (h.strict x (hSΩ hx)).mem
  obtain ⟨c₅, c5, hc₅⟩ := exists_pos_lower hS (sw.continuousOn.mono hSΩ)
    fun x hx => L.w_pos (h.strict x (hSΩ hx)).mem
  have c4' := inv_pos.2 c4
  have c5' := inv_pos.2 c5
  -- positivity for small `τ`
  have hev : ∀ᶠ τ in 𝓝 (0:ℝ), ∀ x ∈ S, (L.resid τ (g x) (energy P g x) (J x)).PosDef ∧
      0 < gtr (g x) (L.resid τ (g x) (energy P g x) (J x)) := by
    refine hS.eventually_forall_of_forall_eventually fun x hx => ?_
    have hxΩ := hSΩ hx
    have hst := h.strict x hxΩ
    have hsnd : Filter.Tendsto (fun z : ℝ × Pt m => z.2) (𝓝 (0, x)) (𝓝 x) := continuous_snd.tendsto _
    have hfst : Filter.Tendsto (fun z : ℝ × Pt m => z.1) (𝓝 (0, x)) (𝓝 0) := continuous_fst.tendsto _
    have t1 : Filter.Tendsto (fun z : ℝ × Pt m => L.resid z.1 (g z.2) (energy P g z.2) (J z.2)) (𝓝 (0, x))
        (𝓝 (L.A (g x) (energy P g x) (J x))) := by
      refine tendsto_mat.2 fun a b => ?_
      have e1 := ((contDiffOn_entry sA a b).continuousOn.continuousAt (hΩ.mem_nhds hxΩ)).tendsto.comp hsnd
      have e2 := ((contDiffOn_entry sD a b).continuousOn.continuousAt (hΩ.mem_nhds hxΩ)).tendsto.comp hsnd
      have e3 := e1.sub (hfst.mul e2)
      rw [zero_mul, sub_zero] at e3
      exact e3
    have t2 : Filter.Tendsto (fun z : ℝ × Pt m => g z.2) (𝓝 (0, x)) (𝓝 (g x)) :=
      (h.smooth_g.continuousOn.continuousAt (hΩ.mem_nhds hxΩ)).tendsto.comp hsnd
    have t3 := tendsto_gtr t2 t1
    have htr : 0 < gtr (g x) (L.A (g x) (energy P g x) (J x)) :=
      (trace_stress_pos_iff L (h.lorentz x hxΩ) hst.timelike hst.mem).2 hst.flow
    filter_upwards [t1.eventually (G4c_posDef_eventually hst.posDef), t3.eventually (lt_mem_nhds htr),
      hsnd.eventually (hΩ.mem_nhds hxΩ)] with z z1 z2 z3
    refine ⟨z1 ?_, z2⟩
    have s1 : (L.A (g z.2) (energy P g z.2) (J z.2)).IsSymm := by
      have := (h.strict z.2 z3).posDef.isHermitian
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact s1.sub (((inv_isSymm (h.lorentz z.2 z3).symm).add ((dyad_isSymm _).smul _)).smul _)
  obtain ⟨τ₀, hτ₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨B₁ + B₂ + B₃ + B₄ + B₅ + c₄⁻¹ + c₅⁻¹, τ₀, by linarith, hτ₀, fun x hx => ⟨?_, fun τ' h1 h2 => ?_⟩⟩
  · have hn := (abs_le.1 (hB₄ x hx)).2
    have hw := (abs_le.1 (hB₅ x hx)).2
    refine ⟨fun a b => (hB₁ x hx (a, b)).trans (by linarith), fun a b => (hB₂ x hx (a, b)).trans (by linarith),
      fun a => (hB₃ x hx a).trans (by linarith), (h.strict x (hSΩ hx)).mem, ?_, by linarith, ?_, by linarith⟩
    · exact (inv_le_of_inv_le₀ c4 (by linarith)).trans (hc₄ x hx)
    · exact (inv_le_of_inv_le₀ c5 (by linarith)).trans (hc₅ x hx)
  · have h3 := hball (y := τ') (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos h1]; exact h2) x hx
    exact ⟨h3.1.posSemidef, h3.2.le⟩

/-- **G5. The decomposition used in one stage.** `L₀ ⊆ interior S₀ ⊆ S₀ ⊆ S₁ ⊆ Ω` compact. On `S₀` the state is near
a fluid with parameter `τ` (no condition if `S₀ = ∅`), elsewhere it is only strict. `resid τ'` is decomposed on `S₁`,
with a cutoff `θ` outside, and on `L₀` only the twelve terms of G3 are active.
Proof: `θ` smooth, `1` on `S₁`, support in `Ω`; `ζ` smooth, `1` near `L₀`, support in `interior S₀`; terms
`θ ζ C_l^{near}`, `θ (1-ζ) C_l^{far}`, with G3 on `interior S₀` and G4b on `tsupport θ`; the vectors of G3 are
multiplied by a cutoff that is `1` on `tsupport ζ`. The room `-g(J,J) - ∑ C_l f_l² = (1-θ)|J|² + θ (w+4τ')/κ_{τ'}` is
bounded below by G1. -/
theorem decomposition (L : Law) : ∃ (om : ℝ → ℝ → ℝ) (K : ℝ → ℝ), IsConst K ∧
    (∀ M τ, 1 ≤ M → 0 < τ → 0 < om M τ) ∧ ∀ (Ω : Set (Pt m)) (g : Pt m → Mat4) (J : Pt m → Vec4)
    (L₀ S₀ S₁ : Set (Pt m)) (M τ : ℝ), IsOpen Ω → StrictSub P L Ω g J → IsCompact L₀ → IsCompact S₀ → IsCompact S₁ →
    L₀ ⊆ interior S₀ → S₀ ⊆ S₁ → S₁ ⊆ Ω → 1 ≤ M → 0 < τ → K M * √τ ≤ 1 →
    (∀ x ∈ S₀, L.Val M (g x) (J x) (trT P g x) ∧ MLe (L.resid τ (g x) (energy P g x) (J x)) (om M τ)) →
    ∃ (N : ℕ) (S₂ : Set (Pt m)) (M' τ₀ : ℝ), IsCompact S₂ ∧ S₁ ⊆ S₂ ∧ S₂ ⊆ Ω ∧ 1 ≤ M' ∧ 0 < τ₀ ∧
      ∀ τ', 0 < τ' → τ' < τ₀ → ∃ (θ : Pt m → ℝ) (f : Idx12 ⊕ Fin N → Pt m → Vec4) (C : Idx12 ⊕ Fin N → Pt m → ℝ),
        (∀ l, ContDiffOn ℝ ∞ (f l) Ω ∧ ContDiffOn ℝ ∞ (C l) Ω ∧ tsupport (C l) ⊆ S₂) ∧
        (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧ (∀ x ∈ S₁, θ x = 1) ∧
        (∀ x ∈ S₂, L.bfun τ' (trT P g x) • ∑ l, C l x • dyad (f l x)
            = θ x • L.resid τ' (g x) (energy P g x) (J x) ∧
          AdmN M' (g x) (J x) (L.bfun τ' (trT P g x)) (fun l => x ∈ tsupport (C l)) (fun l => f l x)
            (fun l => C l x) ∧
          (L.resid τ' (g x) (energy P g x) (J x)).PosSemidef ∧
          0 ≤ gtr (g x) (L.resid τ' (g x) (energy P g x) (J x))) ∧
        ∀ x ∈ L₀, (∀ l, x ∈ tsupport (C l) → ∃ i, l = Sum.inl i) ∧
          AdmN (K M) (g x) (J x) (L.bfun τ' (trT P g x)) (fun l => x ∈ tsupport (C l)) (fun l => f l x)
            (fun l => C l x) ∧
          ∀ l, x ∈ tsupport (C l) → |ip (g x) (J x) (f l x)| + √(C l x) ≤ K M * √τ := by
  obtain ⟨om, K₁, hK₁, hom, hnd⟩ := near_decomp L
  have hK₁0 : ∀ M, 0 < K₁ M := fun M => by have := hK₁.2 M; linarith
  refine ⟨om, fun M => K₁ M + 2 * (max M 1) ^ 3, ⟨fun M M' h => ?_, fun M => ?_⟩, hom, ?_⟩
  · have h1 := hK₁.1 h
    have h2 := max_le_max_right (1:ℝ) h
    have h3 : (0:ℝ) ≤ max M 1 := by positivity
    show K₁ M + 2 * (max M 1) ^ 3 ≤ K₁ M' + 2 * (max M' 1) ^ 3
    gcongr
  · have h1 := hK₁.2 M
    have : (0:ℝ) ≤ 2 * (max M 1) ^ 3 := by positivity
    linarith
  intro Ω g J L₀ S₀ S₁ M τ hΩ h hL₀ hS₀ hS₁ h01 h02 h03 hM hτ hsmall hnear
  have hMmax : max M 1 = M := max_eq_left hM
  simp only [hMmax] at hsmall ⊢
  have hM3 : (1:ℝ) ≤ M ^ 3 := one_le_pow₀ hM
  have hsq0 := Real.sqrt_nonneg τ
  have hsm₁ : K₁ M * √τ ≤ 1 := by nlinarith
  have hτ1 : τ ≤ 1 := by
    have h1 : √τ ≤ 1 := by nlinarith [hK₁.2 M]
    calc τ = √τ ^ 2 := (Real.sq_sqrt hτ.le).symm
      _ ≤ 1 := pow_le_one₀ hsq0 h1
  have hdet : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (h.lorentz x hx).isUnit_det.ne_zero
  have hE := contDiffOn_energy P hΩ h.smooth_g hdet
  -- cutoff functions
  obtain ⟨θ, t1, t2, t3, t4, V₁, -, t6, t7⟩ := exists_cutoff hS₁ hΩ h03
  obtain ⟨ζ, z1, z2, z3, z4, V₀, z5, z6, z7⟩ := exists_cutoff hL₀ (isOpen_interior (s := S₀)) h01
  obtain ⟨ξ, x1, x2, x3, x4, V₂, -, x6, x7⟩ := exists_cutoff z3 (isOpen_interior (s := S₀)) z4
  obtain ⟨N, S₂', ff, Mf, τf, f1, f2, f3, f4, hfar⟩ := far_decomp P hΩ h t3 t4
  set S₂ := S₂' ∪ tsupport θ with hS₂
  have hS₂c : IsCompact S₂ := f1.union t3
  have hS₂Ω : S₂ ⊆ Ω := Set.union_subset f2 t4
  have hS₁θ : S₁ ⊆ tsupport θ := fun x hx => subset_tsupport _ (by simp [t7 x (t6 hx)])
  obtain ⟨Mv, τv, v1, v2, hval⟩ := compact_values P hΩ h hS₂c hS₂Ω
  have hMv0 : 0 < Mv := by linarith
  have hMv3 : (1:ℝ) ≤ Mv ^ 3 := one_le_pow₀ v1
  refine ⟨N, S₂, K₁ M + Mf + 2 * Mv ^ 3, min (τ / 2) (min τf τv), hS₂c, hS₁θ.trans Set.subset_union_right, hS₂Ω, ?_, ?_,
    fun τ' hτ' hτ'0 => ?_⟩
  · have := hK₁.2 M; linarith
  · positivity
  have q1 : τ' ≤ τ / 2 := (hτ'0.trans_le (min_le_left _ _)).le
  have q2 : τ' < τf := hτ'0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have q3 : τ' < τv := hτ'0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have q4 : τ' ≤ 1 := by linarith
  have hU : interior S₀ ⊆ Ω := interior_subset.trans (h02.trans h03)
  obtain ⟨fn, Cn, n1, n2⟩ := hnd m (interior S₀) g (energy P g) J M τ τ' isOpen_interior (h.smooth_g.mono hU)
    (hE.1.mono hU) (h.smooth_J.mono hU)
    (fun x hx => ⟨h.lorentz x (hU hx), (h.strict x (hU hx)).timelike, energy_isSymm P
      (((h.smooth_g.contDiffAt (hΩ.mem_nhds (hU hx)))).of_le (WithTop.coe_le_coe.2 le_top))
      (by filter_upwards [hΩ.mem_nhds (hU hx)] with y hy using (h.lorentz y hy).symm) (hdet x (hU hx))⟩)
    hM hτ hsm₁ (fun x hx => hnear x (interior_subset hx)) hτ' q1
  obtain ⟨Cf, c1, c2, c3, c4, c5⟩ := hfar τ' hτ' q2
  -- the terms
  let f : Idx12 ⊕ Fin N → Pt m → Vec4 := Sum.elim (fun l x => ξ x • fn l x) (fun i _ => ff i)
  let C : Idx12 ⊕ Fin N → Pt m → ℝ :=
    Sum.elim (fun l x => θ x * (ζ x * Cn l x)) (fun i x => θ x * ((1 - ζ x) * Cf i x))
  have hinl : ∀ l x, x ∈ tsupport (C (Sum.inl l)) → x ∈ tsupport ζ := fun l x hx => by
    have h1 : tsupport (C (Sum.inl l)) ⊆ tsupport ζ := by
      refine closure_mono fun y hy => ?_
      simp only [C, Sum.elim_inl, Function.mem_support, ne_eq, mul_eq_zero, not_or] at hy
      exact hy.2.1
    exact h1 hx
  have hinr : ∀ i x, x ∈ tsupport (C (Sum.inr i)) → x ∈ tsupport (Cf i) := fun i x hx => by
    have h1 : tsupport (C (Sum.inr i)) ⊆ tsupport (Cf i) := by
      refine closure_mono fun y hy => ?_
      simp only [C, Sum.elim_inr, Function.mem_support, ne_eq, mul_eq_zero, not_or] at hy
      exact hy.2.2
    exact h1 hx
  have hsuppθ : ∀ l, tsupport (C l) ⊆ tsupport θ := by
    rintro (l | i)
    all_goals
      refine closure_mono fun y hy => ?_
      simp only [C, Sum.elim_inl, Sum.elim_inr, Function.mem_support, ne_eq, mul_eq_zero, not_or] at hy
      exact hy.1
  have hξ : ∀ x ∈ tsupport ζ, ξ x = 1 := fun x hx => x7 x (x6 hx)
  have hζ0 : ∀ x, x ∉ interior S₀ → ζ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h1 => hx (z4 h1)
  -- values at a point: weight, bounds
  have hb : ∀ (B : ℝ) (x : Pt m), 1 ≤ B → L.Val B (g x) (J x) (trT P g x) →
      (B ^ 3)⁻¹ ≤ L.bfun τ' (trT P g x) ∧ L.bfun τ' (trT P g x) ≤ 2 * B ^ 3 ∧
      (B ^ 3)⁻¹ ≤ (L.w (trT P g x) + 4 * τ') / L.bfun τ' (trT P g x) := by
    intro B x hB hv
    have hB0 : 0 < B := by linarith
    have hn : 0 < L.n (trT P g x) := L.n_pos _ hv.mem
    have hw : 0 < L.w (trT P g x) := L.w_pos hv.mem
    have hw1 := hv.w_ge
    have hw2 := hv.w_le
    have hn1 := hv.n_ge
    have hn2 := hv.n_le
    have hn3 : L.n (trT P g x) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hn.le hn2 2
    have hn4 : B⁻¹ ^ 2 ≤ L.n (trT P g x) ^ 2 := pow_le_pow_left₀ (by positivity) hn1 2
    refine ⟨?_, ?_, ?_⟩
    · rw [Law.bfun, le_div_iff₀ (by positivity)]
      calc (B ^ 3)⁻¹ * L.n (trT P g x) ^ 2 ≤ (B ^ 3)⁻¹ * B ^ 2 := by gcongr
        _ = B⁻¹ := by field_simp
        _ ≤ _ := by linarith
    · rw [Law.bfun, div_le_iff₀ (by positivity)]
      calc L.w (trT P g x) + τ' ≤ 2 * B := by linarith
        _ = 2 * B ^ 3 * B⁻¹ ^ 2 := by field_simp
        _ ≤ _ := by gcongr
    · have h1 : (L.w (trT P g x) + 4 * τ') / L.bfun τ' (trT P g x)
          = L.n (trT P g x) ^ 2 * ((L.w (trT P g x) + 4 * τ') / (L.w (trT P g x) + τ')) := by
        unfold Law.bfun; field_simp
      have h2 : 1 ≤ (L.w (trT P g x) + 4 * τ') / (L.w (trT P g x) + τ') := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h3 : (B ^ 3)⁻¹ ≤ B⁻¹ ^ 2 := by
        rw [← inv_pow]
        exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hB) (by norm_num)
      rw [h1]
      nlinarith [sq_nonneg (L.n (trT P g x))]
  -- the identity
  have hid : ∀ x ∈ Ω, L.bfun τ' (trT P g x) • ∑ l, C l x • dyad (f l x)
      = θ x • L.resid τ' (g x) (energy P g x) (J x) := by
    intro x hx
    by_cases hθ : x ∈ tsupport θ
    · have h1 := c5 x hθ
      have h2 : (ζ x) • L.resid τ' (g x) (energy P g x) (J x)
          = L.bfun τ' (trT P g x) • ∑ l, (ζ x * Cn l x) • dyad (ξ x • fn l x) := by
        by_cases h3 : x ∈ tsupport ζ
        · have h4 := (n2 x (z4 h3)).1
          rw [h4, hξ x h3]
          simp only [one_smul, mul_smul, ← Finset.smul_sum]
          rw [smul_comm]
          rfl
        · have h5 : ζ x = 0 := image_eq_zero_of_notMem_tsupport h3
          simp [h5]
      have h6 : (1 - ζ x) • L.resid τ' (g x) (energy P g x) (J x)
          = L.bfun τ' (trT P g x) • ∑ i, ((1 - ζ x) * Cf i x) • dyad (ff i) := by
        rw [h1]; simp only [mul_smul, ← Finset.smul_sum]; rw [smul_comm]
      have h7 : L.resid τ' (g x) (energy P g x) (J x) = (ζ x) • L.resid τ' (g x) (energy P g x) (J x)
          + (1 - ζ x) • L.resid τ' (g x) (energy P g x) (J x) := by rw [← add_smul]; simp
      rw [Fintype.sum_sum_type]
      simp only [f, C, Sum.elim_inl, Sum.elim_inr]
      simp only [mul_smul (θ x), ← Finset.smul_sum]
      rw [← smul_add, smul_comm, smul_add, ← h2, ← h6, ← h7]
    · have h1 : θ x = 0 := image_eq_zero_of_notMem_tsupport hθ
      have h2 : ∀ l, C l x = 0 := fun l => image_eq_zero_of_notMem_tsupport fun h3 => hθ (hsuppθ l h3)
      simp [h1, h2]
  have hC0 : ∀ l x, x ∈ Ω → 0 ≤ C l x := by
    rintro (l | i) x hx
    · by_cases h1 : x ∈ interior S₀
      · exact mul_nonneg (t2 x).1 (mul_nonneg (z2 x).1 ((n2 x h1).2 l).1)
      · simp [C, hζ0 x h1]
    · exact mul_nonneg (t2 x).1 (mul_nonneg (by linarith [(z2 x).2]) (c3 x i))
  -- the room
  have hroom : ∀ (B : ℝ), ∀ x ∈ Ω, 1 ≤ B → L.Val B (g x) (J x) (trT P g x) →
      0 ≤ gtr (g x) (L.resid τ' (g x) (energy P g x) (J x)) →
      (B ^ 3)⁻¹ ≤ -ip (g x) (J x) (J x) - ∑ l, C l x * ip (g x) (f l x) (f l x) := by
    intro B x hx hB hv htr
    obtain ⟨b1, -, b3⟩ := hb B x hB hv
    have hB0 : 0 < B := by linarith
    have hb0 : 0 < L.bfun τ' (trT P g x) := (by positivity : (0:ℝ) < (B ^ 3)⁻¹).trans_le b1
    have h1 := congrArg (gtr (g x)) (hid x hx)
    rw [gtr_smul, gtr_smul, gtr_sum_dyad] at h1
    have h2 := L.gtr_resid τ' (J x) (h.lorentz x hx) (g := g x) (T := energy P g x) hv.mem
    rw [h2] at h1 htr
    set Sf := ∑ l, C l x * ip (g x) (f l x) (f l x)
    set κ := L.bfun τ' (gtr (g x) (energy P g x)) with hκ
    set W := L.w (gtr (g x) (energy P g x)) + 4 * τ' with hW
    have hκ' : L.bfun τ' (trT P g x) = κ := rfl
    have hW' : L.w (trT P g x) + 4 * τ' = W := rfl
    rw [hκ'] at h1 hb0 b3
    rw [hW'] at b3
    have h3 : W / κ ≤ -ip (g x) (J x) (J x) := by rw [div_le_iff₀ hb0]; linarith
    have h4 : Sf = θ x * (-ip (g x) (J x) (J x) - W / κ) := by
      have h5 : κ * Sf = κ * (θ x * (-ip (g x) (J x) (J x) - W / κ)) := by
        rw [h1]; field_simp
      exact mul_left_cancel₀ hb0.ne' h5
    rw [h4]
    have h6 := (t2 x).2
    have h7 := (t2 x).1
    nlinarith
  refine ⟨θ, f, C, ?_, t2, fun x hx => t7 x (t6 hx), fun x hx => ⟨hid x (hS₂Ω hx), ?_, ?_⟩, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · rintro (l | i)
    · refine ⟨(contDiff_cutoff_smul isOpen_interior x1 x4 (n1 l).1).contDiffOn, ?_,
        (hsuppθ _).trans Set.subset_union_right⟩
      have h1 := (contDiff_cutoff_smul isOpen_interior z1 z4 (n1 l).2)
      exact (t1.mul h1).contDiffOn
    · refine ⟨contDiffOn_const, ?_, (hsuppθ _).trans Set.subset_union_right⟩
      exact t1.contDiffOn.mul ((contDiffOn_const.sub z1.contDiffOn).mul (c1 i))
  · -- admissible on `S₂`
    have hxΩ := hS₂Ω hx
    obtain ⟨hv, hv'⟩ := hval x hx
    obtain ⟨b1, b2, -⟩ := hb Mv x v1 hv
    have hr := hroom Mv x hxΩ v1 hv (hv' τ' hτ' q3).2
    set B := K₁ M + Mf + 2 * Mv ^ 3 with hB
    have hB1 : K₁ M ≤ B := by linarith
    have hB2 : Mf ≤ B := by have := hK₁0 M; linarith
    have hB3 : 2 * Mv ^ 3 ≤ B := by have := hK₁0 M; linarith
    have hB4 : Mv ≤ B := by nlinarith [mul_self_nonneg (Mv - 1)]
    have hB5 : B⁻¹ ≤ (Mv ^ 3)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    refine ⟨h.lorentz x hxΩ, hv.g_le.mono hB4, hv.inv_le.mono hB4, hv.J_le.mono hB4, ?_, ?_, hB5.trans b1, b2.trans hB3,
      fun l => hC0 l x hxΩ, fun l hl => image_eq_zero_of_notMem_tsupport hl, hB5.trans hr⟩
    · rintro (l | i) hl
      · have h1 := hinl l x hl
        simp only [f, Sum.elim_inl, hξ x h1, one_smul]
        exact ((n2 x (z4 h1)).2 l).2.1.mono hB1
      · exact (c4 x (c2 i (hinr i x hl)) i (hinr i x hl)).1.mono hB2
    · rintro (l | i) hl
      · have h1 := hinl l x hl
        simp only [f, Sum.elim_inl, hξ x h1, one_smul]
        exact (inv_anti₀ (hK₁0 M) hB1).trans ((n2 x (z4 h1)).2 l).2.2.1
      · exact (inv_anti₀ (by linarith) hB2).trans (c4 x (c2 i (hinr i x hl)) i (hinr i x hl)).2
  · exact (hval x hx).2 τ' hτ' q3
  · -- only the twelve terms near `L₀`
    rintro (l | i) hl
    · exact ⟨l, rfl⟩
    · exfalso
      refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hl
      filter_upwards [z5.mem_nhds (z6 hx)] with y hy
      simp [C, z7 y hy]
  · -- admissible on `L₀`, with the constant `K(M)`
    have hxi := h01 hx
    have hx0 := interior_subset hxi
    have hxΩ := hU hxi
    obtain ⟨hv, -⟩ := hnear x hx0
    obtain ⟨b1, b2, -⟩ := hb M x hM hv
    have hx2 : x ∈ S₂ := Or.inr (hS₁θ (h02 hx0))
    have hr := hroom M x hxΩ hM hv ((hval x hx2).2 τ' hτ' q3).2
    set B := K₁ M + 2 * M ^ 3 with hB
    have hB1 : K₁ M ≤ B := by linarith
    have hB3 : 2 * M ^ 3 ≤ B := by have := hK₁0 M; linarith
    have hB4 : M ≤ B := by nlinarith [mul_self_nonneg (M - 1)]
    have hB5 : B⁻¹ ≤ (M ^ 3)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have hno : ∀ i, x ∉ tsupport (C (Sum.inr i)) := fun i => by
      refine notMem_tsupport_iff_eventuallyEq.2 ?_
      filter_upwards [z5.mem_nhds (z6 hx)] with y hy
      simp [C, z7 y hy]
    refine ⟨h.lorentz x hxΩ, hv.g_le.mono hB4, hv.inv_le.mono hB4, hv.J_le.mono hB4, ?_, ?_, hB5.trans b1, b2.trans hB3,
      fun l => hC0 l x hxΩ, fun l hl => image_eq_zero_of_notMem_tsupport hl, hB5.trans hr⟩
    · rintro (l | i) hl
      · have h1 := hinl l x hl
        simp only [f, Sum.elim_inl, hξ x h1, one_smul]
        exact ((n2 x (z4 h1)).2 l).2.1.mono hB1
      · exact absurd hl (hno i)
    · rintro (l | i) hl
      · have h1 := hinl l x hl
        simp only [f, Sum.elim_inl, hξ x h1, one_smul]
        exact (inv_anti₀ (hK₁0 M) hB1).trans ((n2 x (z4 h1)).2 l).2.2.1
      · exact absurd hl (hno i)
  · rintro (l | i) hl
    · have h1 := hinl l x hl
      have h2 := ((n2 x (h01 hx)).2 l).2.2.2
      have h3 : C (Sum.inl l) x = Cn l x := by
        have h4 : x ∈ S₁ := h02 (interior_subset (h01 hx))
        simp [C, t7 x (t6 h4), z7 x (z6 hx)]
      rw [h3]
      simp only [f, Sum.elim_inl, hξ x h1, one_smul]
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ hsq0)
      have : (0:ℝ) ≤ 2 * M ^ 3 := by positivity
      linarith
    · exfalso
      refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hl
      filter_upwards [z5.mem_nhds (z6 hx)] with y hy
      simp [C, z7 y hy]

end Flexibility
