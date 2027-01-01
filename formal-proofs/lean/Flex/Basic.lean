import Mathlib

open Matrix
noncomputable section
namespace Flexibility

/-! ## 0. Vectors, metrics, tensors at one point -/

section Algebra
variable {ι : Type*} [Fintype ι]

/-- `g(v,w) = g_{ab} v^a w^b`. The same expression with `g⁻¹` is the product of covectors. -/
def ip (g : Matrix ι ι ℝ) (v w : ι → ℝ) : ℝ := v ⬝ᵥ (g *ᵥ w)

/-- The tensor `v^a v^b`, written `v v` in the paper. -/
def dyad (v : ι → ℝ) : Matrix ι ι ℝ := Matrix.of fun a b => v a * v b

/-- The trace `tr A = g_{ab} A^{ab}` of a tensor with upper indices. -/
def gtr (g A : Matrix ι ι ℝ) : ℝ := ∑ a, ∑ b, g a b * A a b

/-- The length `|J| = (-g(J,J))^{1/2}` of a timelike vector. -/
def tlen (g : Matrix ι ι ℝ) (J : ι → ℝ) : ℝ := √(-ip g J J)

/-- `g` is a Lorentzian inner product, signature `(-,+,…,+)`: it is symmetric, there is a vector `u` with
`g(u,u) < 0`, and `g` is positive definite on the orthogonal complement of `u`. -/
structure IsLorentzian (g : Matrix ι ι ℝ) : Prop where
  symm : g.IsSymm
  exists_timelike : ∃ u, ip g u u < 0 ∧ ∀ v, ip g u v = 0 → v ≠ 0 → 0 < ip g v v

@[simp] lemma dyad_apply (v : ι → ℝ) (a b : ι) : dyad v a b = v a * v b := rfl

lemma ip_eq_sum (g : Matrix ι ι ℝ) (v w : ι → ℝ) : ip g v w = ∑ a, ∑ b, g a b * (v a * w b) := by
  simp only [ip, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma ip_add_left (g : Matrix ι ι ℝ) (u v w : ι → ℝ) : ip g (u + v) w = ip g u w + ip g v w := by
  simp [ip, add_dotProduct]
lemma ip_add_right (g : Matrix ι ι ℝ) (u v w : ι → ℝ) : ip g u (v + w) = ip g u v + ip g u w := by
  simp [ip, mulVec_add, dotProduct_add]
lemma ip_sub_left (g : Matrix ι ι ℝ) (u v w : ι → ℝ) : ip g (u - v) w = ip g u w - ip g v w := by
  simp [ip, sub_dotProduct]
lemma ip_sub_right (g : Matrix ι ι ℝ) (u v w : ι → ℝ) : ip g u (v - w) = ip g u v - ip g u w := by
  simp [ip, mulVec_sub, dotProduct_sub]
lemma ip_smul_left (g : Matrix ι ι ℝ) (c : ℝ) (v w : ι → ℝ) : ip g (c • v) w = c * ip g v w := by
  simp [ip, smul_dotProduct]
lemma ip_smul_right (g : Matrix ι ι ℝ) (c : ℝ) (v w : ι → ℝ) : ip g v (c • w) = c * ip g v w := by
  simp [ip, mulVec_smul, dotProduct_smul]
@[simp] lemma ip_zero_left (g : Matrix ι ι ℝ) (w : ι → ℝ) : ip g 0 w = 0 := by simp [ip]
@[simp] lemma ip_zero_right (g : Matrix ι ι ℝ) (w : ι → ℝ) : ip g w 0 = 0 := by simp [ip]

lemma ip_comm {g : Matrix ι ι ℝ} (hg : g.IsSymm) (v w : ι → ℝ) : ip g v w = ip g w v := by
  rw [ip_eq_sum, ip_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hg.apply a b]; ring

lemma gtr_add (g A B : Matrix ι ι ℝ) : gtr g (A + B) = gtr g A + gtr g B := by
  simp [gtr, mul_add, Finset.sum_add_distrib]
lemma gtr_sub (g A B : Matrix ι ι ℝ) : gtr g (A - B) = gtr g A - gtr g B := by
  simp [gtr, mul_sub, Finset.sum_sub_distrib]
lemma gtr_smul (g : Matrix ι ι ℝ) (c : ℝ) (A : Matrix ι ι ℝ) : gtr g (c • A) = c * gtr g A := by
  simp only [gtr, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
lemma gtr_dyad (g : Matrix ι ι ℝ) (v : ι → ℝ) : gtr g (dyad v) = ip g v v := by
  rw [ip_eq_sum]; rfl

lemma dyad_smul (c : ℝ) (v : ι → ℝ) : dyad (c • v) = c ^ 2 • dyad v := by
  ext a b; simp; ring

lemma dyad_isSymm (v : ι → ℝ) : (dyad v).IsSymm := by
  ext a b; simp [mul_comm]

/-- Orthogonality to *any* timelike vector implies being spacelike or zero. -/
lemma IsLorentzian.pos_of_orthogonal {g : Matrix ι ι ℝ} (hg : IsLorentzian g) {J v : ι → ℝ}
    (hJ : ip g J J < 0) (h : ip g J v = 0) (hv : v ≠ 0) : 0 < ip g v v := by
  obtain ⟨u, hu, hpos⟩ := hg.exists_timelike
  by_contra hcon
  rw [not_lt] at hcon
  have hc := ip_comm hg.symm
  have hw : ip g u (ip g u v • J - ip g u J • v) = 0 := by
    rw [ip_sub_right, ip_smul_right, ip_smul_right]; ring
  have hww : ip g (ip g u v • J - ip g u J • v) (ip g u v • J - ip g u J • v) ≤ 0 := by
    simp only [ip_sub_right, ip_smul_right, ip_sub_left, ip_smul_left, h, hc v J]
    nlinarith [mul_nonneg (sq_nonneg (ip g u v)) (neg_nonneg.2 hJ.le),
      mul_nonneg (sq_nonneg (ip g u J)) (neg_nonneg.2 hcon)]
  have h0 : ip g u v • J - ip g u J • v = 0 := by
    by_contra hne; exact absurd (hpos _ hw hne) (not_lt.2 hww)
  have h1 : ip g J (ip g u v • J - ip g u J • v) = 0 := by rw [h0]; simp
  rw [ip_sub_right, ip_smul_right, ip_smul_right, h, mul_zero, sub_zero] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd (hpos v h2 hv) (not_lt.2 hcon)
  · exact absurd h2 hJ.ne

variable [DecidableEq ι]

lemma IsLorentzian.isUnit_det {g : Matrix ι ι ℝ} (hg : IsLorentzian g) : IsUnit g.det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv, hgv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  obtain ⟨u, _, hpos⟩ := hg.exists_timelike
  have h1 := hpos v (by simp [ip, hgv]) hv
  simp [ip, hgv] at h1

lemma inv_isSymm {g : Matrix ι ι ℝ} (hg : g.IsSymm) : (g⁻¹).IsSymm := by
  unfold Matrix.IsSymm; rw [Matrix.transpose_nonsing_inv, hg]

/-- `g_{ab} g^{ab}` is the dimension. -/
lemma gtr_inv {g : Matrix ι ι ℝ} (hg : IsLorentzian g) : gtr g g⁻¹ = Fintype.card ι := by
  have h : ∀ a, ∑ b, g a b * g⁻¹ a b = 1 := fun a => by
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit_det) a) a
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun b _ => by rw [(inv_isSymm hg.symm).apply a b]
  simp [gtr, h]

/-- `g^{ab} g_{bc} v^c = v^a`. -/
lemma inv_mulVec_mulVec {g : Matrix ι ι ℝ} (hg : IsUnit g.det) (v : ι → ℝ) : g⁻¹ *ᵥ (g *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g hg, Matrix.one_mulVec]

lemma mulVec_inv_mulVec {g : Matrix ι ι ℝ} (hg : IsUnit g.det) (v : ι → ℝ) : g *ᵥ (g⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv g hg, Matrix.one_mulVec]

/-- **Section 4.2, direction of the oscillation.** A nonzero covector `k` that annihilates a timelike vector `J` satisfies
`k^2 = g^{ab} k_a k_b > 0`. -/
theorem covector_sq_pos {g : Matrix ι ι ℝ} (hg : IsLorentzian g) {J k : ι → ℝ} (hJ : ip g J J < 0)
    (hkJ : k ⬝ᵥ J = 0) (hk : k ≠ 0) : 0 < ip g⁻¹ k k := by
  have hu := hg.isUnit_det
  have h1 : ip g J (g⁻¹ *ᵥ k) = 0 := by rw [ip, mulVec_inv_mulVec hu, dotProduct_comm, hkJ]
  have h2 : g⁻¹ *ᵥ k ≠ 0 := fun h => hk (by rw [← mulVec_inv_mulVec hu k, h, mulVec_zero])
  have h3 := hg.pos_of_orthogonal hJ h1 h2
  rwa [ip, mulVec_inv_mulVec hu, dotProduct_comm] at h3

end Algebra
end Flexibility
