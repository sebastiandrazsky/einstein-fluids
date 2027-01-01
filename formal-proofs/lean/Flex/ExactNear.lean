import Flex.ExactStatement

/-!
# Package 5, part 1: the frame of `J^⊥` in null coordinates and the decomposition near a fluid

* `nullFrame`: the proposition `NullFrame`. Gram-Schmidt for the projections of `∂_0, ∂_2, ∂_3` to `J^⊥`, then a
  constant orthogonal matrix whose first column is `(2,3,6)/7`.
* `alpha_lower`: `(J¹)²/|J|² ≥ 1/(68 M⁶)`.
* `trans_of_frame`: for each of the twelve vectors there is a covector `g e_m` that kills `J` and `f`, but not `∂_0`.
* `near_point`: G3 for prescribed `p, w, n`, by the reduction to the law of dust, with transversality.
-/

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology
noncomputable section
namespace Flexibility
namespace Exact
namespace P5

/-! ## 1. Gram-Schmidt for three given vectors -/

section gramSchmidt
variable (V : Fin 3 → Mat4 × Vec4 → Vec4)

def gs1 (q : Mat4 × Vec4) : Vec4 := G2a_nrm q.1 (V 0 q)
def gsv2 (q : Mat4 × Vec4) : Vec4 := V 1 q - ip q.1 (gs1 V q) (V 1 q) • gs1 V q
def gs2 (q : Mat4 × Vec4) : Vec4 := G2a_nrm q.1 (gsv2 V q)
def gsv3 (q : Mat4 × Vec4) : Vec4 :=
  V 2 q - ip q.1 (gs1 V q) (V 2 q) • gs1 V q - ip q.1 (gs2 V q) (V 2 q) • gs2 V q
def gs3 (q : Mat4 × Vec4) : Vec4 := G2a_nrm q.1 (gsv3 V q)

variable {V}

/-- Gram-Schmidt for three independent vectors in `J^⊥` (the proof of `exists_frame`). -/
theorem gram_schmidt {g : Mat4} {J : Vec4} (hg : IsLorentzian g) (hJ : ip g J J < 0)
    (hE : ∀ i, ip g J (V i (g, J)) = 0)
    (hind : ∀ a b c : ℝ, a • V 0 (g, J) + b • V 1 (g, J) + c • V 2 (g, J) = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (sE : ∀ i, ContDiffAt ℝ ∞ (V i) (g, J)) :
    (∀ i, ContDiffAt ℝ ∞ ((![gs1 V, gs2 V, gs3 V] : Fin 3 → Mat4 × Vec4 → Vec4) i) (g, J)) ∧
    (∀ i, ip g J ((![gs1 V, gs2 V, gs3 V] : Fin 3 → Mat4 × Vec4 → Vec4) i (g, J)) = 0) ∧
    (∀ i j, ip g ((![gs1 V, gs2 V, gs3 V] : Fin 3 → Mat4 × Vec4 → Vec4) i (g, J))
      ((![gs1 V, gs2 V, gs3 V] : Fin 3 → Mat4 × Vec4 → Vec4) j (g, J)) = if i = j then 1 else 0) ∧
    0 < ip g (V 0 (g, J)) (V 0 (g, J)) := by
  have hc := ip_comm hg.symm
  -- first vector
  have p1 : 0 < ip g (V 0 (g, J)) (V 0 (g, J)) := by
    refine hg.pos_of_orthogonal hJ (hE 0) fun h => ?_
    exact one_ne_zero (hind 1 0 0 (by simp [h])).1
  have n1 : ip g (gs1 V (g, J)) (gs1 V (g, J)) = 1 := G2a_nrm_self p1
  have o1 : ip g J (gs1 V (g, J)) = 0 := by
    change ip g J (G2a_nrm g _) = 0
    rw [G2a_nrm, ip_smul_right, hE, mul_zero]
  obtain ⟨r1, hr1⟩ : ∃ r : ℝ, gs1 V (g, J) = r • V 0 (g, J) := ⟨_, rfl⟩
  -- second vector
  have v2 : gsv2 V (g, J) = V 1 (g, J) - ip g (gs1 V (g, J)) (V 1 (g, J)) • gs1 V (g, J) := rfl
  have o2' : ip g J (gsv2 V (g, J)) = 0 := by
    rw [v2, ip_sub_right, ip_smul_right, hE, o1]; ring
  have q12' : ip g (gs1 V (g, J)) (gsv2 V (g, J)) = 0 := by
    rw [v2, ip_sub_right, ip_smul_right, n1]; ring
  obtain ⟨r2, hr2⟩ : ∃ r : ℝ, gsv2 V (g, J) = V 1 (g, J) - r • V 0 (g, J) :=
    ⟨ip g (gs1 V (g, J)) (V 1 (g, J)) * r1, by rw [mul_smul, ← hr1]; rfl⟩
  have p2 : 0 < ip g (gsv2 V (g, J)) (gsv2 V (g, J)) := by
    refine hg.pos_of_orthogonal hJ o2' fun h => ?_
    rw [hr2] at h
    exact one_ne_zero (hind (-r2) 1 0 (by rw [← h]; module)).2.1
  have n2 : ip g (gs2 V (g, J)) (gs2 V (g, J)) = 1 := G2a_nrm_self p2
  have o2 : ip g J (gs2 V (g, J)) = 0 := by
    change ip g J (G2a_nrm g _) = 0
    rw [G2a_nrm, ip_smul_right, o2', mul_zero]
  have q12 : ip g (gs1 V (g, J)) (gs2 V (g, J)) = 0 := by
    change ip g _ (G2a_nrm g _) = 0
    rw [G2a_nrm, ip_smul_right, q12', mul_zero]
  have q21 : ip g (gs2 V (g, J)) (gs1 V (g, J)) = 0 := by rw [hc, q12]
  obtain ⟨r3, hr3⟩ : ∃ r : ℝ, gs2 V (g, J) = r • gsv2 V (g, J) := ⟨_, rfl⟩
  -- third vector
  have v3 : gsv3 V (g, J) = V 2 (g, J) - ip g (gs1 V (g, J)) (V 2 (g, J)) • gs1 V (g, J)
    - ip g (gs2 V (g, J)) (V 2 (g, J)) • gs2 V (g, J) := rfl
  have o3' : ip g J (gsv3 V (g, J)) = 0 := by
    rw [v3, ip_sub_right, ip_sub_right, ip_smul_right, ip_smul_right, hE, o1, o2]; ring
  have q13' : ip g (gs1 V (g, J)) (gsv3 V (g, J)) = 0 := by
    rw [v3, ip_sub_right, ip_sub_right, ip_smul_right, ip_smul_right, n1, q12]; ring
  have q23' : ip g (gs2 V (g, J)) (gsv3 V (g, J)) = 0 := by
    rw [v3, ip_sub_right, ip_sub_right, ip_smul_right, ip_smul_right, n2, q21]; ring
  have p3 : 0 < ip g (gsv3 V (g, J)) (gsv3 V (g, J)) := by
    refine hg.pos_of_orthogonal hJ o3' fun h => ?_
    rw [v3, hr3, hr2, hr1] at h
    generalize ip g (r1 • V 0 (g, J)) (V 2 (g, J)) = s1 at h
    generalize ip g (r3 • (V 1 (g, J) - r2 • V 0 (g, J))) (V 2 (g, J)) = s2 at h
    exact one_ne_zero (hind (-(s1 * r1) + s2 * r3 * r2) (-(s2 * r3)) 1 (by rw [← h]; module)).2.2
  have n3 : ip g (gs3 V (g, J)) (gs3 V (g, J)) = 1 := G2a_nrm_self p3
  have o3 : ip g J (gs3 V (g, J)) = 0 := by
    change ip g J (G2a_nrm g _) = 0
    rw [G2a_nrm, ip_smul_right, o3', mul_zero]
  have q13 : ip g (gs1 V (g, J)) (gs3 V (g, J)) = 0 := by
    change ip g _ (G2a_nrm g _) = 0
    rw [G2a_nrm, ip_smul_right, q13', mul_zero]
  have q23 : ip g (gs2 V (g, J)) (gs3 V (g, J)) = 0 := by
    change ip g _ (G2a_nrm g _) = 0
    rw [G2a_nrm, ip_smul_right, q23', mul_zero]
  have q31 : ip g (gs3 V (g, J)) (gs1 V (g, J)) = 0 := by rw [hc, q13]
  have q32 : ip g (gs3 V (g, J)) (gs2 V (g, J)) = 0 := by rw [hc, q23]
  -- smoothness
  have sg : ContDiffAt ℝ ∞ (fun q : Mat4 × Vec4 => q.1) (g, J) := contDiffAt_fst
  have s1 : ContDiffAt ℝ ∞ (gs1 V) (g, J) := G2a_nrm_smooth sg (sE 0) p1
  have s2 : ContDiffAt ℝ ∞ (gs2 V) (g, J) :=
    G2a_nrm_smooth sg ((sE 1).sub ((G2a_ip sg s1 (sE 1)).smul s1)) p2
  have s3 : ContDiffAt ℝ ∞ (gs3 V) (g, J) :=
    G2a_nrm_smooth sg (((sE 2).sub ((G2a_ip sg s1 (sE 2)).smul s1)).sub ((G2a_ip sg s2 (sE 2)).smul s2)) p3
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_, p1⟩
  · fin_cases i
    exacts [s1, s2, s3]
  · fin_cases i
    exacts [o1, o2, o3]
  · fin_cases i <;> fin_cases j
    exacts [n1, q12, q13, q21, n2, q23, q31, q32, n3]

end gramSchmidt

/-! ## 2. The frame `NullFrame` -/

/-- The projection of `v` to `J^⊥`. -/
def prj (v : Vec4) (q : Mat4 × Vec4) : Vec4 := v - (ip q.1 v q.2 / ip q.1 q.2 q.2) • q.2

lemma prj_orth {g : Mat4} {J : Vec4} (hs : g.IsSymm) (hJ : ip g J J ≠ 0) (v : Vec4) : ip g J (prj v (g, J)) = 0 := by
  simp only [prj]
  rw [ip_sub_right, ip_smul_right, div_mul_cancel₀ _ hJ, ip_comm hs v J, sub_self]

lemma prj_smooth {g : Mat4} {J : Vec4} (hJ : ip g J J ≠ 0) (v : Vec4) : ContDiffAt ℝ ∞ (prj v) (g, J) := by
  have sg : ContDiffAt ℝ ∞ (fun q : Mat4 × Vec4 => q.1) (g, J) := contDiffAt_fst
  have sJ : ContDiffAt ℝ ∞ (fun q : Mat4 × Vec4 => q.2) (g, J) := contDiffAt_snd
  exact contDiffAt_const.sub (((G2a_ip sg contDiffAt_const sJ).div (G2a_ip sg sJ sJ) hJ).smul sJ)

/-- `g(∂_0, v) = -v¹`. -/
lemma nullG_ip {g : Mat4} (hN : NullG g) (v : Vec4) : ip g (Pi.single 0 1) v = -v 1 := by
  have h : ip g (Pi.single 0 1) v = ∑ a, g 0 a * v a := by rw [ip, single_dotProduct, one_mul]; rfl
  rw [h, Fin.sum_univ_four, hN 0, hN 1, hN 2, hN 3]; simp

/-- In null coordinates a timelike vector has `J¹ ≠ 0`. -/
lemma nullG_J1 {g : Mat4} {J : Vec4} (hg : IsLorentzian g) (hN : NullG g) (hJ : ip g J J < 0) : J 1 ≠ 0 := by
  intro h
  have h1 : ip g J (Pi.single 0 1) = 0 := by rw [ip_comm hg.symm, nullG_ip hN, h, neg_zero]
  have h2 := hg.pos_of_orthogonal hJ h1 (by simp)
  rw [nullG_ip hN] at h2
  simp at h2

/-- A constant orthogonal matrix with the first column `(2,3,6)/7`. -/
def rot : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2/7, 3/7, 6/7], ![3/7, -6/7, 2/7], ![6/7, 2/7, -3/7]]

lemma ip_sum3 (g : Mat4) (c d : Fin 3 → ℝ) (b : Fin 3 → Vec4) :
    ip g (∑ k, c k • b k) (∑ l, d l • b l) = ∑ k, ∑ l, c k * d l * ip g (b k) (b l) := by
  simp only [Fin.sum_univ_three, ip_add_left, ip_add_right, ip_smul_left, ip_smul_right]; ring

/-- **P5a.** -/
theorem nullFrame : NullFrame := by
  let V : Fin 3 → Mat4 × Vec4 → Vec4 := ![prj (Pi.single 0 1), prj (Pi.single 2 1), prj (Pi.single 3 1)]
  let b : Fin 3 → Mat4 × Vec4 → Vec4 := ![gs1 V, gs2 V, gs3 V]
  refine ⟨fun i q => ∑ k, rot i k • b k q, fun g J hg hN hJ => ?_⟩
  have hJ0 := hJ.ne
  have hJ1 := nullG_J1 hg hN hJ
  have hE : ∀ i, ip g J (V i (g, J)) = 0 := fun i => by fin_cases i <;> exact prj_orth hg.symm hJ0 _
  have sE : ∀ i, ContDiffAt ℝ ∞ (V i) (g, J) := fun i => by fin_cases i <;> exact prj_smooth hJ0 _
  have hind : ∀ a b c : ℝ, a • V 0 (g, J) + b • V 1 (g, J) + c • V 2 (g, J) = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c h
    have h' : a • prj (Pi.single 0 1) (g, J) + b • prj (Pi.single 2 1) (g, J) + c • prj (Pi.single 3 1) (g, J) = 0 := h
    simp only [prj] at h'
    generalize ip g (Pi.single 0 1) J / ip g J J = s0 at h'
    generalize ip g (Pi.single 2 1) J / ip g J J = s2 at h'
    generalize ip g (Pi.single 3 1) J / ip g J J = s3 at h'
    have e0 := congrFun h' 0
    have e1 := congrFun h' 1
    have e2 := congrFun h' 2
    have e3 := congrFun h' 3
    simp at e0 e1 e2 e3
    have hs : (a * s0 + b * s2 + c * s3) * J 1 = 0 := by linarith
    have hs0 := (mul_eq_zero.1 hs).resolve_right hJ1
    refine ⟨?_, ?_, ?_⟩
    · linear_combination e0 + J 0 * hs0
    · linear_combination e2 + J 2 * hs0
    · linear_combination e3 + J 3 * hs0
  obtain ⟨t1, t2, t3, t4⟩ := gram_schmidt hg hJ hE hind sE
  change ∀ i, ContDiffAt ℝ ∞ (b i) (g, J) at t1
  change ∀ i, ip g J (b i (g, J)) = 0 at t2
  change ∀ i j, ip g (b i (g, J)) (b j (g, J)) = if i = j then 1 else 0 at t3
  have t4' : 0 < ip g (V 0 (g, J)) (V 0 (g, J)) := t4
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_, √(ip g (V 0 (g, J)) (V 0 (g, J))), ?_, fun i => ?_⟩
  · exact ContDiffAt.sum fun k _ => (t1 k).const_smul (rot i k)
  · simp only [Fin.sum_univ_three, ip_add_right, ip_smul_right, t2]; ring
  · rw [ip_sum3]
    simp only [t3, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [rot] <;> norm_num
  · rw [Real.sq_sqrt t4'.le]
    change ip g (prj (Pi.single 0 1) (g, J)) (prj (Pi.single 0 1) (g, J)) = _
    simp only [prj]
    simp only [ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right, ip_comm hg.symm J (Pi.single 0 1), nullG_ip hN]
    simp only [Pi.single_apply]
    field_simp
    simp
  · have h1 : ∀ k, ip g (Pi.single 0 1) (b k (g, J)) = ip g (V 0 (g, J)) (b k (g, J)) := fun k => by
      change _ = ip g (prj (Pi.single 0 1) (g, J)) _
      simp only [prj]
      rw [ip_sub_left, ip_smul_left, t2 k]; ring
    have h2 : V 0 (g, J) = √(ip g (V 0 (g, J)) (V 0 (g, J))) • b 0 (g, J) := by
      change V 0 (g, J) = _ • ((√(ip g (V 0 (g, J)) (V 0 (g, J))))⁻¹ • V 0 (g, J))
      rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 t4').ne', one_smul]
    have h3 : ∀ k, ip g (Pi.single 0 1) (b k (g, J))
        = √(ip g (V 0 (g, J)) (V 0 (g, J))) * if 0 = k then 1 else 0 := fun k => by
      rw [h1]; conv_lhs => rw [h2]
      rw [ip_smul_left, t3]
    simp only [Fin.sum_univ_three, ip_add_right, ip_smul_right, h3]
    fin_cases i <;> simp [rot] <;> ring

/-! ## 3. Transversality -/

/-- **The component of `∂_0` in `J^⊥` is bounded below.** With `v = ∂_0 + s ∂_1`, `s = 1/(514 M⁶)`, in
`g(v,v) + g(J,v)²/|J|² ≥ 0`. -/
theorem alpha_lower {g : Mat4} {J : Vec4} {M : ℝ} (hg : IsLorentzian g) (hN : NullG g) (hM : 1 ≤ M) (h1 : MLe g M)
    (h2 : VLe J M) (hj : (M ^ 2)⁻¹ ≤ -ip g J J) : (1028 * M ^ 6)⁻¹ ≤ (J 1) ^ 2 / (-ip g J J) := by
  have hM0 : 0 < M := by linarith
  have hj0 : 0 < -ip g J J := (by positivity : (0:ℝ) < (M ^ 2)⁻¹).trans_le hj
  set s : ℝ := (514 * M ^ 6)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have h3 := D3b_nonneg hg hj0 (Pi.single 0 1 + s • Pi.single 1 1)
  have hc := ip_comm hg.symm
  set c := ip g J (Pi.single 1 1) with hcdef
  have h4 : |c| ≤ 16 * (M * (M * 1)) := by
    have := MLe.ip h1 h2 (v := Pi.single 1 1) (V := 1) (fun a => by
      rw [Pi.single_apply]; split_ifs <;> simp)
    convert this using 1
  have h5 : c ^ 2 ≤ 256 * M ^ 4 := by
    rw [← sq_abs]
    calc |c| ^ 2 ≤ (16 * (M * (M * 1))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
      _ = _ := by ring
  have h6 : ip g (Pi.single 1 1) (Pi.single 1 1) = g 1 1 := by simp [ip]
  have h7 : ip g (Pi.single 0 1 + s • Pi.single 1 1) (Pi.single 0 1 + s • Pi.single 1 1) = -2 * s + s ^ 2 * g 1 1 := by
    simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, hc (Pi.single 1 1) (Pi.single 0 1), h6,
      nullG_ip hN]
    simp; ring
  have h8 : ip g J (Pi.single 0 1 + s • Pi.single 1 1) = -J 1 + s * c := by
    rw [ip_add_right, ip_smul_right, hc J (Pi.single 0 1), nullG_ip hN]
  rw [h7, h8] at h3
  set j := -ip g J J with hjdef
  have h9 : (-J 1 + s * c) ^ 2 / j ≤ 2 * ((J 1) ^ 2 / j) + 2 * s ^ 2 * (c ^ 2 / j) := by
    have : 2 * ((J 1) ^ 2 / j) + 2 * s ^ 2 * (c ^ 2 / j) = (2 * (J 1) ^ 2 + 2 * s ^ 2 * c ^ 2) / j := by ring
    rw [this]
    refine div_le_div_of_nonneg_right ?_ hj0.le
    nlinarith [sq_nonneg (J 1 + s * c)]
  have h10 : c ^ 2 / j ≤ 256 * M ^ 6 := by
    rw [div_le_iff₀ hj0]
    calc c ^ 2 ≤ 256 * M ^ 4 := h5
      _ = 256 * M ^ 6 * (M ^ 2)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  have h11 : g 1 1 ≤ 2 * M ^ 6 := by
    have h12 := (abs_le.1 (h1 1 1)).2
    have h13 : M ≤ M ^ 6 := le_self_pow₀ hM (by norm_num)
    have : (0:ℝ) < M ^ 6 := by positivity
    linarith
  have h14 : s ^ 2 * (514 * M ^ 6) = s := by rw [hs]; field_simp
  have h15 : s ^ 2 * g 1 1 ≤ s ^ 2 * (2 * M ^ 6) := by gcongr
  have h16 : 2 * s ^ 2 * (c ^ 2 / j) ≤ 2 * s ^ 2 * (256 * M ^ 6) := by gcongr
  have h17 : (1028 * M ^ 6)⁻¹ = s / 2 := by rw [hs]; field_simp; norm_num
  rw [h17]
  nlinarith

/-- A frame vector `e_m` orthogonal to `f` gives the phase `g e_m`. -/
theorem trans_of_frame {g : Mat4} {J f : Vec4} {M α : ℝ} {e : Fin 3 → Vec4} {m : Fin 3} (hg : IsLorentzian g)
    (hM : 1 ≤ M) (h1 : MLe g M) (hb : VLe (e m) (2 * M ^ 2)) (h0 : ip g J (e m) = 0)
    (hα : ip g (Pi.single 0 1) (e m) = α * (![2, 3, 6] m / 7)) (hα' : (33 * M ^ 3)⁻¹ ≤ |α|)
    (hm : ip g (e m) f = 0) : Trans (924 * M ^ 6) J f := by
  have hM0 : 0 < M := by linarith
  set k := g *ᵥ e m with hk
  have h2 : VLe k (8 * M ^ 3) := (h1.mulVec hb).mono (le_of_eq (by ring))
  have h3 : ‖k‖ ≤ 8 * M ^ 3 := (vLe_iff (by positivity)).1 h2
  have h4 : k 0 = α * (![2, 3, 6] m / 7) := by rw [← hα, ip, single_dotProduct, one_mul]
  have h5 : (2:ℝ) / 7 ≤ |(![2, 3, 6] m / 7 : ℝ)| := by fin_cases m <;> norm_num [abs_of_pos]
  have h6 : (33 * M ^ 3)⁻¹ * (2 / 7) ≤ |k 0| := by
    rw [h4, abs_mul]; exact mul_le_mul hα' h5 (by norm_num) (abs_nonneg _)
  have h7 : 0 < ‖k‖ := by
    have h8 : |k 0| ≤ ‖k‖ := norm_le_pi_norm k 0
    have : 0 < (33 * M ^ 3)⁻¹ * (2 / 7) := by positivity
    linarith
  refine ⟨‖k‖⁻¹ • k, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h7.ne']
  · rw [smul_dotProduct, dotProduct_comm]
    change _ • ip g J (e m) = 0
    rw [h0, smul_zero]
  · rw [smul_dotProduct, dotProduct_comm]
    change _ • ip g f (e m) = 0
    rw [ip_comm hg.symm, hm, smul_zero]
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 h7)]
    calc (924 * M ^ 6)⁻¹ = (8 * M ^ 3)⁻¹ * ((33 * M ^ 3)⁻¹ * (2 / 7)) := by field_simp; norm_num
      _ ≤ ‖k‖⁻¹ * |k 0| := mul_le_mul (inv_anti₀ h7 h3) h6 (by positivity) (inv_nonneg.2 h7.le)

/-- For each of the twelve vectors `F_i ± F_j` a frame vector `e_m` is orthogonal to it. -/
theorem exists_orth {g : Mat4} {J : Vec4} (hg : IsLorentzian g) {z : ℝ} {e : Fin 3 → Vec4}
    (h0 : ∀ i, ip g J (e i) = 0) (h1 : ∀ i j, ip g (e i) (e j) = if i = j then 1 else 0) (l : Idx12) :
    ∃ m, ip g (e m) (G3_col (G3_F z g J e) *ᵥ vec12 l) = 0 := by
  have hd : ∀ i j : Fin 4, ∃ m : Fin 3, m.succ ≠ i ∧ m.succ ≠ j := by decide
  obtain ⟨m, m1, m2⟩ := hd l.1.1.1 l.1.1.2
  have hA : ∀ A : Fin 4, m.succ ≠ A → ip g (e m) (G3_F z g J e A) = 0 := by
    intro A
    refine Fin.cases (fun _ => ?_) (fun k hk => ?_) A
    · simp only [G3_F, Fin.cons_zero]
      rw [ip_smul_right, ip_comm hg.symm (e m) J, h0, mul_zero]
    · simp only [G3_F, Fin.cons_succ]
      rw [h1, ite_eq_right fun h => hk (by rw [h])]
  exact ⟨m, by rw [G3_col_vec, ip_add_right, ip_smul_right, hA _ m1, hA _ m2]; ring⟩

/-! ## 4. Reduction to the law of dust -/

/-- `T - p g⁻¹`. -/
def dT (p : ℝ) (g T : Mat4) : Mat4 := T - p • g⁻¹
/-- `(w/n) J`. -/
def dJ (w n : ℝ) (J : Vec4) : Vec4 := (w / n) • J

lemma dust_n (w : ℝ) : Law.dust.n (-w) = w := neg_neg w
lemma dust_w (w : ℝ) : Law.dust.w (-w) = w := by
  change - -w + 0 = w; ring

lemma gtr_dT {p w n : ℝ} {g T : Mat4} {J : Vec4} (h : PStrict p w n g T J) : gtr g (dT p g T) = -w := by
  rw [dT, gtr_sub, gtr_smul, gtr_inv h.lor, h.trace]; simp; ring

lemma dust_bfun {p w n : ℝ} {g T : Mat4} {J : Vec4} (h : PStrict p w n g T J) (τ : ℝ) :
    Law.dust.bfun τ (gtr g (dT p g T)) = (w + τ) / w ^ 2 := by
  rw [gtr_dT h, Law.bfun, dust_n, dust_w]

/-- `resid` of the law of dust for `(T - p g⁻¹, (w/n) J)` is `presid`. -/
theorem dust_resid {p w n : ℝ} {g T : Mat4} {J : Vec4} (h : PStrict p w n g T J) (τ : ℝ) :
    Law.dust.resid τ g (dT p g T) (dJ w n J) = presid p w n τ g T J := by
  have hw := h.w_pos.ne'
  have hn := h.n_pos.ne'
  rw [Law.resid_eq, dust_bfun h, dJ, dyad_smul, smul_smul]
  have h1 : (w + τ) / w ^ 2 * (w / n) ^ 2 = (w + τ) / n ^ 2 := by field_simp
  have h2 : Law.dust.p (gtr g (dT p g T)) = 0 := rfl
  rw [h1, h2, dT, presid, zero_add, add_smul]
  abel

/-- The vectors near a fluid. -/
def nf (p w n : ℝ) (g T : Mat4) (J : Vec4) (e : Fin 3 → Vec4) (l : Idx12) : Vec4 :=
  G3_f Law.dust g (dT p g T) (dJ w n J) e l
/-- The coefficients near a fluid. -/
def nC (τ τ' p w n : ℝ) (g T : Mat4) (J : Vec4) (e : Fin 3 → Vec4) (l : Idx12) : ℝ :=
  (n / w) ^ 2 * G3_C Law.dust τ τ' g (dT p g T) (dJ w n J) e l

/-- **G3 at one point for prescribed `p, w, n`, with transversality.** -/
theorem near_point {p w n : ℝ} {g T : Mat4} {J : Vec4} (h : PStrict p w n g T J) {e : Fin 3 → Vec4} {α : ℝ}
    (h0 : ∀ i, ip g J (e i) = 0) (h1 : ∀ i j, ip g (e i) (e j) = if i = j then 1 else 0)
    (hα : α ^ 2 = (J 1) ^ 2 / (-ip g J J)) (hα' : ∀ i, ip g (Pi.single 0 1) (e i) = α * (![2, 3, 6] i / 7))
    {M τ τ' : ℝ} (hM : 1 ≤ M) (hτ : 0 < τ) (hsm : 8 * (M ^ 3) ^ 2 * √τ ≤ 1) (hv : PVal M p w n g J)
    (hE : MLe (presid p w n τ g T J) (τ ^ 3 / (16384 * (M ^ 3) ^ 8))) (hτ' : 0 < τ') (hττ : τ' ≤ τ / 2) :
    0 < G3_z Law.dust g (dT p g T) (dJ w n J) ∧
      presid p w n τ' g T J = pb w n τ' • ∑ l, nC τ τ' p w n g T J e l • dyad (nf p w n g T J e l) ∧
      ∀ l, 0 ≤ nC τ τ' p w n g T J e l ∧ VLe (nf p w n g T J e l) (1000 * M ^ 8) ∧
        (1000 * M ^ 8)⁻¹ ≤ ip g (nf p w n g T J e l) (nf p w n g T J e l) ∧
        |ip g J (nf p w n g T J e l)| + √(nC τ τ' p w n g T J e l) ≤ 1000 * M ^ 8 * √τ ∧
        Trans (1000 * M ^ 8) J (nf p w n g T J e l) := by
  have hM0 : 0 < M := by linarith
  have hw := h.w_pos
  have hn := h.n_pos
  have hM3 : M ≤ M ^ 3 := le_self_pow₀ hM (by norm_num)
  have hM68 : M ^ 6 ≤ M ^ 8 := pow_le_pow_right₀ hM (by norm_num)
  have hM8 : 0 < M ^ 8 := by positivity
  have hsq0 := Real.sqrt_nonneg τ
  have hn' : n⁻¹ ≤ M := inv_le_of_inv_le₀ hM0 hv.n_ge
  have hw' : w⁻¹ ≤ M := inv_le_of_inv_le₀ hM0 hv.w_ge
  have hwn : w / n ≤ M ^ 2 := by
    rw [div_eq_mul_inv, sq]; exact mul_le_mul hv.w_le hn' (inv_nonneg.2 hn.le) hM0.le
  have hnw : n / w ≤ M ^ 2 := by
    rw [div_eq_mul_inv, sq]; exact mul_le_mul hv.n_le hw' (inv_nonneg.2 hw.le) hM0.le
  have hwn0 : 0 < w / n := div_pos hw hn
  have hnw0 : 0 < n / w := div_pos hn hw
  have h0' : ∀ i, ip g (dJ w n J) (e i) = 0 := fun i => by rw [dJ, ip_smul_left, h0, mul_zero]
  have hJ' : ip g (dJ w n J) (dJ w n J) < 0 := by
    rw [dJ, ip_smul_left, ip_smul_right]
    have := h.timelike
    have h2 := mul_pos hwn0 (mul_pos hwn0 (neg_pos.2 this))
    linarith
  have hTs : (dT p g T).IsSymm := h.symm.sub ((inv_isSymm h.lor.symm).smul _)
  have hv' : Law.dust.Val (M ^ 3) g (dJ w n J) (gtr g (dT p g T)) := by
    rw [gtr_dT h]
    have hi : (M ^ 3)⁻¹ ≤ M⁻¹ := inv_anti₀ hM0 hM3
    refine ⟨hv.g_le.mono hM3, hv.inv_le.mono hM3, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (hv.J_le.smul (w / n)).mono ?_
      rw [abs_of_pos hwn0]
      calc w / n * M ≤ M ^ 2 * M := by gcongr
        _ = M ^ 3 := by ring
    · change -w < 0; linarith
    · rw [dust_n]; exact hi.trans hv.w_ge
    · rw [dust_n]; exact hv.w_le.trans hM3
    · rw [dust_w]; exact hi.trans hv.w_ge
    · rw [dust_w]; exact hv.w_le.trans hM3
  obtain ⟨g1, g2, g3⟩ := G3_point Law.dust h.lor hJ' hTs h0' h1 (one_le_pow₀ hM) hτ hsm hv'
    (by rw [dust_resid h]; exact hE) hτ' hττ
  -- bounds for the frame
  have hj : (M ^ 2)⁻¹ ≤ -ip g J J := by
    rw [← tlen_sq h.timelike, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (hv.n_ge.trans h.flow.le) 2
  have hfb : ∀ i, VLe (e i) (2 * M ^ 2) := fun i => by
    have := G3_frame_bound h.lor hM hv.inv_le hv.J_le hj one_pos le_rfl h0 h1 i.succ
    simpa only [G3_F, Fin.cons_succ] using this
  have hαl : (33 * M ^ 3)⁻¹ ≤ |α| := by
    refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
    rw [sq_abs, hα]
    refine le_trans ?_ (alpha_lower h.lor h.null hM hv.g_le hv.J_le hj)
    rw [inv_pow]
    exact inv_anti₀ (by positivity) (by nlinarith [pow_pos hM0 6])
  refine ⟨g1, ?_, fun l => ?_⟩
  · rw [← dust_resid h, g2, dust_bfun h, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    simp only [nC, pb]
    field_simp
  · obtain ⟨c1, c2, c3, c4⟩ := g3 l
    change VLe (nf p w n g T J e l) _ at c2
    change _ ≤ ip g (nf p w n g T J e l) (nf p w n g T J e l) at c3
    change |ip g (dJ w n J) (nf p w n g T J e l)| + _ ≤ _ at c4
    have hk : 8 * (M ^ 3) ^ 2 ≤ 1000 * M ^ 8 := by
      have : (M ^ 3) ^ 2 = M ^ 6 := by ring
      rw [this]; linarith
    refine ⟨mul_nonneg (sq_nonneg _) c1, c2.mono hk, (inv_anti₀ (by positivity) hk).trans c3, ?_, ?_⟩
    · have d1 : |ip g J (nf p w n g T J e l)| = n / w * |ip g (dJ w n J) (nf p w n g T J e l)| := by
        rw [dJ, ip_smul_left, abs_mul, abs_of_pos hwn0]; field_simp
      have d2 : √(nC τ τ' p w n g T J e l) = n / w * √(G3_C Law.dust τ τ' g (dT p g T) (dJ w n J) e l) := by
        rw [nC, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnw0.le]
      rw [d1, d2, ← mul_add]
      calc _ ≤ M ^ 2 * (8 * (M ^ 3) ^ 2 * √τ) :=
            mul_le_mul hnw c4 (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
        _ = 8 * (M ^ 8 * √τ) := by ring
        _ ≤ 1000 * (M ^ 8 * √τ) := by gcongr; norm_num
        _ = _ := by ring
    · obtain ⟨m, hm⟩ := exists_orth (z := G3_z Law.dust g (dT p g T) (dJ w n J)) h.lor h0' h1 l
      obtain ⟨k, k1, k2, k3, k4⟩ := trans_of_frame h.lor hM hv.g_le (hfb m) (h0 m) (hα' m) hαl hm
      exact ⟨k, k1, k2, k3, (inv_anti₀ (by positivity) (by nlinarith)).trans k4⟩

/-! ## 5. The decomposition near a fluid on an open set -/

/-- **Decomposition near a fluid**, smooth on the open set `U`. -/
theorem near_exact {U : Set (Pt 4)} {p w n : Pt 4 → ℝ} {g T : Pt 4 → Mat4} {J : Pt 4 → Vec4}
    (hp : ContDiffOn ℝ ∞ p U) (hw : ContDiffOn ℝ ∞ w U) (hn : ContDiffOn ℝ ∞ n U) (hg : ContDiffOn ℝ ∞ g U)
    (hT : ContDiffOn ℝ ∞ T U) (hJ : ContDiffOn ℝ ∞ J U)
    (hs : ∀ x ∈ U, PStrict (p x) (w x) (n x) (g x) (T x) (J x)) {M τ τ' : ℝ} (hM : 1 ≤ M) (hτ : 0 < τ)
    (hsm : 1000 * M ^ 8 * √τ ≤ 1)
    (hv : ∀ x ∈ U, PVal M (p x) (w x) (n x) (g x) (J x) ∧
      MLe (presid (p x) (w x) (n x) τ (g x) (T x) (J x)) (τ ^ 3 / (16384 * (M ^ 3) ^ 8)))
    (hτ' : 0 < τ') (hττ : τ' ≤ τ / 2) :
    ∃ (f : Idx12 → Pt 4 → Vec4) (C : Idx12 → Pt 4 → ℝ), (∀ l, ContDiffOn ℝ ∞ (f l) U ∧ ContDiffOn ℝ ∞ (C l) U) ∧
      ∀ x ∈ U, presid (p x) (w x) (n x) τ' (g x) (T x) (J x)
          = pb (w x) (n x) τ' • ∑ l, C l x • dyad (f l x) ∧
        ∀ l, 0 ≤ C l x ∧ VLe (f l x) (1000 * M ^ 8) ∧ (1000 * M ^ 8)⁻¹ ≤ ip (g x) (f l x) (f l x) ∧
          |ip (g x) (J x) (f l x)| + √(C l x) ≤ 1000 * M ^ 8 * √τ ∧ Trans (1000 * M ^ 8) (J x) (f l x) := by
  obtain ⟨e, he⟩ := nullFrame
  have hsm' : 8 * (M ^ 3) ^ 2 * √τ ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg τ)) hsm
    have h1 : (M ^ 3) ^ 2 = M ^ 6 := by ring
    have h2 : M ^ 6 ≤ M ^ 8 := pow_le_pow_right₀ hM (by norm_num)
    have h3 : 0 < M ^ 8 := by positivity
    rw [h1]; linarith
  have hfr := fun x hx => he (g x) (J x) (hs x hx).lor (hs x hx).null (hs x hx).timelike
  have hpt := fun x hx => near_point (hs x hx) (hfr x hx).2.1 (hfr x hx).2.2.1
    (Classical.choose_spec (hfr x hx).2.2.2).1 (Classical.choose_spec (hfr x hx).2.2.2).2 hM hτ hsm'
    (hv x hx).1 (hv x hx).2 hτ' hττ
  have hes : ∀ i, ContDiffOn ℝ ∞ (fun x => e i (g x, J x)) U := fun i x hx =>
    ((hfr x hx).1 i).comp_contDiffWithinAt x ((hg x hx).prodMk (hJ x hx))
  have hTd : ContDiffOn ℝ ∞ (fun x => dT (p x) (g x) (T x)) U :=
    hT.sub (hp.smul (contDiffOn_inv hg fun x hx => (hs x hx).lor.isUnit_det.ne_zero))
  have hJd : ContDiffOn ℝ ∞ (fun x => dJ (w x) (n x) (J x)) U := (hw.div hn fun x hx => (hs x hx).n_pos.ne').smul hJ
  have hsmooth := fun l => G3_smooth Law.dust (τ := τ) hg hTd hJd hes (fun x hx => (hs x hx).lor)
    (fun x hx => by
      have h1 := (hs x hx).timelike
      have h2 := div_pos (hs x hx).w_pos (hs x hx).n_pos
      have h3 := mul_pos h2 (mul_pos h2 (neg_pos.2 h1))
      rw [dJ, ip_smul_left, ip_smul_right]; linarith)
    (fun x hx => by
      rw [gtr_dT (hs x hx)]
      have := (hs x hx).w_pos
      change -w x < 0; linarith) (fun x hx => (hpt x hx).1) hτ' l
  exact ⟨fun l x => nf (p x) (w x) (n x) (g x) (T x) (J x) (fun i => e i (g x, J x)) l,
    fun l x => nC τ τ' (p x) (w x) (n x) (g x) (T x) (J x) (fun i => e i (g x, J x)) l,
    fun l => ⟨(hsmooth l).1, ((hn.div hw fun x hx => (hs x hx).w_pos.ne').pow 2).mul (hsmooth l).2⟩,
    fun x hx => (hpt x hx).2⟩

end P5

/-- **P5a.** -/
theorem nullFrame : NullFrame := P5.nullFrame

end Exact
end Flexibility
