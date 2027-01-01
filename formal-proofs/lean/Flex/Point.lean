import Flex.Jet
import Flex.Loop

/-!
# Group D: estimates at one point (linear algebra with constants)

No analysis. `K(M)` is always a monotone function of the bound `M`, with values `≥ 1`.
-/

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

/-- Monotone constants `≥ 1`. -/
def IsConst (K : ℝ → ℝ) : Prop := Monotone K ∧ ∀ M, 1 ≤ K M

/-! ## D1. Bounds for sums, products -/

theorem D1_sum4 {F : Fin 4 → ℝ} {B : ℝ} (h : ∀ a, |F a| ≤ B) : |∑ a, F a| ≤ 4 * B := by
  have h1 : |∑ a, F a| ≤ ∑ a, |F a| := Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ a, |F a| ≤ ∑ _a : Fin 4, B := Finset.sum_le_sum fun a _ => h a
  have h3 : ∑ _a : Fin 4, B = 4 * B := by simp
  linarith

theorem D1_mul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem VLe.dot {u v : Vec4} {U V : ℝ} (hu : VLe u U) (hv : VLe v V) : |u ⬝ᵥ v| ≤ 4 * (U * V) :=
  D1_sum4 (F := fun a => u a * v a) fun a => D1_mul (hu a) (hv a)

theorem MLe.mulVec {A : Mat4} {v : Vec4} {U V : ℝ} (hA : MLe A U) (hv : VLe v V) : VLe (A *ᵥ v) (4 * (U * V)) := fun a =>
  D1_sum4 (F := fun b => A a b * v b) fun b => D1_mul (hA a b) (hv b)

theorem MLe.mul {A B : Mat4} {U V : ℝ} (hA : MLe A U) (hB : MLe B V) : MLe (A * B) (4 * (U * V)) := by
  intro a b
  rw [Matrix.mul_apply]
  exact D1_sum4 fun c => D1_mul (hA a c) (hB c b)

theorem MLe.ip {g : Mat4} {u v : Vec4} {G U V : ℝ} (hg : MLe g G) (hu : VLe u U) (hv : VLe v V) :
    |ip g u v| ≤ 16 * (G * (U * V)) := by
  have h1 : |u ⬝ᵥ (g *ᵥ v)| ≤ 4 * (U * (4 * (G * V))) := VLe.dot hu (MLe.mulVec hg hv)
  have h2 : 4 * (U * (4 * (G * V))) = 16 * (G * (U * V)) := by ring
  rw [h2] at h1
  exact h1

theorem MLe.gtr {g A : Mat4} {G U : ℝ} (hg : MLe g G) (hA : MLe A U) : |gtr g A| ≤ 16 * (G * U) := by
  have h1 : |∑ a, ∑ b, g a b * A a b| ≤ 4 * (4 * (G * U)) :=
    D1_sum4 fun a => D1_sum4 fun b => D1_mul (hg a b) (hA a b)
  have h2 : 4 * (4 * (G * U)) = 16 * (G * U) := by ring
  rw [h2] at h1
  exact h1

theorem VLe.dyad {v : Vec4} {V : ℝ} (hv : VLe v V) : MLe (dyad v) (V * V) := fun a b =>
  D1_mul (hv a) (hv b)

theorem MLe.add {A B : Mat4} {U V : ℝ} (hA : MLe A U) (hB : MLe B V) : MLe (A + B) (U + V) := fun a b =>
  (abs_add_le (A a b) (B a b)).trans (add_le_add (hA a b) (hB a b))

theorem VLe.add {u v : Vec4} {U V : ℝ} (hu : VLe u U) (hv : VLe v V) : VLe (u + v) (U + V) := fun a =>
  (abs_add_le (u a) (v a)).trans (add_le_add (hu a) (hv a))

theorem MLe.smul {A : Mat4} {U : ℝ} (c : ℝ) (hA : MLe A U) : MLe (c • A) (|c| * U) := fun a b =>
  D1_mul (x := c) (y := A a b) le_rfl (hA a b)

theorem VLe.smul {v : Vec4} {V : ℝ} (c : ℝ) (hv : VLe v V) : VLe (c • v) (|c| * V) := fun a =>
  D1_mul (x := c) (y := v a) le_rfl (hv a)

theorem MLe.mono {A : Mat4} {U V : ℝ} (hA : MLe A U) (h : U ≤ V) : MLe A V := fun a b => (hA a b).trans h
theorem VLe.mono {v : Vec4} {U V : ℝ} (hA : VLe v U) (h : U ≤ V) : VLe v V := fun a => (hA a).trans h

/-- `MLe` and `VLe` are the maximum norms. -/
theorem mLe_iff {A : Mat4} {U : ℝ} (hU : 0 ≤ U) : MLe A U ↔ ‖A‖ ≤ U := by
  rw [Matrix.norm_le_iff hU]
  rfl
theorem vLe_iff {v : Vec4} {U : ℝ} (hU : 0 ≤ U) : VLe v U ↔ ‖v‖ ≤ U := by
  rw [pi_norm_le_iff_of_nonneg hU]
  rfl

/-! ## D2. Lorentzian metrics -/

open Filter Topology in
theorem D2_lorentzian_eventually {G₀ : Mat4} (h : IsLorentzian G₀) :
    ∀ᶠ G in 𝓝 G₀, G.IsSymm → IsLorentzian G := by
  obtain ⟨u, hu, hpos⟩ := h.exists_timelike
  have h1 : ∀ᶠ G in 𝓝 G₀, ip G u u < 0 :=
    (tendsto_ip (A := fun G : Mat4 => G) tendsto_id tendsto_const_nhds tendsto_const_nhds).eventually (gt_mem_nhds hu)
  have h2 : ∀ᶠ G in 𝓝 G₀, ∀ v ∈ Metric.sphere (0 : Vec4) 1, ip G u v ≠ 0 ∨ 0 < ip G v v := by
    refine (isCompact_sphere (0 : Vec4) 1).eventually_forall_of_forall_eventually fun v hv => ?_
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    have hA : Tendsto (fun z : Mat4 × Vec4 => z.1) (𝓝 (G₀, v)) (𝓝 G₀) := continuous_fst.continuousAt
    have hB : Tendsto (fun z : Mat4 × Vec4 => z.2) (𝓝 (G₀, v)) (𝓝 v) := continuous_snd.continuousAt
    by_cases h3 : ip G₀ u v = 0
    · exact ((tendsto_ip hA hB hB).eventually (lt_mem_nhds (hpos v h3 hv0))).mono fun _ h => Or.inr h
    · exact ((tendsto_ip hA tendsto_const_nhds hB).eventually_ne h3).mono fun _ h => Or.inl h
  filter_upwards [h1, h2] with G h3 h4 h5
  refine ⟨h5, u, h3, fun v hv hv0 => ?_⟩
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have h6 := (h4 (‖v‖⁻¹ • v) (by simp [norm_smul, hn.ne'])).resolve_left (by
    rw [not_not, ip_smul_right, hv, mul_zero])
  rw [ip_smul_left, ip_smul_right] at h6
  have h7 := inv_pos.2 hn
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h6 h7.le) h7.le

/-- Lorentzian metrics are open in the symmetric matrices. Proof: with `u` as in the definition,
`g(v,v) + 2 g(u,v)²/|g(u,u)|` is positive definite, hence `≥ c |v|²` (compactness of the sphere); the same `u`
serves for all symmetric `g'` near `g`. -/
theorem IsLorentzian.isOpen_symm : IsOpen {g : Mat4 | IsLorentzian ((2:ℝ)⁻¹ • (g + gᵀ))} := by
  open Filter Topology in
    rw [isOpen_iff_eventually]
    intro g hg
    have hc : Tendsto (fun G : Mat4 => (2:ℝ)⁻¹ • (G + Gᵀ)) (𝓝 g) (𝓝 ((2:ℝ)⁻¹ • (g + gᵀ))) := by
      refine tendsto_mat.2 fun a b => ?_
      have h1 : Tendsto (fun G : Mat4 => G a b) (𝓝 g) (𝓝 (g a b)) := tendsto_entry (A := fun G => G) tendsto_id a b
      have h2 : Tendsto (fun G : Mat4 => G b a) (𝓝 g) (𝓝 (g b a)) := tendsto_entry (A := fun G => G) tendsto_id b a
      exact (h1.add h2).const_mul (2:ℝ)⁻¹
    filter_upwards [hc.eventually (D2_lorentzian_eventually hg)] with G hG
    refine hG ?_
    ext a b
    show (2:ℝ)⁻¹ * (G b a + G a b) = (2:ℝ)⁻¹ * (G a b + G b a)
    rw [add_comm]

/-- The same as a statement with a radius. -/
theorem IsLorentzian.exists_radius {g : Mat4} (hg : IsLorentzian g) :
    ∃ r > 0, ∀ g' : Mat4, g'.IsSymm → MLe (g' - g) r → IsLorentzian g' := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (D2_lorentzian_eventually hg)
  refine ⟨r, hr, fun g' hs hg' => h ?_ hs⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (mLe_iff hr.le).1 hg'

/-- `g'⁻¹ = g⁻¹ - g⁻¹ (g' - g) g'⁻¹`. -/
theorem D2i_identity {g g' : Mat4} (hd : IsUnit g.det) (hd' : IsUnit g'.det) :
    g'⁻¹ = g⁻¹ - g⁻¹ * (g' - g) * g'⁻¹ := by
  rw [mul_sub, sub_mul, mul_assoc, Matrix.mul_nonsing_inv g' hd', Matrix.nonsing_inv_mul g hd, mul_one, one_mul]
  abel

/-- Quantitative openness and bound of the inverse: if `|g|, |g⁻¹| ≤ M` and `|g' - g| ≤ 1/(32 M)`, then `g'` is
invertible with `|g'⁻¹| ≤ 2M`. (`g'⁻¹ = g⁻¹ - g⁻¹ (g' - g) g'⁻¹`.) -/
theorem inv_bound {g g' : Mat4} {M : ℝ} (hM : 1 ≤ M) (hd : IsUnit g.det) (hd' : IsUnit g'.det)
    (hi : MLe g⁻¹ M) (h : MLe (g' - g) (32 * M)⁻¹) : MLe g'⁻¹ (2 * M) := by
  have hM0 : 0 < M := by linarith
  set X := ‖g'⁻¹‖ with hX
  have h1 : MLe g'⁻¹ X := (mLe_iff (norm_nonneg _)).2 le_rfl
  have h2 : MLe (g⁻¹ * (g' - g) * g'⁻¹) (4 * (4 * (M * (32 * M)⁻¹) * X)) := (hi.mul h).mul h1
  have h3 : 4 * (4 * (M * (32 * M)⁻¹) * X) = X / 2 := by field_simp; ring
  rw [h3] at h2
  have h4 : MLe g'⁻¹ (M + X / 2) := by
    intro a b
    have h5 : g'⁻¹ a b = g⁻¹ a b - (g⁻¹ * (g' - g) * g'⁻¹) a b := congrFun (congrFun (D2i_identity hd hd') a) b
    rw [h5]
    exact (abs_sub _ _).trans (add_le_add (hi a b) (h2 a b))
  have h6 : X ≤ M + X / 2 := (mLe_iff (by positivity)).1 h4
  exact h1.mono (by linarith)

/-- `g + J♭J♭/|J|²` is nonnegative. -/
theorem D3a_nonneg {g : Mat4} (hg : IsLorentzian g) {J : Vec4} (hJ : 0 < -ip g J J) (x : Vec4) :
    0 ≤ ip g x x + (ip g J x) ^ 2 / (-ip g J J) := by
  have hc := ip_comm hg.symm
  set j := -ip g J J with hj
  have hJJ : ip g J J = -j := by rw [hj]; ring
  have hj0 : j ≠ 0 := hJ.ne'
  have horth : ip g J (x + (ip g J x / j) • J) = 0 := by
    rw [ip_add_right, ip_smul_right, hJJ]; field_simp; ring
  have hself : ip g (x + (ip g J x / j) • J) (x + (ip g J x / j) • J) = ip g x x + (ip g J x) ^ 2 / j := by
    simp only [ip_add_right, ip_add_left, ip_smul_right, ip_smul_left, hJJ, hc x J]
    field_simp; ring
  rw [← hself]
  by_cases hw : x + (ip g J x / j) • J = 0
  · rw [hw]; simp
  · exact (hg.pos_of_orthogonal (by rw [hJJ]; linarith) horth hw).le

/-- `|g(k,k)| ≤ 4 M k·k`. -/
theorem D3a_quad {g : Mat4} {M : ℝ} (hg : MLe g M) (k : Vec4) : ip g k k ≤ 4 * M * (k ⬝ᵥ k) := by
  have h1 : ∀ a b, g a b * (k a * k b) ≤ M * ((k a * k a + k b * k b) / 2) := fun a b => by
    have h2 := abs_le.1 (hg a b)
    have h3 : |k a * k b| ≤ (k a * k a + k b * k b) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (k a + k b), sq_nonneg (k a - k b)]
    calc g a b * (k a * k b) ≤ |g a b * (k a * k b)| := le_abs_self _
      _ = |g a b| * |k a * k b| := abs_mul _ _
      _ ≤ M * ((k a * k a + k b * k b) / 2) :=
          mul_le_mul (hg a b) h3 (abs_nonneg _) ((abs_nonneg _).trans (hg a b))
  rw [ip_eq_sum]
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h1 a b).trans (le_of_eq ?_)
  simp only [dotProduct, Fin.sum_univ_four]; ring

/-- `(k·u)² ≤ 4 U² k·k` if `|u_a| ≤ U`. -/
theorem D3a_cs {u k : Vec4} {U : ℝ} (hu : VLe u U) : (k ⬝ᵥ u) ^ 2 ≤ 4 * U ^ 2 * (k ⬝ᵥ k) := by
  have h1 : (k ⬝ᵥ u) ^ 2 ≤ (∑ a, k a ^ 2) * ∑ a, u a ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h2 : ∑ a, u a ^ 2 ≤ 4 * U ^ 2 := by
    have h3 : ∀ a, u a ^ 2 ≤ U ^ 2 := fun a => by
      rw [← sq_abs (u a)]; exact pow_le_pow_left₀ (abs_nonneg _) (hu a) 2
    rw [Fin.sum_univ_four]; linarith [h3 0, h3 1, h3 2, h3 3]
  have h4 : k ⬝ᵥ k = ∑ a, k a ^ 2 := by
    simp only [dotProduct]; exact Finset.sum_congr rfl fun a _ => by ring
  have h5 : 0 ≤ ∑ a, k a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  rw [h4]
  calc (k ⬝ᵥ u) ^ 2 ≤ (∑ a, k a ^ 2) * ∑ a, u a ^ 2 := h1
    _ ≤ (∑ a, k a ^ 2) * (4 * U ^ 2) := mul_le_mul_of_nonneg_left h2 h5
    _ = _ := by ring

/-- The form `γ⁻¹(k,k) - 2 s k·k + s² γ(k,k)` is `γ` of a vector, hence nonnegative. -/
theorem D3a_form {g : Mat4} (hg : IsLorentzian g) {J : Vec4} (hJ : 0 < -ip g J J) (k : Vec4) (s : ℝ) :
    0 ≤ ip g⁻¹ k k + 2 * (k ⬝ᵥ J) ^ 2 / (-ip g J J) - 2 * s * (k ⬝ᵥ k)
      + s ^ 2 * (ip g k k + 2 * (ip g J k) ^ 2 / (-ip g J J)) := by
  have hc := ip_comm hg.symm
  have hu := hg.isUnit_det
  set v := g⁻¹ *ᵥ k with hv
  have hgv : g *ᵥ v = k := mulVec_inv_mulVec hu k
  have h1 : ∀ x : Vec4, ip g x v = k ⬝ᵥ x := fun x => by rw [ip, hgv, dotProduct_comm]
  have h2 : ip g⁻¹ k k = ip g v v := by rw [h1]; rfl
  set j := -ip g J J with hj
  have hJJ : ip g J J = -j := by rw [hj]; ring
  have hj0 : j ≠ 0 := hJ.ne'
  set y := k ⬝ᵥ J with hy
  set x : Vec4 := v + (2 * y / j) • J - s • k with hx
  have h3 : ip g J x = -y - s * ip g J k := by
    rw [hx, ip_sub_right, ip_add_right, ip_smul_right, ip_smul_right, hJJ, h1]
    field_simp; ring
  have h4 : ip g x x = ip g v v - 2 * s * (k ⬝ᵥ k) + s ^ 2 * ip g k k - 4 * s * y * ip g J k / j := by
    simp only [hx, ip_sub_right, ip_sub_left, ip_add_right, ip_add_left, ip_smul_right, ip_smul_left, hJJ,
      hc v J, hc v k, hc k J, h1 J, h1 k, ← hy]
    field_simp; ring
  have h5 := D3a_nonneg hg (J := J) hJ x
  rw [← hj] at h5
  have h6 : 0 ≤ (ip g J x) ^ 2 / j := by positivity
  have h7 : 0 ≤ ip g x x + 2 * ((ip g J x) ^ 2 / j) := by linarith
  rw [h2]
  refine h7.trans (le_of_eq ?_)
  rw [h3, h4]; field_simp; ring

/-- **D3a. The positive definite companion of `g⁻¹`.** `γ⁻¹ = g⁻¹ + 2 J J/|J|²` is the inverse of the positive definite
`γ = g + 2 J♭J♭/|J|²`, `|γ_ab| ≤ C(M)`, and `(k·k)² ≤ γ⁻¹(k,k) γ(k,k) ≤ γ⁻¹(k,k) 4 C(M) k·k`. -/
theorem riem_lower : ∃ K : ℝ → ℝ, IsConst K ∧ ∀ (M : ℝ) (g : Mat4) (J k : Vec4), 1 ≤ M → IsLorentzian g →
    MLe g M → VLe J M → M⁻¹ ≤ -ip g J J →
    k ⬝ᵥ k ≤ K M * (ip g⁻¹ k k + 2 * (k ⬝ᵥ J) ^ 2 / (-ip g J J)) := by
  refine ⟨fun M => 132 * max M 1 ^ 5, ⟨fun M M' hM => ?_, fun M => ?_⟩, ?_⟩
  · have h1 := max_le_max_right (1:ℝ) hM
    have h4 : (0:ℝ) ≤ max M 1 := by positivity
    show 132 * max M 1 ^ 5 ≤ 132 * max M' 1 ^ 5
    gcongr
  · have h1 : (1:ℝ) ≤ max M 1 ^ 5 := one_le_pow₀ (le_max_right M 1)
    show 1 ≤ 132 * max M 1 ^ 5
    linarith
  intro M g J k hM hg h1 h2 h3
  have hM0 : 0 < M := by linarith
  have hJ : 0 < -ip g J J := (inv_pos.2 hM0).trans_le h3
  simp only [max_eq_left hM]
  set C := 132 * M ^ 5 with hC
  have hC0 : 0 < C := by positivity
  have hkk : 0 ≤ k ⬝ᵥ k := Finset.sum_nonneg fun a _ => mul_self_nonneg _
  -- `γ(k,k) ≤ C k·k`
  have h4 : ip g J k = k ⬝ᵥ (g *ᵥ J) := by rw [ip_comm hg.symm]; rfl
  have h5 : (ip g J k) ^ 2 ≤ 4 * (4 * (M * M)) ^ 2 * (k ⬝ᵥ k) := by
    rw [h4]; exact D3a_cs (h1.mulVec h2)
  have h6 : 2 * (ip g J k) ^ 2 / (-ip g J J) ≤ 128 * M ^ 5 * (k ⬝ᵥ k) := by
    rw [div_le_iff₀ hJ]
    have h7 : 128 * M ^ 5 * (k ⬝ᵥ k) * M⁻¹ ≤ 128 * M ^ 5 * (k ⬝ᵥ k) * -ip g J J :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h8 : 128 * M ^ 5 * (k ⬝ᵥ k) * M⁻¹ = 2 * (4 * (4 * (M * M)) ^ 2 * (k ⬝ᵥ k)) := by
      field_simp; ring
    linarith
  have h9 : ip g k k ≤ 4 * M ^ 5 * (k ⬝ᵥ k) := by
    refine (D3a_quad h1 k).trans ?_
    have : M ≤ M ^ 5 := le_self_pow₀ hM (by norm_num)
    gcongr
  have h10 : ip g k k + 2 * (ip g J k) ^ 2 / (-ip g J J) ≤ C * (k ⬝ᵥ k) := by
    rw [hC]; linarith
  have h11 := D3a_form hg hJ k C⁻¹
  have h12 : C⁻¹ ^ 2 * (ip g k k + 2 * (ip g J k) ^ 2 / (-ip g J J)) ≤ C⁻¹ * (k ⬝ᵥ k) := by
    refine (mul_le_mul_of_nonneg_left h10 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h13 : C⁻¹ * (k ⬝ᵥ k) ≤ ip g⁻¹ k k + 2 * (k ⬝ᵥ J) ^ 2 / (-ip g J J) := by linarith
  rwa [inv_mul_le_iff₀ hC0] at h13

/-- `g + J♭J♭/|J|²` is nonnegative. -/
theorem D3b_nonneg {g : Mat4} (hg : IsLorentzian g) {J : Vec4} (hJ : 0 < -ip g J J) (x : Vec4) :
    0 ≤ ip g x x + (ip g J x) ^ 2 / (-ip g J J) := by
  have hc := ip_comm hg.symm
  set j := -ip g J J with hj
  have hJJ : ip g J J = -j := by rw [hj]; ring
  have hj0 : j ≠ 0 := hJ.ne'
  have horth : ip g J (x + (ip g J x / j) • J) = 0 := by
    rw [ip_add_right, ip_smul_right, hJJ]; field_simp; ring
  have hself : ip g (x + (ip g J x / j) • J) (x + (ip g J x / j) • J) = ip g x x + (ip g J x) ^ 2 / j := by
    simp only [ip_add_right, ip_add_left, ip_smul_right, ip_smul_left, hJJ, hc x J]
    field_simp; ring
  rw [← hself]
  by_cases hw : x + (ip g J x / j) • J = 0
  · rw [hw]; simp
  · exact (hg.pos_of_orthogonal (by rw [hJJ]; linarith) horth hw).le

/-- `g⁻¹ + J J/|J|²` is nonnegative. -/
theorem D3b_nonneg_inv {g : Mat4} (hg : IsLorentzian g) {J : Vec4} (hJ : 0 < -ip g J J) (v : Vec4) :
    0 ≤ ip g⁻¹ v v + (v ⬝ᵥ J) ^ 2 / (-ip g J J) := by
  have h1 := D3b_nonneg hg hJ (g⁻¹ *ᵥ v)
  have h2 : ∀ x : Vec4, ip g x (g⁻¹ *ᵥ v) = v ⬝ᵥ x := fun x => by
    rw [ip, mulVec_inv_mulVec hg.isUnit_det, dotProduct_comm]
  rw [h2, h2] at h1
  exact h1

/-- **D3b.** If `|J|² ≥ (1 + z) ν²` then `g⁻¹ + ν⁻² J J ≥ (z/K(M)) 1`. Proof: `ν⁻² ≥ (1+z)/|J|²`, and
`g⁻¹ + (1+z) ûû - z (g⁻¹ + 2ûû) = (1-z)(g⁻¹ + ûû) ≥ 0`; D3a. -/
theorem fluid_pos : ∃ K : ℝ → ℝ, IsConst K ∧ ∀ (M : ℝ) (g : Mat4) (J v : Vec4) (ν z : ℝ), 1 ≤ M → IsLorentzian g →
    MLe g M → VLe J M → M⁻¹ ≤ -ip g J J → 0 < ν → 0 < z → z ≤ 1 → (1 + z) * ν ^ 2 ≤ -ip g J J →
    z / K M * (v ⬝ᵥ v) ≤ ip g⁻¹ v v + (ν ^ 2)⁻¹ * (v ⬝ᵥ J) ^ 2 := by
  obtain ⟨K, hK, h⟩ := riem_lower
  refine ⟨K, hK, fun M g J v ν z hM hg h1 h2 h3 hν hz hz1 h4 => ?_⟩
  have hM0 : 0 < M := by linarith
  have hJ : 0 < -ip g J J := (inv_pos.2 hM0).trans_le h3
  have hK0 : 0 < K M := by have := hK.2 M; linarith
  have h5 := h M g J v hM hg h1 h2 h3
  have h6 := D3b_nonneg_inv hg hJ v
  set j := -ip g J J with hj
  set y := (v ⬝ᵥ J) ^ 2 with hy
  have hy0 : 0 ≤ y := sq_nonneg _
  have h7 : (1 + z) * (y / j) ≤ (ν ^ 2)⁻¹ * y := by
    have h8 : (1 + z) / j ≤ (ν ^ 2)⁻¹ := by
      rw [div_le_iff₀ hJ, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact h4
    calc (1 + z) * (y / j) = (1 + z) / j * y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h8 hy0
  have h9 : z / K M * (v ⬝ᵥ v) ≤ z * (ip g⁻¹ v v + 2 * y / j) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK0]
    calc z * (v ⬝ᵥ v) ≤ z * (K M * (ip g⁻¹ v v + 2 * y / j)) := mul_le_mul_of_nonneg_left h5 hz.le
      _ = _ := by ring
  have h10 : 2 * y / j = 2 * (y / j) := by ring
  rw [h10] at h9
  have h11 := mul_nonneg (sub_nonneg.2 hz1) h6
  nlinarith

/-- **D3. Lower bound for `k²`** (Section 4.2, direction of the oscillation). If `|k| = 1` and `k` almost annihilates `J`, then
`g^{ab} k_a k_b ≥ 1/K(M)`. From D3a: `k² = γ⁻¹(k,k) - 2 k(J)²/|J|²`. -/
theorem cov_lower : ∃ K : ℝ → ℝ, IsConst K ∧ ∀ (M : ℝ) (g : Mat4) (J k : Vec4), 1 ≤ M → IsLorentzian g →
    MLe g M → VLe J M → M⁻¹ ≤ -ip g J J → ‖k‖ = 1 → K M * |k ⬝ᵥ J| ≤ 1 → (K M)⁻¹ ≤ ip g⁻¹ k k := by
  obtain ⟨C, hC, h⟩ := riem_lower
  have hC0 : ∀ M, 0 < C M := fun M => by have := hC.2 M; linarith
  refine ⟨fun M => 4 * max M 1 * C M, ⟨fun M M' hM => ?_, fun M => ?_⟩, ?_⟩
  · have h1 := max_le_max_right (1:ℝ) hM
    have h2 := hC.1 hM
    have h3 := hC0 M
    have h4 : (0:ℝ) < max M 1 := by positivity
    show 4 * max M 1 * C M ≤ 4 * max M' 1 * C M'
    gcongr
  · have h1 := le_max_right M 1
    have h2 := hC.2 M
    nlinarith
  intro M g J k hM hg h1 h2 h3 hk h4
  have hM0 : 0 < M := by linarith
  have h5 := h M g J k hM hg h1 h2 h3
  simp only [max_eq_left hM] at h4 ⊢
  set y := k ⬝ᵥ J with hy
  set D := C M with hD
  have hD1 : 1 ≤ D := hC.2 M
  have hD0 : 0 < D := hC0 M
  -- `k·k ≥ 1`
  have h6 : 1 ≤ k ⬝ᵥ k := by
    obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖k a‖
    have h7 : ‖k‖ ≤ ‖k a‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ha
    have h8 : 1 ≤ k a * k a := by
      rw [hk, Real.norm_eq_abs] at h7
      have := abs_mul_abs_self (k a)
      nlinarith
    exact h8.trans (Finset.single_le_sum (f := fun a => k a * k a) (fun a _ => mul_self_nonneg _) (Finset.mem_univ a))
  -- the second term
  have h9 : 2 * y ^ 2 / (-ip g J J) ≤ (2 * D)⁻¹ := by
    have h10 : 0 < -ip g J J := (inv_pos.2 hM0).trans_le h3
    have h11 : |y| ≤ (4 * M * D)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity), mul_comm]; exact h4
    have h12 : y ^ 2 ≤ (4 * M * D)⁻¹ ^ 2 := by
      rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) h11 2
    rw [div_le_iff₀ h10]
    have h13 : (2 * D)⁻¹ * M⁻¹ ≤ (2 * D)⁻¹ * -ip g J J := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h14 : 2 * (4 * M * D)⁻¹ ^ 2 ≤ (2 * D)⁻¹ * M⁻¹ := by
      have h15 : (2 * D)⁻¹ * M⁻¹ - 2 * (4 * M * D)⁻¹ ^ 2 = (4 * M * D - 1) / (8 * M ^ 2 * D ^ 2) := by
        field_simp; ring
      have h16 : 0 ≤ (4 * M * D - 1) / (8 * M ^ 2 * D ^ 2) := div_nonneg (by nlinarith) (by positivity)
      linarith
    linarith
  have h17 : D⁻¹ ≤ ip g⁻¹ k k + 2 * y ^ 2 / (-ip g J J) := by
    rw [← one_div, div_le_iff₀ hD0]; linarith
  have h18 : D⁻¹ - (2 * D)⁻¹ = (2 * D)⁻¹ := by field_simp; ring
  have h19 : (4 * M * D)⁻¹ ≤ (2 * D)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  linarith

/-- A covector of norm 1 takes the value 1 at a vector `l` with components `≤ 1`. -/
theorem exists_dual {k : Vec4} (hk : ‖k‖ = 1) : ∃ l : Vec4, VLe l 1 ∧ k ⬝ᵥ l = 1 := by
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖k a‖
  have h1 : ‖k‖ ≤ ‖k a‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ha
  have h2 : ‖k a‖ ≤ ‖k‖ := norm_le_pi_norm k a
  have h3 : |k a| = 1 := by rw [← Real.norm_eq_abs]; linarith
  refine ⟨Pi.single a (k a), fun b => ?_, ?_⟩
  · by_cases hb : b = a
    · subst hb; rw [Pi.single_eq_same]; exact h3.le
    · rw [Pi.single_eq_of_ne hb]; simp
  · rw [dotProduct_single, ← abs_mul_abs_self, h3, one_mul]

/-! ## D4. Admissible values -/

theorem Adm.mono {M M' : ℝ} {g : Mat4} {J f : Vec4} {b c : ℝ} (h : Adm M g J f b c) (hM : 1 ≤ M) (hMM : M ≤ M') :
    Adm M' g J f b c := by
  have h0 : M'⁻¹ ≤ M⁻¹ := inv_anti₀ (by linarith) hMM
  exact ⟨h.lor, h.g_le.mono hMM, h.inv_le.mono hMM, h.J_le.mono hMM, h.f_le.mono hMM, h0.trans h.f_sp,
    h0.trans h.b_ge, h.b_le.trans hMM, h.c_nonneg, h0.trans h.room⟩

/-- A smaller amplitude is admissible too. -/
theorem Adm.of_le {M : ℝ} {g : Mat4} {J f : Vec4} {b c c' : ℝ} (h : Adm M g J f b c) (hM : 1 ≤ M) (h0 : 0 ≤ c')
    (hc : c' ≤ c) : Adm M g J f b c' := by
  have h1 : 0 ≤ ip g f f := (inv_nonneg.2 (by linarith)).trans h.f_sp
  have h2 : c' * ip g f f ≤ c * ip g f f := mul_le_mul_of_nonneg_right hc h1
  have h3 := h.room
  exact ⟨h.lor, h.g_le, h.inv_le, h.J_le, h.f_le, h.f_sp, h.b_ge, h.b_le, h0, by linarith⟩

/-- The parameters of the loop at admissible values lie in `LoopDom (16 M³)`. -/
theorem Adm.loopDom {M : ℝ} {g : Mat4} {J f : Vec4} {b c : ℝ} (h : Adm M g J f b c) (hM : 1 ≤ M) :
    LoopDom (16 * M ^ 3) (-ip g J J, ip g J f, ip g f f, c) := by
  have hM0 : 0 < M := by linarith
  have h1 : M ≤ 16 * M ^ 3 := by
    have h2 : M ^ 1 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
    rw [pow_one] at h2
    linarith
  have h2 : (16 * M ^ 3)⁻¹ ≤ M⁻¹ := inv_anti₀ hM0 h1
  have h3 : 16 * (M * (M * M)) = 16 * M ^ 3 := by ring
  have h4 : |ip g J J| ≤ 16 * M ^ 3 := h3 ▸ h.g_le.ip h.J_le h.J_le
  have h5 : |ip g J f| ≤ 16 * M ^ 3 := h3 ▸ h.g_le.ip h.J_le h.f_le
  have h6 : |ip g f f| ≤ 16 * M ^ 3 := h3 ▸ h.g_le.ip h.f_le h.f_le
  have h7 : 0 ≤ ip g f f := (inv_pos.2 hM0).le.trans h.f_sp
  have h8 : 0 ≤ c * ip g f f := mul_nonneg h.c_nonneg h7
  have h9 := h.room
  refine ⟨?_, ?_, h5, h2.trans h.f_sp, (le_abs_self _).trans h6, h.c_nonneg, h2.trans h9⟩
  · show (16 * M ^ 3)⁻¹ ≤ -ip g J J
    linarith
  · show -ip g J J ≤ 16 * M ^ 3
    exact (neg_le_abs _).trans h4

theorem AdmN.adm {ι : Type} [Fintype ι] {M : ℝ} {g : Mat4} {J : Vec4} {b : ℝ} {act : ι → Prop} {f : ι → Vec4}
    {c : ι → ℝ} (h : AdmN M g J b act f c) (hM : 1 ≤ M) {l : ι} (hl : act l) : Adm M g J (f l) b (c l) := by
  classical
  refine ⟨h.lor, h.g_le, h.inv_le, h.J_le, h.f_le l hl, h.f_sp l hl, h.b_ge, h.b_le, h.c_nonneg l, ?_⟩
  have h1 : c l * ip g (f l) (f l) ≤ ∑ l, c l * ip g (f l) (f l) := by
    refine Finset.single_le_sum (f := fun l => c l * ip g (f l) (f l)) (fun l' _ => ?_) (Finset.mem_univ l)
    by_cases h2 : act l'
    · exact mul_nonneg (h.c_nonneg l') ((inv_nonneg.2 (by linarith)).trans (h.f_sp l' h2))
    · simp [h.c_zero l' h2]
  have := h.room; linarith

theorem AdmN.mono {ι : Type} [Fintype ι] {M M' : ℝ} {g : Mat4} {J : Vec4} {b : ℝ} {act : ι → Prop} {f : ι → Vec4}
    {c : ι → ℝ} (h : AdmN M g J b act f c) (hM : 1 ≤ M) (hMM : M ≤ M') : AdmN M' g J b act f c := by
  have h0 : M'⁻¹ ≤ M⁻¹ := inv_anti₀ (by linarith) hMM
  exact ⟨h.lor, h.g_le.mono hMM, h.inv_le.mono hMM, h.J_le.mono hMM, fun l hl => (h.f_le l hl).mono hMM,
    fun l hl => h0.trans (h.f_sp l hl), h0.trans h.b_ge, h.b_le.trans hMM, h.c_nonneg, h.c_zero, h0.trans h.room⟩

/-! ### D5. Admissible values after a step. The constant is `K(M) = 1000 max(M,1)⁷`. -/

/-- `|g'(v,v) - g(v,v)| ≤ 16 e M²` if `|g' - g| ≤ e`, `|v| ≤ M`. -/
theorem D5_ip_diff {g g' : Mat4} {v : Vec4} {e M : ℝ} (h : MLe (g' - g) e) (hv : VLe v M) :
    |ip g' v v - ip g v v| ≤ 16 * (e * (M * M)) := by
  have h1 : ip (g' - g) v v = ip g' v v - ip g v v := by
    simp [ip, sub_mulVec, dotProduct_sub]
  rw [← h1]
  exact h.ip hv hv

/-- `C_l g(f_l,f_l) ≥ C_l/M`, also for the terms that are not active. -/
theorem D5_term {ι : Type} [Fintype ι] {M : ℝ} {g : Mat4} {J : Vec4} {b : ℝ} {act : ι → Prop}
    {f : ι → Vec4} {c : ι → ℝ} (h : AdmN M g J b act f c) (l : ι) : c l * M⁻¹ ≤ c l * ip g (f l) (f l) := by
  by_cases hl : act l
  · exact mul_le_mul_of_nonneg_left (h.f_sp l hl) (h.c_nonneg l)
  · simp [h.c_zero l hl]

/-- `Σ_l C_l ≤ 16 M⁴`. -/
theorem D5_sum_le {ι : Type} [Fintype ι] {M : ℝ} {g : Mat4} {J : Vec4} {b : ℝ} {act : ι → Prop}
    {f : ι → Vec4} {c : ι → ℝ} (h : AdmN M g J b act f c) (hM : 1 ≤ M) : ∑ l, c l ≤ 16 * M ^ 4 := by
  have hM0 : 0 < M := by linarith
  have h1 : (∑ l, c l) * M⁻¹ ≤ ∑ l, c l * ip g (f l) (f l) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => D5_term h l
  have h2 : |ip g J J| ≤ 16 * (M * (M * M)) := h.g_le.ip h.J_le h.J_le
  have h3 := (neg_le_abs (ip g J J)).trans h2
  have h4 := h.room
  have h5 : 0 < M⁻¹ := inv_pos.2 hM0
  have h6 : (∑ l, c l) * M⁻¹ ≤ 16 * (M * (M * M)) := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ hM0] at h6
  calc ∑ l, c l ≤ 16 * (M * (M * M)) * M := h6
    _ = 16 * M ^ 4 := by ring

/-- The step for a family with the explicit constant `1000 M⁷`, `M ≥ 1`. -/
theorem D5_core {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℝ} {g g' : Mat4} {J J' : Vec4} {b : ℝ} {act : ι → Prop}
    {f : ι → Vec4} {c : ι → ℝ} {l₀ : ι} (hM : 1 ≤ M) (h : AdmN M g J b act f c) (hg' : IsLorentzian g')
    (h1 : MLe (g' - g) (1000 * M ^ 7)⁻¹) (h2 : VLe (J' - J) M)
    (h3 : |ip g' J' J' - (ip g J J + c l₀ * ip g (f l₀) (f l₀))| ≤ (1000 * M ^ 7)⁻¹) :
    AdmN (1000 * M ^ 7) g' J' b (fun l => act l ∧ l ≠ l₀) f (Function.update c l₀ 0) := by
  have hM0 : 0 < M := by linarith
  have hp : ∀ k, 1 ≤ M ^ k := fun k => one_le_pow₀ hM
  have hM7 : M ≤ M ^ 7 := by
    have := pow_le_pow_right₀ hM (show 1 ≤ 7 by norm_num)
    rwa [pow_one] at this
  have hK0 : 0 < 1000 * M ^ 7 := by positivity
  have hMK : 32 * M ≤ 1000 * M ^ 7 := by linarith
  set e := (1000 * M ^ 7)⁻¹ with he
  have he0 : 0 < e := inv_pos.2 hK0
  have he32 : e ≤ (32 * M)⁻¹ := inv_anti₀ (by positivity) hMK
  have he1 : e ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  -- `1/M` in units of `e`
  have hMe : M⁻¹ = 1000 * M ^ 6 * e := by rw [he]; field_simp
  have heM : e ≤ M⁻¹ := by rw [hMe]; nlinarith [hp 6]
  have hd : ∀ l, act l → |ip g' (f l) (f l) - ip g (f l) (f l)| ≤ 16 * (e * (M * M)) := fun l hl =>
    D5_ip_diff h1 (h.f_le l hl)
  have h26 : M * M ≤ M ^ 6 := by
    have := pow_le_pow_right₀ hM (show 2 ≤ 6 by norm_num)
    calc M * M = M ^ 2 := by ring
      _ ≤ M ^ 6 := this
  refine ⟨hg', fun i j => ?_, ?_, fun i => ?_, fun l hl => (h.f_le l hl.1).mono (by linarith), fun l hl => ?_,
    heM.trans h.b_ge, h.b_le.trans (by linarith), fun l => ?_, fun l hl => ?_, ?_⟩
  · -- `|g'| ≤ M + 1`
    have h4 : g' i j = g i j + (g' - g) i j := by simp
    rw [h4]
    have h5 := (abs_add_le (g i j) ((g' - g) i j)).trans (add_le_add (h.g_le i j) (h1 i j))
    linarith
  · exact (inv_bound hM h.lor.isUnit_det hg'.isUnit_det h.inv_le (h1.mono he32)).mono (by linarith)
  · have h4 : J' i = J i + (J' - J) i := by simp
    rw [h4]
    have h5 := (abs_add_le (J i) ((J' - J) i)).trans (add_le_add (h.J_le i) (h2 i))
    linarith
  · -- `g'(f,f) ≥ 1/M - 16 e M² ≥ e`
    have h4 := (abs_le.1 (hd l hl.1)).1
    have h5 := h.f_sp l hl.1
    rw [hMe] at h5
    have h6 : e * (M * M) ≤ e * M ^ 6 := mul_le_mul_of_nonneg_left h26 he0.le
    have h7 : e * 1 ≤ e * M ^ 6 := mul_le_mul_of_nonneg_left (hp 6) he0.le
    linarith
  · by_cases hl : l = l₀
    · subst hl; simp
    · rw [Function.update_of_ne hl]; exact h.c_nonneg l
  · by_cases hl' : l = l₀
    · subst hl'; simp
    · rw [Function.update_of_ne hl']; exact h.c_zero l fun ha => hl ⟨ha, hl'⟩
  · -- the room
    have h4 : ∑ l, Function.update c l₀ 0 l * ip g' (f l) (f l) ≤
        ∑ l, ((c l * ip g (f l) (f l) - if l = l₀ then c l₀ * ip g (f l₀) (f l₀) else 0)
          + c l * (16 * (e * (M * M)))) := by
      refine Finset.sum_le_sum fun l _ => ?_
      have h0 : 0 ≤ c l * (16 * (e * (M * M))) := mul_nonneg (h.c_nonneg l) (by positivity)
      by_cases hl : l = l₀
      · subst hl
        rw [Function.update_self, ite_eq_left rfl]
        linarith
      · rw [Function.update_of_ne hl, ite_eq_right hl]
        by_cases ha : act l
        · have h5 := (abs_le.1 (hd l ha)).2
          have h6 : c l * ip g' (f l) (f l) ≤ c l * (ip g (f l) (f l) + 16 * (e * (M * M))) :=
            mul_le_mul_of_nonneg_left (by linarith) (h.c_nonneg l)
          linarith
        · simp [h.c_zero l ha]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ l₀,
      ite_eq_left (Finset.mem_univ _), ← Finset.sum_mul] at h4
    have h5 : (∑ l, c l) * (16 * (e * (M * M))) ≤ 16 * M ^ 4 * (16 * (e * (M * M))) :=
      mul_le_mul_of_nonneg_right (D5_sum_le h hM) (by positivity)
    have h6 : 16 * M ^ 4 * (16 * (e * (M * M))) = 256 * (e * M ^ 6) := by ring
    have h7 := (abs_le.1 h3).2
    have h8 := h.room
    rw [hMe] at h8
    have h9 : e * 1 ≤ e * M ^ 6 := mul_le_mul_of_nonneg_left (hp 6) he0.le
    linarith

theorem D5_isConst : IsConst fun M => 1000 * max M 1 ^ 7 := by
  refine ⟨fun M M' h => ?_, fun M => ?_⟩
  · have h1 : max M 1 ≤ max M' 1 := max_le_max_right 1 h
    have h2 : (0:ℝ) ≤ max M 1 := zero_le_one.trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h1 7) (by norm_num)
  · have h1 : (1:ℝ) ≤ max M 1 ^ 7 := one_le_pow₀ (le_max_right _ _)
    show (1:ℝ) ≤ 1000 * max M 1 ^ 7
    linarith

theorem D5_le_const (M : ℝ) : M ≤ 1000 * max M 1 ^ 7 := by
  have h1 : (1:ℝ) ≤ max M 1 := le_max_right _ _
  have h2 : max M 1 ^ 1 ≤ max M 1 ^ 7 := pow_le_pow_right₀ h1 (by norm_num)
  rw [pow_one] at h2
  have h3 : M ≤ max M 1 := le_max_left _ _
  linarith

/-- **D5. Stability of admissible values.** After a step with amplitude `c₁ ≤ c`, the amplitude `c - c₁` is
admissible for the new values, with a new bound `K(M)`; the size of `J' - J` is measured by `M`. -/
theorem Adm.after : ∃ K : ℝ → ℝ, IsConst K ∧ (∀ M, M ≤ K M) ∧ ∀ (M : ℝ) (g g' : Mat4) (J J' f : Vec4) (b c c₁ : ℝ),
    1 ≤ M → Adm M g J f b c → 0 ≤ c₁ → c₁ ≤ c → IsLorentzian g' → MLe (g' - g) (K M)⁻¹ → VLe (J' - J) M →
    |ip g' J' J' - (ip g J J + c₁ * ip g f f)| ≤ (K M)⁻¹ → Adm (K M) g' J' f b (c - c₁) := by
  refine ⟨fun M => 1000 * max M 1 ^ 7, D5_isConst, D5_le_const, ?_⟩
  intro M g g' J J' f b c c₁ hM h h0 hc hg' h1 h2 h3
  simp only [max_eq_left hM] at h1 h3 ⊢
  have h4 : AdmN M g J b (fun _ : Bool => True) (fun _ => f) (fun l => if l then c₁ else c - c₁) := by
    refine ⟨h.lor, h.g_le, h.inv_le, h.J_le, fun _ _ => h.f_le, fun _ _ => h.f_sp, h.b_ge, h.b_le, fun l => ?_,
      fun l hl => absurd trivial hl, ?_⟩
    · cases l
      · simpa using hc
      · simpa using h0
    · have h5 := h.room
      simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
      linarith
  have h6 := D5_core (l₀ := true) hM h4 hg' h1 h2 (by simpa using h3)
  have h7 : (1:ℝ) ≤ 1000 * M ^ 7 := by
    have : 1 ≤ M ^ 7 := one_le_pow₀ hM
    linarith
  have h8 := h6.adm h7 (l := false) ⟨trivial, by simp⟩
  simpa using h8

/-- The same for families: the term `l₀` is removed. (`Σ_l c_l ≤ 16 M⁴`, since `g(f_l,f_l) ≥ 1/M` for active `l`,
so the constant does not depend on the number of terms.) -/
theorem AdmN.after : ∃ K : ℝ → ℝ, IsConst K ∧ (∀ M, M ≤ K M) ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (M : ℝ) (g g' : Mat4) (J J' : Vec4) (b : ℝ) (act : ι → Prop) (f : ι → Vec4) (c : ι → ℝ) (l₀ : ι),
    1 ≤ M → AdmN M g J b act f c → IsLorentzian g' → MLe (g' - g) (K M)⁻¹ → VLe (J' - J) M →
    |ip g' J' J' - (ip g J J + c l₀ * ip g (f l₀) (f l₀))| ≤ (K M)⁻¹ →
    AdmN (K M) g' J' b (fun l => act l ∧ l ≠ l₀) f (Function.update c l₀ 0) := by
  refine ⟨fun M => 1000 * max M 1 ^ 7, D5_isConst, D5_le_const, ?_⟩
  intro ι _ _ M g g' J J' b act f c l₀ hM h hg' h1 h2 h3
  simp only [max_eq_left hM] at h1 h3 ⊢
  exact D5_core hM h hg' h1 h2 h3

/-- A crude bound for `|g(J,f_l)| + √C_l` (`C_l ≤ 16 M⁴` as above). -/
theorem AdmN.psi_le {ι : Type} [Fintype ι] {M : ℝ} {g : Mat4} {J : Vec4} {b : ℝ} {act : ι → Prop} {f : ι → Vec4}
    {c : ι → ℝ} (h : AdmN M g J b act f c) (hM : 1 ≤ M) {l : ι} (hl : act l) :
    |ip g J (f l)| + √(c l) ≤ 20 * M ^ 3 := by
  have hM0 : 0 < M := by linarith
  have h1 : |ip g J (f l)| ≤ 16 * (M * (M * M)) := h.g_le.ip h.J_le (h.f_le l hl)
  have h2 : c l ≤ 16 * M ^ 4 :=
    (Finset.single_le_sum (f := c) (fun l' _ => h.c_nonneg l') (Finset.mem_univ l)).trans (D5_sum_le h hM)
  have h3 : √(c l) ≤ 4 * M ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc c l ≤ 16 * M ^ 4 := h2
      _ = (4 * M ^ 2) ^ 2 := by ring
  have h4 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  calc |ip g J (f l)| + √(c l) ≤ 16 * (M * (M * M)) + 4 * M ^ 2 := add_le_add h1 h3
    _ = 16 * M ^ 3 + 4 * M ^ 2 := by ring
    _ ≤ 20 * M ^ 3 := by linarith

end Flexibility
