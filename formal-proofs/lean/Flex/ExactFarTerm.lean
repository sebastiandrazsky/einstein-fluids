import Flex.ExactTerm

/-!
# Package 4, part 2: one term with a constant vector (`TermExactT → TermFarB → TermFar`)

The spatial components are 1, 2, 3. `∂_0` is independent of `J, h` if and only if one of the minors
`J_j h_i - J_i h_j`, `i, j ∈ {1,2,3}`, does not vanish (`trans_of_minor`). Let `h_j` be a component with a lower bound.
The coefficient `C` is divided into `C₁ + C₂`: on the support of `C₁` a minor with index `j` is at least `r/3`, on the
support of `C₂` they are at most `r`. After the term `C₁ h h` the minors on the support of `C₂` are still small, with a
constant that does not depend on `r`; so `J_j` has a lower bound there, and `h + δ e_i` in place of `h` gives a minor of
size `δ`. The error of the replacement is `O(δ)`.
-/

open Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Exact

/-- A covector that kills `J` and `h`, but not `∂_0`, from a spatial minor. -/
theorem trans_of_minor {B r : ℝ} {J h : Vec4} {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hJ : VLe J B) (hh : VLe h B) (hr : 0 < r) (hΔ : r ≤ |J i * h j - J j * h i|) :
    Trans (1 + 2 * B ^ 2 / r) J h := by
  set Δ := J i * h j - J j * h i with hΔd
  have hΔ0 : Δ ≠ 0 := fun h0 => by rw [h0, abs_zero] at hΔ; linarith
  have hB : 0 ≤ B := (abs_nonneg _).trans (hJ 0)
  have hR : 0 ≤ 2 * B ^ 2 / r := by positivity
  set a := (h 0 * J j - J 0 * h j) / Δ with ha
  set c := (J 0 * h i - h 0 * J i) / Δ with hc
  have hb : ∀ y z u v : ℝ, |y| ≤ B → |z| ≤ B → |u| ≤ B → |v| ≤ B → |(y * z - u * v) / Δ| ≤ 2 * B ^ 2 / r := by
    intro y z u v h1 h2 h3 h4
    rw [abs_div]
    have h5 : |y * z - u * v| ≤ 2 * B ^ 2 := by
      have := (abs_sub (y * z) (u * v)).trans (add_le_add (D1_mul h1 h2) (D1_mul h3 h4))
      linarith
    exact div_le_div₀ (by positivity) h5 hr hΔ
  have ha' : |a| ≤ 2 * B ^ 2 / r := hb _ _ _ _ (hh 0) (hJ j) (hJ 0) (hh j)
  have hc' : |c| ≤ 2 * B ^ 2 / r := hb _ _ _ _ (hJ 0) (hh i) (hh 0) (hJ i)
  set k : Vec4 := Pi.single 0 1 + Pi.single i a + Pi.single j c with hk
  have hk0 : k 0 = 1 := by simp [hk, Pi.single_eq_of_ne hi.symm, Pi.single_eq_of_ne hj.symm]
  have hdot : ∀ v : Vec4, k ⬝ᵥ v = v 0 + a * v i + c * v j := fun v => by
    simp [hk, add_dotProduct]
  have hkJ : k ⬝ᵥ J = 0 := by
    rw [hdot, ha, hc]; field_simp; rw [hΔd]; ring
  have hkh : k ⬝ᵥ h = 0 := by
    rw [hdot, ha, hc]; field_simp; rw [hΔd]; ring
  have hkle : ‖k‖ ≤ 1 + 2 * B ^ 2 / r := by
    refine (vLe_iff (by linarith)).1 fun d => ?_
    by_cases h0 : d = 0
    · subst h0; rw [hk0, abs_one]; linarith
    · by_cases h1 : d = i
      · subst h1
        have : k d = a := by simp [hk, h0, hij]
        rw [this]; linarith
      · by_cases h2 : d = j
        · subst h2
          have : k d = c := by simp [hk, h0, h1]
          rw [this]; linarith
        · have : k d = 0 := by simp [hk, h0, h1, h2]
          rw [this, abs_zero]; linarith
  have hk1 : 1 ≤ ‖k‖ := by
    have := norm_le_pi_norm k 0
    rwa [hk0, norm_one] at this
  have hkp : 0 < ‖k‖ := by linarith
  refine ⟨‖k‖⁻¹ • k, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hkp.ne']
  · rw [smul_dotProduct, hkJ, smul_zero]
  · rw [smul_dotProduct, hkh, smul_zero]
  · rw [Pi.smul_apply, hk0, smul_eq_mul, mul_one, abs_of_pos (inv_pos.2 hkp)]
    exact inv_anti₀ hkp hkle

/-- In null coordinates `∂_0` is null, so a vector that is not null has a spatial component with a lower bound. -/
theorem spatial_lower {M : ℝ} {g : Mat4} {v : Vec4} (hM : 1 ≤ M) (hg : NullG g) (hgM : MLe g M) (hv : VLe v M)
    (h : M⁻¹ ≤ |ip g v v|) : ∃ j : Fin 4, j ≠ 0 ∧ (32 * M ^ 3)⁻¹ ≤ |v j| := by
  by_contra hcon
  push Not at hcon
  have hM0 : 0 < M := by linarith
  set c := (32 * M ^ 3)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hg0 : g 0 0 = 0 := by simpa using hg 0
  have h1 : ∀ a b, |g a b * (v a * v b)| ≤ M * (M * c) := fun a b => by
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · subst ha; subst hb; rw [hg0, zero_mul, abs_zero]; positivity
      · exact D1_mul (hgM a b) (D1_mul (hv a) (hcon b hb).le)
    · rw [mul_comm (v a)]
      exact D1_mul (hgM a b) (D1_mul (hv b) (hcon a ha).le)
  have h2 : |ip g v v| ≤ 4 * (4 * (M * (M * c))) := by
    rw [ip_eq_sum]; exact D1_sum4 fun a => D1_sum4 fun b => h1 a b
  have h3 : 4 * (4 * (M * (M * c))) = M⁻¹ / 2 := by rw [hc]; field_simp; norm_num
  have h4 : 0 < M⁻¹ := inv_pos.2 hM0
  linarith

/-- On the support of `F` the bound `a ≤ G` holds if it holds where `F ≠ 0`. -/
theorem tsupport_ge {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) {F G : Pt 4 → ℝ} (hG : ContinuousOn G Ω) {a : ℝ}
    (h : ∀ y ∈ Ω, F y ≠ 0 → a ≤ G y) {x : Pt 4} (hx : x ∈ tsupport F) (hxΩ : x ∈ Ω) : a ≤ G x := by
  by_contra hcon
  rw [not_le] at hcon
  have h1 : ∀ᶠ y in nhds x, G y < a := (hG.continuousAt (hΩ.mem_nhds hxΩ)).eventually (gt_mem_nhds hcon)
  have h2 : F =ᶠ[nhds x] 0 := by
    filter_upwards [h1, hΩ.mem_nhds hxΩ] with y hy hyΩ
    by_contra h3
    exact absurd (h y hyΩ h3) (not_le.2 hy)
  exact notMem_tsupport_iff_eventuallyEq.2 h2 hx

/-- The tensor of a step may be replaced by a near one. -/
theorem err_swap {g g₁ : Pt 4 → Mat4} {J J₁ : Pt 4 → Vec4} {x : Pt 4} {b e a : ℝ} {R R' : Mat4}
    (h : StepErr std g J g₁ J₁ b R x e) (h1 : MLe (b • (R' - R)) a) (h2 : |gtr (g x) R' - gtr (g x) R| ≤ a) :
    StepErr std g J g₁ J₁ b R' x (e + a) := by
  have ha : 0 ≤ a := (abs_nonneg _).trans h2
  refine ⟨fun i j => ?_, ?_, h.trace.trans (by linarith)⟩
  · have h3 := h.tensor i j
    have h4 := h1 i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h3 h4 ⊢
    rw [abs_le] at *
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  · have h3 := h.norm
    rw [abs_le] at *
    constructor <;> linarith [h3.1, h3.2, h2.1, h2.2]

/-- The change of `h` into `h' = h + δ e_i`: products and the tensor. -/
theorem shift_bounds {A δ : ℝ} {g : Mat4} {h : Vec4} {i : Fin 4} (hA : 1 ≤ A) (hg : MLe g A) (hh : VLe h A)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    VLe (h + δ • Pi.single i 1) (2 * A) ∧
    |ip g (h + δ • Pi.single i 1) (h + δ • Pi.single i 1) - ip g h h| ≤ 48 * A ^ 2 * δ ∧
    MLe (dyad h - dyad (h + δ • Pi.single i 1)) (3 * A * δ) := by
  set u : Vec4 := δ • Pi.single i 1 with hu
  have hu1 : VLe u δ := fun a => by
    have := (p4_single_le i).smul δ a
    rwa [mul_one, abs_of_nonneg hδ] at this
  have hA0 : 0 < A := by linarith
  have h1 : δ * δ ≤ A * δ := mul_le_mul_of_nonneg_right (by linarith) hδ
  refine ⟨(hh.add hu1).mono (by linarith), ?_, fun a b => ?_⟩
  · have h2 : ip g (h + u) (h + u) - ip g h h = ip g h u + (ip g u h + ip g u u) := by
      simp only [ip_add_left, ip_add_right]; ring
    rw [h2]
    have h3 := hg.ip hh hu1
    have h4 := hg.ip hu1 hh
    have h5 := hg.ip hu1 hu1
    have h6 : A * (δ * δ) ≤ A * (A * δ) := mul_le_mul_of_nonneg_left h1 hA0.le
    refine (abs_add_le _ _).trans ((add_le_add h3 ((abs_add_le _ _).trans (add_le_add h4 h5))).trans ?_)
    linarith
  · have h2 : (dyad h - dyad (h + u)) a b = -(h a * u b + (u a * h b + u a * u b)) := by
      simp only [Matrix.sub_apply, dyad_apply, Pi.add_apply]; ring
    rw [h2, abs_neg]
    refine (abs_add_le _ _).trans ((add_le_add (D1_mul (hh a) (hu1 b)) ((abs_add_le _ _).trans
      (add_le_add (D1_mul (hu1 a) (hh b)) (D1_mul (hu1 a) (hu1 b))))).trans ?_)
    linarith

/-- The shifted vector is admissible, with the bound `2A`. -/
theorem shift_adm {A δ b c : ℝ} {g : Mat4} {J h : Vec4} {i : Fin 4} (hA : 1 ≤ A) (H : Adm A g J h b c)
    (hδ : 0 ≤ δ) (hδ1 : 1536 * A ^ 7 * δ ≤ 1) : Adm (2 * A) g J (h + δ • Pi.single i 1) b c := by
  have hA0 : 0 < A := by linarith
  have hp : ∀ k, 1 ≤ A ^ k := fun k => one_le_pow₀ hA
  have h0 : δ ≤ 1 := by nlinarith [hp 7]
  obtain ⟨h1, h2, -⟩ := shift_bounds (i := i) hA H.g_le H.f_le hδ h0
  have hinv : (2 * A)⁻¹ = A⁻¹ / 2 := by field_simp
  have hinv0 : 0 < A⁻¹ := inv_pos.2 hA0
  -- `768 A⁶ δ ≤ 1/(2A)`
  have h3 : 768 * A ^ 6 * δ ≤ A⁻¹ / 2 := by
    rw [← hinv, ← one_div, le_div_iff₀ (by positivity)]
    calc 768 * A ^ 6 * δ * (2 * A) = 1536 * A ^ 7 * δ := by ring
      _ ≤ 1 := hδ1
  have h4 : 48 * A ^ 2 * δ ≤ 768 * A ^ 6 * δ := by
    have : A ^ 2 ≤ A ^ 6 := pow_le_pow_right₀ hA (by norm_num)
    exact mul_le_mul_of_nonneg_right (by nlinarith [hp 6]) hδ
  have hc := F3b_amp_le H hA
  have h2' := abs_le.1 h2
  refine ⟨H.lor, H.g_le.mono (by linarith), H.inv_le.mono (by linarith), H.J_le.mono (by linarith), h1, ?_, ?_,
    H.b_le.trans (by linarith), H.c_nonneg, ?_⟩
  · have := H.f_sp; rw [hinv]; linarith [h2'.1]
  · have := H.b_ge; rw [hinv]; linarith
  · have h5 := H.room
    have h6 : c * (ip g (h + δ • Pi.single i 1) (h + δ • Pi.single i 1) - ip g h h) ≤ 16 * A ^ 4 * (48 * A ^ 2 * δ) :=
      (mul_le_mul_of_nonneg_left h2'.2 H.c_nonneg).trans (mul_le_mul_of_nonneg_right hc (by positivity))
    have h7 : 16 * A ^ 4 * (48 * A ^ 2 * δ) = 768 * A ^ 6 * δ := by ring
    rw [hinv]
    linarith

/-- **The nearly dependent case.** If all minors with the index `j` are small and `h_j` is not, then `h + δ e_i` has
the property `Trans`. -/
theorem trans_shift {A δ c₀ r : ℝ} {g : Mat4} {J h : Vec4} {b c : ℝ} {i j : Fin 4} (hA : 1 ≤ A) (H : Adm A g J h b c)
    (hn : NullG g) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) (hc₀ : c₀ = (32 * A ^ 3)⁻¹) (hhj : c₀ ≤ |h j|)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : r ≤ δ * (c₀ ^ 2 / (2 * A)) / 2)
    (hmin : ∀ l : Fin 4, l ≠ 0 → |J j * h l - J l * h j| ≤ r) :
    Trans (1 + 2 * (2 * A) ^ 2 / (δ * (c₀ ^ 2 / (2 * A)) / 2)) J (h + δ • Pi.single i 1) := by
  have hA0 : 0 < A := by linarith
  have hc₀0 : 0 < c₀ := by rw [hc₀]; positivity
  have hff : 0 ≤ ip g h h := (inv_pos.2 hA0).le.trans H.f_sp
  have hJJ : A⁻¹ ≤ |ip g J J| := by
    have h1 := H.room
    have h2 := mul_nonneg H.c_nonneg hff
    exact le_trans (by linarith) (neg_le_abs _)
  obtain ⟨l, hl, hJl⟩ := spatial_lower hA hn H.g_le H.J_le hJJ
  rw [← hc₀] at hJl
  set c₁ := c₀ ^ 2 / (2 * A) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hc₁' : 2 * A * c₁ = c₀ ^ 2 := by rw [hc₁]; field_simp
  -- `|J_j| ≥ c₁`
  have hJj : c₁ ≤ |J j| := by
    have h1 := hmin l hl
    have h2 : |J l * h j| ≤ |J j * h l| + |J j * h l - J l * h j| := by
      have := abs_sub_abs_le_abs_sub (J l * h j) (J j * h l)
      rw [abs_sub_comm] at this
      linarith
    rw [abs_mul, abs_mul] at h2
    have h3 : c₀ ^ 2 ≤ |J l| * |h j| := by rw [sq]; exact mul_le_mul hJl hhj hc₀0.le (abs_nonneg _)
    have h4 : |J j| * |h l| ≤ |J j| * A := mul_le_mul_of_nonneg_left (H.f_le l) (abs_nonneg _)
    have h5 : δ * c₁ / 2 ≤ A * c₁ := by nlinarith
    by_contra hcon
    rw [not_le] at hcon
    have h6 : |J j| * A < c₁ * A := mul_lt_mul_of_pos_right hcon hA0
    linarith
  refine trans_of_minor (i := j) (j := i) hj hi hij.symm (H.J_le.mono (by linarith))
    (shift_bounds hA H.g_le H.f_le hδ.le hδ1).1 (by positivity) ?_
  have h1 : J j * (h + δ • Pi.single i 1 : Vec4) i - J i * (h + δ • Pi.single i 1 : Vec4) j
      = δ * J j + (J j * h i - J i * h j) := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, smul_eq_mul, mul_one,
      mul_zero, add_zero]
    ring
  rw [h1]
  have h2 := hmin i hi
  have h3 : δ * c₁ ≤ |δ * J j| := by rw [abs_mul, abs_of_pos hδ]; exact mul_le_mul_of_nonneg_left hJj hδ.le
  have h4 := abs_sub_abs_le_abs_sub (δ * J j) (-(J j * h i - J i * h j))
  rw [sub_neg_eq_add, abs_neg] at h4
  linarith

/-- The error of the replacement of `h + δ e_i` by `h`. -/
theorem swap_shift {A δ e b c : ℝ} {g g₁ : Pt 4 → Mat4} {J J₁ : Pt 4 → Vec4} {x : Pt 4} {h : Vec4} {i : Fin 4}
    (hA : 1 ≤ A) (H : Adm A (g x) (J x) h b c) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h1 : StepErr std g J g₁ J₁ b (c • dyad (h + δ • Pi.single i 1)) x e) :
    StepErr std g J g₁ J₁ b (c • dyad h) x (e + 768 * A ^ 6 * δ) := by
  have hA0 : 0 < A := by linarith
  obtain ⟨-, s2, s3⟩ := shift_bounds (i := i) hA H.g_le H.f_le hδ hδ1
  set h' : Vec4 := h + δ • Pi.single i 1 with hh'
  have h0 : 0 ≤ A ^ 6 * δ := by positivity
  have h2 : |c| ≤ 16 * A ^ 4 := by rw [abs_of_nonneg H.c_nonneg]; exact F3b_amp_le H hA
  have h3 : |b| ≤ A := by rw [abs_of_nonneg ((inv_pos.2 hA0).le.trans H.b_ge)]; exact H.b_le
  refine err_swap h1 (fun a d => ?_) ?_
  · have h4 : (b • (c • dyad h - c • dyad h')) a d = b * (c * (dyad h - dyad h') a d) := by
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
    rw [h4]
    refine (D1_mul h3 (D1_mul h2 (s3 a d))).trans ?_
    linarith
  · have h4 : gtr (g x) (c • dyad h) - gtr (g x) (c • dyad h') = c * -(ip (g x) h' h' - ip (g x) h h) := by
      rw [gtr_smul, gtr_smul, gtr_dyad, gtr_dyad]; ring
    rw [h4]
    have h5 : |-(ip (g x) h' h' - ip (g x) h h)| ≤ 48 * A ^ 2 * δ := by rw [abs_neg]; exact s2
    exact (D1_mul h2 h5).trans (le_of_eq (by ring))

/-- The minors after a step with the vector `h`. -/
theorem minor_after {M K E : ℝ} {J J₁ h : Vec4} {j l : Fin 4} (hM : 1 ≤ M) (hh : VLe h M)
    (hd : ∀ v, VLe v 1 → |v ⬝ᵥ J₁| ≤ K * (|v ⬝ᵥ J| + |v ⬝ᵥ h|) + E) (hlj : l ≠ j) :
    |J₁ j * h l - J₁ l * h j| ≤ K * |J j * h l - J l * h j| + M * E := by
  have hM0 : 0 < M := by linarith
  set v : Vec4 := M⁻¹ • (h l • Pi.single j 1 - h j • Pi.single l 1) with hv
  have hvdot : ∀ w : Vec4, v ⬝ᵥ w = M⁻¹ * (w j * h l - w l * h j) := fun w => by
    simp only [hv, smul_dotProduct, sub_dotProduct, single_dotProduct, one_mul, smul_eq_mul]; ring
  have hMh : ∀ a, |M⁻¹ * h a| ≤ 1 := fun a => by
    rw [abs_mul, abs_of_pos (inv_pos.2 hM0), inv_mul_le_iff₀ hM0, mul_one]; exact hh a
  have hv1 : VLe v 1 := fun a => by
    by_cases h1 : a = j
    · subst h1
      have : v a = M⁻¹ * h l := by simp [hv, Ne.symm hlj]
      rw [this]; exact hMh l
    · by_cases h2 : a = l
      · subst h2
        have : v a = -(M⁻¹ * h j) := by simp [hv, h1]
        rw [this, abs_neg]; exact hMh j
      · have : v a = 0 := by simp [hv, h1, h2]
        rw [this, abs_zero]; exact zero_le_one
  have h1 := hd v hv1
  have h2 : h j * h l - h l * h j = 0 := by ring
  rw [hvdot, hvdot, hvdot, h2, mul_zero, abs_zero, add_zero, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hM0)] at h1
  have h4 := mul_le_mul_of_nonneg_left h1 hM0.le
  have h5 : M * (M⁻¹ * |J₁ j * h l - J₁ l * h j|) = |J₁ j * h l - J₁ l * h j| := by field_simp
  have h6 : M * (K * (M⁻¹ * |J j * h l - J l * h j|) + E) = K * |J j * h l - J l * h j| + M * E := by field_simp
  rwa [h5, h6] at h4

/-- **The division of the coefficient**: large minors on the support of `C₁`, small ones on the support of `C₂`. -/
theorem exists_split {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) {J : Pt 4 → Vec4} (hJ : ContDiffOn ℝ ∞ J Ω) {C : Pt 4 → ℝ}
    (hC : ContDiffOn ℝ ∞ C Ω) (hSΩ : tsupport C ⊆ Ω) (h : Vec4) {j : Fin 4} (hj : j ≠ 0) {M r : ℝ} (hr0 : 0 < r)
    (hJM : ∀ x ∈ tsupport C, VLe (J x) M) (hhM : ∀ x ∈ tsupport C, VLe h M) (hC0 : ∀ x ∈ tsupport C, 0 ≤ C x) :
    ∃ C₁ C₂ : Pt 4 → ℝ, ContDiffOn ℝ ∞ C₁ Ω ∧ ContDiffOn ℝ ∞ C₂ Ω ∧ tsupport C₁ ⊆ tsupport C ∧
      tsupport C₂ ⊆ tsupport C ∧ (∀ x ∈ tsupport C, 0 ≤ C₁ x ∧ 0 ≤ C₂ x) ∧ (∀ x, C₁ x + C₂ x = C x) ∧
      (∀ x ∈ tsupport C₁, Trans (1 + 2 * M ^ 2 / (r / 3)) (J x) h) ∧
      ∀ x ∈ tsupport C₂, ∀ l : Fin 4, l ≠ 0 → |J x j * h l - J x l * h j| ≤ r := by
  set q : Pt 4 → ℝ := fun x => ∑ l : Fin 3, (J x j * h l.succ - J x l.succ * h j) ^ 2 with hq
  have hqs : ContDiffOn ℝ ∞ q Ω := ContDiffOn.sum fun l _ =>
    (((contDiffOn_coord hJ j).mul contDiffOn_const).sub ((contDiffOn_coord hJ l.succ).mul contDiffOn_const)).pow 2
  set φ : Pt 4 → ℝ := fun x => Real.smoothTransition (2 * q x / r ^ 2 - 1) with hφ
  have hφs : ContDiffOn ℝ ∞ φ Ω := Real.smoothTransition.contDiff.comp_contDiffOn
    (((contDiffOn_const.mul hqs).div_const _).sub contDiffOn_const)
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => Real.smoothTransition.nonneg _
  have hφ1 : ∀ x, φ x ≤ 1 := fun x => Real.smoothTransition.le_one _
  have hs1 : tsupport (fun x => φ x * C x) ⊆ tsupport C := tsupport_mul_subset_right
  have hs2 : tsupport (fun x => (1 - φ x) * C x) ⊆ tsupport C := tsupport_mul_subset_right
  have hr2 : 0 < r ^ 2 := by positivity
  refine ⟨fun x => φ x * C x, fun x => (1 - φ x) * C x, hφs.mul hC, (contDiffOn_const.sub hφs).mul hC, hs1, hs2,
    fun x hx => ⟨mul_nonneg (hφ0 x) (hC0 x hx), mul_nonneg (sub_nonneg.2 (hφ1 x)) (hC0 x hx)⟩, fun x => by ring,
    fun x hx => ?_, fun x hx l hl0 => ?_⟩
  · have h1 : r ^ 2 / 2 ≤ q x := by
      refine tsupport_ge hΩ hqs.continuousOn (fun y _ hne => ?_) hx (hSΩ (hs1 hx))
      by_contra hcon
      rw [not_le] at hcon
      refine hne ?_
      have h2 : φ y = 0 := Real.smoothTransition.zero_of_nonpos (by
        rw [sub_nonpos, div_le_one hr2]; linarith)
      simp only [h2, zero_mul]
    obtain ⟨l, h2⟩ : ∃ l : Fin 3, (r / 3) ^ 2 ≤ (J x j * h l.succ - J x l.succ * h j) ^ 2 := by
      by_contra hcon
      push Not at hcon
      have h3 := hcon 0
      have h4 := hcon 1
      have h5 := hcon 2
      have h6 : q x = _ := Fin.sum_univ_three _
      rw [h6] at h1
      nlinarith
    have h3 := sq_le_sq.1 h2
    rw [abs_of_pos (show 0 < r / 3 by positivity)] at h3
    refine trans_of_minor (i := j) (j := l.succ) hj (Fin.succ_ne_zero l) (fun h4 => ?_) (hJM x (hs1 hx))
      (hhM x (hs1 hx)) (by positivity) h3
    rw [← h4, sub_self, abs_zero] at h3
    linarith
  · have h1 : -r ^ 2 ≤ -q x := by
      refine tsupport_ge hΩ hqs.continuousOn.neg (fun y _ hne => ?_) hx (hSΩ (hs2 hx))
      by_contra hcon
      rw [not_le] at hcon
      have hcon' : r ^ 2 < q y := neg_lt_neg_iff.1 hcon
      refine hne ?_
      have h2 : φ y = 1 := Real.smoothTransition.one_of_one_le (by
        rw [le_sub_iff_add_le, le_div_iff₀ hr2]; linarith)
      simp only [h2, sub_self, zero_mul]
    obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.2 hl0
    refine abs_le_of_sq_le_sq ?_ hr0.le
    have h2 : (J x j * h l'.succ - J x l'.succ * h j) ^ 2 ≤ q x :=
      Finset.single_le_sum (f := fun l : Fin 3 => (J x j * h l.succ - J x l.succ * h j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ l')
    linarith

/-- `TermFar` with a bound of the new current that depends on `M` only (needed for `TermsExactB`). -/
def TermFarB : Prop := ∃ Kf : ℝ → ℝ, ∀ (M b : ℝ) (Ω : Set (Pt 4)) (g : Pt 4 → Mat4) (J : Pt 4 → Vec4) (h : Vec4)
    (β C : Pt 4 → ℝ), 1 ≤ M → IsOpen Ω → Fwd Ω b → ContDiffOn ℝ ∞ g Ω → ContDiffOn ℝ ∞ J Ω →
    ContDiffOn ℝ ∞ β Ω → ContDiffOn ℝ ∞ C Ω → (∀ x ∈ Ω, IsLorentzian (g x) ∧ NullG (g x)) →
    IsCompact (tsupport C) → tsupport C ⊆ Ω → (∀ x ∈ tsupport C, x 0 < b) →
    (∀ x ∈ tsupport C, Adm M (g x) (J x) h (β x) (C x)) →
    ∀ e : ℝ, 0 < e → ∃ (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4), XMove Ω (tsupport C) b e g J g' J' ∧
      ∀ x ∈ tsupport C, StepErr std g J g' J' (β x) (C x • dyad h) x e ∧ VLe (J' x) (Kf M)

/-- **P4b. One far term.** Order of the choices: `δ`, then `r`, then the accuracies `e₁`, `e₂` of the two parts. -/
theorem termFarB (hT : TermExactT) : TermFarB := by
  obtain ⟨K, H, hK, -, hT⟩ := hT
  refine ⟨fun M => 2 * K (2 * gam (2 * K M * M + M + 1)) * (2 * gam (2 * K M * M + M + 1)) + 1
    + gam (2 * K M * M + M + 1), ?_⟩
  intro M b Ω g J h β C hM hΩ hF hg hJ hβ hC hl hS hSΩ hSb hA e he
  rcases (tsupport C).eq_empty_or_nonempty with hE | ⟨x₀, hx₀⟩
  · refine ⟨g, J, XMove.refl he.le hg hJ hl, fun x hx => ?_⟩
    rw [hE] at hx; exact absurd hx (Set.notMem_empty x)
  have hM0 : 0 < M := by linarith
  have hKM : 1 ≤ K M := hK.2 M
  have hKM0 : 0 < K M := by linarith
  have hKMM : 0 ≤ K M * M := by positivity
  set M' := 2 * K M * M + M + 1 with hM'
  have hM'1 : 1 ≤ M' := by linarith
  set A := gam M' with hAdef
  have hA1 : 1 ≤ A := one_le_gam _
  have hA0 : 0 < A := by linarith
  have hM'A : M' ≤ A := le_gam _
  have hMA : M ≤ A := by linarith
  have hC0 : ∀ x ∈ tsupport C, 0 ≤ C x := fun x hx => (hA x hx).c_nonneg
  -- the two indices
  set c₀ := (32 * A ^ 3)⁻¹ with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  obtain ⟨j, hj, hhj⟩ : ∃ j : Fin 4, j ≠ 0 ∧ c₀ ≤ |h j| := by
    have h1 := hA x₀ hx₀
    obtain ⟨j, hj, h2⟩ := spatial_lower hM (hl x₀ (hSΩ hx₀)).2 h1.g_le h1.f_le (h1.f_sp.trans (le_abs_self _))
    exact ⟨j, hj, (inv_anti₀ (by positivity) (by gcongr)).trans h2⟩
  obtain ⟨i, hi, hij⟩ : ∃ i : Fin 4, i ≠ 0 ∧ i ≠ j := by
    by_cases h1 : j = 1
    · exact ⟨2, by decide, by rw [h1]; decide⟩
    · exact ⟨1, by decide, fun h => h1 h.symm⟩
  -- the numbers
  set e' := min e 1 with he'
  have he'0 : 0 < e' := lt_min he one_pos
  have he'e : e' ≤ e := min_le_left _ _
  have he'1 : e' ≤ 1 := min_le_right _ _
  set δ := e' / (10000 * A ^ 7) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδe : 10000 * A ^ 7 * δ = e' := by rw [hδ]; field_simp
  have hδ2 : 1536 * A ^ 7 * δ ≤ 1 := by
    have : 0 ≤ A ^ 7 * δ := by positivity
    linarith
  have hδ3 : 768 * A ^ 6 * δ ≤ e' / 4 := by
    have h1 : A ^ 6 * δ ≤ A ^ 7 * δ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA1 (by norm_num)) hδ0.le
    have : 0 ≤ A ^ 7 * δ := by positivity
    linarith
  have hδ1 : δ ≤ 1 := by
    have h1 : 1 * δ ≤ A ^ 7 * δ := mul_le_mul_of_nonneg_right (one_le_pow₀ hA1) hδ0.le
    linarith
  set c₁ := c₀ ^ 2 / (2 * A) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hδc : 0 < δ * c₁ := by positivity
  set r := δ * c₁ / (4 * K M) with hr
  have hr0 : 0 < r := by positivity
  have hKr : K M * r = δ * c₁ / 4 := by rw [hr]; field_simp
  set Q := 1 + 16 * M ^ 2 + 256 * M ^ 6 with hQ
  have hQ0 : 0 < Q := by positivity
  set e₁ := min (δ * c₁ / (4 * M)) (e' / (4 * Q * A)) with he₁
  have he₁0 : 0 < e₁ := lt_min (by positivity) (by positivity)
  have he₁a : M * e₁ ≤ δ * c₁ / 4 := by
    calc M * e₁ ≤ M * (δ * c₁ / (4 * M)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hM0.le
      _ = δ * c₁ / 4 := by field_simp
  have he₁b : Q * e₁ * A ≤ e' / 4 := by
    calc Q * e₁ * A ≤ Q * (e' / (4 * Q * A)) * A :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hQ0.le) hA0.le
      _ = e' / 4 := by field_simp
  have he₁c : Q * e₁ ≤ e' / 4 := (le_mul_of_one_le_right (by positivity) hA1).trans he₁b
  have p1 : 0 ≤ 16 * M ^ 2 * e₁ := by positivity
  have p2 : 0 ≤ 256 * M ^ 6 * e₁ := by positivity
  have hQe : Q * e₁ = e₁ + 16 * M ^ 2 * e₁ + 256 * M ^ 6 * e₁ := by rw [hQ]; ring
  set e₂ := e' / (4 * (1 + 16 * A ^ 2)) with he₂
  have he₂0 : 0 < e₂ := by positivity
  have he₂a : (1 + 16 * A ^ 2) * e₂ = e' / 4 := by rw [he₂]; field_simp
  have p3 : 0 ≤ 16 * A ^ 2 * e₂ := by positivity
  have hsm : ∀ y, y ≤ Q * e₁ → y ≤ A⁻¹ := fun y hy => by
    refine hy.trans ?_
    rw [← one_div, le_div_iff₀ hA0]; linarith
  -- the division of `C`
  obtain ⟨C₁, C₂, hC₁s, hC₂s, hs1, hs2, hC₁₂0, hC₁₂, ht1, ht2⟩ := exists_split hΩ hJ hC hSΩ h hj (M := M) hr0
    (fun x hx => (hA x hx).J_le) (fun x hx => (hA x hx).f_le) hC0
  have hC₁0 : ∀ x ∈ tsupport C, 0 ≤ C₁ x := fun x hx => (hC₁₂0 x hx).1
  have hC₂0 : ∀ x ∈ tsupport C, 0 ≤ C₂ x := fun x hx => (hC₁₂0 x hx).2
  have hC₁1 : ∀ x ∈ tsupport C, C₁ x ≤ C x := fun x hx => by linarith [hC₁₂ x, hC₂0 x hx]
  have hC₂1 : ∀ x ∈ tsupport C, C₂ x ≤ C x := fun x hx => by linarith [hC₁₂ x, hC₁0 x hx]
  -- the first part
  obtain ⟨g₁, J₁, hm₁, hst₁⟩ := hT M (1 + 2 * M ^ 2 / (r / 3)) b Ω g J (fun _ => h) β C₁ hM
    (by have : 0 ≤ 2 * M ^ 2 / (r / 3) := by positivity
        linarith) hΩ hF hg hJ contDiffOn_const hβ hC₁s hl
    (hS.of_isClosed_subset (isClosed_tsupport _) hs1) (hs1.trans hSΩ) (fun x hx => hSb x (hs1 hx))
    (fun x hx => ⟨(hA x (hs1 hx)).of_le hM (hC₁0 x (hs1 hx)) (hC₁1 x (hs1 hx)), ht1 x hx⟩) e₁ he₁0
  have hall₁ : ∀ x ∈ tsupport C, StepErr std g J g₁ J₁ (β x) (C₁ x • dyad h) x ((1 + 16 * M ^ 2) * e₁) ∧
      ∀ v, VLe v 1 → |v ⬝ᵥ J₁ x| ≤ K M * (|v ⬝ᵥ J x| + |v ⬝ᵥ h|) + e₁ := fun x hx => by
    by_cases hx1 : x ∈ tsupport C₁
    · obtain ⟨h1, -, h3⟩ := hst₁ x hx1
      exact ⟨p4_err_mono h1 (by linarith), h3⟩
    · obtain ⟨-, h2, h3, -⟩ := hm₁.quiet_step (hSΩ hx) (hSb x hx) hx1 (hA x hx).J_le (β x)
      have h4 : C₁ x = 0 := image_eq_zero_of_notMem_tsupport hx1
      refine ⟨by rw [h4, zero_smul]; exact h3, fun v _ => ?_⟩
      rw [h2]
      have h5 : 0 ≤ |v ⬝ᵥ J x| := abs_nonneg _
      have h6 : 0 ≤ |v ⬝ᵥ h| := abs_nonneg _
      have h7 : |v ⬝ᵥ J x| + |v ⬝ᵥ h| ≤ K M * (|v ⬝ᵥ J x| + |v ⬝ᵥ h|) := le_mul_of_one_le_left (by linarith) hKM
      linarith
  have hA₁ : ∀ x ∈ tsupport C, Adm A (g₁ x) (J₁ x) h (β x) (C₂ x) := fun x hx => by
    obtain ⟨h1, h2⟩ := hall₁ x hx
    have hx' := hA x hx
    rw [show C₂ x = C x - C₁ x by linarith [hC₁₂ x]]
    refine adm_after hM'1 (hx'.mono hM (by linarith)) (hC₁0 x hx) (hC₁1 x hx) (hm₁.lorentz x (hSΩ hx)).1
      ((hm₁.close x (hSΩ hx) (hSb x hx)).1.mono (hsm _ (by linarith)))
      ((p4_dual_bound hKM0.le hx'.J_le hx'.f_le h2).mono (by linarith)) ?_
    have h3 := h1.norm
    rw [gtr_smul, gtr_dyad] at h3
    exact h3.trans (hsm _ (by linarith))
  have ht3 : ∀ x ∈ tsupport C₂, ∀ l : Fin 4, l ≠ 0 → |J₁ x j * h l - J₁ x l * h j| ≤ δ * c₁ / 2 := fun x hx l hl0 => by
    by_cases hlj : l = j
    · subst hlj; rw [sub_self, abs_zero]; positivity
    have h1 := minor_after hM (hA x (hs2 hx)).f_le (hall₁ x (hs2 hx)).2 hlj
    have h2 := mul_le_mul_of_nonneg_left (ht2 x hx l hl0) hKM0.le
    linarith
  -- the second part
  set h' : Vec4 := h + δ • Pi.single i 1 with hh'
  obtain ⟨g₂, J₂, hm₂, hst₂⟩ := hT (2 * A) (1 + 2 * (2 * A) ^ 2 / (δ * c₁ / 2)) b Ω g₁ J₁ (fun _ => h') β C₂
    (by linarith) (by have : 0 ≤ 2 * (2 * A) ^ 2 / (δ * c₁ / 2) := by positivity
                      linarith) hΩ hF hm₁.smooth_g hm₁.smooth_J contDiffOn_const hβ hC₂s hm₁.lorentz
    (hS.of_isClosed_subset (isClosed_tsupport _) hs2) (hs2.trans hSΩ) (fun x hx => hSb x (hs2 hx))
    (fun x hx => ⟨shift_adm hA1 (hA₁ x (hs2 hx)) hδ0.le hδ2,
      trans_shift hA1 (hA₁ x (hs2 hx)) (hm₁.lorentz x (hSΩ (hs2 hx))).2 hi hj hij hc₀ hhj hδ0 hδ1 le_rfl (ht3 x hx)⟩)
    e₂ he₂0
  refine ⟨g₂, J₂, (hm₁.trans hm₂).mono (Set.union_subset hs1 hs2) (by linarith), fun x hx => ?_⟩
  have hx' := hA x hx
  have hx1 := hA₁ x hx
  have hK2 : 0 ≤ K (2 * A) := by linarith [hK.2 (2 * A)]
  have hcur : VLe (J₂ x) (2 * K (2 * A) * (2 * A) + 1 + A) := by
    by_cases hx2 : x ∈ tsupport C₂
    · exact (p4_dual_bound hK2 (hx1.J_le.mono (by linarith)) (shift_bounds hA1 hx1.g_le hx1.f_le hδ0.le hδ1).1
        (hst₂ x hx2).2.2).mono (by linarith)
    · rw [hm₂.off_J x hx2]
      have : 0 ≤ 2 * K (2 * A) * (2 * A) := by positivity
      exact hx1.J_le.mono (by linarith)
  refine ⟨?_, hcur⟩
  have herr₂ : StepErr std g₁ J₁ g₂ J₂ (β x) (C₂ x • dyad h) x ((1 + 16 * A ^ 2) * e₂ + 768 * A ^ 6 * δ) := by
    have h0 : 0 ≤ A ^ 6 * δ := by positivity
    by_cases hx2 : x ∈ tsupport C₂
    · exact p4_err_mono (swap_shift hA1 hx1 hδ0.le hδ1 (hst₂ x hx2).1) (by linarith)
    · have h1 : C₂ x = 0 := image_eq_zero_of_notMem_tsupport hx2
      obtain ⟨-, -, h3, -⟩ := hm₂.quiet_step (hSΩ hx) (hSb x hx) hx2 hx1.J_le (β x)
      rw [h1, zero_smul]
      exact p4_err_mono h3 (by linarith)
  have h1 := (hall₁ x hx).1.trans std herr₂ (F3b_trace hx'.f_le (hC₂0 x hx)
    ((hC₂1 x hx).trans (F3b_amp_le hx' hM)) (hm₁.close x (hSΩ hx) (hSb x hx)).1) p2
  have h2 : C₁ x • dyad h + C₂ x • dyad h = C x • dyad h := by
    rw [← add_smul, hC₁₂ x]
  rw [h2] at h1
  exact p4_err_mono h1 (by linarith)

/-- **P4b** as in `ExactStatement.lean`. -/
theorem termFar (hT : TermExactT) : TermFar := by
  obtain ⟨Kf, h⟩ := termFarB hT
  intro M b Ω g J v β C a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 e he
  obtain ⟨g', J', h1, h2⟩ := h M b Ω g J v β C a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 e he
  exact ⟨g', J', h1, fun x hx => (h2 x hx).1⟩

end Exact
end Flexibility
