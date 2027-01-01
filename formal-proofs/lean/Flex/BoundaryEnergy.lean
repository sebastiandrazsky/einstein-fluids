import Flex.BoundaryMollify

/-!
# Boundary step, part 4c: energy and momentum are conserved for metrics of class `C^{1,1}`

`∇_a T^{ab} = 0` in the sense of distributions, with `T^c_e = T^{cb} g_{be}`:
`∫ √|g| (T^c_e ∂_c φ + ½ T^{ab} ∂_e g_{ab} φ) = 0` for every test function `φ` on `M` and every `e`.

* `weakDivT_smooth`: smooth metrics (contracted Bianchi identity and integration by parts);
* `weakDivT_c11`: metrics of class `C^{1,1}` (smooth approximation and dominated convergence);
* `Filled.energy_conserved`, `Filled.einstein_ae`: the glued solution.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

variable {m : ℕ} (P : Fin 4 → Pt m)

/-- `√|g| (T^c_e ∂_c φ + ½ T^{ab} ∂_e g_{ab} φ)`. -/
def divTInt (g : Pt m → Mat4) (T : Pt m → Mat4) (φ : Pt m → ℝ) (e : Fin 4) (x : Pt m) : ℝ :=
  √|(g x).det| * (∑ c, (∑ b, T x c b * g x b e) * pd P c φ x
    + 1 / 2 * (∑ a, ∑ b, T x a b * pd P e (fun y => g y a b) x) * φ x)

/-- **`∇_a T^{ab} = 0` on `M` in the sense of distributions.** -/
def WeakDivT (M : Set (Pt m)) (g : Pt m → Mat4) (T : Pt m → Mat4) : Prop :=
  ∀ φ, IsTest M φ → ∀ e, Integrable (divTInt P g T φ e) ∧ ∫ x, divTInt P g T φ e x = 0

/-- Smooth metrics. -/
theorem weakDivT_smooth {U : Set (Pt m)} (hU : IsOpen U) {g : Pt m → Mat4} (hg : ContDiffOn ℝ ∞ g U)
    (hs : ∀ x ∈ U, (g x).IsSymm) (hd : ∀ x ∈ U, (g x).det ≠ 0) : WeakDivT P U g (energy P g) := by
  intro φ hφ e
  have hT := (contDiffOn_energy P hU hg hd).1
  -- the densities
  let F : Fin 4 → Pt m → ℝ := fun c y => √|(g y).det| * ∑ b, energy P g y c b * g y b e
  have hF : ∀ c, ContDiffOn ℝ ∞ (F c) U := fun c => by
    have h1 : ContDiffOn ℝ ∞ (fun y => (fun a => ∑ b, energy P g y a b * g y b e : Vec4)) U :=
      contDiffOn_pi.2 fun a => ContDiffOn.sum fun b _ => (contDiffOn_entry hT a b).mul (contDiffOn_entry hg b e)
    exact (contDiffOn_dens hg h1 hd c)
  let H : Pt m → ℝ := fun y => √|(g y).det| * (1 / 2 * ∑ a, ∑ b, energy P g y a b * pd P e (fun y => g y a b) y)
  have hdiv : ∀ x ∈ U, ∑ c, pd P c (F c) x = H x := fun x hx => by
    have h1 := Bianchi.einstein_divergence P hU hg hs hd hx e
    have h2 : ∀ c, pd P c (F c) x
        = (8 * Real.pi)⁻¹ * pd P c (fun y => √|(g y).det| * ∑ b, einstein P g y c b * g y b e) x := fun c => by
      have e1 : F c = fun y => (8 * Real.pi)⁻¹ * (√|(g y).det| * ∑ b, einstein P g y c b * g y b e) := by
        funext y
        simp only [F, energy, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        ring
      have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
      have e2 : (fun y => √|(g y).det| * ∑ b, einstein P g y c b * g y b e) = fun y => (8 * Real.pi) * F c y := by
        funext y; rw [e1]; field_simp
      have h3 : DifferentiableAt ℝ (fun y => √|(g y).det| * ∑ b, einstein P g y c b * g y b e) x := by
        rw [e2]
        exact (((hF c).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).const_mul _
      rw [e1, pd_const_mul P _ h3]
    simp only [h2, ← Finset.mul_sum]
    rw [h1]
    simp only [H, energy, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    ring
  have hHc : ContinuousOn H U := by
    have h1 : ContinuousOn (fun x => ∑ c, pd P c (F c) x) U :=
      continuousOn_finsetSum _ fun c _ => (contDiffOn_pd P hU (hF c) c).continuousOn
    exact h1.congr fun x hx => (hdiv x hx).symm
  have hsplit : ∀ x, divTInt P g (energy P g) φ e x = ∑ c, F c x * pd P c φ x + H x * φ x := fun x => by
    simp only [divTInt, F, H, mul_add, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have i1 : ∀ c, Integrable fun x => F c x * pd P c φ x := fun c => by
    obtain ⟨h1, h2, h3⟩ := I6a_test P hφ c
    exact I6a_int hU (hF c).continuousOn h1 h2 h3
  have i2 : Integrable fun x => H x * φ x := I6a_int hU hHc hφ.1.continuous hφ.2.1 hφ.2.2
  have i3 : ∀ c, Integrable fun x => pd P c (F c) x * φ x := fun c =>
    I6a_int hU (contDiffOn_pd P hU (hF c) c).continuousOn hφ.1.continuous hφ.2.1 hφ.2.2
  have hfun : divTInt P g (energy P g) φ e = fun x => ∑ c, F c x * pd P c φ x + H x * φ x := funext hsplit
  rw [hfun]
  refine ⟨(integrable_finsetSum _ fun c _ => i1 c).add i2, ?_⟩
  rw [integral_add (integrable_finsetSum _ fun c _ => i1 c) i2, integral_finsetSum _ fun c _ => i1 c]
  have h4 : ∀ c, ∫ x, F c x * pd P c φ x = -∫ x, pd P c (F c) x * φ x := fun c => by
    rw [integral_pd_mul_test P hU (hF c) hφ c, neg_neg]
  have h5 : ∫ x, H x * φ x = ∑ c, ∫ x, pd P c (F c) x * φ x := by
    rw [← integral_finsetSum _ fun c _ => i3 c]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show H x * φ x = ∑ c, pd P c (F c) x * φ x
    by_cases hx : x ∈ U
    · rw [← hdiv x hx, Finset.sum_mul]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h)]; simp
  simp only [h4, h5, Finset.sum_neg_distrib, neg_add_cancel]

/-! ## The integrand as a function of the 2-jet -/

/-- The coefficients of `∂_c φ`. -/
def jetA (e c : Fin 4) (z : Mat4 × Jet1 × Jet2) : ℝ := √|z.1.det| * ∑ b, jetT z.1 z.2.1 z.2.2 c b * z.1 b e
/-- The coefficient of `φ`. -/
def jetB (e : Fin 4) (z : Mat4 × Jet1 × Jet2) : ℝ :=
  √|z.1.det| * (1 / 2 * ∑ a, ∑ b, jetT z.1 z.2.1 z.2.2 a b * z.2.1 e a b)

lemma jetA_cont {z : Mat4 × Jet1 × Jet2} (hd : z.1.det ≠ 0) (e c : Fin 4) : ContinuousAt (jetA e c) z := by
  have h1 : ContinuousAt (fun z : Mat4 × Jet1 × Jet2 => √|z.1.det|) z :=
    ((continuous_id.matrix_det.comp continuous_fst).abs.sqrt).continuousAt
  exact h1.mul (B3_sum fun b => (B3_entry hd c b).mul (B3_g b e))

lemma jetB_cont {z : Mat4 × Jet1 × Jet2} (hd : z.1.det ≠ 0) (e : Fin 4) : ContinuousAt (jetB e) z := by
  have h1 : ContinuousAt (fun z : Mat4 × Jet1 × Jet2 => √|z.1.det|) z :=
    ((continuous_id.matrix_det.comp continuous_fst).abs.sqrt).continuousAt
  exact h1.mul (continuousAt_const.mul (B3_sum fun a => B3_sum fun b => (B3_entry hd a b).mul (B3_p e a b)))

lemma divTInt_eq_jet {g : Pt m → Mat4} {x : Pt m} (h : energy P g x = jetT (g x) (j1 P g x) (j2 P g x))
    (φ : Pt m → ℝ) (e : Fin 4) : divTInt P g (energy P g) φ e x
      = ∑ c, jetA e c (g x, j1 P g x, j2 P g x) * pd P c φ x + jetB e (g x, j1 P g x, j2 P g x) * φ x := by
  simp only [divTInt, jetA, jetB, h, mul_add, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rfl

/-- **Energy and momentum are conserved for metrics of class `C^{1,1}`**: `∇_a T^{ab} = 0` in the sense of distributions on
`M`, for the energy tensor `T = G[g]/8π` (defined almost everywhere). -/
theorem weakDivT_c11 {M : Set (Pt m)} (hM : IsOpen M) {g : Pt m → Mat4} (hg : ∀ a b, C11On (fun x => g x a b) M)
    (hs : ∀ x ∈ M, (g x).IsSymm) (hd : ∀ x ∈ M, (g x).det ≠ 0) : WeakDivT P M g (energy P g) := by
  intro φ hφ e
  obtain ⟨G, C, c1, c2, c3, c4, c5, c6⟩ := approx_metric P hM hφ.2.1 hφ.2.2 hg hs hd
  let z : ℕ → Pt m → Mat4 × Jet1 × Jet2 := fun n x => (G n x, j1 P (G n) x, j2 P (G n) x)
  -- the smooth case for `G n`
  have hsm : ∀ n, Integrable (divTInt P (G n) (energy P (G n)) φ e) ∧
      ∫ x, divTInt P (G n) (energy P (G n)) φ e x = 0 := fun n => by
    have hop : IsOpen {x | (G n x).det ≠ 0} := isOpen_ne_fun (continuous_id.matrix_det.comp (c1 n).continuous) continuous_const
    exact weakDivT_smooth P hop (c1 n).contDiffOn (fun x _ => c2 n x) (fun x hx => hx) φ
      ⟨hφ.1, hφ.2.1, fun x hx => c4 _ (c5 n x hx)⟩ e
  -- bounds
  have hbA : ∀ c, ∃ B : ℝ, ∀ z ∈ C, ‖jetA e c z‖ ≤ B := fun c =>
    c3.exists_bound_of_continuousOn fun z hz => (jetA_cont (c4 z hz) e c).continuousWithinAt
  choose BA hBA using hbA
  obtain ⟨BB, hBB⟩ := c3.exists_bound_of_continuousOn (f := jetB e) fun z hz => (jetB_cont (c4 z hz) e).continuousWithinAt
  have hoff : ∀ x, x ∉ tsupport φ → φ x = 0 ∧ ∀ c, pd P c φ x = 0 := fun x hx => by
    refine ⟨image_eq_zero_of_notMem_tsupport hx, fun c => ?_⟩
    rw [pd_congr P (notMem_tsupport_iff_eventuallyEq.1 hx)]
    exact pd_const P c 0 x
  have hzero : ∀ (g T : Pt m → Mat4) x, x ∉ tsupport φ → divTInt P g T φ e x = 0 := fun g T x hx => by
    obtain ⟨h1, h2⟩ := hoff x hx
    simp only [divTInt, h1, h2, mul_zero, Finset.sum_const_zero, add_zero]
  let bd : Pt m → ℝ := fun x => ∑ c, BA c * |pd P c φ x| + BB * |φ x|
  have hbd : Integrable bd := by
    refine (integrable_finsetSum _ fun c _ => ?_).add ?_
    · obtain ⟨h1, h2, h3⟩ := I6a_test P hφ c
      exact ((h1.integrable_of_hasCompactSupport h2).abs).const_mul _
    · exact ((hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1).abs).const_mul _
  have hjet : ∀ n, ∀ x ∈ tsupport φ, divTInt P (G n) (energy P (G n)) φ e x
      = ∑ c, jetA e c (z n x) * pd P c φ x + jetB e (z n x) * φ x := fun n x hx =>
    divTInt_eq_jet P (energy_eq_jet P ((c1 n).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (c4 _ (c5 n x hx))) φ e
  have hbound : ∀ n, ∀ᵐ x, ‖divTInt P (G n) (energy P (G n)) φ e x‖ ≤ bd x := fun n => Eventually.of_forall fun x => by
    by_cases hx : x ∈ tsupport φ
    · rw [hjet n x hx]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)) ?_)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hBA c _ (c5 n x hx)) (norm_nonneg _)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hBB _ (c5 n x hx)) (norm_nonneg _)
    · obtain ⟨h1, h2⟩ := hoff x hx
      rw [hzero _ _ x hx]
      simp only [bd, h1, h2, abs_zero, mul_zero, Finset.sum_const_zero, add_zero, norm_zero, le_refl]
  have hlim : ∀ᵐ x, Tendsto (fun n => divTInt P (G n) (energy P (G n)) φ e x) atTop
      (𝓝 (divTInt P g (energy P g) φ e x)) := by
    filter_upwards [c6] with x hx
    by_cases hxs : x ∈ tsupport φ
    · obtain ⟨h1, h2⟩ := hx hxs
      have hdx := hd x (hφ.2.2 hxs)
      rw [divTInt_eq_jet P h2]
      simp only [hjet _ x hxs]
      refine (tendsto_finsetSum _ fun c _ => ?_).add ?_
      · exact ((jetA_cont (z := (g x, j1 P g x, j2 P g x)) hdx e c).tendsto.comp h1).mul_const _
      · exact ((jetB_cont (z := (g x, j1 P g x, j2 P g x)) hdx e).tendsto.comp h1).mul_const _
    · rw [hzero _ _ x hxs]
      simp only [hzero _ _ x hxs]
      exact tendsto_const_nhds
  have hmeas : ∀ n, AEStronglyMeasurable (divTInt P (G n) (energy P (G n)) φ e) := fun n => (hsm n).1.aestronglyMeasurable
  have hm : AEStronglyMeasurable (divTInt P g (energy P g) φ e) := aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim
  refine ⟨hbd.mono' hm ?_, ?_⟩
  · filter_upwards [hlim, ae_all_iff.2 hbound] with x h1 h2
    exact le_of_tendsto h1.norm (Eventually.of_forall h2)
  · have h1 := tendsto_integral_of_dominated_convergence bd hmeas hbd hbound hlim
    simp only [fun n => (hsm n).2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds

/-! ## The glued solution -/

/-- The tensor of the perfect fluid of law `L` with rest frame trace `t[g]` and velocity `u`. -/
def fluidT (L : Law) (g : Pt m → Mat4) (u : Pt m → Vec4) (x : Pt m) : Mat4 := Matrix.of fun a b =>
  (L.ε (trT P g x) + L.p (trT P g x)) * (u x a * u x b) + L.p (trT P g x) * (g x)⁻¹ a b

/-- The energy tensor of the glued solution: the fluid in `Ω`, the given `T₀` outside. -/
def gluedT (L : Law) (Ω : Set (Pt m)) (T₀ : Pt m → Mat4) (g : Pt m → Mat4) (u : Pt m → Vec4) (x : Pt m) : Mat4 :=
  open Classical in if x ∈ Ω then fluidT P L g u x else T₀ x

variable {P} {L : Law} {M Ω : Set (Pt m)} {g₀ g : Pt m → Mat4} {j₀ : Pt m → Vec4} {η : Pt m → ℝ} {u : Pt m → Vec4}
  {B : Pt m → Mat4}

/-- **Einstein's equations almost everywhere on `M`.** If `g₀` solves `G = 8π T₀` at almost every point of `M ∖ Ω`, then `g`
solves `G = 8π T` at almost every point of `M`, with `T` the fluid in `Ω` and `T₀` outside; no term on `∂Ω`. -/
theorem Filled.einstein_ae (h : Filled P L M Ω g₀ j₀ η g u B) {T₀ : Pt m → Mat4}
    (hT₀ : ∀ᵐ x, x ∈ M → x ∉ Ω → einstein P g₀ x = (8 * Real.pi) • T₀ x) :
    ∀ᵐ x, x ∈ M → einstein P g x = (8 * Real.pi) • gluedT P L Ω T₀ g u x := by
  filter_upwards [hT₀] with x hx hxM
  by_cases hxΩ : x ∈ Ω
  · rw [gluedT, ite_eq_left hxΩ]
    ext a b
    rw [h.einstein_in x hxΩ a b]; rfl
  · rw [gluedT, ite_eq_right hxΩ, h.einstein_out x hxM hxΩ, hx hxM hxΩ]

/-- **Energy and momentum of the glued solution are conserved on `M`** in the sense of distributions, for the energy tensor of
the metric. -/
theorem Filled.energy_conserved (h : Filled P L M Ω g₀ j₀ η g u B) (hM : IsOpen M) : WeakDivT P M g (energy P g) :=
  weakDivT_c11 P hM h.c11 (fun x hx => (h.lorentz x hx).1) fun x hx => (h.lorentz x hx).isUnit_det.ne_zero

/-- The same with the matter: `∇_a T^{ab} = 0` on `M` in the sense of distributions for `T` = fluid in `Ω`, `T₀` outside. -/
theorem Filled.matter_conserved (h : Filled P L M Ω g₀ j₀ η g u B) (hM : IsOpen M) {T₀ : Pt m → Mat4}
    (hT₀ : ∀ᵐ x, x ∈ M → x ∉ Ω → einstein P g₀ x = (8 * Real.pi) • T₀ x) :
    WeakDivT P M g (gluedT P L Ω T₀ g u) := by
  intro φ hφ e
  obtain ⟨h1, h2⟩ := h.energy_conserved hM φ hφ e
  have h3 : divTInt P g (energy P g) φ e =ᵐ[volume] divTInt P g (gluedT P L Ω T₀ g u) φ e := by
    filter_upwards [h.einstein_ae hT₀] with x hx
    by_cases hxM : x ∈ M
    · have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
      have h4 : energy P g x = gluedT P L Ω T₀ g u x := by
        rw [energy, hx hxM, smul_smul, inv_mul_cancel₀ h8, one_smul]
      simp only [divTInt, h4]
    · have hxs : x ∉ tsupport φ := fun h => hxM (hφ.2.2 h)
      have h5 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxs
      have h6 : ∀ c, pd P c φ x = 0 := fun c => by
        rw [pd_congr P (notMem_tsupport_iff_eventuallyEq.1 hxs)]; exact pd_const P c 0 x
      simp only [divTInt, h5, h6, mul_zero, Finset.sum_const_zero, add_zero]
  exact ⟨h1.congr h3, by rw [← integral_congr_ae h3]; exact h2⟩

/-- **Theorem A: energy and momentum are conserved.** For every solution in the sense of `Conclusion` (no boundary, no gluing)
`∇_a T^{ab} = 0` on `Ω` in the sense of distributions, `T` the fluid tensor. -/
theorem Conclusion.energy_conserved {J₀ : Pt m → Vec4} (h : Conclusion P L Ω g₀ J₀ η g u B) (hΩ : IsOpen Ω) :
    WeakDivT P Ω g (fluidT P L g u) := by
  have hC2 : ∀ a b, C11On (fun x => g x a b) Ω := fun a b => by
    have h1 : ContDiffOn ℝ 2 (fun x => g x a b) Ω := fun x hx =>
      contDiffWithinAt_pi.1 (contDiffWithinAt_pi.1 (h.metric_C2 x hx) a) b
    refine ⟨h1.differentiableOn two_ne_zero, fun x hx => ?_⟩
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ fun x => g x a b) x :=
      (h1.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (by norm_num)
    obtain ⟨K, t, ht, h3⟩ := h2.exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, h3⟩
  have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
  have hT : ∀ x ∈ Ω, energy P g x = fluidT P L g u x := fun x hx => by
    ext a b
    rw [energy, Matrix.smul_apply, h.einstein_eq x hx a b, smul_eq_mul, inv_mul_cancel_left₀ h8]; rfl
  intro φ hφ e
  have h1 := weakDivT_c11 P hΩ hC2 (fun x hx => (h.lorentz x hx).symm) (fun x hx => (h.lorentz x hx).isUnit_det.ne_zero) φ hφ e
  have h3 : divTInt P g (energy P g) φ e = divTInt P g (fluidT P L g u) φ e := funext fun x => by
    by_cases hx : x ∈ Ω
    · simp only [divTInt, hT x hx]
    · have hxs : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
      simp only [divTInt, image_eq_zero_of_notMem_tsupport hxs, pd_eq_zero_of_notMem P hxs, mul_zero, Finset.sum_const_zero,
        add_zero]
  rwa [h3] at h1

end Flexibility
