import Flex.ExactStatement

/-!
# Package 3 of Theorem B, part 1: jets

* `jetSmooth : JetSmooth`: Ricci tensor, energy tensor and trace are smooth functions of the 2-jet of the metric.
* `jetT_lip`: the energy tensor is affine in the second derivatives, with a constant that depends only on the bounds
  of `g, g⁻¹`; `symbol_le` is the same for the symbol.
* `oscJ`: the 2-jet of `g + s² H(x, ℓ(x)/s)` as a smooth function of `(x, θ, s)`, `θ = ℓ(x)/s`, up to `s = 0`.
* `volume_jet_bound`: `1/√|det g|` and its first and second derivatives are bounded on compact sets of jets.
* `osc_source`: for `g_s = g + s² H(x, ℓ(x)/s)` the coefficient `R_00[g_s]` and the source `8π √|g_s| (t[g_s] - t[g])` of
  the differential equation are smooth functions of `(x, θ, s)` up to `s = 0`, and the source has mean zero for `s = 0`.
* `correction_size`: the size of the correction `(F/√|g|) dx¹dx¹` at one point.
-/

open Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Exact

/-! ## 1. Smoothness in the jet -/

/-- The jets with an invertible metric. -/
def detSet : Set (Mat4 × Jet1 × Jet2) := {z | z.1.det ≠ 0}

lemma isOpen_detSet : IsOpen detSet :=
  isOpen_ne.preimage (f := fun z : Mat4 × Jet1 × Jet2 => z.1.det) continuous_fst.matrix_det

lemma js_g (a b : Fin 4) : ContDiffOn ℝ ∞ (fun z : Mat4 × Jet1 × Jet2 => z.1 a b) detSet :=
  contDiffOn_entry (g := fun z : Mat4 × Jet1 × Jet2 => z.1) contDiffOn_fst a b

lemma js_inv (a b : Fin 4) : ContDiffOn ℝ ∞ (fun z : Mat4 × Jet1 × Jet2 => z.1⁻¹ a b) detSet :=
  contDiffOn_entry (contDiffOn_inv (g := fun z : Mat4 × Jet1 × Jet2 => z.1) contDiffOn_fst fun _ hz => hz) a b

lemma js_p (d a b : Fin 4) : ContDiffOn ℝ ∞ (fun z : Mat4 × Jet1 × Jet2 => z.2.1 d a b) detSet := by
  have h : ContDiffOn ℝ ∞ (fun z : Mat4 × Jet1 × Jet2 => z.2.1) detSet :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  exact contDiffOn_pi.1 (contDiffOn_pi.1 (contDiffOn_pi.1 h d) a) b

lemma js_s (c d a b : Fin 4) : ContDiffOn ℝ ∞ (fun z : Mat4 × Jet1 × Jet2 => z.2.2 c d a b) detSet := by
  have h : ContDiffOn ℝ ∞ (fun z : Mat4 × Jet1 × Jet2 => z.2.2) detSet :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  exact contDiffOn_pi.1 (contDiffOn_pi.1 (contDiffOn_pi.1 (contDiffOn_pi.1 h c) d) a) b

lemma js_chr (a b c : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : Mat4 × Jet1 × Jet2 => jetChr z.1 z.2.1 a b c) detSet := by
  unfold jetChr
  exact contDiffOn_const.mul (ContDiffOn.sum fun d _ => (js_inv a d).mul
    (((js_p b d c).add (js_p c d b)).sub (js_p d b c)))

lemma js_dchr (e a b c : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : Mat4 × Jet1 × Jet2 => jetDChr z.1 z.2.1 z.2.2 e a b c) detSet := by
  unfold jetDChr
  exact contDiffOn_const.mul (ContDiffOn.sum fun d _ =>
    ((ContDiffOn.sum fun m _ => ContDiffOn.sum fun n _ =>
      ((js_inv a m).mul (js_p e m n)).mul (js_inv n d)).neg.mul
      (((js_p b d c).add (js_p c d b)).sub (js_p d b c))).add
    ((js_inv a d).mul (((js_s e b d c).add (js_s e c d b)).sub (js_s e d b c))))

lemma js_ric (b c : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : Mat4 × Jet1 × Jet2 => jetRic z.1 z.2.1 z.2.2 b c) detSet := by
  unfold jetRic
  exact ((ContDiffOn.sum fun a _ => js_dchr a a b c).sub (ContDiffOn.sum fun a _ => js_dchr c a b a)).add
    (ContDiffOn.sum fun a _ => ContDiffOn.sum fun d _ => ((js_chr a a d).mul (js_chr d b c)).sub
      ((js_chr a c d).mul (js_chr d b a)))

lemma js_T : ContDiffOn ℝ ∞ (fun z : Mat4 × Jet1 × Jet2 => jetT z.1 z.2.1 z.2.2) detSet := by
  refine contDiffOn_mat.2 fun a b => ?_
  have h : ∀ z : Mat4 × Jet1 × Jet2, jetT z.1 z.2.1 z.2.2 a b = (8 * Real.pi)⁻¹ *
      ∑ c, ∑ d, z.1⁻¹ a c * z.1⁻¹ b d * (jetRic z.1 z.2.1 z.2.2 c d
        - 1 / 2 * (∑ i, ∑ j, z.1⁻¹ i j * jetRic z.1 z.2.1 z.2.2 i j) * z.1 c d) := fun z => rfl
  simp only [h]
  exact contDiffOn_const.mul (ContDiffOn.sum fun c _ => ContDiffOn.sum fun d _ => ((js_inv a c).mul (js_inv b d)).mul
    ((js_ric c d).sub ((contDiffOn_const.mul
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (js_inv i j).mul (js_ric i j))).mul (js_g c d))))

lemma js_tr : ContDiffOn ℝ ∞ (fun z : Mat4 × Jet1 × Jet2 => gtr z.1 (jetT z.1 z.2.1 z.2.2)) detSet :=
  contDiffOn_gtr (g := fun z : Mat4 × Jet1 × Jet2 => z.1) contDiffOn_fst js_T

/-- **P3a.** Ricci tensor and trace are smooth functions of the 2-jet of the metric. -/
theorem jetSmooth : JetSmooth := fun a b => ⟨js_ric a b, js_tr⟩

/-! ## 2. The energy tensor is affine in the second derivatives, with bounds -/

lemma jetDChr_sub (g : Mat4) (p : Jet1) (s s' : Jet2) (e a b c : Fin 4) :
    jetDChr g p s' e a b c - jetDChr g p s e a b c = 1 / 2 * ∑ d, g⁻¹ a d *
      ((s' e b d c - s e b d c) + (s' e c d b - s e c d b) - (s' e d b c - s e d b c)) := by
  unfold jetDChr
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun d _ => by ring

lemma jetDChr_lip {g : Mat4} {p : Jet1} {s s' : Jet2} {M y : ℝ} (hi : MLe g⁻¹ M)
    (h : ∀ c d a b, |s' c d a b - s c d a b| ≤ y) (e a b c : Fin 4) :
    |jetDChr g p s' e a b c - jetDChr g p s e a b c| ≤ 6 * (M * y) := by
  rw [jetDChr_sub, abs_mul]
  have h1 : ∀ d, |g⁻¹ a d * ((s' e b d c - s e b d c) + (s' e c d b - s e c d b) - (s' e d b c - s e d b c))|
      ≤ M * (3 * y) := fun d => by
    refine D1_mul (hi a d) ?_
    have h2 := abs_le.1 (h e b d c)
    have h3 := abs_le.1 (h e c d b)
    have h4 := abs_le.1 (h e d b c)
    rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have h2 := D1_sum4 h1
  have h3 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  rw [h3]; linarith

lemma jetRic_lip {g : Mat4} {p : Jet1} {s s' : Jet2} {M y : ℝ} (hi : MLe g⁻¹ M)
    (h : ∀ c d a b, |s' c d a b - s c d a b| ≤ y) (b c : Fin 4) :
    |jetRic g p s' b c - jetRic g p s b c| ≤ 48 * (M * y) := by
  have h1 : jetRic g p s' b c - jetRic g p s b c
      = ∑ a, (jetDChr g p s' a a b c - jetDChr g p s a a b c)
        - ∑ a, (jetDChr g p s' c a b a - jetDChr g p s c a b a) := by
    unfold jetRic
    simp only [Finset.sum_sub_distrib]; ring
  rw [h1]
  have h2 := D1_sum4 fun a => jetDChr_lip (p := p) hi h a a b c
  have h3 := D1_sum4 fun a => jetDChr_lip (p := p) hi h c a b a
  refine (abs_sub _ _).trans ?_
  linarith

lemma einOfRic_le {g : Mat4} {R : Fin 4 → Fin 4 → ℝ} {M z : ℝ} (hM : 1 ≤ M) (hg : MLe g M) (hi : MLe g⁻¹ M)
    (h : ∀ a b, |R a b| ≤ z) : MLe (einOfRic g R) (144 * M ^ 4 * z) := by
  have hz : 0 ≤ z := (abs_nonneg _).trans (h 0 0)
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  intro a b
  have h1 : |∑ i, ∑ j, g⁻¹ i j * R i j| ≤ 4 * (4 * (M * z)) :=
    D1_sum4 fun i => D1_sum4 fun j => D1_mul (hi i j) (h i j)
  have h2 : ∀ c d, |R c d - 1 / 2 * (∑ i, ∑ j, g⁻¹ i j * R i j) * g c d| ≤ 9 * M ^ 2 * z := fun c d => by
    have h3 := D1_mul h1 (hg c d)
    have h4 : |1 / 2 * (∑ i, ∑ j, g⁻¹ i j * R i j) * g c d| ≤ 8 * M ^ 2 * z := by
      rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
      nlinarith
    refine (abs_sub _ _).trans ?_
    have h5 := h c d
    nlinarith
  have h3 : |∑ c, ∑ d, g⁻¹ a c * g⁻¹ b d * (R c d - 1 / 2 * (∑ i, ∑ j, g⁻¹ i j * R i j) * g c d)|
      ≤ 4 * (4 * (M * M * (9 * M ^ 2 * z))) :=
    D1_sum4 fun c => D1_sum4 fun d => D1_mul (D1_mul (hi a c) (hi b d)) (h2 c d)
  have h4 : |(8 * Real.pi)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have h5 := D1_mul h4 h3
  calc |einOfRic g R a b| ≤ 1 * (4 * (4 * (M * M * (9 * M ^ 2 * z)))) := h5
    _ = 144 * M ^ 4 * z := by ring

/-- The constant of `jetT_lip`. -/
def Kl (M : ℝ) : ℝ := 6912 * max M 1 ^ 5

lemma Kl_const : IsConst Kl := E3a_const 5 (by norm_num)

/-- **The energy tensor is Lipschitz in the second derivatives**, with a constant that depends only on the bounds of
`g, g⁻¹` (it is affine in them). -/
theorem jetT_lip {g : Mat4} {p : Jet1} {s s' : Jet2} {M y : ℝ} (hM : 1 ≤ M) (hg : MLe g M) (hi : MLe g⁻¹ M)
    (h : ∀ c d a b, |s' c d a b - s c d a b| ≤ y) : MLe (jetT g p s' - jetT g p s) (Kl M * y) := by
  have h1 : jetT g p s' = jetT g p s + einOfRic g fun a b => jetRic g p s' a b - jetRic g p s a b := by
    unfold jetT
    rw [← B4_ein]
    congr 1
    funext a b; ring
  rw [h1, add_sub_cancel_left]
  refine (einOfRic_le hM hg hi fun a b => jetRic_lip hi h a b).mono (le_of_eq ?_)
  rw [Kl, max_eq_left hM]; ring

/-- The symbol is bounded by the plane wave. -/
theorem symbol_le {g : Mat4} {k : Vec4} {h : Mat4} {M y : ℝ} (hM : 1 ≤ M) (hs : g.IsSymm) (hg : MLe g M)
    (hi : MLe g⁻¹ M) (hk : ‖k‖ ≤ 1) (hh : h.IsSymm) (hy : MLe h y) :
    MLe (einOfRic g (ricSymbol g k h)) (Kl M * y) := by
  have hka : ∀ a, |k a| ≤ 1 := (vLe_iff zero_le_one).2 hk
  have h1 := jetT_add_symbol hs (fun _ _ _ => 0) (fun _ _ _ _ => 0) k hh
  have h2 := jetT_lip (g := g) (p := fun _ _ _ => 0) (s := fun _ _ _ _ => 0)
    (s' := fun c d a b => 0 + k c * k d * h a b) hM hg hi (y := y) fun c d a b => by
      rw [zero_add, sub_zero]
      calc |k c * k d * h a b| ≤ 1 * 1 * y := D1_mul (D1_mul (hka c) (hka d)) (hy a b)
        _ = y := by ring
  rw [h1, add_sub_cancel_left] at h2
  exact h2

/-- The trace of the symbol is a linear function of the plane wave. -/
def symTr (g : Mat4) (k : Vec4) : Mat4 →ₗ[ℝ] ℝ where
  toFun h := gtr g (einOfRic g (ricSymbol g k h))
  map_add' h h' := by
    have h1 : ricSymbol g k (h + h') = fun a b => ricSymbol g k h a b + ricSymbol g k h' a b := by
      funext a b
      simp only [ricSymbol, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    rw [h1, B4_ein, gtr_add]
  map_smul' c h := by
    have h1 : ricSymbol g k (c • h) = fun a b => c * ricSymbol g k h a b := by
      funext a b
      have e1 : ∀ (u : Vec4) (b : Fin 4), ∑ i, u i * (c * h b i) = c * ∑ i, u i * h b i := fun u b => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have e2 : ∑ i, ∑ j, g⁻¹ i j * (c * h i j) = c * ∑ i, ∑ j, g⁻¹ i j * h i j := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp only [ricSymbol, Matrix.smul_apply, smul_eq_mul]
      rw [e2, e1 _ b, e1 _ a]
      ring
    have h2 : einOfRic g (fun a b => c * ricSymbol g k h a b) = c • einOfRic g (ricSymbol g k h) := by
      have e2 : ∑ i, ∑ j, g⁻¹ i j * (c * ricSymbol g k h i j) = c * ∑ i, ∑ j, g⁻¹ i j * ricSymbol g k h i j := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      unfold einOfRic
      rw [e2, smul_comm c]
      generalize ∑ i, ∑ j, g⁻¹ i j * ricSymbol g k h i j = t
      congr 1
      ext a b
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, gtr_smul]; rfl

lemma symTr_apply (g : Mat4) (k : Vec4) (h : Mat4) : symTr g k h = gtr g (einOfRic g (ricSymbol g k h)) := rfl

/-- The mean of the trace of the symbol vanishes for a periodic second derivative. -/
lemma symTr_mean (g : Mat4) (k : Vec4) {h₁ h₂ : Fin 4 → Fin 4 → ℝ → ℝ} (hd : ∀ a b θ, HasDerivAt (h₁ a b) (h₂ a b θ) θ)
    (hc : ∀ a b, Continuous (h₂ a b)) (hp : ∀ a b, h₁ a b 1 = h₁ a b 0) :
    ∫ θ in (0:ℝ)..1, symTr g k (Matrix.of fun a b => h₂ a b θ) = 0 := by
  have h1 : ∀ θ : ℝ, HasDerivAt (fun s => symTr g k (Matrix.of fun a b => h₁ a b s))
      (symTr g k (Matrix.of fun a b => h₂ a b θ)) θ := fun θ => by
    have h2 : HasDerivAt (fun s => (Matrix.of fun a b => h₁ a b s : Mat4)) (Matrix.of fun a b => h₂ a b θ) θ :=
      hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => hd a b θ
    exact ((symTr g k).toContinuousLinearMap.hasFDerivAt (x := (Matrix.of fun a b => h₁ a b θ : Mat4))).comp_hasDerivAt θ h2
  have h3 : Continuous fun θ => symTr g k (Matrix.of fun a b => h₂ a b θ) :=
    (symTr g k).toContinuousLinearMap.continuous.comp (continuous_pi fun a => continuous_pi fun b => hc a b)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => h1 θ) (h3.intervalIntegrable _ _)]
  simp only [hp, sub_self]

/-! ## 3. The 2-jet of `g + s² H(x, ℓ(x)/s)` -/

section osc
variable {m : ℕ} (P : Fin 4 → Pt m)

/-- The derivative in `x`, for fixed `θ`. -/
def dx (d : Fin 4) (W : Pt m × ℝ → ℝ) (z : Pt m × ℝ) : ℝ := fderiv ℝ W z (P d, 0)
/-- The derivative in `θ`. -/
def dt (W : Pt m × ℝ → ℝ) (z : Pt m × ℝ) : ℝ := fderiv ℝ W z (0, 1)

/-- **The 2-jet of `g + s² H(x, ℓ(x)/s)`** as a function of `((x, θ), s)`, `θ = ℓ(x)/s`. It is a polynomial in `s`. -/
def oscJ (g : Pt m → Mat4) (k : Vec4) (H H₁ H₂ : Fin 4 → Fin 4 → Pt m × ℝ → ℝ) (z : (Pt m × ℝ) × ℝ) :
    Mat4 × Jet1 × Jet2 :=
  (g z.1.1 + Matrix.of fun a b => z.2 ^ 2 * H a b z.1,
   fun d a b => j1 P g z.1.1 d a b + (z.2 ^ 2 * dx P d (H a b) z.1 + z.2 * (k d * H₁ a b z.1)),
   fun c d a b => j2 P g z.1.1 c d a b + (z.2 ^ 2 * dx P c (dx P d (H a b)) z.1
     + z.2 * (k c * dt (dx P d (H a b)) z.1 + k d * dx P c (H₁ a b) z.1) + k c * k d * H₂ a b z.1))

lemma dx_profile {S : Set (Pt m)} (hS : IsClosed S) {W : Pt m × ℝ → ℝ} (hW : Profile S W) (d : Fin 4) :
    Profile S (dx P d W) := A5_profile_fderiv hS hW _
lemma dt_profile {S : Set (Pt m)} (hS : IsClosed S) {W : Pt m × ℝ → ℝ} (hW : Profile S W) :
    Profile S (dt W) := A5_profile_fderiv hS hW _

/-- The derivatives of `s² W(x, ℓ(x)/s)`. -/
lemma osc_scalar {S : Set (Pt m)} (hS : IsClosed S) {W W₁ W₂ : Pt m × ℝ → ℝ} (hW : Profile S W) (hW1 : Profile S W₁)
    (h₁ : ∀ x θ, HasDerivAt (fun s => W (x, s)) (W₁ (x, θ)) θ)
    (h₂ : ∀ x θ, HasDerivAt (fun s => W₁ (x, s)) (W₂ (x, θ)) θ) (ℓ : Pt m →L[ℝ] ℝ) {s : ℝ} (hs : s ≠ 0) :
    ContDiff ℝ ∞ (fun y => ((s⁻¹) ^ 2)⁻¹ * W (y, s⁻¹ * ℓ y)) ∧ ∀ x,
      (∀ d, pd P d (fun y => ((s⁻¹) ^ 2)⁻¹ * W (y, s⁻¹ * ℓ y)) x
        = s ^ 2 * dx P d W (x, s⁻¹ * ℓ x) + s * (kvec P ℓ d * W₁ (x, s⁻¹ * ℓ x))) ∧
      ∀ c d, pd P c (pd P d fun y => ((s⁻¹) ^ 2)⁻¹ * W (y, s⁻¹ * ℓ y)) x
        = s ^ 2 * dx P c (dx P d W) (x, s⁻¹ * ℓ x) + s * (kvec P ℓ c * dt (dx P d W) (x, s⁻¹ * ℓ x)
          + kvec P ℓ d * dx P c W₁ (x, s⁻¹ * ℓ x)) + kvec P ℓ c * kvec P ℓ d * W₂ (x, s⁻¹ * ℓ x) := by
  have pV := fun d => dx_profile P hS hW d
  have hsm : ∀ {V : Pt m × ℝ → ℝ}, Profile S V → ContDiff ℝ ∞ (fun y => V (y, s⁻¹ * ℓ y)) := fun hV =>
    A5_smooth hV.smooth ℓ s⁻¹
  have hdf : ∀ {V : Pt m × ℝ → ℝ}, Profile S V → ∀ x, DifferentiableAt ℝ (fun y => V (y, s⁻¹ * ℓ y)) x := fun hV x =>
    (hsm hV).differentiable (by simp) x
  have hc : ((s⁻¹) ^ 2)⁻¹ = s ^ 2 := by field_simp
  have hs1 : s ^ 2 * s⁻¹ = s := by field_simp
  have hs2 : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
  have h1 : ∀ d, (pd P d fun y => ((s⁻¹) ^ 2)⁻¹ * W (y, s⁻¹ * ℓ y)) = fun y =>
      s ^ 2 * dx P d W (y, s⁻¹ * ℓ y) + s * kvec P ℓ d * W₁ (y, s⁻¹ * ℓ y) := fun d => by
    funext y
    rw [pd_const_mul P _ (hdf hW y), A5_chain_rule P hW.smooth, A5_fderiv_snd hW.smooth h₁, hc]
    show s ^ 2 * (dx P d W (y, s⁻¹ * ℓ y) + s⁻¹ * kvec P ℓ d * W₁ (y, s⁻¹ * ℓ y)) = _
    linear_combination (kvec P ℓ d * W₁ (y, s⁻¹ * ℓ y)) * hs1
  refine ⟨contDiff_const.mul (hsm hW), fun x => ⟨fun d => ?_, fun c d => ?_⟩⟩
  · rw [h1]; ring
  · rw [h1, pd_add P ((hdf (pV d) x).const_mul _) ((hdf hW1 x).const_mul _), pd_const_mul P _ (hdf (pV d) x),
      pd_const_mul P _ (hdf hW1 x), A5_chain_rule P (pV d).smooth, A5_chain_rule P hW1.smooth,
      A5_fderiv_snd hW1.smooth h₂]
    show s ^ 2 * (dx P c (dx P d W) (x, s⁻¹ * ℓ x) + s⁻¹ * kvec P ℓ c * dt (dx P d W) (x, s⁻¹ * ℓ x))
      + s * kvec P ℓ d * (dx P c W₁ (x, s⁻¹ * ℓ x) + s⁻¹ * kvec P ℓ c * W₂ (x, s⁻¹ * ℓ x)) = _
    linear_combination (kvec P ℓ c * dt (dx P d W) (x, s⁻¹ * ℓ x)) * hs1
      + (kvec P ℓ d * kvec P ℓ c * W₂ (x, s⁻¹ * ℓ x)) * hs2

variable {Ω S : Set (Pt m)} {g : Pt m → Mat4} {k : Vec4} {H H₁ H₂ : Fin 4 → Fin 4 → Pt m × ℝ → ℝ}

lemma oscJ_smooth (hΩ : IsOpen Ω) (hS : IsClosed S) (hg : ContDiffOn ℝ ∞ g Ω) (hH : ∀ a b, Profile S (H a b))
    (hH₁ : ∀ a b, Profile S (H₁ a b)) (hH₂ : ∀ a b, Profile S (H₂ a b)) :
    ContDiffOn ℝ ∞ (oscJ P g k H H₁ H₂) ((Ω ×ˢ Set.univ) ×ˢ Set.univ) := by
  have hf : ∀ {F : Pt m → ℝ}, ContDiffOn ℝ ∞ F Ω →
      ContDiffOn ℝ ∞ (fun z : (Pt m × ℝ) × ℝ => F z.1.1) ((Ω ×ˢ Set.univ) ×ˢ Set.univ) := fun hF =>
    hF.comp (contDiff_fst.comp contDiff_fst).contDiffOn fun z hz => hz.1.1
  have hp : ∀ {V : Pt m × ℝ → ℝ}, Profile S V →
      ContDiffOn ℝ ∞ (fun z : (Pt m × ℝ) × ℝ => V z.1) ((Ω ×ˢ Set.univ) ×ˢ Set.univ) := fun hV =>
    (hV.smooth.comp contDiff_fst).contDiffOn
  have hs : ContDiffOn ℝ ∞ (fun z : (Pt m × ℝ) × ℝ => z.2) ((Ω ×ˢ Set.univ) ×ˢ Set.univ) := contDiffOn_snd
  have hgab := fun a b => contDiffOn_entry hg a b
  refine ContDiffOn.prodMk (contDiffOn_mat.2 fun a b => ?_) (ContDiffOn.prodMk ?_ ?_)
  · exact (hf (hgab a b)).add ((hs.pow 2).mul (hp (hH a b)))
  · refine contDiffOn_pi.2 fun d => contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => ?_
    exact (hf (contDiffOn_pd P hΩ (hgab a b) d)).add (((hs.pow 2).mul (hp (dx_profile P hS (hH a b) d))).add
      (hs.mul (contDiffOn_const.mul (hp (hH₁ a b)))))
  · refine contDiffOn_pi.2 fun c => contDiffOn_pi.2 fun d => contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => ?_
    exact (hf (contDiffOn_pd P hΩ (contDiffOn_pd P hΩ (hgab a b) d) c)).add
      ((((hs.pow 2).mul (hp (dx_profile P hS (dx_profile P hS (hH a b) d) c))).add
      (hs.mul ((contDiffOn_const.mul (hp (dt_profile hS (dx_profile P hS (hH a b) d)))).add
        (contDiffOn_const.mul (hp (dx_profile P hS (hH₁ a b) c)))))).add (contDiffOn_const.mul (hp (hH₂ a b))))

/-- On the graph `θ = ℓ(x)/s` it is the 2-jet. -/
lemma oscJ_eq (hΩ : IsOpen Ω) (hS : IsClosed S) (hg : ContDiffOn ℝ ∞ g Ω) (ℓ : Pt m →L[ℝ] ℝ)
    (hH : ∀ a b, Profile S (H a b)) (hH₁ : ∀ a b, Profile S (H₁ a b))
    (h₁ : ∀ a b x θ, HasDerivAt (fun s => H a b (x, s)) (H₁ a b (x, θ)) θ)
    (h₂ : ∀ a b x θ, HasDerivAt (fun s => H₁ a b (x, s)) (H₂ a b (x, θ)) θ) {s : ℝ} (hs : s ≠ 0)
    {g' : Pt m → Mat4} (hg' : g' = fun x => g x + Matrix.of fun a b => ((s⁻¹) ^ 2)⁻¹ * H a b (x, s⁻¹ * ℓ x))
    {x : Pt m} (hx : x ∈ Ω) :
    oscJ P g (kvec P ℓ) H H₁ H₂ ((x, s⁻¹ * ℓ x), s) = (g' x, j1 P g' x, j2 P g' x) := by
  subst hg'
  have hc : ((s⁻¹) ^ 2)⁻¹ = s ^ 2 := by field_simp
  have hosc := fun a b => osc_scalar P hS (hH a b) (hH₁ a b) (h₁ a b) (h₂ a b) ℓ hs
  have hgab := fun a b => contDiffOn_entry hg a b
  have hda : ∀ y ∈ Ω, ∀ a b, DifferentiableAt ℝ (fun y => g y a b) y := fun y hy a b =>
    ((hgab a b).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have hdu : ∀ a b y, DifferentiableAt ℝ (fun y => ((s⁻¹) ^ 2)⁻¹ * H a b (y, s⁻¹ * ℓ y)) y := fun a b y =>
    ((hosc a b).1.differentiable (by simp)) y
  have e1 : ∀ y ∈ Ω, ∀ d a b, pd P d (fun y => g y a b + ((s⁻¹) ^ 2)⁻¹ * H a b (y, s⁻¹ * ℓ y)) y
      = pd P d (fun y => g y a b) y + pd P d (fun y => ((s⁻¹) ^ 2)⁻¹ * H a b (y, s⁻¹ * ℓ y)) y :=
    fun y hy d a b => pd_add P (hda y hy a b) (hdu a b y)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext a b
    show g x a b + s ^ 2 * _ = g x a b + ((s⁻¹) ^ 2)⁻¹ * _
    rw [hc]
  · funext d a b
    show pd P d (fun y => g y a b) x + _ = pd P d (fun y => g y a b + ((s⁻¹) ^ 2)⁻¹ * H a b (y, s⁻¹ * ℓ y)) x
    rw [e1 x hx, ((hosc a b).2 x).1 d]
  · funext c d a b
    show pd P c (pd P d fun y => g y a b) x + _
      = pd P c (pd P d fun y => g y a b + ((s⁻¹) ^ 2)⁻¹ * H a b (y, s⁻¹ * ℓ y)) x
    have h1 : (pd P d fun y => g y a b + ((s⁻¹) ^ 2)⁻¹ * H a b (y, s⁻¹ * ℓ y)) =ᶠ[nhds x]
        fun y => pd P d (fun y => g y a b) y + pd P d (fun y => ((s⁻¹) ^ 2)⁻¹ * H a b (y, s⁻¹ * ℓ y)) y := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact e1 y hy d a b
    rw [pd_congr P h1, pd_add P, ((hosc a b).2 x).2 c d]
    · exact ((contDiffOn_pd P hΩ (hgab a b) d).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    · exact ((contDiffOn_pd P hΩ (hosc a b).1.contDiffOn d).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)

/-- Outside the support it is the jet of `g`. -/
lemma oscJ_off (hS : IsClosed S) (hH : ∀ a b, Profile S (H a b)) (hH₁ : ∀ a b, Profile S (H₁ a b))
    (hH₂ : ∀ a b, Profile S (H₂ a b)) {x : Pt m} (hx : x ∉ S) (θ s : ℝ) :
    oscJ P g k H H₁ H₂ ((x, θ), s) = (g x, j1 P g x, j2 P g x) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext a b
    simp only [oscJ, Matrix.add_apply, Matrix.of_apply, (hH a b).off x hx, mul_zero, add_zero]
  · funext d a b
    simp only [oscJ, (dx_profile P hS (hH a b) d).off x hx, (hH₁ a b).off x hx, mul_zero, add_zero]
  · funext c d a b
    simp only [oscJ, (dx_profile P hS (dx_profile P hS (hH a b) d) c).off x hx,
      (dt_profile hS (dx_profile P hS (hH a b) d)).off x hx, (dx_profile P hS (hH₁ a b) c).off x hx,
      (hH₂ a b).off x hx, mul_zero, add_zero]

lemma oscJ_periodic (hS : IsClosed S) (hH : ∀ a b, Profile S (H a b)) (hH₁ : ∀ a b, Profile S (H₁ a b))
    (hH₂ : ∀ a b, Profile S (H₂ a b)) (x : Pt m) (θ s : ℝ) :
    oscJ P g k H H₁ H₂ ((x, θ + 1), s) = oscJ P g k H H₁ H₂ ((x, θ), s) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext a b
    simp only [oscJ, Matrix.add_apply, Matrix.of_apply, (hH a b).periodic]
  · funext d a b
    simp only [oscJ, (dx_profile P hS (hH a b) d).periodic, (hH₁ a b).periodic]
  · funext c d a b
    simp only [oscJ, (dx_profile P hS (dx_profile P hS (hH a b) d) c).periodic,
      (dt_profile hS (dx_profile P hS (hH a b) d)).periodic, (dx_profile P hS (hH₁ a b) c).periodic,
      (hH₂ a b).periodic]

lemma oscJ_fract (hS : IsClosed S) (hH : ∀ a b, Profile S (H a b)) (hH₁ : ∀ a b, Profile S (H₁ a b))
    (hH₂ : ∀ a b, Profile S (H₂ a b)) (x : Pt m) (θ s : ℝ) :
    oscJ P g k H H₁ H₂ ((x, Int.fract θ), s) = oscJ P g k H H₁ H₂ ((x, θ), s) := by
  have h1 : Function.Periodic (fun t => oscJ P g k H H₁ H₂ ((x, t), s)) 1 := fun t =>
    oscJ_periodic P hS hH hH₁ hH₂ x t s
  have h2 := h1.sub_int_mul_eq (x := θ) ⌊θ⌋
  rw [mul_one, Int.self_sub_floor] at h2
  exact h2

lemma oscJ_zero (x : Pt m) (θ : ℝ) : oscJ P g k H H₁ H₂ ((x, θ), 0)
    = (g x, j1 P g x, fun c d a b => j2 P g x c d a b + k c * k d * H₂ a b (x, θ)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext a b; simp [oscJ]
  · funext d a b; simp [oscJ]
  · funext c d a b; simp [oscJ]

/-! ## 4. The factor `1/√|det g|` -/

/-- Matrices as plain functions (the space of continuous linear maps is then found without detours). -/
abbrev E4 := Fin 4 → Fin 4 → ℝ

lemma fderiv_entry {g : Pt m → E4} {x : Pt m} (hg : DifferentiableAt ℝ g x) (a : Fin 4) :
    fderiv ℝ g x (P a) = j1 P g x a := by
  funext i j
  have h1 := hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hg.hasFDerivAt i) j
  have h2 : pd P a (fun y => g y i j) x = fderiv ℝ g x (P a) i j := by
    unfold pd; rw [h1.fderiv]; rfl
  exact h2.symm

/-- The first and second derivatives of `φ(g(x))`. -/
lemma pd_comp_metric {φ : E4 → ℝ} {g : Pt m → E4} {x : Pt m} (hφ : ContDiffAt ℝ ∞ φ (g x))
    (hg : ContDiffAt ℝ ∞ g x) :
    (∀ a, pd P a (fun y => φ (g y)) x = fderiv ℝ φ (g x) (j1 P g x a)) ∧
    ∀ c d, pd P c (pd P d fun y => φ (g y)) x
      = fderiv ℝ (fderiv ℝ φ) (g x) (j1 P g x c) (j1 P g x d) + fderiv ℝ φ (g x) (j2 P g x c d) := by
  have hg1 : ContDiffAt ℝ 1 g x := hg.of_le (by simp)
  have hφ1 : ContDiffAt ℝ 1 φ (g x) := hφ.of_le (by simp)
  have e1 : ∀ᶠ y in nhds x, ContDiffAt ℝ 1 g y := hg1.eventually (by simp)
  have e2 : ∀ᶠ y in nhds x, ContDiffAt ℝ 1 φ (g y) := hg.continuousAt.eventually (hφ1.eventually (by simp))
  have h1 : ∀ᶠ y in nhds x, ∀ a, pd P a (fun y => φ (g y)) y = fderiv ℝ φ (g y) (j1 P g y a) := by
    filter_upwards [e1, e2] with y hy hy' a
    have h2 := ((hy'.differentiableAt one_ne_zero).hasFDerivAt.comp y (hy.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    rw [← fderiv_entry P (hy.differentiableAt one_ne_zero)]
    show fderiv ℝ (φ ∘ g) y (P a) = _
    rw [h2]; rfl
  refine ⟨h1.self_of_nhds, fun c d => ?_⟩
  rw [pd_congr P (h1.mono fun y hy => hy d)]
  have h3 : HasFDerivAt (fun y => fderiv ℝ φ (g y)) ((fderiv ℝ (fderiv ℝ φ) (g x)).comp (fderiv ℝ g x)) x := by
    have h4 : ContDiffAt ℝ 1 (fderiv ℝ φ) (g x) := hφ.fderiv_right (by simp)
    exact (h4.differentiableAt one_ne_zero).hasFDerivAt.comp x (hg1.differentiableAt one_ne_zero).hasFDerivAt
  have h5 : HasFDerivAt (fun y => fderiv ℝ g y (P d)) ((fderiv ℝ (fderiv ℝ g) x).flip (P d)) x := by
    have h4 : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right (by simp)
    simpa using (h4.differentiableAt one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const (P d) x)
  have h6 : (fun y => fderiv ℝ g y (P d)) =ᶠ[nhds x] fun y => j1 P g y d := by
    filter_upwards [e1] with y hy
    exact fderiv_entry P (hy.differentiableAt one_ne_zero) d
  have h7 : HasFDerivAt (fun y => j1 P g y d) ((fderiv ℝ (fderiv ℝ g) x).flip (P d)) x :=
    h5.congr_of_eventuallyEq h6.symm
  have h8 : fderiv ℝ (fderiv ℝ g) x (P c) (P d) = j2 P g x c d := by
    funext i j
    have k1 := hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 h7 i) j
    have k2 : pd P c (fun y => j1 P g y d i j) x = fderiv ℝ (fderiv ℝ g) x (P c) (P d) i j := by
      unfold pd
      rw [k1.fderiv]; rfl
    exact k2.symm
  have h9 := (h3.clm_apply h7).fderiv
  unfold pd
  rw [h9]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [h8, fderiv_entry P (hg1.differentiableAt one_ne_zero), add_comm]

/-- `1/√|det A|`. -/
def vol (A : Mat4) : ℝ := (√|A.det|)⁻¹

lemma vol_smooth : ContDiffOn ℝ ∞ vol {A : Mat4 | A.det ≠ 0} :=
  (contDiffOn_sqrtDet (g := fun A : Mat4 => A) contDiffOn_id fun _ h => h).inv fun _ h =>
    (Real.sqrt_pos.2 (abs_pos.2 h)).ne'

/-- **The factor `1/√|det g|` and its derivatives** are bounded for all metrics with 2-jets in a compact set. -/
theorem volume_jet_bound {Z : Set (Mat4 × Jet1 × Jet2)} (hZ : IsCompact Z) (hd : Z ⊆ detSet) :
    ∃ R, 1 ≤ R ∧ ∀ (g : Pt m → Mat4) (x : Pt m), ContDiffAt ℝ ∞ g x → (g x, j1 P g x, j2 P g x) ∈ Z →
      |vol (g x)| ≤ R ∧ (∀ a, |pd P a (fun y => vol (g y)) x| ≤ R) ∧
        ∀ c d, |pd P c (pd P d fun y => vol (g y)) x| ≤ R := by
  obtain ⟨φ, hφ⟩ : ∃ φ : E4 → ℝ, φ = vol := ⟨_, rfl⟩
  obtain ⟨U, hUd⟩ : ∃ U : Set E4, U = {A : Mat4 | A.det ≠ 0} := ⟨_, rfl⟩
  have hU : IsOpen U := by
    rw [hUd]; exact isOpen_ne.preimage (f := fun A : Mat4 => A.det) continuous_id.matrix_det
  have hsm : ContDiffOn ℝ ∞ φ U := by rw [hφ, hUd]; exact vol_smooth
  have hf1 : ContDiffOn ℝ ∞ (fderiv ℝ φ) U := hsm.fderiv_of_isOpen hU (by exact le_rfl)
  have hf2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ φ)) U := hf1.fderiv_of_isOpen hU (by exact le_rfl)
  have hfst : ContinuousOn (fun z : Mat4 × Jet1 × Jet2 => (z.1 : E4)) Z := continuous_fst.continuousOn
  have hd' : Set.MapsTo (fun z : Mat4 × Jet1 × Jet2 => (z.1 : E4)) Z U := by rw [hUd]; exact hd
  have hp : ∀ a, ContinuousOn (fun z : Mat4 × Jet1 × Jet2 => z.2.1 a) Z := fun a =>
    ((continuous_apply a).comp (continuous_fst.comp continuous_snd)).continuousOn
  have hs : ∀ c d, ContinuousOn (fun z : Mat4 × Jet1 × Jet2 => z.2.2 c d) Z := fun c d =>
    ((continuous_apply d).comp ((continuous_apply c).comp (continuous_snd.comp continuous_snd))).continuousOn
  have c0 := hsm.continuousOn.comp hfst hd'
  have c1 : ∀ a, ContinuousOn (fun z : Mat4 × Jet1 × Jet2 => fderiv ℝ φ (z.1 : E4) (z.2.1 a)) Z := fun a =>
    (hf1.continuousOn.comp hfst hd').clm_apply (hp a)
  have c2 : ∀ c d, ContinuousOn (fun z : Mat4 × Jet1 × Jet2 =>
      fderiv ℝ (fderiv ℝ φ) (z.1 : E4) (z.2.1 c) (z.2.1 d) + fderiv ℝ φ (z.1 : E4) (z.2.2 c d)) Z := fun c d =>
    (((hf2.continuousOn.comp hfst hd').clm_apply (hp c)).clm_apply (hp d)).add
      ((hf1.continuousOn.comp hfst hd').clm_apply (hs c d))
  obtain ⟨R₀, h0, hR₀⟩ := exists_bound hZ c0
  choose R₁ h1 hR₁ using fun a => exists_bound hZ (c1 a)
  choose R₂ h2 hR₂ using fun c d => exists_bound hZ (c2 c d)
  have n1 : 0 ≤ ∑ a, R₁ a := Finset.sum_nonneg fun a _ => zero_le_one.trans (h1 a)
  have n2 : ∀ c, 0 ≤ ∑ d, R₂ c d := fun c => Finset.sum_nonneg fun d _ => zero_le_one.trans (h2 c d)
  have n3 : 0 ≤ ∑ c, ∑ d, R₂ c d := Finset.sum_nonneg fun c _ => n2 c
  refine ⟨R₀ + ∑ a, R₁ a + ∑ c, ∑ d, R₂ c d, by linarith, fun g x hg hz => ?_⟩
  rw [← hφ]
  obtain ⟨p1, p2⟩ := pd_comp_metric P (φ := φ) (g := g) (hsm.contDiffAt (hU.mem_nhds (hd' hz))) hg
  refine ⟨(hR₀ _ hz).trans (by linarith), fun a => ?_, fun c d => ?_⟩
  · refine (congrArg abs (p1 a)).le.trans ((hR₁ a _ hz).trans ?_)
    have := Finset.single_le_sum (f := R₁) (fun a _ => zero_le_one.trans (h1 a)) (Finset.mem_univ a)
    linarith
  · refine (congrArg abs (p2 c d)).le.trans ((hR₂ c d _ hz).trans ?_)
    have k1 := Finset.single_le_sum (f := R₂ c) (fun d _ => zero_le_one.trans (h2 c d)) (Finset.mem_univ d)
    have k2 := Finset.single_le_sum (f := fun c => ∑ d, R₂ c d) (fun c _ => n2 c) (Finset.mem_univ c)
    linarith

end osc

/-! ## 5. The source of the differential equation -/

/-- For small `s` the oscillating metric is invertible for all phases. -/
lemma exists_s0 {Ω S : Set (Pt 4)} (hS : IsCompact S) (hSΩ : S ⊆ Ω) {g : Pt 4 → Mat4}
    (hg : ContDiffOn ℝ ∞ g Ω) (hlor : ∀ x ∈ Ω, IsLorentzian (g x)) (k : Vec4) {H H₁ H₂ : Fin 4 → Fin 4 → Pt 4 × ℝ → ℝ}
    (hH : ∀ a b, Profile S (H a b)) (hH₁ : ∀ a b, Profile S (H₁ a b)) (hH₂ : ∀ a b, Profile S (H₂ a b))
    (hsymm : ∀ a b, H a b = H b a) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ x ∈ Ω, ∀ θ s, |s| < s₀ → oscJ std g k H H₁ H₂ ((x, θ), s) ∈ detSet := by
  obtain ⟨r, hr, hrad⟩ := E2a_radius hS (hg.continuousOn.mono hSΩ) fun x hx => hlor x (hSΩ hx)
  obtain ⟨B, hB0, hB⟩ := A5_common_bound hS (ι := Fin 4 × Fin 4) (V := fun i => H i.1 i.2) fun i => hH i.1 i.2
  refine ⟨min 1 (r / (B + 1)), by positivity, fun x hx θ s hs => ?_⟩
  by_cases hxS : x ∈ S
  · have h1 : s ^ 2 * B ≤ r := by
      have h2 : |s| ≤ 1 := hs.le.trans (min_le_left _ _)
      have h3 : |s| * (B + 1) ≤ r := (le_div_iff₀ (by positivity)).1 (hs.le.trans (min_le_right _ _))
      have h4 : s ^ 2 ≤ |s| := by rw [← sq_abs]; nlinarith [abs_nonneg s]
      nlinarith [abs_nonneg s]
    refine (hrad x hxS _ (Matrix.IsSymm.ext fun a b => ?_) fun a b => ?_).isUnit_det.ne_zero
    · show g x b a + s ^ 2 * H b a (x, θ) = g x a b + s ^ 2 * H a b (x, θ)
      rw [(hlor x hx).symm.apply a b, hsymm a b]
    · show |g x a b + s ^ 2 * H a b (x, θ) - g x a b| ≤ r
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg s)]
      exact (mul_le_mul_of_nonneg_left (hB (a, b) (x, θ)) (sq_nonneg s)).trans h1
  · rw [oscJ_off std hS.isClosed hH hH₁ hH₂ hxS]
    exact (hlor x hx).isUnit_det.ne_zero

lemma two_le_top : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

lemma trT_eq_jet {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) {g : Pt 4 → Mat4} (hg : ContDiffOn ℝ ∞ g Ω)
    {x : Pt 4} (hx : x ∈ Ω) (hd : (g x).det ≠ 0) :
    gtr (g x) (jetT (g x) (j1 std g x) (j2 std g x)) = trT std g x := by
  unfold trT
  rw [energy_eq_jet std ((hg.contDiffAt (hΩ.mem_nhds hx)).of_le two_le_top) hd]

/-- **The coefficient and the source** of the differential equation for the correction of
`g_s = g + s² H(x, ℓ(x)/s)`, as functions of `((x, θ), s)`; and a compact set that contains the 2-jets of all `g_s` over a
compact set. -/
theorem osc_source {Ω S : Set (Pt 4)} (hΩ : IsOpen Ω) (hS : IsCompact S) (hSΩ : S ⊆ Ω) {g : Pt 4 → Mat4}
    (hg : ContDiffOn ℝ ∞ g Ω) (hlor : ∀ x ∈ Ω, IsLorentzian (g x)) (ℓ : Pt 4 →L[ℝ] ℝ)
    {H H₁ H₂ : Fin 4 → Fin 4 → Pt 4 × ℝ → ℝ} (hH : ∀ a b, Profile S (H a b)) (hH₁ : ∀ a b, Profile S (H₁ a b))
    (hH₂ : ∀ a b, Profile S (H₂ a b)) (hsymm : ∀ a b, H a b = H b a) (hsymm₂ : ∀ a b, H₂ a b = H₂ b a)
    (h₁ : ∀ a b x θ, HasDerivAt (fun s => H a b (x, s)) (H₁ a b (x, θ)) θ)
    (h₂ : ∀ a b x θ, HasDerivAt (fun s => H₁ a b (x, s)) (H₂ a b (x, θ)) θ) :
    ∃ (s₀ : ℝ) (ρ σ : (Pt 4 × ℝ) × ℝ → ℝ), 0 < s₀ ∧
      ContDiffOn ℝ ∞ ρ ((Ω ×ˢ Set.univ) ×ˢ Set.Ioo (-s₀) s₀) ∧ ContDiffOn ℝ ∞ σ ((Ω ×ˢ Set.univ) ×ˢ Set.Ioo (-s₀) s₀) ∧
      (∀ x ∈ Ω, ∀ θ s, ρ ((x, θ + 1), s) = ρ ((x, θ), s) ∧ σ ((x, θ + 1), s) = σ ((x, θ), s)) ∧
      (∀ x, x ∉ S → ∀ θ s, σ ((x, θ), s) = 0) ∧ (∀ x ∈ S, ∫ θ in (0:ℝ)..1, σ ((x, θ), 0) = 0) ∧
      (∀ s, 0 < s → s < s₀ → ∀ gs : Pt 4 → Mat4,
        (gs = fun x => g x + Matrix.of fun a b => ((s⁻¹) ^ 2)⁻¹ * H a b (x, s⁻¹ * ℓ x)) → ContDiffOn ℝ ∞ gs Ω →
        ∀ x ∈ Ω, ρ ((x, s⁻¹ * ℓ x), s) = ricci std gs x 0 0 ∧
          σ ((x, s⁻¹ * ℓ x), s) = 8 * Real.pi * √|(gs x).det| * (trT std gs x - trT std g x)) ∧
      ∀ L : Set (Pt 4), IsCompact L → L ⊆ Ω → ∃ Z : Set (Mat4 × Jet1 × Jet2), IsCompact Z ∧ Z ⊆ detSet ∧
        ∀ s, 0 < s → s ≤ s₀ / 2 → ∀ gs : Pt 4 → Mat4,
          (gs = fun x => g x + Matrix.of fun a b => ((s⁻¹) ^ 2)⁻¹ * H a b (x, s⁻¹ * ℓ x)) →
          ∀ x ∈ L, (gs x, j1 std gs x, j2 std gs x) ∈ Z := by
  classical
  have hSc := hS.isClosed
  have hdet : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (hlor x hx).isUnit_det.ne_zero
  obtain ⟨s₀, hs₀, hZd⟩ := exists_s0 hS hSΩ hg hlor (kvec std ℓ) hH hH₁ hH₂ hsymm
  set Φ := oscJ std g (kvec std ℓ) H H₁ H₂ with hΦ
  have hΦs : ContDiffOn ℝ ∞ Φ ((Ω ×ˢ Set.univ) ×ˢ Set.univ) := oscJ_smooth std hΩ hSc hg hH hH₁ hH₂
  have hΦs' : ContDiffOn ℝ ∞ Φ ((Ω ×ˢ Set.univ) ×ˢ Set.Ioo (-s₀) s₀) :=
    hΦs.mono (Set.prod_mono_right (Set.subset_univ _))
  have hmaps : Set.MapsTo Φ ((Ω ×ˢ Set.univ) ×ˢ Set.Ioo (-s₀) s₀) detSet := fun z hz =>
    hZd z.1.1 hz.1.1 z.1.2 z.2 (abs_lt.2 hz.2)
  have htr : ContDiffOn ℝ ∞ (trT std g) Ω := (contDiffOn_energy std hΩ hg hdet).2
  -- the source without the cutoff
  let σ₀ : (Pt 4 × ℝ) × ℝ → ℝ := fun z => 8 * Real.pi * √|(Φ z).1.det| *
    (gtr (Φ z).1 (jetT (Φ z).1 (Φ z).2.1 (Φ z).2.2) - trT std g z.1.1)
  have hoffσ : ∀ x ∈ Ω, x ∉ S → ∀ θ s, σ₀ ((x, θ), s) = 0 := fun x hx hxS θ s => by
    have h1 : Φ ((x, θ), s) = (g x, j1 std g x, j2 std g x) := oscJ_off std hSc hH hH₁ hH₂ hxS θ s
    simp only [σ₀, h1, trT_eq_jet hΩ hg hx (hdet x hx), sub_self, mul_zero]
  have hσ₀ : ∀ x ∈ Ω, ∀ θ s, (if x ∈ S then σ₀ ((x, θ), s) else 0) = σ₀ ((x, θ), s) := fun x hx θ s => by
    by_cases hxS : x ∈ S
    · rw [ite_eq_left hxS]
    · rw [ite_eq_right hxS, hoffσ x hx hxS]
  have hper : ∀ x θ s, Φ ((x, θ + 1), s) = Φ ((x, θ), s) := oscJ_periodic std hSc hH hH₁ hH₂
  refine ⟨s₀, fun z => jetRic (Φ z).1 (Φ z).2.1 (Φ z).2.2 0 0, fun z => if z.1.1 ∈ S then σ₀ z else 0, hs₀,
    (js_ric 0 0).comp hΦs' hmaps, ?_, fun x _ θ s => ?_, fun x hx θ s => ite_eq_right hx, fun x hx => ?_, ?_, ?_⟩
  · have h1 : ContDiffOn ℝ ∞ σ₀ ((Ω ×ˢ Set.univ) ×ˢ Set.Ioo (-s₀) s₀) := by
      refine (contDiffOn_const.mul (contDiffOn_sqrtDet (contDiffOn_fst.comp hΦs' (Set.mapsTo_univ _ _))
        fun z hz => hmaps hz)).mul ((js_tr.comp hΦs' hmaps).sub ?_)
      exact htr.comp (contDiff_fst.comp contDiff_fst).contDiffOn fun z hz => hz.1.1
    exact h1.congr fun z hz => hσ₀ z.1.1 hz.1.1 z.1.2 z.2
  · simp only [σ₀, hper, and_self]
  · -- the mean for `s = 0`
    have hxΩ := hSΩ hx
    have h1 : ∀ θ : ℝ, (if x ∈ S then σ₀ ((x, θ), 0) else 0)
        = 8 * Real.pi * √|(g x).det| * symTr (g x) (kvec std ℓ) (Matrix.of fun a b => H₂ a b (x, θ)) := fun θ => by
      have h2 : Φ ((x, θ), 0) = _ := oscJ_zero std x θ
      have h3 := jetT_add_symbol (hlor x hxΩ).symm (j1 std g x) (j2 std g x) (kvec std ℓ)
        (h := Matrix.of fun a b => H₂ a b (x, θ)) (Matrix.IsSymm.ext fun a b => by
          show H₂ b a (x, θ) = H₂ a b (x, θ); rw [hsymm₂ a b])
      rw [ite_eq_left hx]
      simp only [σ₀, h2]
      have h4 : gtr (g x) (jetT (g x) (j1 std g x) fun c d a b => j2 std g x c d a b
          + kvec std ℓ c * kvec std ℓ d * H₂ a b (x, θ)) = trT std g x
            + symTr (g x) (kvec std ℓ) (Matrix.of fun a b => H₂ a b (x, θ)) := by
        refine (congrArg (gtr (g x)) h3).trans ?_
        rw [gtr_add, trT_eq_jet hΩ hg hxΩ (hdet x hxΩ)]; rfl
      rw [h4, add_sub_cancel_left]
    simp only [h1]
    rw [intervalIntegral.integral_const_mul, symTr_mean (h₁ := fun a b θ => H₁ a b (x, θ)) _ _
      (fun a b θ => h₂ a b x θ) (fun a b => (hH₂ a b).smooth.continuous.comp (by fun_prop)) fun a b => ?_, mul_zero]
    have := (hH₁ a b).periodic x 0
    rwa [zero_add] at this
  · -- the values on the graph
    intro s hs hs' gs hgs hgss x hx
    have h1 : Φ ((x, s⁻¹ * ℓ x), s) = (gs x, j1 std gs x, j2 std gs x) := oscJ_eq std hΩ hSc hg ℓ hH hH₁ h₁ h₂ hs.ne' hgs hx
    have h2 : (gs x).det ≠ 0 := by
      have h3 := hZd x hx (s⁻¹ * ℓ x) s (by rw [abs_of_pos hs]; exact hs')
      rw [h1] at h3; exact h3
    constructor
    · simp only [h1]
      exact (B2_ricci std ((hgss.contDiffAt (hΩ.mem_nhds hx)).of_le two_le_top) h2 0 0).symm
    · simp only [hσ₀ x hx]
      simp only [σ₀, h1, trT_eq_jet hΩ hgss hx h2]
  · -- the compact set of jets
    intro L hL hLΩ
    refine ⟨Φ '' ((L ×ˢ Set.Icc (0:ℝ) 1) ×ˢ Set.Icc (0:ℝ) (s₀ / 2)),
      ((hL.prod isCompact_Icc).prod isCompact_Icc).image_of_continuousOn (hΦs.continuousOn.mono fun z hz =>
        ⟨⟨hLΩ hz.1.1, Set.mem_univ _⟩, Set.mem_univ _⟩), ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hZd z.1.1 (hLΩ hz.1.1) z.1.2 z.2 (by rw [abs_of_nonneg hz.2.1]; linarith [hz.2.2])
    · intro s hs hs' gs hgs x hx
      refine ⟨((x, Int.fract (s⁻¹ * ℓ x)), s), ⟨⟨hx, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hs.le, hs'⟩, ?_⟩
      exact (oscJ_fract std hSc hH hH₁ hH₂ x _ s).trans (oscJ_eq std hΩ hSc hg ℓ hH hH₁ h₁ h₂ hs.ne' hgs (hLΩ hx))

/-! ## 6. The estimates of the correction at one point -/

/-- Second derivatives of a product. -/
lemma pd_mul2 {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) {V F : Pt 4 → ℝ} (hV : ContDiffOn ℝ ∞ V Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    {x : Pt 4} (hx : x ∈ Ω) :
    (∀ d, pd std d (fun y => V y * F y) x = pd std d V x * F x + V x * pd std d F x) ∧
    ∀ c d, pd std c (pd std d fun y => V y * F y) x = pd std c (pd std d V) x * F x + pd std d V x * pd std c F x
      + (pd std c V x * pd std d F x + V x * pd std c (pd std d F) x) := by
  have hd : ∀ {G : Pt 4 → ℝ}, ContDiffOn ℝ ∞ G Ω → ∀ y ∈ Ω, DifferentiableAt ℝ G y := fun hG y hy =>
    (hG.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have h1 : ∀ y ∈ Ω, ∀ d, pd std d (fun y => V y * F y) y = pd std d V y * F y + V y * pd std d F y := fun y hy d =>
    pd_mul std (hd hV y hy) (hd hF y hy)
  refine ⟨h1 x hx, fun c d => ?_⟩
  have h2 : (pd std d fun y => V y * F y) =ᶠ[nhds x] fun y => pd std d V y * F y + V y * pd std d F y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact h1 y hy d
  have k1 := hd (contDiffOn_pd std hΩ hV d) x hx
  have k2 := hd (contDiffOn_pd std hΩ hF d) x hx
  rw [pd_congr std h2, pd_add std (k1.fun_mul (hd hF x hx)) ((hd hV x hx).fun_mul k2), pd_mul std k1 (hd hF x hx),
    pd_mul std (hd hV x hx) k2]

lemma addE_apply (f : ℝ) (g : Mat4) (a b : Fin 4) :
    addE f g a b = g a b + f * (dyad (Pi.single 1 1 : Vec4) a b) := rfl

lemma dyad_single_le (a b : Fin 4) : |dyad (Pi.single 1 1 : Vec4) a b| ≤ 1 := by
  rw [dyad_apply, abs_mul]
  have h : ∀ i : Fin 4, |(Pi.single 1 1 : Vec4) i| ≤ 1 := fun i => by
    by_cases hi : i = 1
    · subst hi; simp
    · simp [Pi.single_eq_of_ne hi]
  exact (mul_le_mul (h a) (h b) (abs_nonneg _) zero_le_one).trans (by norm_num)

/-- **The size of the correction** `(F/√|g|) dx¹dx¹` at one point. -/
lemma correction_size {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) {g : Pt 4 → Mat4} {F : Pt 4 → ℝ} (hg : ContDiffOn ℝ ∞ g Ω)
    (hd : ∀ x ∈ Ω, (g x).det ≠ 0) (hF : ContDiffOn ℝ ∞ F Ω) {x : Pt 4} (hx : x ∈ Ω) {R e q : ℝ} (hR : 1 ≤ R)
    (r0 : |vol (g x)| ≤ R) (r1 : ∀ a, |pd std a (fun y => vol (g y)) x| ≤ R)
    (r2 : ∀ c d, |pd std c (pd std d fun y => vol (g y)) x| ≤ R) (f0 : |F x| ≤ e) (f1 : ∀ a, |pd std a F x| ≤ e)
    (f2 : ∀ c d, |vol (g x) * pd std c (pd std d F) x| ≤ R * e + q) :
    C1Le std g (fun y => addE (vol (g y) * F y) (g y)) x (4 * (R * e)) ∧
    D2Le std g (fun y => addE (vol (g y) * F y) (g y)) x (4 * (R * e) + q) := by
  have hV : ContDiffOn ℝ ∞ (fun y => vol (g y)) Ω := vol_smooth.comp hg fun y hy => hd y hy
  have he : 0 ≤ e := (abs_nonneg _).trans f0
  have hRe : 0 ≤ R * e := by positivity
  obtain ⟨p1, p2⟩ := pd_mul2 hΩ hV hF hx
  have hu : ContDiffOn ℝ ∞ (fun y => vol (g y) * F y) Ω := hV.mul hF
  have hdif : ∀ {G : Pt 4 → ℝ}, ContDiffOn ℝ ∞ G Ω → ∀ y ∈ Ω, DifferentiableAt ℝ G y := fun hG y hy =>
    (hG.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have hgab := fun a b => contDiffOn_entry hg a b
  have q1 : ∀ y ∈ Ω, ∀ d a b, pd std d (fun y => addE (vol (g y) * F y) (g y) a b) y
      = pd std d (fun y => g y a b) y + dyad (Pi.single 1 1 : Vec4) a b * pd std d (fun y => vol (g y) * F y) y :=
    fun y hy d a b => by
      have h1 : (fun y => addE (vol (g y) * F y) (g y) a b)
          = fun y => g y a b + dyad (Pi.single 1 1 : Vec4) a b * (vol (g y) * F y) := by
        funext y; rw [addE_apply, mul_comm (vol (g y) * F y)]
      rw [h1, pd_add std (hdif (hgab a b) y hy) ((hdif hu y hy).const_mul _), pd_const_mul std _ (hdif hu y hy)]
  have q2 : ∀ c d a b, pd std c (pd std d fun y => addE (vol (g y) * F y) (g y) a b) x
      = pd std c (pd std d fun y => g y a b) x
        + dyad (Pi.single 1 1 : Vec4) a b * pd std c (pd std d fun y => vol (g y) * F y) x := fun c d a b => by
    have h2 : (pd std d fun y => addE (vol (g y) * F y) (g y) a b) =ᶠ[nhds x] fun y => pd std d (fun y => g y a b) y
        + dyad (Pi.single 1 1 : Vec4) a b * pd std d (fun y => vol (g y) * F y) y := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact q1 y hy d a b
    have k2 := hdif (contDiffOn_pd std hΩ hu d) x hx
    rw [pd_congr std h2, pd_add std (hdif (contDiffOn_pd std hΩ (hgab a b) d) x hx) (k2.const_mul _),
      pd_const_mul std _ k2]
  have one : ∀ {a b : Fin 4} {t y : ℝ}, |t| ≤ y → |dyad (Pi.single 1 1 : Vec4) a b * t| ≤ y := fun {a b t y} h => by
    have := D1_mul (dyad_single_le a b) h; rwa [one_mul] at this
  refine ⟨⟨fun a b => ?_, fun d a b => ?_⟩, fun c d a b => ?_⟩
  · show |g x a b + vol (g x) * F x * dyad (Pi.single 1 1 : Vec4) a b - g x a b| ≤ _
    rw [add_sub_cancel_left, mul_comm]
    exact one ((D1_mul r0 f0).trans (by linarith))
  · rw [q1 x hx, add_sub_cancel_left]
    refine one ?_
    rw [p1]
    refine (abs_add_le _ _).trans ?_
    linarith [D1_mul (r1 d) f0, D1_mul r0 (f1 d)]
  · rw [q2, add_sub_cancel_left]
    refine one ?_
    rw [p2]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
    linarith [D1_mul (r2 c d) f0, D1_mul (r1 d) (f1 c), D1_mul (r1 c) (f1 d), f2 c d]

end Exact
end Flexibility
