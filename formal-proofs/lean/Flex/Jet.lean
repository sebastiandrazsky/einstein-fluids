import Flex.Calc

/-!
# Group B: the Einstein tensor as a function of the 2-jet of the metric

`p d a b = ∂_d g_ab`, `s c d a b = ∂_c ∂_d g_ab`. The energy tensor is an explicit function `jetT g p s`,
continuous where `det g ≠ 0` and affine in `s`. The coefficients of `s` are the principal symbol.
-/

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

/-- First derivatives of a metric: `p d a b = ∂_d g_ab`. -/
abbrev Jet1 := Fin 4 → Fin 4 → Fin 4 → ℝ
/-- Second derivatives of a metric: `s c d a b = ∂_c ∂_d g_ab`. -/
abbrev Jet2 := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ

/-- `Γ^a_{bc}` from the 1-jet. -/
def jetChr (g : Mat4) (p : Jet1) (a b c : Fin 4) : ℝ :=
  1 / 2 * ∑ d, g⁻¹ a d * (p b d c + p c d b - p d b c)

/-- `∂_e Γ^a_{bc}` from the 2-jet; `∂_e g^{ad} = - g^{am} ∂_e g_{mn} g^{nd}`. -/
def jetDChr (g : Mat4) (p : Jet1) (s : Jet2) (e a b c : Fin 4) : ℝ :=
  1 / 2 * ∑ d, (-(∑ m, ∑ n, g⁻¹ a m * p e m n * g⁻¹ n d) * (p b d c + p c d b - p d b c)
    + g⁻¹ a d * (s e b d c + s e c d b - s e d b c))

/-- `R_{bc}` from the 2-jet. -/
def jetRic (g : Mat4) (p : Jet1) (s : Jet2) (b c : Fin 4) : ℝ :=
  ∑ a, jetDChr g p s a a b c - ∑ a, jetDChr g p s c a b a
    + ∑ a, ∑ d, (jetChr g p a a d * jetChr g p d b c - jetChr g p a c d * jetChr g p d b a)

/-- `T^{ab}` from a tensor in the place of `R_{ab}`: raise the indices of `(R_ab - ½ R g_ab)/8π`. -/
def einOfRic (g : Mat4) (R : Fin 4 → Fin 4 → ℝ) : Mat4 :=
  (8 * Real.pi)⁻¹ • Matrix.of fun a b => ∑ c, ∑ d, g⁻¹ a c * g⁻¹ b d *
    (R c d - 1 / 2 * (∑ i, ∑ j, g⁻¹ i j * R i j) * g c d)

/-- `T^{ab}` from the 2-jet. -/
def jetT (g : Mat4) (p : Jet1) (s : Jet2) : Mat4 := einOfRic g (jetRic g p s)

/-- The 1-jet and the 2-jet of a metric at a point. -/
def j1 {m : ℕ} (P : Fin 4 → Pt m) (g : Pt m → Mat4) (x : Pt m) : Jet1 :=
  fun d a b => pd P d (fun y => g y a b) x
def j2 {m : ℕ} (P : Fin 4 → Pt m) (g : Pt m → Mat4) (x : Pt m) : Jet2 :=
  fun c d a b => pd P c (pd P d fun y => g y a b) x

variable {m : ℕ} (P : Fin 4 → Pt m)

/-! Helper lemmas for B1. -/

theorem B1_entry {g : Pt m → Mat4} {x : Pt m} (hg : DifferentiableAt ℝ g x) (a b : Fin 4) :
    DifferentiableAt ℝ (fun y => g y a b) x :=
  differentiableAt_pi.1 (differentiableAt_pi.1 hg a) b

theorem B1_entry2 {g : Pt m → Mat4} {x : Pt m} (hg : ContDiffAt ℝ 2 g x) (a b : Fin 4) :
    ContDiffAt ℝ 2 (fun y => g y a b) x :=
  contDiffAt_pi.1 (contDiffAt_pi.1 hg a) b

theorem B1_pd_differentiableAt {F : Pt m → ℝ} {x : Pt m} (h : ContDiffAt ℝ 2 F x) (a : Fin 4) :
    DifferentiableAt ℝ (pd P a F) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ F) x := h.fderiv_right (by norm_num)
  exact (h1.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)

theorem B1_det {g : Pt m → Mat4} {x : Pt m} (h : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x) :
    DifferentiableAt ℝ (fun y => (g y).det) x := by
  simp only [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.const_smul ?_ _
  have h1 := (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i y => g y (σ i) i)
    fun i _ => (h (σ i) i).hasFDerivAt).differentiableAt
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp)

theorem B1_inv {g : Pt m → Mat4} {x : Pt m} (h : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x)
    (hd : (g x).det ≠ 0) (a b : Fin 4) : DifferentiableAt ℝ (fun y => (g y)⁻¹ a b) x := by
  have h1 : (fun y => (g y)⁻¹ a b) = fun y => ((g y).det)⁻¹ * ((g y).updateRow b (Pi.single a 1)).det := by
    ext y; rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', Matrix.adjugate_apply, smul_eq_mul]
  rw [h1]
  refine ((B1_det h).inv hd).mul (B1_det (g := fun y => (g y).updateRow b (Pi.single a 1)) fun c d => ?_)
  by_cases hc : c = b
  · subst hc; simp
  · simp only [Matrix.updateRow_ne hc]; exact h c d

/-- Derivative of the inverse matrix, by components. -/
theorem pd_inv {g : Pt m → Mat4} {x : Pt m} (hg : DifferentiableAt ℝ g x) (hd : (g x).det ≠ 0)
    (e a d : Fin 4) :
    DifferentiableAt ℝ (fun y => (g y)⁻¹ a d) x ∧
    pd P e (fun y => (g y)⁻¹ a d) x
      = -(∑ m, ∑ n, (g x)⁻¹ a m * pd P e (fun y => g y m n) x * (g x)⁻¹ n d) := by
  have h := B1_entry hg
  have hinv := B1_inv h hd
  refine ⟨hinv a d, ?_⟩
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.2 hd
  set D : Mat4 := Matrix.of fun p q => pd P e (fun y => (g y)⁻¹ p q) x with hD
  set Q : Mat4 := Matrix.of fun p q => pd P e (fun y => g y p q) x with hQ
  have h1 : D * g x + (g x)⁻¹ * Q = 0 := by
    ext p q
    have h2 : pd P e (fun y => ∑ r, (g y)⁻¹ p r * g y r q) x = 0 := by
      rw [← pd_const P e ((1 : Mat4) p q) x]
      refine pd_congr P ?_
      filter_upwards [(B1_det h).continuousAt.eventually_ne hd] with y hy
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hy)]
    rw [pd_sum P _ fun r _ => (hinv p r).fun_mul (h r q)] at h2
    simp only [pd_mul P (hinv _ _) (h _ _), Finset.sum_add_distrib] at h2
    simpa [Matrix.add_apply, Matrix.mul_apply, hD, hQ] using h2
  have h3 : D = -((g x)⁻¹ * Q * (g x)⁻¹) := by
    have h4 : D * g x = -((g x)⁻¹ * Q) := by rw [eq_neg_iff_add_eq_zero]; exact h1
    calc D = D * g x * (g x)⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = _ := by rw [h4, Matrix.neg_mul]
  have h5 : D a d = -((g x)⁻¹ * Q * (g x)⁻¹) a d := by rw [h3]; rfl
  have h6 : ((g x)⁻¹ * Q * (g x)⁻¹) a d
      = ∑ m, ∑ n, (g x)⁻¹ a m * pd P e (fun y => g y m n) x * (g x)⁻¹ n d := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  rw [← h6, ← h5]; rfl

/-- **B1.** Christoffel symbols and their first derivatives from the jet. -/
theorem pd_christoffel {g : Pt m → Mat4} {x : Pt m} (hg : ContDiffAt ℝ 2 g x) (hd : (g x).det ≠ 0)
    (e a b c : Fin 4) :
    christoffel P g x a b c = jetChr (g x) (j1 P g x) a b c ∧
    pd P e (fun y => christoffel P g y a b c) x = jetDChr (g x) (j1 P g x) (j2 P g x) e a b c := by
  refine ⟨rfl, ?_⟩
  have h1 : DifferentiableAt ℝ g x := hg.differentiableAt two_ne_zero
  have hinv := fun a d => pd_inv P h1 hd e a d
  have h2 : ∀ f a b, DifferentiableAt ℝ (pd P f fun y => g y a b) x := fun f a b =>
    B1_pd_differentiableAt P (B1_entry2 hg a b) f
  have h3 : ∀ d, DifferentiableAt ℝ (fun y => pd P b (fun y => g y d c) y + pd P c (fun y => g y d b) y
      - pd P d (fun y => g y b c) y) x := fun d => ((h2 _ _ _).fun_add (h2 _ _ _)).fun_sub (h2 _ _ _)
  unfold christoffel
  rw [pd_const_mul P _ (DifferentiableAt.fun_sum fun d _ => (hinv a d).1.fun_mul (h3 d)),
    pd_sum P _ fun d _ => (hinv a d).1.fun_mul (h3 d), jetDChr]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pd_mul P (hinv a d).1 (h3 d), pd_sub P ((h2 _ _ _).fun_add (h2 _ _ _)) (h2 _ _ _),
    pd_add P (h2 _ _ _) (h2 _ _ _), (hinv a d).2]
  rfl

/-! Helper lemmas for B2. -/

theorem B2_ricci {g : Pt m → Mat4} {x : Pt m} (hg : ContDiffAt ℝ 2 g x) (hd : (g x).det ≠ 0) (b c : Fin 4) :
    ricci P g x b c = jetRic (g x) (j1 P g x) (j2 P g x) b c := by
  unfold ricci jetRic
  simp only [fun e a b c => (pd_christoffel P hg hd e a b c).2, fun a b c => (pd_christoffel P hg hd 0 a b c).1]

/-- **B2.** The energy tensor of a `C²` metric is `jetT` of its 2-jet. -/
theorem energy_eq_jet {g : Pt m → Mat4} {x : Pt m} (hg : ContDiffAt ℝ 2 g x) (hd : (g x).det ≠ 0) :
    energy P g x = jetT (g x) (j1 P g x) (j2 P g x) := by
  unfold energy jetT einOfRic einstein einsteinLow scalarCurv
  simp only [B2_ricci P hg hd]

/-! Helper lemmas for B3. -/

section
variable {z : Mat4 × Jet1 × Jet2}

theorem B3_g (a b : Fin 4) : ContinuousAt (fun z : Mat4 × Jet1 × Jet2 => z.1 a b) z :=
  tendsto_entry (A := fun z : Mat4 × Jet1 × Jet2 => z.1) (continuous_fst.tendsto z) a b

theorem B3_inv (hd : z.1.det ≠ 0) (a b : Fin 4) :
    ContinuousAt (fun z : Mat4 × Jet1 × Jet2 => z.1⁻¹ a b) z :=
  tendsto_entry (tendsto_matInv (A := fun z : Mat4 × Jet1 × Jet2 => z.1) (continuous_fst.tendsto z) hd) a b

theorem B3_p (d a b : Fin 4) : ContinuousAt (fun z : Mat4 × Jet1 × Jet2 => z.2.1 d a b) z := by
  have h : Continuous fun z : Mat4 × Jet1 × Jet2 => z.2.1 := continuous_fst.comp continuous_snd
  exact ((continuous_apply b).comp ((continuous_apply a).comp ((continuous_apply d).comp h))).continuousAt

theorem B3_s (c d a b : Fin 4) : ContinuousAt (fun z : Mat4 × Jet1 × Jet2 => z.2.2 c d a b) z := by
  have h : Continuous fun z : Mat4 × Jet1 × Jet2 => z.2.2 := continuous_snd.comp continuous_snd
  exact ((continuous_apply b).comp ((continuous_apply a).comp ((continuous_apply d).comp
    ((continuous_apply c).comp h)))).continuousAt

theorem B3_sum {f : Fin 4 → Mat4 × Jet1 × Jet2 → ℝ} (h : ∀ i, ContinuousAt (f i) z) :
    ContinuousAt (fun z => ∑ i, f i z) z :=
  tendsto_finsetSum _ fun i _ => h i

theorem B3_chr (hd : z.1.det ≠ 0) (a b c : Fin 4) :
    ContinuousAt (fun z : Mat4 × Jet1 × Jet2 => jetChr z.1 z.2.1 a b c) z := by
  unfold jetChr
  exact continuousAt_const.mul (B3_sum fun d => (B3_inv hd a d).mul
    (((B3_p b d c).add (B3_p c d b)).sub (B3_p d b c)))

theorem B3_dchr (hd : z.1.det ≠ 0) (e a b c : Fin 4) :
    ContinuousAt (fun z : Mat4 × Jet1 × Jet2 => jetDChr z.1 z.2.1 z.2.2 e a b c) z := by
  unfold jetDChr
  exact continuousAt_const.mul (B3_sum fun d =>
    ((B3_sum fun m => B3_sum fun n => ((B3_inv hd a m).mul (B3_p e m n)).mul (B3_inv hd n d)).neg.mul
      (((B3_p b d c).add (B3_p c d b)).sub (B3_p d b c))).add
    ((B3_inv hd a d).mul (((B3_s e b d c).add (B3_s e c d b)).sub (B3_s e d b c))))

theorem B3_ric (hd : z.1.det ≠ 0) (b c : Fin 4) :
    ContinuousAt (fun z : Mat4 × Jet1 × Jet2 => jetRic z.1 z.2.1 z.2.2 b c) z := by
  unfold jetRic
  exact ((B3_sum fun a => B3_dchr hd a a b c).sub (B3_sum fun a => B3_dchr hd c a b a)).add
    (B3_sum fun a => B3_sum fun d => ((B3_chr hd a a d).mul (B3_chr hd d b c)).sub
      ((B3_chr hd a c d).mul (B3_chr hd d b a)))

theorem B3_entry (hd : z.1.det ≠ 0) (a b : Fin 4) :
    ContinuousAt (fun z : Mat4 × Jet1 × Jet2 => jetT z.1 z.2.1 z.2.2 a b) z := by
  have h : ∀ z : Mat4 × Jet1 × Jet2, jetT z.1 z.2.1 z.2.2 a b = (8 * Real.pi)⁻¹ *
      ∑ c, ∑ d, z.1⁻¹ a c * z.1⁻¹ b d * (jetRic z.1 z.2.1 z.2.2 c d
        - 1 / 2 * (∑ i, ∑ j, z.1⁻¹ i j * jetRic z.1 z.2.1 z.2.2 i j) * z.1 c d) := fun z => rfl
  simp only [h]
  exact continuousAt_const.mul (B3_sum fun c => B3_sum fun d => ((B3_inv hd a c).mul (B3_inv hd b d)).mul
    ((B3_ric hd c d).sub ((continuousAt_const.mul
      (B3_sum fun i => B3_sum fun j => (B3_inv hd i j).mul (B3_ric hd i j))).mul (B3_g c d))))

end

/-- **B3.** `jetT` is continuous where `det g ≠ 0`. -/
theorem jetT_continuousAt {z : Mat4 × Jet1 × Jet2} (hd : z.1.det ≠ 0) :
    ContinuousAt (fun z : Mat4 × Jet1 × Jet2 => jetT z.1 z.2.1 z.2.2) z :=
  tendsto_mat.2 fun a b => B3_entry hd a b

/-! Helper lemmas for B3u. -/

/-- The distance of two jets from the differences of the components. -/
theorem B3u_dist (z : Mat4 × Jet1 × Jet2) (g : Mat4) (p : Jet1) (s : Jet2) {δ ε : ℝ} (h0 : 0 < ε) (h2 : δ < ε)
    (hg : MLe (g - z.1) δ) (hp : ∀ d a b, |p d a b - z.2.1 d a b| ≤ δ)
    (hs : ∀ c d a b, |s c d a b - z.2.2 c d a b| ≤ δ) : dist z (g, p, s) < ε := by
  have e1 : dist z.1 g < ε := by
    rw [dist_comm, dist_eq_norm, Matrix.norm_lt_iff h0]
    intro i j
    exact (hg i j).trans_lt h2
  have e2 : dist z.2.1 p < ε := by
    rw [dist_comm]
    refine (dist_pi_lt_iff h0).2 fun i => (dist_pi_lt_iff h0).2 fun j => (dist_pi_lt_iff h0).2 fun k => ?_
    rw [Real.dist_eq]; exact (hp i j k).trans_lt h2
  have e3 : dist z.2.2 s < ε := by
    rw [dist_comm]
    refine (dist_pi_lt_iff h0).2 fun i => (dist_pi_lt_iff h0).2 fun j => (dist_pi_lt_iff h0).2 fun k =>
      (dist_pi_lt_iff h0).2 fun l => ?_
    rw [Real.dist_eq]; exact (hs i j k l).trans_lt h2
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_lt e1 (max_lt e2 e3)

/-- Uniform continuity near a compact set, for functions with values in a metric space. -/
theorem B3u_near {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {Z : Set X} (hZ : IsCompact Z) {F : X → Y}
    (hF : ∀ z ∈ Z, ContinuousAt F z) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ z ∈ Z, ∀ z', dist z z' < δ → dist (F z) (F z') < η := by
  have h3 := hZ.uniformContinuousAt_of_continuousAt F hF (Metric.dist_mem_uniformity hη)
  obtain ⟨δ, h4, h5⟩ := Metric.mem_uniformity_dist.1 h3
  exact ⟨δ, h4, fun z hz z' h => h5 h hz⟩

/-- **B3'.** Uniform continuity near a compact set of jets (`IsCompact.uniformContinuousAt_of_continuousAt`). -/
theorem jetT_uniform {Z : Set (Mat4 × Jet1 × Jet2)} (hZ : IsCompact Z) (hd : ∀ z ∈ Z, z.1.det ≠ 0) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ z ∈ Z, ∀ (g : Mat4) (p : Jet1) (s : Jet2), MLe (g - z.1) δ →
      (∀ d a b, |p d a b - z.2.1 d a b| ≤ δ) → (∀ c d a b, |s c d a b - z.2.2 c d a b| ≤ δ) →
      MLe (jetT g p s - jetT z.1 z.2.1 z.2.2) η := by
  obtain ⟨δ, h4, h5⟩ := B3u_near hZ (fun z hz => jetT_continuousAt (hd z hz)) hη
  refine ⟨δ / 2, half_pos h4, fun z hz g p s hg hp hs => ?_⟩
  have h6 := h5 z hz (g, p, s) (B3u_dist z g p s h4 (half_lt_self h4) hg hp hs)
  rw [dist_comm, dist_eq_norm] at h6
  exact fun a b => ((Matrix.norm_lt_iff hη).1 h6 a b).le

/-- The change of `R_{ab}` if `k_c k_d h_ab` is added to `∂_c ∂_d g_ab`: formula (4.8). -/
def ricSymbol (g : Mat4) (k : Vec4) (h : Mat4) (a b : Fin 4) : ℝ :=
  1 / 2 * (k a * ∑ c, (g⁻¹ *ᵥ k) c * h b c + k b * ∑ c, (g⁻¹ *ᵥ k) c * h a c - ip g⁻¹ k k * h a b
    - k a * k b * ∑ c, ∑ d, g⁻¹ c d * h c d)

/-! Helper lemmas for B4. -/

theorem B4_dchr (g : Mat4) (p : Jet1) (s : Jet2) (k : Vec4) (h : Mat4) (e a b c : Fin 4) :
    jetDChr g p (fun c d a b => s c d a b + k c * k d * h a b) e a b c = jetDChr g p s e a b c
      + 1 / 2 * ∑ d, g⁻¹ a d * (k e * k b * h d c + k e * k c * h d b - k e * k d * h b c) := by
  unfold jetDChr
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun d _ => by ring

theorem B4_sharp (g : Mat4) (k : Vec4) (h : Fin 4 → ℝ) :
    ∑ c, (g⁻¹ *ᵥ k) c * h c = ∑ c, ∑ d, g⁻¹ c d * (k d * h c) := by
  simp only [mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

theorem B4_ric {g : Mat4} (hg : g.IsSymm) (p : Jet1) (s : Jet2) (k : Vec4) {h : Mat4} (hh : h.IsSymm)
    (b c : Fin 4) : jetRic g p (fun c d a b => s c d a b + k c * k d * h a b) b c
      = jetRic g p s b c + ricSymbol g k h b c := by
  have hGi : ∀ a b, g⁻¹ a b = g⁻¹ b a := fun a b => (inv_isSymm hg).apply b a
  have key : (∑ a, 1 / 2 * ∑ d, g⁻¹ a d * (k a * k b * h d c + k a * k c * h d b - k a * k d * h b c))
      - ∑ a, 1 / 2 * ∑ d, g⁻¹ a d * (k c * k b * h d a + k c * k a * h d b - k c * k d * h b a)
      = ricSymbol g k h b c := by
    have e1 : ∑ a, (g⁻¹ *ᵥ k) a * h c a = ∑ a, ∑ d, g⁻¹ a d * (k a * h d c) := by
      rw [B4_sharp, Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by rw [hGi a d, hh.apply d c]
    have e2 : ∑ a, (g⁻¹ *ᵥ k) a * h b a = ∑ a, ∑ d, g⁻¹ a d * (k d * h b a) := B4_sharp g k (h b)
    have e3 : ip g⁻¹ k k = ∑ a, ∑ d, g⁻¹ a d * (k a * k d) := ip_eq_sum _ _ _
    have e4 : ∑ a, ∑ d, g⁻¹ a d * h a d = ∑ a, ∑ d, g⁻¹ a d * h d a :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by rw [hh.apply d a]
    unfold ricSymbol
    rw [e1, e2, e3, e4]
    simp only [← Finset.mul_sum, ← mul_sub]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring
  unfold jetRic
  simp only [B4_dchr, Finset.sum_add_distrib]
  rw [← key]; ring

theorem B4_ein (g : Mat4) (R R' : Fin 4 → Fin 4 → ℝ) :
    einOfRic g (fun a b => R a b + R' a b) = einOfRic g R + einOfRic g R' := by
  have h0 : (∑ i, ∑ j, g⁻¹ i j * (R i j + R' i j)) = (∑ i, ∑ j, g⁻¹ i j * R i j) + ∑ i, ∑ j, g⁻¹ i j * R' i j := by
    simp only [mul_add, Finset.sum_add_distrib]
  unfold einOfRic
  rw [← smul_add, h0]
  generalize (∑ i, ∑ j, g⁻¹ i j * R i j) = r
  generalize (∑ i, ∑ j, g⁻¹ i j * R' i j) = r'
  congr 1
  ext a b
  simp only [Matrix.of_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

/-- **B4.** `jetT` is affine in the second derivatives, with the symbol of (4.8). -/
theorem jetT_add_symbol {g : Mat4} (hg : g.IsSymm) (p : Jet1) (s : Jet2) (k : Vec4) {h : Mat4} (hh : h.IsSymm) :
    jetT g p (fun c d a b => s c d a b + k c * k d * h a b) = jetT g p s + einOfRic g (ricSymbol g k h) := by
  unfold jetT
  rw [← B4_ein]
  congr 1
  ext b c
  exact B4_ric hg p s k hh b c

/-- The amplitude (4.7) of the metric perturbation that produces `X`: `-(16π/k²) g_ac g_bd X^{cd}`. -/
def ampH (g : Mat4) (k : Vec4) (X : Mat4) : Mat4 := (-(16 * Real.pi) / ip g⁻¹ k k) • (g * X * g)

/-! Helper lemmas for B5. -/

/-- Raising both indices of `u_c v_d`. -/
lemma B5_raise_vec (G : Mat4) (u v : Vec4) (a b : Fin 4) :
    ∑ c, ∑ d, G a c * G b d * (u c * v d) = (G *ᵥ u) a * (G *ᵥ v) b := by
  simp only [mulVec, dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

/-- Raising both indices as a matrix product. -/
lemma B5_raise_mat {G : Mat4} (hG : G.IsSymm) (M : Mat4) (a b : Fin 4) :
    ∑ c, ∑ d, G a c * G b d * M c d = (G * M * G) a b := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
  rw [hG.apply d b]; ring

lemma B5_raise_low {g : Mat4} (hg : g.IsSymm) (hd : IsUnit g.det) (X : Mat4) (a b : Fin 4) :
    ∑ c, ∑ d, g⁻¹ a c * g⁻¹ b d * (g * X * g) c d = X a b := by
  rw [B5_raise_mat (inv_isSymm hg)]
  have h : g⁻¹ * (g * X * g) * g⁻¹ = X := by
    calc g⁻¹ * (g * X * g) * g⁻¹ = (g⁻¹ * g) * X * (g * g⁻¹) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [Matrix.nonsing_inv_mul g hd, Matrix.mul_nonsing_inv g hd, Matrix.one_mul, Matrix.mul_one]
  rw [h]

lemma B5_raise_g {g : Mat4} (hg : g.IsSymm) (hd : IsUnit g.det) (a b : Fin 4) :
    ∑ c, ∑ d, g⁻¹ a c * g⁻¹ b d * g c d = g⁻¹ a b := by
  rw [B5_raise_mat (inv_isSymm hg), Matrix.nonsing_inv_mul g hd, Matrix.one_mul]

/-- `g^{ij} u_i v_j = u · g⁻¹ v`. -/
lemma B5_contract_vec (G : Mat4) (u v : Vec4) : ∑ i, ∑ j, G i j * (u i * v j) = u ⬝ᵥ (G *ᵥ v) :=
  (ip_eq_sum G u v).symm

lemma B5_trace_mul (A B : Mat4) : (A * B).trace = ∑ i, ∑ j, A i j * B j i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- `g^{ij} (g X g)_{ij} = tr X`. -/
lemma B5_contract_low {g : Mat4} (hg : g.IsSymm) (hd : IsUnit g.det) (X : Mat4) :
    ∑ i, ∑ j, g⁻¹ i j * (g * X * g) i j = gtr g X := by
  have h1 : ∑ i, ∑ j, g⁻¹ i j * (g * X * g) i j = (g⁻¹ * (g * X * g)).trace := by
    rw [B5_trace_mul, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
      rw [(inv_isSymm hg).apply j i]
  have h2 : gtr g X = (X * g).trace := by
    rw [B5_trace_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hg.apply i j]; ring
  rw [h1, h2, Matrix.mul_assoc g X g, ← Matrix.mul_assoc g⁻¹ g, Matrix.nonsing_inv_mul g hd, Matrix.one_mul]

/-- The symbol of `ampH`, for `tr X = 0`. -/
lemma B5_ric {g : Mat4} (hg : g.IsSymm) (hd : IsUnit g.det) (k : Vec4) {X : Mat4}
    (htr : gtr g X = 0) (c d : Fin 4) :
    ricSymbol g k (ampH g k X) c d = 1 / 2 * (-(16 * Real.pi) / ip g⁻¹ k k) *
      (k c * (g *ᵥ (X *ᵥ k)) d + (g *ᵥ (X *ᵥ k)) c * k d - ip g⁻¹ k k * (g * X * g) c d) := by
  set t : ℝ := -(16 * Real.pi) / ip g⁻¹ k k with ht
  have e1 : ∀ b, ∑ c, (g⁻¹ *ᵥ k) c * ampH g k X b c = t * (g *ᵥ (X *ᵥ k)) b := fun b => by
    have h1 : (g * X * g) *ᵥ (g⁻¹ *ᵥ k) = g *ᵥ (X *ᵥ k) := by
      rw [← Matrix.mulVec_mulVec, mulVec_inv_mulVec hd, ← Matrix.mulVec_mulVec]
    rw [← h1]
    simp only [ampH, ← ht, Matrix.smul_apply, smul_eq_mul]
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by ring
  have e2 : ∑ c, ∑ d, g⁻¹ c d * ampH g k X c d = 0 := by
    have h1 : ∑ c, ∑ d, g⁻¹ c d * ampH g k X c d = t * ∑ i, ∑ j, g⁻¹ i j * (g * X * g) i j := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [ampH, ← ht, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h1, B5_contract_low hg hd, htr, mul_zero]
  have e3 : ampH g k X c d = t * (g * X * g) c d := by
    simp only [ampH, ← ht, Matrix.smul_apply, smul_eq_mul]
  unfold ricSymbol
  rw [e1, e1, e2, e3]; ring

set_option linter.unusedVariables false in
/-- **B5.** The symbol applied to `ampH`: it is `X` up to terms with `ξ^a = X^{ab} k_b`. Exact identity
(tested numerically). For `X k = 0` it is a right inverse of the symbol. -/
theorem symbol_ampH {g : Mat4} (hg : g.IsSymm) (hd : IsUnit g.det) {k : Vec4} (hk : ip g⁻¹ k k ≠ 0) {X : Mat4}
    (hX : X.IsSymm) (htr : gtr g X = 0) (a b : Fin 4) :
    einOfRic g (ricSymbol g k (ampH g k X)) a b = X a b
      - ((g⁻¹ *ᵥ k) a * (X *ᵥ k) b + (X *ᵥ k) a * (g⁻¹ *ᵥ k) b) / ip g⁻¹ k k
      + g⁻¹ a b * (k ⬝ᵥ (X *ᵥ k)) / ip g⁻¹ k k := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hxi : g⁻¹ *ᵥ (g *ᵥ (X *ᵥ k)) = X *ᵥ k := inv_mulVec_mulVec hd _
  set t : ℝ := -(16 * Real.pi) / ip g⁻¹ k k with ht
  set q : ℝ := ip g⁻¹ k k with hq
  -- the scalar curvature
  have hs : ∑ i, ∑ j, g⁻¹ i j * ricSymbol g k (ampH g k X) i j = t * (k ⬝ᵥ (X *ᵥ k)) := by
    have h1 : ∀ i j, g⁻¹ i j * ricSymbol g k (ampH g k X) i j
        = 1 / 2 * t * (g⁻¹ i j * (k i * (g *ᵥ (X *ᵥ k)) j) + g⁻¹ i j * ((g *ᵥ (X *ᵥ k)) i * k j)
          - q * (g⁻¹ i j * (g * X * g) i j)) := fun i j => by
      rw [B5_ric hg hd k htr]; ring
    simp only [h1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [B5_contract_vec, B5_contract_vec, B5_contract_low hg hd, htr, hxi]
    have h2 : (g *ᵥ (X *ᵥ k)) ⬝ᵥ (g⁻¹ *ᵥ k) = k ⬝ᵥ (X *ᵥ k) := by
      have := ip_comm (inv_isSymm hg) (g *ᵥ (X *ᵥ k)) k
      rw [ip, ip, hxi] at this
      exact this
    rw [h2]; ring
  have hE : einOfRic g (ricSymbol g k (ampH g k X)) a b = (8 * Real.pi)⁻¹ * (1 / 2 * t *
      ((g⁻¹ *ᵥ k) a * (X *ᵥ k) b + (X *ᵥ k) a * (g⁻¹ *ᵥ k) b - q * X a b)
      - 1 / 2 * (t * (k ⬝ᵥ (X *ᵥ k))) * g⁻¹ a b) := by
    unfold einOfRic
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hs]
    congr 1
    have h1 : ∀ c d, g⁻¹ a c * g⁻¹ b d * (ricSymbol g k (ampH g k X) c d
          - 1 / 2 * (t * (k ⬝ᵥ (X *ᵥ k))) * g c d)
        = 1 / 2 * t * (g⁻¹ a c * g⁻¹ b d * (k c * (g *ᵥ (X *ᵥ k)) d)
          + g⁻¹ a c * g⁻¹ b d * ((g *ᵥ (X *ᵥ k)) c * k d) - q * (g⁻¹ a c * g⁻¹ b d * (g * X * g) c d))
          - 1 / 2 * (t * (k ⬝ᵥ (X *ᵥ k))) * (g⁻¹ a c * g⁻¹ b d * g c d) := fun c d => by
      rw [B5_ric hg hd k htr]; ring
    simp only [h1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [B5_raise_vec, B5_raise_vec, B5_raise_low hg hd, B5_raise_g hg hd, hxi]
  rw [hE, ht]
  field_simp
  ring

/-! Helper lemmas for B6. -/

lemma B6_christoffel {n : WithTop ℕ∞} {Ω : Set (Pt m)} {g : Pt m → Mat4} (hg : ContDiffOn ℝ n g Ω)
    (hd : ∀ x ∈ Ω, (g x).det ≠ 0) (hp : ∀ e a b, ContDiffOn ℝ n (pd P e fun y => g y a b) Ω) (a b c : Fin 4) :
    ContDiffOn ℝ n (fun x => christoffel P g x a b c) Ω := by
  unfold christoffel
  exact contDiffOn_const.mul (ContDiffOn.sum fun d _ => (contDiffOn_entry (contDiffOn_inv hg hd) a d).mul
    (((hp b d c).add (hp c d b)).sub (hp d b c)))

lemma B6_ricci {n : WithTop ℕ∞} {Ω : Set (Pt m)} {g : Pt m → Mat4}
    (hc : ∀ a b c, ContDiffOn ℝ n (fun x => christoffel P g x a b c) Ω)
    (hp : ∀ e a b c, ContDiffOn ℝ n (pd P e fun x => christoffel P g x a b c) Ω) (b c : Fin 4) :
    ContDiffOn ℝ n (fun x => ricci P g x b c) Ω := by
  unfold ricci
  exact ((ContDiffOn.sum fun a _ => hp a a b c).sub (ContDiffOn.sum fun a _ => hp c a b a)).add
    (ContDiffOn.sum fun a _ => ContDiffOn.sum fun d _ =>
      ((hc a a d).mul (hc d b c)).sub ((hc a c d).mul (hc d b a)))

lemma B6_energy {n : WithTop ℕ∞} {Ω : Set (Pt m)} {g : Pt m → Mat4} (hg : ContDiffOn ℝ n g Ω)
    (hd : ∀ x ∈ Ω, (g x).det ≠ 0) (hr : ∀ b c, ContDiffOn ℝ n (fun x => ricci P g x b c) Ω) :
    ContDiffOn ℝ n (energy P g) Ω ∧ ContDiffOn ℝ n (trT P g) Ω := by
  have hi : ∀ a b, ContDiffOn ℝ n (fun x => (g x)⁻¹ a b) Ω := contDiffOn_entry (contDiffOn_inv hg hd)
  have hs : ContDiffOn ℝ n (fun x => scalarCurv P g x) Ω := by
    unfold scalarCurv
    exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => (hi a b).mul (hr a b)
  have hl : ∀ a b, ContDiffOn ℝ n (fun x => einsteinLow P g x a b) Ω := fun a b => by
    unfold einsteinLow
    exact (hr a b).sub ((contDiffOn_const.mul hs).mul (contDiffOn_entry hg a b))
  have hE : ContDiffOn ℝ n (energy P g) Ω := by
    refine contDiffOn_mat.2 fun a b => ?_
    have h : ContDiffOn ℝ n (fun x => (8 * Real.pi)⁻¹ *
        ∑ c, ∑ d, (g x)⁻¹ a c * (g x)⁻¹ b d * einsteinLow P g x c d) Ω :=
      contDiffOn_const.mul (ContDiffOn.sum fun c _ => ContDiffOn.sum fun d _ =>
        ((hi a c).mul (hi b d)).mul (hl c d))
    exact h.congr fun x _ => rfl
  exact ⟨hE, contDiffOn_gtr hg hE⟩

/-- **B6.** The energy tensor of a smooth metric is smooth, and so is its trace. -/
theorem contDiffOn_energy {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : Pt m → Mat4} (hg : ContDiffOn ℝ ∞ g Ω)
    (hd : ∀ x ∈ Ω, (g x).det ≠ 0) :
    ContDiffOn ℝ ∞ (energy P g) Ω ∧ ContDiffOn ℝ ∞ (trT P g) Ω := by
  have hc := B6_christoffel P hg hd fun e a b => contDiffOn_pd P hΩ (contDiffOn_entry hg a b) e
  exact B6_energy P hg hd (B6_ricci P hc fun e a b c => contDiffOn_pd P hΩ (hc a b c) e)

/-- **B6'.** For a `C²` metric they are continuous. -/
theorem continuousOn_energy {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : Pt m → Mat4} (hg : ContDiffOn ℝ 2 g Ω)
    (hd : ∀ x ∈ Ω, (g x).det ≠ 0) : ContinuousOn (energy P g) Ω ∧ ContinuousOn (trT P g) Ω := by
  have h1 : ContDiffOn ℝ 1 g Ω := hg.of_le (by norm_num)
  have h0 : ContDiffOn ℝ 0 g Ω := hg.of_le (by norm_num)
  have hp : ∀ e a b, ContDiffOn ℝ 1 (pd P e fun y => g y a b) Ω := fun e a b => by
    have h : ContDiffOn ℝ ((1 : ℕ) + 1) (fun y => g y a b) Ω :=
      (contDiffOn_entry hg a b).of_le (by norm_num)
    simpa using contDiffOn_pd_nat P hΩ 1 h e
  have hc := B6_christoffel P h1 hd hp
  have hp2 : ∀ e a b c, ContDiffOn ℝ 0 (pd P e fun x => christoffel P g x a b c) Ω := fun e a b c => by
    have h : ContDiffOn ℝ ((0 : ℕ) + 1) (fun x => christoffel P g x a b c) Ω :=
      (hc a b c).of_le (by norm_num)
    simpa using contDiffOn_pd_nat P hΩ 0 h e
  have h := B6_energy P h0 hd (B6_ricci P (fun a b c => (hc a b c).of_le (by norm_num)) hp2)
  exact ⟨h.1.continuousOn, h.2.continuousOn⟩

/-! Helper lemmas for B7. -/

lemma B7_christoffel {g g' : Pt m → Mat4} {x : Pt m} (h : g =ᶠ[nhds x] g') (a b c : Fin 4) :
    christoffel P g x a b c = christoffel P g' x a b c := by
  have h1 : ∀ e a b, pd P e (fun y => g y a b) x = pd P e (fun y => g' y a b) x := fun e a b =>
    pd_congr P (h.mono fun y hy => by simp only [hy])
  unfold christoffel
  simp only [h1, h.self_of_nhds]

lemma B7_ricci {g g' : Pt m → Mat4} {x : Pt m} (h : g =ᶠ[nhds x] g') (b c : Fin 4) :
    ricci P g x b c = ricci P g' x b c := by
  have h1 : ∀ e a b c, pd P e (fun y => christoffel P g y a b c) x
      = pd P e (fun y => christoffel P g' y a b c) x := fun e a b c =>
    pd_congr P (h.eventuallyEq_nhds.mono fun y hy => B7_christoffel P hy a b c)
  unfold ricci
  simp only [h1, B7_christoffel P h]

/-- **B7.** The energy tensor at a point only depends on the metric near the point. -/
theorem energy_congr {g g' : Pt m → Mat4} {x : Pt m} (h : g =ᶠ[nhds x] g') :
    energy P g x = energy P g' x ∧ trT P g x = trT P g' x := by
  have h0 : g x = g' x := h.self_of_nhds
  have h1 : energy P g x = energy P g' x := by
    ext a b
    simp only [energy, einstein, einsteinLow, scalarCurv, B7_ricci P h, h0]
  exact ⟨h1, by unfold trT; rw [h1, h0]⟩

/-! Helper lemmas for B7s. -/

/-- `Σ_{a,d} G^{ad} (B_{ad} + C_{ad} - C_{da}) = Σ_{a,d} G^{ad} B_{ad}` for symmetric `G`. -/
lemma B7s_cancel {G : Mat4} (hG : ∀ a b, G a b = G b a) (B C : Fin 4 → Fin 4 → ℝ) :
    ∑ a, ∑ d, G a d * (B a d + C a d - C d a) = ∑ a, ∑ d, G a d * B a d := by
  have h1 : ∑ a, ∑ d, G a d * C d a = ∑ a, ∑ d, G a d * C a d := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by rw [hG d a]
  have h2 : ∑ a, ∑ d, G a d * (B a d + C a d - C d a)
      = ∑ a, ∑ d, G a d * B a d + ∑ a, ∑ d, G a d * C a d - ∑ a, ∑ d, G a d * C d a := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring
  rw [h2, h1]; ring

/-- The matrix `∂_e g^{ad}`. -/
def B7s_dinv (g : Mat4) (p : Jet1) (e : Fin 4) : Mat4 :=
  Matrix.of fun a d => -(∑ m, ∑ n, g⁻¹ a m * p e m n * g⁻¹ n d)

lemma B7s_dinv_symm {g : Mat4} (hG : ∀ a b, g⁻¹ a b = g⁻¹ b a) {p : Jet1} (hp : ∀ d a b, p d a b = p d b a)
    (e a d : Fin 4) : B7s_dinv g p e a d = B7s_dinv g p e d a := by
  simp only [B7s_dinv, Matrix.of_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hG a k, hG n d, hp e k n]; ring

/-- `Σ_a ∂_e Γ^a_{ba} = ½ Σ (∂_e g^{ad} ∂_b g_{da} + g^{ad} ∂_e ∂_b g_{da})`. -/
lemma B7s_trace {g : Mat4} (hG : ∀ a b, g⁻¹ a b = g⁻¹ b a) {p : Jet1} {s : Jet2}
    (hp : ∀ d a b, p d a b = p d b a) (hs : ∀ c d a b, s c d a b = s c d b a) (e b : Fin 4) :
    ∑ a, jetDChr g p s e a b a = 1 / 2 * (∑ a, ∑ d, B7s_dinv g p e a d * p b d a
      + ∑ a, ∑ d, g⁻¹ a d * s e b d a) := by
  rw [← B7s_cancel (B7s_dinv_symm hG hp e) (fun a d => p b d a) (fun a d => p a d b),
    ← B7s_cancel hG (fun a d => s e b d a) (fun a d => s e a d b), ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  unfold jetDChr
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hp d b a, hs e d b a]; rfl

lemma B7s_trace_mul (A B : Mat4) : (A * B).trace = ∑ a, ∑ d, A a d * B d a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- `Σ ∂_e g^{ad} ∂_b g_{da}` is symmetric in `e, b`. -/
lemma B7s_quad (g : Mat4) (p : Jet1) (e b : Fin 4) :
    ∑ a, ∑ d, B7s_dinv g p e a d * p b d a = ∑ a, ∑ d, B7s_dinv g p b a d * p e d a := by
  -- in matrix form: `-tr (G p_e G p_b)`
  have h : ∀ e b, ∑ a, ∑ d, B7s_dinv g p e a d * p b d a
      = -(g⁻¹ * (Matrix.of (p e) : Mat4) * g⁻¹ * (Matrix.of (p b) : Mat4)).trace := fun e b => by
    have h1 : B7s_dinv g p e = -(g⁻¹ * (Matrix.of (p e) : Mat4) * g⁻¹) := by
      ext a d
      simp only [B7s_dinv, Matrix.of_apply, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [h1, B7s_trace_mul]
    simp only [Matrix.neg_apply, Matrix.of_apply, _root_.neg_mul, Finset.sum_neg_distrib]
  rw [h, h, Matrix.mul_assoc (g⁻¹ * (Matrix.of (p e) : Mat4)), Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]

/-- The Ricci tensor of a symmetric 2-jet is symmetric. -/
lemma B7s_jetRic {g : Mat4} (hG : ∀ a b, g⁻¹ a b = g⁻¹ b a) {p : Jet1} {s : Jet2}
    (hp : ∀ d a b, p d a b = p d b a) (hs : ∀ c d a b, s c d a b = s c d b a)
    (hc : ∀ c d a b, s c d a b = s d c a b) (b c : Fin 4) : jetRic g p s b c = jetRic g p s c b := by
  have h1 : ∀ a b c, jetChr g p a b c = jetChr g p a c b := fun a b c => by
    unfold jetChr
    congr 1
    exact Finset.sum_congr rfl fun d _ => by rw [hp d b c]; ring
  have h2 : ∀ e a b c, jetDChr g p s e a b c = jetDChr g p s e a c b := fun e a b c => by
    unfold jetDChr
    congr 1
    exact Finset.sum_congr rfl fun d _ => by rw [hp d b c, hs e d b c]; ring
  have h3 : ∑ a, jetDChr g p s c a b a = ∑ a, jetDChr g p s b a c a := by
    rw [B7s_trace hG hp hs, B7s_trace hG hp hs, B7s_quad g p c b]
    simp only [hc c b]
  have h4 : ∑ a, ∑ d, jetChr g p a c d * jetChr g p d b a = ∑ a, ∑ d, jetChr g p a b d * jetChr g p d c a := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => by ring
  unfold jetRic
  simp only [Finset.sum_sub_distrib]
  rw [h3, h4]
  simp only [fun a => h2 a a b c, fun d => h1 d b c]

/-- Raising the indices keeps the symmetry. -/
lemma B7s_einOfRic {g : Mat4} (hg : g.IsSymm) {R : Fin 4 → Fin 4 → ℝ} (hR : ∀ a b, R a b = R b a) :
    (einOfRic g R).IsSymm := by
  refine Matrix.IsSymm.ext fun a b => ?_
  simp only [einOfRic, Matrix.smul_apply, Matrix.of_apply]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
    rw [hR d c, hg.apply c d]; ring

/-- The energy tensor of a Lorentzian metric is symmetric. -/
theorem energy_isSymm {g : Pt m → Mat4} {x : Pt m} (hg : ContDiffAt ℝ 2 g x) (hs : ∀ᶠ y in nhds x, (g y).IsSymm)
    (hd : (g x).det ≠ 0) : (energy P g x).IsSymm := by
  have hgx : (g x).IsSymm := hs.self_of_nhds
  have h0 : ∀ a b, (fun y => g y a b) =ᶠ[nhds x] fun y => g y b a := fun a b =>
    hs.mono fun y hy => hy.apply b a
  have hent : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) x := fun a b =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hg a) b
  have hp : ∀ d a b, j1 P g x d a b = j1 P g x d b a := fun d a b => pd_congr P (h0 a b)
  have hs' : ∀ c d a b, j2 P g x c d a b = j2 P g x c d b a := fun c d a b =>
    pd_congr P ((h0 a b).eventuallyEq_nhds.mono fun y hy => pd_congr P hy)
  have hc : ∀ c d a b, j2 P g x c d a b = j2 P g x d c a b := fun c d a b => pd_comm P (hent a b)
  rw [energy_eq_jet P hg hd]
  exact B7s_einOfRic hgx (B7s_jetRic (fun a b => (inv_isSymm hgx).apply b a) hp hs' hc)

/-- **B8.** `∂_a (√|g| J^a)` is a smooth function for smooth `g`, `J`, and so is the density. -/
theorem contDiffOn_dens {Ω : Set (Pt m)} {g : Pt m → Mat4} {J : Pt m → Vec4}
    (hg : ContDiffOn ℝ ∞ g Ω) (hJ : ContDiffOn ℝ ∞ J Ω) (hd : ∀ x ∈ Ω, (g x).det ≠ 0) (a : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => dens g J x a) Ω := by
  unfold dens
  exact (contDiffOn_sqrtDet hg hd).mul (contDiffOn_coord hJ a)

end Flexibility
