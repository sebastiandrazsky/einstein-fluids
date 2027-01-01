import Flex.Term

/-!
# Boundary step, part 1a: change of units

The second derivatives of the metric have the unit of an energy density, the current has the unit of a particle density.
`rg s g`, `rJ s ν J` are the metric and the current in the units `s⁻²` for the energy and `ν` for the particle density
(`y = x/s`). The lemmas say how the energy tensor, a step (`Move`), its errors and its sizes change.
`one_term_scaled` is `one_term` in such units: the estimates of one term hold with constants that depend only on the
values measured in these units.
-/

open Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

variable {m : ℕ} (P : Fin 4 → Pt m)

/-- The metric in rescaled coordinates. -/
def rg (s : ℝ) (g : Pt m → Mat4) : Pt m → Mat4 := fun y => g (s • y)
/-- The current in rescaled coordinates, in the unit `ν`. -/
def rJ (s ν : ℝ) (J : Pt m → Vec4) : Pt m → Vec4 := fun y => ν⁻¹ • J (s • y)

lemma rg_inv {s : ℝ} (hs : s ≠ 0) (g : Pt m → Mat4) : rg s⁻¹ (rg s g) = g := by
  funext y; simp only [rg, smul_smul, mul_inv_cancel₀ hs, one_smul]
lemma rJ_inv {s ν : ℝ} (hs : s ≠ 0) (hν : ν ≠ 0) (J : Pt m → Vec4) : rJ s⁻¹ ν⁻¹ (rJ s ν J) = J := by
  funext y
  simp only [rJ, smul_smul, mul_inv_cancel₀ hs, one_smul, inv_inv, mul_inv_cancel₀ hν]

lemma pd_scale (s : ℝ) (F : Pt m → ℝ) (a : Fin 4) (y : Pt m) :
    pd P a (fun z => F (s • z)) y = s * pd P a F (s • y) := by
  have h : fderiv ℝ (fun z => F (s • z)) y = s • fderiv ℝ F (s • y) := fderiv_comp_smul s
  unfold pd; rw [h]; rfl

lemma pd_cmul (c : ℝ) (F : Pt m → ℝ) (a : Fin 4) (y : Pt m) : pd P a (fun z => c * F z) y = c * pd P a F y := by
  have h : fderiv ℝ (c • F) = c • fderiv ℝ F := fderiv_const_smul_field c
  have h2 : (fun z => c * F z) = c • F := rfl
  unfold pd; rw [h2, h]; rfl

lemma pd_rg (s : ℝ) (g : Pt m → Mat4) (c a b : Fin 4) (y : Pt m) :
    pd P c (fun z => rg s g z a b) y = s * pd P c (fun z => g z a b) (s • y) :=
  pd_scale P s (fun z => g z a b) c y

lemma pd2_rg (s : ℝ) (g : Pt m → Mat4) (c d a b : Fin 4) (y : Pt m) :
    pd P c (pd P d fun z => rg s g z a b) y = s ^ 2 * pd P c (pd P d fun z => g z a b) (s • y) := by
  have h : (pd P d fun z => rg s g z a b) = fun y => s * pd P d (fun z => g z a b) (s • y) := by
    funext y; exact pd_rg P s g d a b y
  rw [h, pd_cmul P s (fun y => pd P d (fun z => g z a b) (s • y)), pd_scale P s (pd P d fun z => g z a b)]
  ring

lemma christoffel_rg (s : ℝ) (g : Pt m → Mat4) (y : Pt m) (a b c : Fin 4) :
    christoffel P (rg s g) y a b c = s * christoffel P g (s • y) a b c := by
  simp only [christoffel, pd_rg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  show 1 / 2 * ((g (s • y))⁻¹ a d * _) = _
  ring

lemma ricci_rg (s : ℝ) (g : Pt m → Mat4) (y : Pt m) (b c : Fin 4) :
    ricci P (rg s g) y b c = s ^ 2 * ricci P g (s • y) b c := by
  have h : ∀ e a b c, pd P e (fun y => christoffel P (rg s g) y a b c) y
      = s ^ 2 * pd P e (fun y => christoffel P g y a b c) (s • y) := fun e a b c => by
    have h1 : (fun y => christoffel P (rg s g) y a b c) = fun y => s * christoffel P g (s • y) a b c := by
      funext y; exact christoffel_rg P s g y a b c
    rw [h1, pd_cmul P s (fun y => christoffel P g (s • y) a b c), pd_scale P s (fun y => christoffel P g y a b c)]
    ring
  simp only [ricci]
  simp only [h]
  simp only [christoffel_rg, mul_add, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring

lemma energy_rg (s : ℝ) (g : Pt m → Mat4) (y : Pt m) : energy P (rg s g) y = s ^ 2 • energy P g (s • y) := by
  have h1 : scalarCurv P (rg s g) y = s ^ 2 * scalarCurv P g (s • y) := by
    simp only [scalarCurv, ricci_rg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      show (g (s • y))⁻¹ a b * _ = _
      ring
  have h2 : ∀ a b, einsteinLow P (rg s g) y a b = s ^ 2 * einsteinLow P g (s • y) a b := fun a b => by
    simp only [einsteinLow, ricci_rg, h1]
    show _ - 1 / 2 * _ * g (s • y) a b = _
    ring
  ext a b
  simp only [energy, Matrix.smul_apply, einstein, Matrix.of_apply, h2, smul_eq_mul]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  show (g (s • y))⁻¹ a c * (g (s • y))⁻¹ b d * _ = _
  ring

lemma trT_rg (s : ℝ) (g : Pt m → Mat4) (y : Pt m) : trT P (rg s g) y = s ^ 2 * trT P g (s • y) := by
  unfold trT; rw [energy_rg, gtr_smul]; rfl

/-- The errors of a step in other units. -/
theorem StepErr.scale {s ν : ℝ} (hν : ν ≠ 0) {g g' : Pt m → Mat4} {J J' : Pt m → Vec4} {b : ℝ} {R : Mat4} {e Lam : ℝ}
    {y : Pt m} (h : StepErr P g J g' J' b R (s • y) e) (h1 : s ^ 2 ≤ Lam) (h2 : (ν ^ 2)⁻¹ ≤ Lam) :
    StepErr P (rg s g) (rJ s ν J) (rg s g') (rJ s ν J') (ν ^ 2 * s ^ 2 * b) ((ν ^ 2)⁻¹ • R) y (Lam * e) := by
  have he : 0 ≤ e := (abs_nonneg _).trans h.norm
  have hν2 : ν ^ 2 ≠ 0 := pow_ne_zero 2 hν
  have hip : ∀ (G : Mat4) (V : Vec4), ip G (ν⁻¹ • V) (ν⁻¹ • V) = (ν ^ 2)⁻¹ * ip G V V := fun G V => by
    rw [ip_smul_left, ip_smul_right]; field_simp
  refine ⟨fun a c => ?_, ?_, ?_⟩
  · have h3 := h.tensor a c
    rw [energy_rg, energy_rg]
    have h4 : (s ^ 2 • energy P g' (s • y) - (ν ^ 2 * s ^ 2 * b) • dyad (rJ s ν J' y)
        - (s ^ 2 • energy P g (s • y) - (ν ^ 2 * s ^ 2 * b) • dyad (rJ s ν J y)
          - (ν ^ 2 * s ^ 2 * b) • (ν ^ 2)⁻¹ • R)) a c
        = s ^ 2 * (energy P g' (s • y) - b • dyad (J' (s • y))
          - (energy P g (s • y) - b • dyad (J (s • y)) - b • R)) a c := by
      simp only [rJ, dyad_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp
    rw [h4, abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact mul_le_mul h1 h3 (abs_nonneg _) ((sq_nonneg s).trans h1)
  · have h3 := h.norm
    have h4 : ip (rg s g' y) (rJ s ν J' y) (rJ s ν J' y) - (ip (rg s g y) (rJ s ν J y) (rJ s ν J y)
        + gtr (rg s g y) ((ν ^ 2)⁻¹ • R)) = (ν ^ 2)⁻¹ * (ip (g' (s • y)) (J' (s • y)) (J' (s • y))
          - (ip (g (s • y)) (J (s • y)) (J (s • y)) + gtr (g (s • y)) R)) := by
      simp only [rJ, rg, hip, gtr_smul]; ring
    rw [h4, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg ν))]
    exact mul_le_mul h2 h3 (abs_nonneg _) ((inv_nonneg.2 (sq_nonneg ν)).trans h2)
  · have h3 := h.trace
    rw [trT_rg, trT_rg, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact mul_le_mul h1 h3 (abs_nonneg _) ((sq_nonneg s).trans h1)

/-- The sizes of a step in other units. -/
theorem stepSize_scale {s ν : ℝ} (hs : 0 < s) (hν : 0 < ν) {g g' : Pt m → Mat4} {J J' : Pt m → Vec4} {e : ℝ}
    {y : Pt m} : StepSize P (rg s g) (rJ s ν J) (rg s g') (rJ s ν J') y e ↔
      VLe (J' (s • y) - J (s • y)) (ν * e) ∧ D2Le P g g' (s • y) ((s ^ 2)⁻¹ * e) := by
  have hs2 : 0 < s ^ 2 := by positivity
  have h1 : ∀ a, |(rJ s ν J' y - rJ s ν J y) a| = ν⁻¹ * |(J' (s • y) - J (s • y)) a| := fun a => by
    have : (rJ s ν J' y - rJ s ν J y) a = ν⁻¹ * (J' (s • y) - J (s • y)) a := by
      simp only [rJ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, abs_mul, abs_of_pos (inv_pos.2 hν)]
  have h2 : ∀ c d a b, |pd P c (pd P d fun z => rg s g' z a b) y - pd P c (pd P d fun z => rg s g z a b) y|
      = s ^ 2 * |pd P c (pd P d fun z => g' z a b) (s • y) - pd P c (pd P d fun z => g z a b) (s • y)| :=
    fun c d a b => by rw [pd2_rg, pd2_rg, ← mul_sub, abs_mul, abs_of_pos hs2]
  constructor
  · rintro ⟨h3, h4⟩
    refine ⟨fun a => ?_, fun c d a b => ?_⟩
    · have := h3 a; rw [h1, inv_mul_le_iff₀ hν] at this; exact this
    · have := h4 c d a b; rw [h2] at this
      rwa [← div_eq_inv_mul, le_div_iff₀ hs2, mul_comm]
  · rintro ⟨h3, h4⟩
    refine ⟨fun a => ?_, fun c d a b => ?_⟩
    · rw [h1, inv_mul_le_iff₀ hν]; exact h3 a
    · have := h4 c d a b
      rw [← div_eq_inv_mul, le_div_iff₀ hs2, mul_comm] at this
      rw [h2]; exact this

lemma contDiffOn_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {F : Pt m → E}
    {Ω : Set (Pt m)} (h : ContDiffOn ℝ n F Ω) (s : ℝ) :
    ContDiffOn ℝ n (fun y => F (s • y)) ((fun y => s • y) ⁻¹' Ω) :=
  h.comp (contDiff_const_smul s).contDiffOn fun _ hy => hy

/-- A step in other units. -/
theorem Move.scale {s ν : ℝ} (hs : 0 < s) (hν : 0 < ν) {Ω S : Set (Pt m)} {e e' : ℝ} {g g' : Pt m → Mat4}
    {J J' : Pt m → Vec4} (h : Move P Ω S e g J g' J') (h1 : e ≤ e') (h2 : s * e ≤ e')
    (h3 : (ν * s)⁻¹ * e ≤ e') :
    Move P ((fun y => s • y) ⁻¹' Ω) ((fun y => s • y) ⁻¹' S) e' (rg s g) (rJ s ν J) (rg s g') (rJ s ν J') := by
  refine ⟨contDiffOn_scale h.smooth_g s, (contDiffOn_scale h.smooth_J s).const_smul ν⁻¹,
    fun y hy => h.lorentz _ hy, fun y hy => ?_, fun y hy => ⟨fun a b => ((h.close _ hy).1 a b).trans h1, fun c a b => ?_⟩, ?_⟩
  · obtain ⟨o1, o2⟩ := h.off (s • y) hy
    exact ⟨o1, by simp only [rJ, o2]⟩
  · rw [pd_rg, pd_rg, ← mul_sub, abs_mul, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left ((h.close _ hy).2 c a b) hs.le).trans h2
  · obtain ⟨β, b1, b2, b3, b4, b5⟩ := h.current
    have hνs : 0 < ν * s := mul_pos hν hs
    refine ⟨fun y => (ν * s)⁻¹ • β (s • y), (b1.comp (contDiff_const_smul s)).const_smul _, fun y a b => ?_,
      fun y hy => ?_, fun y a b => ?_, fun y hy a => ?_⟩
    · simp only [Matrix.smul_apply, smul_eq_mul]; rw [b2]; ring
    · simp only [b3 _ hy, smul_zero]
    · simp only [Matrix.smul_apply, smul_eq_mul]
      rw [abs_mul, abs_of_pos (inv_pos.2 hνs)]
      exact (mul_le_mul_of_nonneg_left (b4 _ a b) (inv_pos.2 hνs).le).trans h3
    · have h4 := b5 _ hy a
      have h5 : ∀ (G : Pt m → Mat4) (V : Pt m → Vec4), dens (rg s G) (rJ s ν V) y a = ν⁻¹ * dens G V (s • y) a :=
        fun G V => by simp only [dens, rg, rJ, Pi.smul_apply, smul_eq_mul]; ring
      have h6 : ∀ b, pd P b (fun y => ((ν * s)⁻¹ • β (s • y)) a b) y
          = ν⁻¹ * pd P b (fun y => β y a b) (s • y) := fun b => by
        simp only [Matrix.smul_apply, smul_eq_mul]
        rw [pd_cmul P _ (fun y => β (s • y) a b), pd_scale P s (fun y => β y a b)]
        field_simp
      rw [h5, h5, h4, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun b _ => (h6 b).symm

lemma tsupport_scale {s c : ℝ} (hs : s ≠ 0) (hc : c ≠ 0) (C : Pt m → ℝ) :
    tsupport (fun y => c * C (s • y)) = (fun y => s • y) ⁻¹' tsupport C := by
  have h1 : Function.support (fun y => c * C (s • y)) = Function.support (C ∘ (Homeomorph.smulOfNeZero s hs)) := by
    ext y; simp [hc]
  unfold tsupport
  rw [h1, Function.support_comp_eq_preimage]
  exact ((Homeomorph.smulOfNeZero s hs).preimage_closure _).symm

/-- The values of one term in the units `ν` (particle density) and `σ` (energy density). -/
def HAdm (M ν σ : ℝ) (g : Mat4) (J f : Vec4) (b c : ℝ) : Prop :=
  Adm M g (ν⁻¹ • J) f (ν ^ 2 * σ⁻¹ * b) ((ν ^ 2)⁻¹ * c)

/-- **One term, in units.** `one_term` for the rescaled functions with constant units `ν, σ`. -/
theorem one_term_scaled (hP : Dirs P) : ∃ K : ℝ → ℝ, IsConst K ∧ ∀ (M ν σ : ℝ) (Ω : Set (Pt m)) (g : Pt m → Mat4)
    (J f : Pt m → Vec4) (b C : Pt m → ℝ), 1 ≤ M → 0 < ν → 0 < σ → IsOpen Ω → ContDiffOn ℝ ∞ g Ω → ContDiffOn ℝ ∞ J Ω →
    ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ b Ω → ContDiffOn ℝ ∞ C Ω → (∀ x ∈ Ω, IsLorentzian (g x)) →
    IsCompact (tsupport C) → tsupport C ⊆ Ω → (∀ x ∈ tsupport C, HAdm M ν σ (g x) (J x) (f x) (b x) (C x)) →
    ∀ η : ℝ, 0 < η → ∃ (g' : Pt m → Mat4) (J' : Pt m → Vec4), Move P Ω (tsupport C) η g J g' J' ∧
      ∀ x ∈ tsupport C, StepErr P g J g' J' (b x) (C x • dyad (f x)) x η ∧
        ∀ M₁, 1 ≤ M₁ → HAdm M₁ ν σ (g x) (J x) (f x) (b x) (C x) →
          VLe (J' x - J x) (ν * (K M₁ * (|ip (g x) (ν⁻¹ • J x) (f x)| + √((ν ^ 2)⁻¹ * C x)) + η)) ∧
          D2Le P g g' x (σ * (K M₁ * (|ip (g x) (ν⁻¹ • J x) (f x)| + √((ν ^ 2)⁻¹ * C x)) + η)) := by
  obtain ⟨K, hK, H⟩ := one_term P hP
  refine ⟨K, hK, ?_⟩
  intro M ν σ Ω g J f b C hM hν hσ hΩ hg hJ hf hb hC hlor hS hSΩ hadm η hη
  set s : ℝ := (√σ)⁻¹ with hsdef
  have hs : 0 < s := inv_pos.2 (Real.sqrt_pos.2 hσ)
  have hs2 : s ^ 2 = σ⁻¹ := by rw [hsdef, inv_pow, Real.sq_sqrt hσ.le]
  have hs2' : (s ^ 2)⁻¹ = σ := by rw [hs2, inv_inv]
  have hν2 : 0 < (ν ^ 2)⁻¹ := by positivity
  have hsupp := tsupport_scale (m := m) hs.ne' hν2.ne' C
  let hom := Homeomorph.smulOfNeZero (α := Pt m) s hs.ne'
  set Lam : ℝ := 1 + s⁻¹ + ν * s + σ + ν ^ 2 with hLam
  have hL0 : 0 < Lam := by positivity
  have hL1 : 1 ≤ Lam := by
    have : 0 < s⁻¹ + ν * s + σ + ν ^ 2 := by positivity
    linarith
  have hη' : 0 < η / Lam := div_pos hη hL0
  have hle : ∀ t, t ≤ Lam → t * (η / Lam) ≤ η := fun t ht => by
    calc t * (η / Lam) ≤ Lam * (η / Lam) := mul_le_mul_of_nonneg_right ht hη'.le
      _ = η := by field_simp
  have hpt : ∀ x : Pt m, s • (s⁻¹ • x) = x := fun x => by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  obtain ⟨G, V, hmove, hst⟩ := H M ((fun y => s • y) ⁻¹' Ω) (rg s g) (rJ s ν J) (fun y => f (s • y))
    (fun y => ν ^ 2 * s ^ 2 * b (s • y)) (fun y => (ν ^ 2)⁻¹ * C (s • y)) hM (hΩ.preimage (continuous_const_smul s))
    (contDiffOn_scale hg s) ((contDiffOn_scale hJ s).const_smul ν⁻¹) (contDiffOn_scale hf s)
    (contDiffOn_const.mul (contDiffOn_scale hb s)) (contDiffOn_const.mul (contDiffOn_scale hC s))
    (fun y hy => hlor _ hy) (by rw [hsupp]; exact hom.isCompact_preimage.2 hS)
    (by rw [hsupp]; exact Set.preimage_mono hSΩ)
    (fun y hy => by
      rw [hsupp] at hy
      have := hadm _ hy
      rw [HAdm, ← hs2] at this; exact this) (η / Lam) hη'
  rw [hsupp] at hmove hst
  -- back to the old units
  have hpre : ∀ A : Set (Pt m), (fun y : Pt m => s⁻¹ • y) ⁻¹' ((fun y => s • y) ⁻¹' A) = A := fun A => by
    ext x; simp only [Set.mem_preimage, hpt]
  have hG : rg s (rg s⁻¹ G) = G := by have := rg_inv (inv_ne_zero hs.ne') G; rwa [inv_inv] at this
  have hV : rJ s ν (rJ s⁻¹ ν⁻¹ V) = V := by
    have := rJ_inv (inv_ne_zero hs.ne') (inv_ne_zero hν.ne') V; rwa [inv_inv, inv_inv] at this
  have hm := hmove.scale P (s := s⁻¹) (ν := ν⁻¹) (e' := η) (inv_pos.2 hs) (inv_pos.2 hν)
    (by simpa using hle 1 hL1) (hle _ (by have : 0 < 1 + ν * s + σ + ν ^ 2 := by positivity
                                          linarith))
    (by rw [← mul_inv, inv_inv]
        exact hle _ (by have : 0 < 1 + s⁻¹ + σ + ν ^ 2 := by positivity
                        linarith))
  rw [hpre, hpre, rg_inv hs.ne', rJ_inv hs.ne' hν.ne'] at hm
  refine ⟨_, _, hm, fun x hx => ?_⟩
  have hxp : s⁻¹ • x ∈ (fun y : Pt m => s • y) ⁻¹' tsupport C := by
    simp only [Set.mem_preimage, hpt]; exact hx
  obtain ⟨h1, h2⟩ := hst _ hxp
  constructor
  · have h3 := h1.scale P (s := s⁻¹) (ν := ν⁻¹) (Lam := Lam) (y := x) (inv_ne_zero hν.ne')
      (by rw [inv_pow, hs2']
          have : 0 < 1 + s⁻¹ + ν * s + ν ^ 2 := by positivity
          linarith)
      (by rw [inv_pow, inv_inv]
          have : 0 < 1 + s⁻¹ + ν * s + σ := by positivity
          linarith)
    rw [rg_inv hs.ne', rJ_inv hs.ne' hν.ne'] at h3
    simp only [hpt] at h3
    have e1 : ν⁻¹ ^ 2 * s⁻¹ ^ 2 * (ν ^ 2 * s ^ 2 * b x) = b x := by field_simp
    have e2 : (ν⁻¹ ^ 2)⁻¹ • ((ν ^ 2)⁻¹ * C x) • dyad (f x) = C x • dyad (f x) := by
      rw [smul_smul]; congr 1; field_simp
    have e3 : Lam * (η / Lam) = η := by field_simp
    rw [e1, e2, e3] at h3
    exact h3
  · intro M₁ hM₁ hA
    have h3 := h2 M₁ hM₁ (by
      simp only [hpt, rg, rJ]
      rw [HAdm, ← hs2] at hA; exact hA)
    rw [← hG, ← hV] at h3
    have h4 := (stepSize_scale P hs hν).1 h3
    simp only [hpt, rg, rJ, hs2'] at h4
    have h5 : η / Lam ≤ η := div_le_self hη.le hL1
    exact ⟨h4.1.mono (mul_le_mul_of_nonneg_left (by linarith) hν.le),
      fun c d a b' => (h4.2 c d a b').trans (mul_le_mul_of_nonneg_left (by linarith) hσ.le)⟩

end Flexibility
