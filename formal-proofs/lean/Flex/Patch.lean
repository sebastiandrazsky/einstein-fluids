import Flex.Point

/-!
# Group E: one term in one patch, with a constant phase covector (Proposition 4.2, one set `U`)
-/

open Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

variable {m : ℕ} (P : Fin 4 → Pt m)

/-! ## Errors and sizes of a step -/

/-- **Error of a step at `x`** at most `e`: with the weight `b` and the tensor `R` (`R = C f f` or a sum),
`T' - b J'J' = T - b J J - b R`, `g'(J',J') = g(J,J) + tr R`, `t' = t`, up to `e`. (4.3), (4.4). -/
structure StepErr (g : Pt m → Mat4) (J : Pt m → Vec4) (g' : Pt m → Mat4) (J' : Pt m → Vec4) (b : ℝ) (R : Mat4)
    (x : Pt m) (e : ℝ) : Prop where
  tensor : MLe (energy P g' x - b • dyad (J' x) - (energy P g x - b • dyad (J x) - b • R)) e
  norm : |ip (g' x) (J' x) (J' x) - (ip (g x) (J x) (J x) + gtr (g x) R)| ≤ e
  trace : |trT P g' x - trT P g x| ≤ e

/-- **Size of a step at `x`**: `|J' - J| ≤ e`, `|∂∂(g' - g)| ≤ e`. -/
structure StepSize (g : Pt m → Mat4) (J : Pt m → Vec4) (g' : Pt m → Mat4) (J' : Pt m → Vec4)
    (x : Pt m) (e : ℝ) : Prop where
  cur : VLe (J' x - J x) e
  d2 : D2Le P g g' x e

/-! ## E1. The profiles -/

/-- The parameters of the loop at the point `x`. -/
def lpar (g : Pt m → Mat4) (J f : Pt m → Vec4) (C : Pt m → ℝ) (x : Pt m) : LPar :=
  (-ip (g x) (J x) (J x), ip (g x) (J x) (f x), ip (g x) (f x) (f x), C x)

/-- `Γ(x,θ) = α J + γ f`. -/
def loopVec (α γ : LPar × ℝ → ℝ) (g : Pt m → Mat4) (J f : Pt m → Vec4) (C : Pt m → ℝ) (x : Pt m) (θ : ℝ) : Vec4 :=
  α (lpar g J f C x, θ) • J x + γ (lpar g J f C x, θ) • f x

/-- `∫₀¹ Γ Γ dθ`. -/
def loopSec (α γ : LPar × ℝ → ℝ) (g : Pt m → Mat4) (J f : Pt m → Vec4) (C : Pt m → ℝ) (x : Pt m) : Mat4 :=
  Matrix.of fun a b => ∫ θ in (0:ℝ)..1, loopVec α γ g J f C x θ a * loopVec α γ g J f C x θ b

/-- `X = b (Γ Γ - ∫ Γ Γ)`. -/
def loopX (α γ : LPar × ℝ → ℝ) (g : Pt m → Mat4) (J f : Pt m → Vec4) (b C : Pt m → ℝ) (x : Pt m) (θ : ℝ) : Mat4 :=
  b x • (dyad (loopVec α γ g J f C x θ) - loopSec α γ g J f C x)

/-!
### E1: the profiles of a term (`exists_profiles`)

The two integrands are smooth on `U × ℝ`, where `U ⊆ Ω` is the open set of points at which the loop parameters are in
`LoopOpen` (and `k² ≠ 0`); it contains the support of `C`. Outside the support they are zero. A6 extends them by zero,
the means vanish by the property (a) of the loop, and A3 gives the primitives.
-/

/-! ### E1: Smoothness -/

lemma E1_lpar {Ω : Set (Pt m)} {g : Pt m → Mat4} {J f : Pt m → Vec4} {C : Pt m → ℝ}
    (hg : ContDiffOn ℝ ∞ g Ω) (hJ : ContDiffOn ℝ ∞ J Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hC : ContDiffOn ℝ ∞ C Ω) :
    ContDiffOn ℝ ∞ (lpar g J f C) Ω :=
  (contDiffOn_ip hg hJ hJ).neg.prodMk
    ((contDiffOn_ip hg hJ hf).prodMk ((contDiffOn_ip hg hf hf).prodMk hC))

/-- A function of `x` as a function of `(x, θ)`. -/
lemma E1_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (Pt m)} {F : Pt m → E}
    (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (fun z : Pt m × ℝ => F z.1) (U ×ˢ (Set.univ : Set ℝ)) :=
  hF.comp contDiffOn_fst fun _ hz => hz.1

lemma E1_coef {U : Set (Pt m)} {q : Pt m → LPar} (hq : ContDiffOn ℝ ∞ q U) (hU : ∀ x ∈ U, q x ∈ LoopOpen)
    {F : LPar × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (LoopOpen ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun z : Pt m × ℝ => F (q z.1, z.2)) (U ×ˢ (Set.univ : Set ℝ)) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : Pt m × ℝ => (q z.1, z.2)) (U ×ˢ (Set.univ : Set ℝ)) :=
    (E1_lift hq).prodMk contDiffOn_snd
  exact hF.comp h1 fun z hz => ⟨hU _ hz.1, Set.mem_univ _⟩

/-- A function that is smooth on `U × ℝ` is continuous in `θ` for `x ∈ U`. -/
lemma E1_cont {U : Set (Pt m)} {F : Pt m × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (U ×ˢ (Set.univ : Set ℝ))) {x : Pt m}
    (hx : x ∈ U) : Continuous fun θ => F (x, θ) :=
  hF.continuousOn.comp_continuous (by fun_prop) fun _ => ⟨hx, Set.mem_univ _⟩

section loop
variable {U : Set (Pt m)} {g : Pt m → Mat4} {J f : Pt m → Vec4} {b C : Pt m → ℝ} {α γ : LPar × ℝ → ℝ}

lemma E1_loopVec (hg : ContDiffOn ℝ ∞ g U) (hJ : ContDiffOn ℝ ∞ J U) (hf : ContDiffOn ℝ ∞ f U)
    (hC : ContDiffOn ℝ ∞ C U) (hU : ∀ x ∈ U, lpar g J f C x ∈ LoopOpen)
    (hα : ContDiffOn ℝ ∞ α (LoopOpen ×ˢ Set.univ)) (hγ : ContDiffOn ℝ ∞ γ (LoopOpen ×ˢ Set.univ)) (a : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : Pt m × ℝ => loopVec α γ g J f C z.1 z.2 a) (U ×ˢ (Set.univ : Set ℝ)) := by
  have hq := E1_lpar hg hJ hf hC
  exact ((E1_coef hq hU hα).mul (E1_lift (contDiffOn_coord hJ a))).add
    ((E1_coef hq hU hγ).mul (E1_lift (contDiffOn_coord hf a)))

lemma E1_loopSec (hUo : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hJ : ContDiffOn ℝ ∞ J U) (hf : ContDiffOn ℝ ∞ f U)
    (hC : ContDiffOn ℝ ∞ C U) (hU : ∀ x ∈ U, lpar g J f C x ∈ LoopOpen)
    (hα : ContDiffOn ℝ ∞ α (LoopOpen ×ˢ Set.univ)) (hγ : ContDiffOn ℝ ∞ γ (LoopOpen ×ˢ Set.univ)) (a a' : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => loopSec α γ g J f C x a a') U := by
  have h := E1_loopVec hg hJ hf hC hU hα hγ
  exact contDiffOn_integral_param hUo ((h a).mul (h a'))

lemma E1_loopX (hUo : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hJ : ContDiffOn ℝ ∞ J U) (hf : ContDiffOn ℝ ∞ f U)
    (hb : ContDiffOn ℝ ∞ b U) (hC : ContDiffOn ℝ ∞ C U) (hU : ∀ x ∈ U, lpar g J f C x ∈ LoopOpen)
    (hα : ContDiffOn ℝ ∞ α (LoopOpen ×ˢ Set.univ)) (hγ : ContDiffOn ℝ ∞ γ (LoopOpen ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun z : Pt m × ℝ => loopX α γ g J f b C z.1 z.2) (U ×ˢ (Set.univ : Set ℝ)) := by
  refine contDiffOn_mat.2 fun a a' => ?_
  have h := E1_loopVec hg hJ hf hC hU hα hγ
  exact (E1_lift hb).mul (((h a).mul (h a')).sub (E1_lift (E1_loopSec hUo hg hJ hf hC hU hα hγ a a')))

end loop

lemma E1_ampH {U : Set (Pt m)} {g : Pt m → Mat4} {k : Vec4} {X : Pt m × ℝ → Mat4} (hg : ContDiffOn ℝ ∞ g U)
    (hd : ∀ x ∈ U, (g x).det ≠ 0) (hk : ∀ x ∈ U, ip (g x)⁻¹ k k ≠ 0)
    (hX : ContDiffOn ℝ ∞ X (U ×ˢ (Set.univ : Set ℝ))) (a a' : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : Pt m × ℝ => ampH (g z.1) k (X z) a a') (U ×ˢ (Set.univ : Set ℝ)) := by
  have h1 : ContDiffOn ℝ ∞ (fun x => -(16 * Real.pi) / ip (g x)⁻¹ k k) U :=
    contDiffOn_const.div (contDiffOn_ip (contDiffOn_inv hg hd) contDiffOn_const contDiffOn_const) hk
  have h2 := contDiffOn_matMul (contDiffOn_matMul (E1_lift hg) hX) (E1_lift hg)
  exact (E1_lift h1).mul (contDiffOn_entry h2 a a')

/-! ### E1: Values outside the support, means, symmetry -/

lemma E1_ampH_zero (g : Mat4) (k : Vec4) : ampH g k 0 = 0 := by simp [ampH]

lemma E1_ampH_symm {g : Mat4} (hg : g.IsSymm) (k : Vec4) {X : Mat4} (hX : X.IsSymm) (a a' : Fin 4) :
    ampH g k X a a' = ampH g k X a' a := by
  have h : (ampH g k X).IsSymm := by
    unfold Matrix.IsSymm ampH
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, hg.eq, hX.eq, Matrix.mul_assoc]
  exact h.apply a' a

lemma E1_ampH_mean (g : Mat4) (k : Vec4) {X : ℝ → Mat4} (hX : ∀ i j, Continuous fun θ => X θ i j)
    (h0 : ∀ i j, ∫ θ in (0:ℝ)..1, X θ i j = 0) (a a' : Fin 4) :
    ∫ θ in (0:ℝ)..1, ampH g k (X θ) a a' = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → Fin 4 → ℝ, ∀ θ, ampH g k (X θ) a a' = ∑ i, ∑ j, c i j * X θ j i := by
    refine ⟨fun i j => -(16 * Real.pi) / ip g⁻¹ k k * (g a j * g i a'), fun θ => ?_⟩
    simp only [ampH, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∀ i j, IntervalIntegrable (fun θ => c i j * X θ j i) volume 0 1 := fun i j =>
    Continuous.intervalIntegrable (continuous_const.mul (hX j i)) _ _
  have h3 : ∀ i, IntervalIntegrable (fun θ => ∑ j, c i j * X θ j i) volume 0 1 := fun i =>
    Continuous.intervalIntegrable (continuous_finsetSum _ fun j _ => continuous_const.mul (hX j i)) _ _
  simp only [hc]
  rw [intervalIntegral.integral_finsetSum fun i _ => h3 i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => h2 i j]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, h0, mul_zero]

section loop
variable {g : Pt m → Mat4} {J f : Pt m → Vec4} {b C : Pt m → ℝ} {α γ : LPar × ℝ → ℝ} {x : Pt m}

lemma E1_loopX_symm (θ : ℝ) : (loopX α γ g J f b C x θ).IsSymm := by
  ext a a'
  simp only [loopX, loopSec, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply, dyad_apply, Matrix.of_apply,
    smul_eq_mul]
  simp only [mul_comm (loopVec α γ g J f C x _ a')]

/-- Where the loop is constant, `X = 0`. -/
lemma E1_loopX_zero (h : ∀ θ, loopVec α γ g J f C x θ = J x) (θ : ℝ) : loopX α γ g J f b C x θ = 0 := by
  ext a a'
  simp [loopX, loopSec, h]

lemma E1_loopX_mean (h : ∀ a, Continuous fun θ => loopVec α γ g J f C x θ a) (a a' : Fin 4) :
    ∫ θ in (0:ℝ)..1, loopX α γ g J f b C x θ a a' = 0 := by
  have h1 : IntervalIntegrable (fun θ => loopVec α γ g J f C x θ a * loopVec α γ g J f C x θ a') volume 0 1 :=
    Continuous.intervalIntegrable ((h a).mul (h a')) _ _
  simp only [loopX, loopSec, Matrix.smul_apply, Matrix.sub_apply, dyad_apply, Matrix.of_apply, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1 intervalIntegrable_const,
    intervalIntegral.integral_const]
  simp

lemma E1_loopVec_mean (hα : Continuous fun θ => α (lpar g J f C x, θ))
    (hγ : Continuous fun θ => γ (lpar g J f C x, θ)) (h1 : ∫ θ in (0:ℝ)..1, α (lpar g J f C x, θ) = 1)
    (h2 : ∫ θ in (0:ℝ)..1, γ (lpar g J f C x, θ) = 0) (r : ℝ) (a : Fin 4) :
    ∫ θ in (0:ℝ)..1, r * (loopVec α γ g J f C x θ a - J x a) = 0 := by
  have h3 : IntervalIntegrable (fun θ => α (lpar g J f C x, θ) * J x a) volume 0 1 :=
    Continuous.intervalIntegrable (hα.mul continuous_const) _ _
  have h4 : IntervalIntegrable (fun θ => γ (lpar g J f C x, θ) * f x a) volume 0 1 :=
    Continuous.intervalIntegrable (hγ.mul continuous_const) _ _
  simp only [loopVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (h3.add h4) intervalIntegrable_const,
    intervalIntegral.integral_add h3 h4,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, h1, h2,
    intervalIntegral.integral_const]
  simp

end loop

/-- **E1. Profiles.** The periodic primitive `Y` of `√|g| (Γ - J)` and the second periodic primitive `H` of
`ampH g k X` exist as smooth functions on `Pt m × ℝ` that vanish for `x` outside the support of `C`.
Proof: the two functions are smooth on `Ω × ℝ` (near points of the support by admissibility, elsewhere they are
zero since `C ≤ c₁` there), A6, mean zero by the property (a), A3. (`1 ≤ M` is needed: for `M = 0` the
set `LoopDom M` contains the points `(0,0,0,c)`, where the coefficients need not be smooth.) -/
theorem exists_profiles {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J f : Pt m → Vec4} {b C : Pt m → ℝ}
    (hg : ContDiffOn ℝ ∞ g Ω) (hJ : ContDiffOn ℝ ∞ J Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (hS : IsCompact (tsupport C)) (hSΩ : tsupport C ⊆ Ω)
    (hlor : ∀ x ∈ Ω, IsLorentzian (g x)) {Kf : ℝ → ℝ} {M η c₁ : ℝ} (hM : 1 ≤ M) {α γ : LPar × ℝ → ℝ}
    (hL : LoopCoeffs Kf M η α γ c₁) (hdom : ∀ x ∈ tsupport C, LoopDom M (lpar g J f C x))
    {k : Vec4} (hk : ∀ x ∈ tsupport C, 0 < ip (g x)⁻¹ k k) :
    ∃ (Y : Fin 4 → Pt m × ℝ → ℝ) (H H₁ : Fin 4 → Fin 4 → Pt m × ℝ → ℝ),
      (∀ a, Profile (tsupport C) (Y a)) ∧ (∀ a a', Profile (tsupport C) (H a a')) ∧ (∀ a a', H a a' = H a' a) ∧
      (∀ a x θ, HasDerivAt (fun s => Y a (x, s)) (√|(g x).det| * (loopVec α γ g J f C x θ a - J x a)) θ) ∧
      (∀ a a' x θ, HasDerivAt (fun s => H a a' (x, s)) (H₁ a a' (x, θ)) θ) ∧
      ∀ a a' x θ, HasDerivAt (fun s => H₁ a a' (x, s)) (ampH (g x) k (loopX α γ g J f b C x θ) a a') θ := by
  have _ := hS
  have hSc : IsClosed (tsupport C) := isClosed_tsupport C
  have hdet : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (hlor x hx).isUnit_det.ne_zero
  -- the open set where everything is smooth
  have hq : ContDiffOn ℝ ∞ (lpar g J f C) Ω := E1_lpar hg hJ hf hC
  have hkk : ContDiffOn ℝ ∞ (fun x => ip (g x)⁻¹ k k) Ω :=
    contDiffOn_ip (contDiffOn_inv hg hdet) contDiffOn_const contDiffOn_const
  obtain ⟨U, hUdef⟩ : ∃ U : Set (Pt m), U = (Ω ∩ lpar g J f C ⁻¹' LoopOpen) ∩ (Ω ∩ (fun x => ip (g x)⁻¹ k k) ⁻¹' Set.Ioi 0) :=
    ⟨_, rfl⟩
  have hUo : IsOpen U := by
    rw [hUdef]
    exact (hq.continuousOn.isOpen_inter_preimage hΩ isOpen_loopOpen).inter
      (hkk.continuousOn.isOpen_inter_preimage hΩ isOpen_Ioi)
  have hUΩ : U ⊆ Ω := by rw [hUdef]; exact fun x hx => hx.1.1
  have hUL : ∀ x ∈ U, lpar g J f C x ∈ LoopOpen := by rw [hUdef]; exact fun x hx => hx.1.2
  have hUk : ∀ x ∈ U, ip (g x)⁻¹ k k ≠ 0 := by rw [hUdef]; exact fun x hx => ne_of_gt hx.2.2
  have hSU : tsupport C ⊆ U := by
    rw [hUdef]
    exact fun x hx => ⟨⟨hSΩ hx, (hdom x hx).mem_open hM⟩, hSΩ hx, hk x hx⟩
  have hg' := hg.mono hUΩ
  have hJ' := hJ.mono hUΩ
  have hf' := hf.mono hUΩ
  have hb' := hb.mono hUΩ
  have hC' := hC.mono hUΩ
  have hV := E1_loopVec hg' hJ' hf' hC' hUL hL.smooth.1 hL.smooth.2
  -- outside the support the loop is constant
  have hoff : ∀ x, x ∉ tsupport C → ∀ θ, loopVec α γ g J f C x θ = J x := fun x hx θ => by
    have h1 : C x = 0 := image_eq_zero_of_notMem_tsupport hx
    obtain ⟨h2, h3⟩ := hL.trivial (lpar g J f C x) θ (by show C x ≤ c₁; rw [h1]; exact hL.c₁_pos.le)
    simp [loopVec, h2, h3]
  have hperV : ∀ x θ, loopVec α γ g J f C x (θ + 1) = loopVec α γ g J f C x θ := fun x θ => by
    obtain ⟨h1, h2⟩ := hL.periodic (lpar g J f C x) θ
    simp only [loopVec, h1, h2]
  -- the first integrand
  have hy : ∀ a, Profile (tsupport C)
      (fun z : Pt m × ℝ => √|(g z.1).det| * (loopVec α γ g J f C z.1 z.2 a - J z.1 a)) := fun a => by
    refine ⟨contDiff_of_off hUo hSc hSU ?_ ?_, fun x θ => ?_, ?_⟩
    · exact (E1_lift (contDiffOn_sqrtDet hg' fun x hx => hdet x (hUΩ hx))).mul
        ((hV a).sub (E1_lift (contDiffOn_coord hJ' a)))
    · intro x hx θ; simp only [hoff x hx θ, sub_self, mul_zero]
    · simp only [hperV]
    · intro x hx θ; simp only [hoff x hx θ, sub_self, mul_zero]
  have hy0 : ∀ a x, ∫ θ in (0:ℝ)..1, √|(g x).det| * (loopVec α γ g J f C x θ a - J x a) = 0 := fun a x => by
    by_cases hx : x ∈ tsupport C
    · obtain ⟨h1, h2⟩ := hL.mean _ (hdom x hx)
      exact E1_loopVec_mean (E1_cont (E1_coef (hq.mono hUΩ) hUL hL.smooth.1) (hSU hx))
        (E1_cont (E1_coef (hq.mono hUΩ) hUL hL.smooth.2) (hSU hx)) h1 h2 _ a
    · simp [hoff x hx]
  -- the second integrand
  have hX0 : ∀ x, x ∉ tsupport C → ∀ θ, loopX α γ g J f b C x θ = 0 := fun x hx θ => E1_loopX_zero (hoff x hx) θ
  have hh : ∀ a a', Profile (tsupport C)
      (fun z : Pt m × ℝ => ampH (g z.1) k (loopX α γ g J f b C z.1 z.2) a a') := fun a a' => by
    refine ⟨contDiff_of_off hUo hSc hSU ?_ ?_, fun x θ => ?_, ?_⟩
    · exact E1_ampH hg' (fun x hx => hdet x (hUΩ hx)) hUk
        (E1_loopX hUo hg' hJ' hf' hb' hC' hUL hL.smooth.1 hL.smooth.2) a a'
    · intro x hx θ; simp only [hX0 x hx θ, E1_ampH_zero, Matrix.zero_apply]
    · simp only [loopX, hperV]
    · intro x hx θ; simp only [hX0 x hx θ, E1_ampH_zero, Matrix.zero_apply]
  have hh0 : ∀ a a' x, ∫ θ in (0:ℝ)..1, ampH (g x) k (loopX α γ g J f b C x θ) a a' = 0 := fun a a' x => by
    by_cases hx : x ∈ tsupport C
    · have hXs := E1_loopX hUo hg' hJ' hf' hb' hC' hUL hL.smooth.1 hL.smooth.2
      exact E1_ampH_mean (g x) k (X := fun θ => loopX α γ g J f b C x θ)
        (fun i j => E1_cont (contDiffOn_entry hXs i j) (hSU hx))
        (fun i j => E1_loopX_mean (fun a => E1_cont (hV a) (hSU hx)) i j) a a'
    · simp [hX0 x hx, E1_ampH_zero]
  have hhs : ∀ a a' x θ, ampH (g x) k (loopX α γ g J f b C x θ) a a'
      = ampH (g x) k (loopX α γ g J f b C x θ) a' a := fun a a' x θ => by
    by_cases hx : x ∈ tsupport C
    · exact E1_ampH_symm (hlor x (hSΩ hx)).symm k (E1_loopX_symm θ) a a'
    · simp only [hX0 x hx θ, E1_ampH_zero, Matrix.zero_apply]
  -- primitives
  choose Y hY _ hYd using fun a => (hy a).exists_primitive (hy0 a)
  choose G hG hG0 hGd using fun a a' => (hh a a').exists_primitive (hh0 a a')
  choose H hH _ hHd using fun a a' => (hG a a').exists_primitive (hG0 a a')
  refine ⟨Y, fun a a' => H (min a a') (max a a'), fun a a' => G (min a a') (max a a'), hY, fun a a' => hH _ _,
    fun a a' => ?_, hYd, fun a a' => hHd _ _, fun a a' x θ => ?_⟩
  · simp only [min_comm a a', max_comm a a']
  · have h1 := hGd (min a a') (max a a') x θ
    rcases le_total a a' with h | h
    · simpa only [min_eq_left h, max_eq_right h] using h1
    · rw [hhs a a' x θ]
      simpa only [min_eq_right h, max_eq_left h] using h1

/-! ## E2. High frequency -/

/-!
### E2a: the metric at high frequency (`metric_osc`)
-/

/-- The derivative in `θ` of a profile is a profile. -/
theorem E2a_profile_deriv {S : Set (Pt m)} {W W₁ : Pt m × ℝ → ℝ} (hW : Profile S W)
    (h : ∀ x θ, HasDerivAt (fun s => W (x, s)) (W₁ (x, θ)) θ) : Profile S W₁ := by
  have key : W₁ = fun z => fderiv ℝ W z ((0 : Pt m), (1:ℝ)) := by
    funext ⟨x, θ⟩
    have h1 : HasFDerivAt W (fderiv ℝ W (x, θ)) (x, θ) :=
      ((hW.smooth.differentiable (by simp)) (x, θ)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : Pt m), (1:ℝ)) θ :=
      (hasDerivAt_const θ x).prodMk (hasDerivAt_id θ)
    exact (h x θ).unique (h1.comp_hasDerivAt θ h2)
  refine ⟨?_, fun x θ => ?_, fun x hx θ => ?_⟩
  · rw [key]
    exact (hW.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  · have h1 : HasDerivAt (fun s => W (x, s + 1)) (W₁ (x, θ + 1)) θ := (h x (θ + 1)).comp_add_const θ 1
    have h2 : (fun s => W (x, s + 1)) = fun s => W (x, s) := funext fun s => hW.periodic x s
    rw [h2] at h1
    exact h1.unique (h x θ)
  · have h1 := h x θ
    have h2 : (fun s => W (x, s)) = fun _ => (0:ℝ) := funext fun s => hW.off x hx s
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const θ (0:ℝ))

theorem E2a_profile_fract {S : Set (Pt m)} {W : Pt m × ℝ → ℝ} (hW : Profile S W) (x : Pt m) (θ : ℝ) :
    W (x, Int.fract θ) = W (x, θ) := by
  have h1 : Function.Periodic (fun s => W (x, s)) 1 := hW.periodic x
  have h2 := h1.sub_int_mul_eq (x := θ) ⌊θ⌋
  rw [mul_one, Int.self_sub_floor] at h2
  exact h2

/-- The estimates for one component `λ⁻² W(x, λℓ(x))`. -/
theorem E2a_one {S : Set (Pt m)} (hS : IsCompact S) {W W₁ W₂ : Pt m × ℝ → ℝ} (hW : Profile S W)
    (h₁ : ∀ x θ, HasDerivAt (fun s => W (x, s)) (W₁ (x, θ)) θ)
    (h₂ : ∀ x θ, HasDerivAt (fun s => W₁ (x, s)) (W₂ (x, θ)) θ) (ℓ : Pt m →L[ℝ] ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ lam : ℝ, 1 ≤ lam →
      ContDiff ℝ ∞ (fun y => (lam ^ 2)⁻¹ * W (y, lam * ℓ y)) ∧ ∀ x,
      |(lam ^ 2)⁻¹ * W (x, lam * ℓ x)| ≤ B / lam ∧
      (∀ c, |pd P c (fun y => (lam ^ 2)⁻¹ * W (y, lam * ℓ y)) x| ≤ B / lam) ∧
      ∀ c d, |pd P c (pd P d fun y => (lam ^ 2)⁻¹ * W (y, lam * ℓ y)) x
        - kvec P ℓ c * kvec P ℓ d * W₂ (x, lam * ℓ x)| ≤ B / lam := by
  obtain ⟨B₀, hB₀, hosc⟩ := osc_bounds P hS hW h₁ h₂ ℓ
  obtain ⟨B₁, hB₁, hbd⟩ := (E2a_profile_deriv hW h₁).bounded hS
  have hk0 : 0 ≤ ‖kvec P ℓ‖ := norm_nonneg _
  have hk : ∀ a, |kvec P ℓ a| ≤ ‖kvec P ℓ‖ := fun a => by
    have := norm_le_pi_norm (kvec P ℓ) a
    rwa [Real.norm_eq_abs] at this
  have hB : 0 ≤ ‖kvec P ℓ‖ * B₁ := mul_nonneg hk0 hB₁
  refine ⟨B₀ + ‖kvec P ℓ‖ * B₁, by positivity, fun lam hlam => ?_⟩
  obtain ⟨hsm, hx⟩ := hosc lam hlam
  have hl0 : 0 < lam := by linarith
  have hl2 : 0 < (lam ^ 2)⁻¹ := by positivity
  set u : Pt m → ℝ := fun y => W (y, lam * ℓ y) with hu
  have hdu : ∀ y, DifferentiableAt ℝ u y := fun y => (hsm.differentiable (by simp)) y
  have hpdu : ∀ d, ContDiffOn ℝ ∞ (pd P d u) Set.univ := fun d => contDiffOn_pd P isOpen_univ hsm.contDiffOn d
  have hdpu : ∀ d y, DifferentiableAt ℝ (pd P d u) y := fun d y =>
    ((contDiffOn_univ.1 (hpdu d)).differentiable (by simp)) y
  have hpd1 : ∀ d, pd P d (fun y => (lam ^ 2)⁻¹ * u y) = fun y => (lam ^ 2)⁻¹ * pd P d u y := fun d =>
    funext fun y => pd_const_mul P _ (hdu y)
  -- `(λ²)⁻¹ * (t * λ) = t / λ`
  have hcan : ∀ t, (lam ^ 2)⁻¹ * (t * lam) = t / lam := fun t => by field_simp
  refine ⟨contDiff_const.mul hsm, fun x => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hx x
  refine ⟨?_, fun c => ?_, fun c d => ?_⟩
  · rw [abs_mul, abs_of_pos hl2, ← hcan]
    refine mul_le_mul_of_nonneg_left (a1.trans ?_) hl2.le
    nlinarith
  · rw [hpd1, abs_mul, abs_of_pos hl2, ← hcan]
    refine mul_le_mul_of_nonneg_left ?_ hl2.le
    have h1 : |lam * kvec P ℓ c * W₁ (x, lam * ℓ x)| ≤ lam * (‖kvec P ℓ‖ * B₁) := by
      rw [abs_mul, abs_mul, abs_of_pos hl0, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hk c) (hbd _) (abs_nonneg _) hk0) hl0.le
    have h2 := a2 c
    have h3 : |pd P c u x| ≤ B₀ + lam * (‖kvec P ℓ‖ * B₁) := by
      calc |pd P c u x| = |(pd P c u x - lam * kvec P ℓ c * W₁ (x, lam * ℓ x))
            + lam * kvec P ℓ c * W₁ (x, lam * ℓ x)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add h2 h1)
    nlinarith
  · rw [hpd1, pd_const_mul P _ (hdpu d x)]
    have h1 : (lam ^ 2)⁻¹ * pd P c (pd P d u) x - kvec P ℓ c * kvec P ℓ d * W₂ (x, lam * ℓ x)
        = (lam ^ 2)⁻¹ * (pd P c (pd P d u) x - lam ^ 2 * (kvec P ℓ c * kvec P ℓ d) * W₂ (x, lam * ℓ x)) := by
      field_simp
    rw [h1, abs_mul, abs_of_pos hl2, ← hcan]
    refine mul_le_mul_of_nonneg_left ((a3 c d).trans ?_) hl2.le
    nlinarith

/-- The estimates for all components with one constant. -/
theorem E2a_all {S : Set (Pt m)} (hS : IsCompact S) {H H₁ H₂ : Fin 4 → Fin 4 → Pt m × ℝ → ℝ}
    (hH : ∀ a b, Profile S (H a b))
    (h₁ : ∀ a b x θ, HasDerivAt (fun s => H a b (x, s)) (H₁ a b (x, θ)) θ)
    (h₂ : ∀ a b x θ, HasDerivAt (fun s => H₁ a b (x, s)) (H₂ a b (x, θ)) θ) (ℓ : Pt m →L[ℝ] ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ lam : ℝ, 1 ≤ lam → ∀ a b,
      ContDiff ℝ ∞ (fun y => (lam ^ 2)⁻¹ * H a b (y, lam * ℓ y)) ∧ ∀ x,
      |(lam ^ 2)⁻¹ * H a b (x, lam * ℓ x)| ≤ B / lam ∧
      (∀ c, |pd P c (fun y => (lam ^ 2)⁻¹ * H a b (y, lam * ℓ y)) x| ≤ B / lam) ∧
      ∀ c d, |pd P c (pd P d fun y => (lam ^ 2)⁻¹ * H a b (y, lam * ℓ y)) x
        - kvec P ℓ c * kvec P ℓ d * H₂ a b (x, lam * ℓ x)| ≤ B / lam := by
  choose B hB0 hB using fun a b => E2a_one P hS (hH a b) (h₁ a b) (h₂ a b) ℓ
  have hle : ∀ a b, B a b ≤ ∑ a, ∑ b, B a b := fun a b =>
    (Finset.single_le_sum (f := fun b => B a b) (fun b _ => hB0 a b) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, B a b) (fun a _ => Finset.sum_nonneg fun b _ => hB0 a b)
        (Finset.mem_univ a))
  refine ⟨∑ a, ∑ b, B a b, Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hB0 a b,
    fun lam hlam a b => ?_⟩
  have hl0 : 0 < lam := by linarith
  have hdiv : B a b / lam ≤ (∑ a, ∑ b, B a b) / lam := div_le_div_of_nonneg_right (hle a b) hl0.le
  obtain ⟨q1, q2⟩ := hB a b lam hlam
  exact ⟨q1, fun x => ⟨(q2 x).1.trans hdiv, fun c => ((q2 x).2.1 c).trans hdiv,
    fun c d => ((q2 x).2.2 c d).trans hdiv⟩⟩

/-- Metrics close to `g` on a compact set are Lorentzian, with one radius. -/
theorem E2a_radius {S : Set (Pt m)} (hS : IsCompact S) {g : Pt m → Mat4} (hg : ContinuousOn g S)
    (hlor : ∀ x ∈ S, IsLorentzian (g x)) :
    ∃ r > 0, ∀ x ∈ S, ∀ g' : Mat4, g'.IsSymm → MLe (g' - g x) r → IsLorentzian g' := by
  have hsy : ∀ A : Mat4, A.IsSymm → (2:ℝ)⁻¹ • (A + Aᵀ) = A := fun A hA => by
    rw [hA.eq]; ext a b; simp; ring
  have hK : IsCompact (g '' S) := hS.image_of_continuousOn hg
  have hsub : g '' S ⊆ {A : Mat4 | IsLorentzian ((2:ℝ)⁻¹ • (A + Aᵀ))} := by
    rintro _ ⟨x, hx, rfl⟩
    show IsLorentzian _
    rw [hsy _ (hlor x hx).symm]; exact hlor x hx
  obtain ⟨r, hr, hr2⟩ := hK.exists_cthickening_subset_open IsLorentzian.isOpen_symm hsub
  refine ⟨r, hr, fun x hx g' hs hg' => ?_⟩
  have h1 : g' ∈ Metric.cthickening r (g '' S) := by
    refine Metric.mem_cthickening_of_dist_le g' (g x) r _ ⟨x, hx, rfl⟩ ?_
    rw [dist_eq_norm]
    exact (Matrix.norm_le_iff hr.le).2 fun a b => hg' a b
  have h2 : IsLorentzian ((2:ℝ)⁻¹ • (g' + g'ᵀ)) := hr2 h1
  rwa [hsy _ hs] at h2

/-- The set of jets `(g, ∂g, ∂∂g + k k H₂(x,θ))`, `x ∈ S`, `θ ∈ [0,1]`, is compact. -/
theorem E2a_jets_compact {Ω S : Set (Pt m)} (hΩ : IsOpen Ω) (hS : IsCompact S) (hSΩ : S ⊆ Ω) {g : Pt m → Mat4}
    (hg : ContDiffOn ℝ ∞ g Ω) (k : Vec4) {H₂ : Fin 4 → Fin 4 → Pt m × ℝ → ℝ}
    (hc : ∀ a b, Continuous (H₂ a b)) :
    IsCompact ((fun z : Pt m × ℝ => ((g z.1, j1 P g z.1,
      fun c d a b => j2 P g z.1 c d a b + k c * k d * H₂ a b z) : Mat4 × Jet1 × Jet2)) ''
        (S ×ˢ Set.Icc (0:ℝ) 1)) := by
  refine (hS.prod isCompact_Icc).image_of_continuousOn ?_
  have hfst : ContinuousOn (fun z : Pt m × ℝ => z.1) (S ×ˢ Set.Icc (0:ℝ) 1) := continuous_fst.continuousOn
  have hmaps : Set.MapsTo (fun z : Pt m × ℝ => z.1) (S ×ˢ Set.Icc (0:ℝ) 1) Ω := fun z hz => hSΩ hz.1
  have hgab : ∀ a b, ContDiffOn ℝ ∞ (fun y => g y a b) Ω := fun a b => contDiffOn_entry hg a b
  refine ContinuousOn.prodMk (hg.continuousOn.comp hfst hmaps) (ContinuousOn.prodMk ?_ ?_)
  · refine continuousOn_pi.2 fun d => continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
    exact (contDiffOn_pd P hΩ (hgab a b) d).continuousOn.comp hfst hmaps
  · refine continuousOn_pi.2 fun c => continuousOn_pi.2 fun d => continuousOn_pi.2 fun a =>
      continuousOn_pi.2 fun b => ?_
    refine ContinuousOn.add ?_ (continuousOn_const.mul (hc a b).continuousOn)
    exact (contDiffOn_pd P hΩ (contDiffOn_pd P hΩ (hgab a b) d) c).continuousOn.comp hfst hmaps

/-- **E2a. The metric at high frequency.** `g' = g + λ⁻² H(x, λℓ(x))` for large `λ`: smooth, Lorentzian, close in
`C¹`, second derivatives `∂∂g + k k H₂`, energy tensor `T` plus the symbol applied to `H₂`.
Proof: A5 for the first two claims; for the energy tensor B2, B3 (uniform continuity near the compact set of
jets `(g, ∂g, ∂∂g + k k H₂(x,θ))`, `x ∈ S`, `θ ∈ [0,1]`, `IsCompact.uniformContinuousAt_of_continuousAt`), B4. -/
theorem metric_osc {Ω S : Set (Pt m)} (hΩ : IsOpen Ω) (hS : IsCompact S) (hSΩ : S ⊆ Ω) {g : Pt m → Mat4}
    (hg : ContDiffOn ℝ ∞ g Ω) (hlor : ∀ x ∈ Ω, IsLorentzian (g x)) (ℓ : Pt m →L[ℝ] ℝ)
    {H H₁ H₂ : Fin 4 → Fin 4 → Pt m × ℝ → ℝ} (hH : ∀ a b, Profile S (H a b)) (hsymm : ∀ a b, H a b = H b a)
    (h₁ : ∀ a b x θ, HasDerivAt (fun s => H a b (x, s)) (H₁ a b (x, θ)) θ)
    (h₂ : ∀ a b x θ, HasDerivAt (fun s => H₁ a b (x, s)) (H₂ a b (x, θ)) θ) {η : ℝ} (hη : 0 < η) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ lam, Λ ≤ lam → ∀ g' : Pt m → Mat4,
      (g' = fun x => g x + Matrix.of fun a b => (lam ^ 2)⁻¹ * H a b (x, lam * ℓ x)) →
      ContDiffOn ℝ ∞ g' Ω ∧ (∀ x ∈ Ω, IsLorentzian (g' x)) ∧ (∀ x, x ∉ S → g' x = g x) ∧ ∀ x ∈ Ω, C1Le P g g' x η ∧
      (∀ c d a b, |j2 P g' x c d a b - (j2 P g x c d a b + kvec P ℓ c * kvec P ℓ d * H₂ a b (x, lam * ℓ x))| ≤ η) ∧
      MLe (energy P g' x - (energy P g x + einOfRic (g x) (ricSymbol (g x) (kvec P ℓ)
        (Matrix.of fun a b => H₂ a b (x, lam * ℓ x))))) η := by
  have hH₁ : ∀ a b, Profile S (H₁ a b) := fun a b => E2a_profile_deriv (hH a b) (h₁ a b)
  have hH₂ : ∀ a b, Profile S (H₂ a b) := fun a b => E2a_profile_deriv (hH₁ a b) (h₂ a b)
  -- symmetry of the derivatives
  have hs₁ : ∀ a b z, H₁ a b z = H₁ b a z := fun a b ⟨x, θ⟩ => by
    have := h₁ a b x θ
    rw [hsymm a b] at this
    exact this.unique (h₁ b a x θ)
  have hs₂ : ∀ a b z, H₂ a b z = H₂ b a z := fun a b ⟨x, θ⟩ => by
    have h := h₂ a b x θ
    have h' : (fun s => H₁ a b (x, s)) = fun s => H₁ b a (x, s) := funext fun s => hs₁ a b (x, s)
    rw [h'] at h
    exact h.unique (h₂ b a x θ)
  have hdet : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (hlor x hx).isUnit_det.ne_zero
  obtain ⟨r, hr, hrad⟩ := E2a_radius hS (hg.continuousOn.mono hSΩ) fun x hx => hlor x (hSΩ hx)
  have hZ := E2a_jets_compact P hΩ hS hSΩ hg (kvec P ℓ) (H₂ := H₂) fun a b => (hH₂ a b).smooth.continuous
  obtain ⟨δ, hδ, hunif⟩ := jetT_uniform hZ (by
    rintro _ ⟨z, hz, rfl⟩
    exact hdet z.1 (hSΩ hz.1)) hη
  obtain ⟨B, hB0, hB⟩ := E2a_all P hS hH h₁ h₂ ℓ
  set e := min η (min δ r) with he
  have he0 : 0 < e := lt_min hη (lt_min hδ hr)
  have heη : e ≤ η := min_le_left _ _
  have heδ : e ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have her : e ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨max 1 (B / e), le_max_left _ _, ?_⟩
  rintro lam hlam g' rfl
  have hl1 : 1 ≤ lam := (le_max_left _ _).trans hlam
  have hl0 : 0 < lam := by linarith
  have hBe : B / lam ≤ e := by
    rw [div_le_iff₀ hl0]
    have h1 := (div_le_iff₀ he0).1 ((le_max_right _ _).trans hlam)
    linarith
  set g' : Pt m → Mat4 := fun x => g x + Matrix.of fun a b => (lam ^ 2)⁻¹ * H a b (x, lam * ℓ x) with hg'
  have hg'ab : ∀ x a b, g' x a b = g x a b + (lam ^ 2)⁻¹ * H a b (x, lam * ℓ x) := fun x a b => rfl
  have hoff : ∀ x, x ∉ S → g' x = g x := fun x hx => by
    ext a b; rw [hg'ab, (hH a b).off x hx]; simp
  have hgab : ∀ a b, ContDiffOn ℝ ∞ (fun y => g y a b) Ω := fun a b => contDiffOn_entry hg a b
  have hsm : ContDiffOn ℝ ∞ g' Ω := contDiffOn_mat.2 fun a b =>
    (hgab a b).add (hB lam hl1 a b).1.contDiffOn
  have hg's : ∀ x ∈ Ω, (g' x).IsSymm := fun x hx => by
    refine Matrix.IsSymm.ext fun a b => ?_
    rw [hg'ab, hg'ab, (hlor x hx).symm.apply a b, hsymm a b]
  have hclose : ∀ x, MLe (g' x - g x) e := fun x a b => by
    have h1 : (g' x - g x) a b = (lam ^ 2)⁻¹ * H a b (x, lam * ℓ x) := by
      rw [Matrix.sub_apply, hg'ab]; ring
    rw [h1]; exact ((hB lam hl1 a b).2 x).1.trans hBe
  have hlor' : ∀ x ∈ Ω, IsLorentzian (g' x) := fun x hx => by
    by_cases hxS : x ∈ S
    · exact hrad x hxS _ (hg's x hx) fun a b => (hclose x a b).trans her
    · rw [hoff x hxS]; exact hlor x hx
  -- derivatives of the components
  have hda : ∀ x ∈ Ω, ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x := fun x hx a b =>
    ((hgab a b).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hdu : ∀ a b x, DifferentiableAt ℝ (fun y => (lam ^ 2)⁻¹ * H a b (y, lam * ℓ y)) x := fun a b x =>
    ((hB lam hl1 a b).1.differentiable (by simp)) x
  have hpd1 : ∀ x ∈ Ω, ∀ d a b, pd P d (fun y => g' y a b) x
      = pd P d (fun y => g y a b) x + pd P d (fun y => (lam ^ 2)⁻¹ * H a b (y, lam * ℓ y)) x :=
    fun x hx d a b => pd_add P (hda x hx a b) (hdu a b x)
  have hpd2 : ∀ x ∈ Ω, ∀ c d a b, pd P c (pd P d fun y => g' y a b) x
      = pd P c (pd P d fun y => g y a b) x
        + pd P c (pd P d fun y => (lam ^ 2)⁻¹ * H a b (y, lam * ℓ y)) x := fun x hx c d a b => by
    have h1 : (pd P d fun y => g' y a b) =ᶠ[nhds x] fun y => pd P d (fun y => g y a b) y
        + pd P d (fun y => (lam ^ 2)⁻¹ * H a b (y, lam * ℓ y)) y := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hpd1 y hy d a b
    rw [pd_congr P h1]
    refine pd_add P ?_ ?_
    · exact ((contDiffOn_pd P hΩ (hgab a b) d).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    · exact ((contDiffOn_pd P hΩ (hB lam hl1 a b).1.contDiffOn d).contDiffAt (hΩ.mem_nhds hx)).differentiableAt
        (by simp)
  have hj1 : ∀ x ∈ Ω, ∀ d a b, |j1 P g' x d a b - j1 P g x d a b| ≤ e := fun x hx d a b => by
    have h1 : j1 P g' x d a b - j1 P g x d a b
        = pd P d (fun y => (lam ^ 2)⁻¹ * H a b (y, lam * ℓ y)) x := by
      show pd P d (fun y => g' y a b) x - pd P d (fun y => g y a b) x = _
      rw [hpd1 x hx]; ring
    rw [h1]; exact (((hB lam hl1 a b).2 x).2.1 d).trans hBe
  have hj2 : ∀ x ∈ Ω, ∀ c d a b, |j2 P g' x c d a b
      - (j2 P g x c d a b + kvec P ℓ c * kvec P ℓ d * H₂ a b (x, lam * ℓ x))| ≤ e := fun x hx c d a b => by
    have h1 : j2 P g' x c d a b - (j2 P g x c d a b + kvec P ℓ c * kvec P ℓ d * H₂ a b (x, lam * ℓ x))
        = pd P c (pd P d fun y => (lam ^ 2)⁻¹ * H a b (y, lam * ℓ y)) x
          - kvec P ℓ c * kvec P ℓ d * H₂ a b (x, lam * ℓ x) := by
      show pd P c (pd P d fun y => g' y a b) x - (pd P c (pd P d fun y => g y a b) x + _) = _
      rw [hpd2 x hx]; ring
    rw [h1]; exact (((hB lam hl1 a b).2 x).2.2 c d).trans hBe
  have h2top : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  refine ⟨hsm, hlor', hoff, fun x hx => ⟨⟨fun a b => (hclose x a b).trans heη,
    fun c a b => (hj1 x hx c a b).trans heη⟩, fun c d a b => (hj2 x hx c d a b).trans heη, ?_⟩⟩
  by_cases hxS : x ∈ S
  · -- a point of `S`: uniform continuity of `jetT` near the compact set of jets
    have hsym2 : (Matrix.of fun a b => H₂ a b (x, lam * ℓ x) : Mat4).IsSymm :=
      Matrix.IsSymm.ext fun a b => hs₂ b a _
    have hE' := energy_eq_jet P ((hsm.contDiffAt (hΩ.mem_nhds hx)).of_le h2top) (hlor' x hx).isUnit_det.ne_zero
    have hE := energy_eq_jet P ((hg.contDiffAt (hΩ.mem_nhds hx)).of_le h2top) (hdet x hx)
    have hsymb := jetT_add_symbol (hlor x hx).symm (j1 P g x) (j2 P g x) (kvec P ℓ) hsym2
    rw [hE', hE, ← hsymb]
    refine hunif (g x, j1 P g x, fun c d a b => j2 P g x c d a b
      + kvec P ℓ c * kvec P ℓ d * H₂ a b (x, lam * ℓ x)) ?_ (g' x) (j1 P g' x) (j2 P g' x)
      (fun a b => (hclose x a b).trans heδ) (fun d a b => (hj1 x hx d a b).trans heδ)
      (fun c d a b => (hj2 x hx c d a b).trans heδ)
    refine ⟨(x, Int.fract (lam * ℓ x)), ⟨hxS, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    have h1 : ∀ a b, H₂ a b (x, Int.fract (lam * ℓ x)) = H₂ a b (x, lam * ℓ x) := fun a b =>
      E2a_profile_fract (hH₂ a b) x _
    simp only [h1]
  · -- outside `S` nothing changes
    have h1 : g' =ᶠ[nhds x] g := by
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hxS] with y hy
      exact hoff y hy
    have h2 : (Matrix.of fun a b => H₂ a b (x, lam * ℓ x) : Mat4) = 0 := by
      ext a b; exact (hH₂ a b).off x hxS _
    have h3 : einOfRic (g x) (ricSymbol (g x) (kvec P ℓ) (0 : Mat4)) = 0 := by
      have h4 : ricSymbol (g x) (kvec P ℓ) (0 : Mat4) = fun _ _ => 0 := by
        funext a b; simp [ricSymbol]
      rw [h4]; ext a b; simp [einOfRic]
    rw [h2, h3, (energy_congr P h1).1, add_zero, sub_self]
    intro a b
    simpa using hη.le

/-!
### E2b: the current at high frequency
-/

/-- The `θ`-derivative of a profile is a profile. -/
theorem E2b_deriv {S : Set (Pt m)} {W W₁ : Pt m × ℝ → ℝ} (hW : Profile S W)
    (h₁ : ∀ x θ, HasDerivAt (fun s => W (x, s)) (W₁ (x, θ)) θ) : Profile S W₁ := by
  have h2 : W₁ = fun z => fderiv ℝ W z ((0 : Pt m), (1 : ℝ)) := by
    funext z
    obtain ⟨x, θ⟩ := z
    have h3 : HasFDerivAt W (fderiv ℝ W (x, θ)) (x, θ) :=
      ((hW.smooth.differentiable (by simp)).differentiableAt).hasFDerivAt
    have h4 : HasDerivAt (fun s : ℝ => ((x, s) : Pt m × ℝ)) ((0 : Pt m), (1 : ℝ)) θ :=
      (hasDerivAt_const θ x).prodMk (hasDerivAt_id θ)
    exact (h₁ x θ).unique (h3.comp_hasDerivAt θ h4)
  refine ⟨?_, fun x θ => ?_, fun x hx θ => ?_⟩
  · rw [h2]
    exact (hW.smooth.fderiv_right (m := ∞) (by exact le_rfl)).clm_apply contDiff_const
  · have h3 : HasDerivAt (fun s => W (x, s + 1)) (W₁ (x, θ + 1)) θ := (h₁ x (θ + 1)).comp_add_const θ 1
    have h4 : (fun s => W (x, s + 1)) = fun s => W (x, s) := funext fun s => hW.periodic x s
    rw [h4] at h3
    exact h3.unique (h₁ x θ)
  · have h3 : (fun s => W (x, s)) = fun _ => 0 := funext fun s => hW.off x hx s
    have h4 := h₁ x θ
    rw [h3] at h4
    exact h4.unique (hasDerivAt_const θ 0)

/-- `|det g|^{-1/2}` is uniformly continuous near the values of `g` on a compact set. -/
theorem E2b_near {S : Set (Pt m)} (hS : IsCompact S) {g : Pt m → Mat4} (hg : ContinuousOn g S)
    (hd : ∀ x ∈ S, (g x).det ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ S, ∀ A : Mat4, MLe (A - g x) δ → |(√|A.det|)⁻¹ - (√|(g x).det|)⁻¹| ≤ ε := by
  have h1 : IsCompact (g '' S) := hS.image_of_continuousOn hg
  have h2 : ∀ A ∈ g '' S, ContinuousAt (fun A : Mat4 => (√|A.det|)⁻¹) A := by
    rintro _ ⟨x, hx, rfl⟩
    have h3 : ContinuousAt (fun A : Mat4 => A.det) (g x) := (continuous_id.matrix_det).continuousAt
    exact (Real.continuous_sqrt.continuousAt.comp h3.abs).inv₀
      (Real.sqrt_pos.2 (abs_pos.2 (hd x hx))).ne'
  have h3 := h1.uniformContinuousAt_of_continuousAt _ h2 (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, h4, h5⟩ := Metric.mem_uniformity_dist.1 h3
  refine ⟨δ / 2, by positivity, fun x hx A hA => ?_⟩
  have h6 : dist (g x) A < δ := by
    rw [dist_comm, dist_eq_norm]
    exact ((mLe_iff (by positivity)).1 hA).trans_lt (by linarith)
  have h7 := h5 h6 (Set.mem_image_of_mem g hx)
  rw [← Real.dist_eq, dist_comm]; exact le_of_lt h7

/-- The algebra of the estimate at one point. -/
theorem E2b_alg {r r' j D D₀ Q R ε d : ℝ} (hr : r ≠ 0) (hQ : |r * j + D₀| ≤ Q) (hR : |r⁻¹| ≤ R)
    (hε : |r'⁻¹ - r⁻¹| ≤ ε) (hε1 : ε ≤ 1) (hd : |D - D₀| ≤ d) :
    |r'⁻¹ * (r * j + D) - (j + r⁻¹ * D₀)| ≤ ε * Q + (R + 1) * d := by
  have h1 : r'⁻¹ * (r * j + D) - (j + r⁻¹ * D₀)
      = (r'⁻¹ - r⁻¹) * (r * j + D₀) + r'⁻¹ * (D - D₀) := by
    have : r⁻¹ * (r * j) = j := by field_simp
    linear_combination this
  have h2 : |r'⁻¹| ≤ R + 1 := by
    have h3 : r'⁻¹ = (r'⁻¹ - r⁻¹) + r⁻¹ := by ring
    rw [h3]
    exact (abs_add_le _ _).trans (by linarith)
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hε hQ (abs_nonneg _) ((abs_nonneg _).trans hε))
    (mul_le_mul h2 hd (abs_nonneg _) ((abs_nonneg _).trans h2))

/-- The divergence of `β = λ⁻¹ (y l - l y)` up to `8 L B / λ`. -/
theorem E2b_div {k l : Vec4} (hl : k ⬝ᵥ l = 1) {dy : Fin 4 → Fin 4 → ℝ} {Y₁ : Fin 4 → ℝ} {B L lam : ℝ}
    (hL : VLe l L) (hlam : 0 < lam) (h : ∀ a b, |dy a b - lam * k b * Y₁ a| ≤ B) (a : Fin 4) :
    |∑ b, lam⁻¹ * (l b * dy a b - l a * dy b b) - (Y₁ a - l a * ∑ c, k c * Y₁ c)| ≤ 8 * L * B * lam⁻¹ := by
  have h1 : ∑ b, lam⁻¹ * (l b * dy a b - l a * dy b b) - (Y₁ a - l a * ∑ c, k c * Y₁ c)
      = lam⁻¹ * ∑ b, (l b * (dy a b - lam * k b * Y₁ a) - l a * (dy b b - lam * k b * Y₁ b)) := by
    have h2 : Y₁ a = lam⁻¹ * ∑ b, l b * (lam * k b * Y₁ a) := by
      have h3 : ∑ b, l b * (lam * k b * Y₁ a) = lam * Y₁ a * (k ⬝ᵥ l) := by
        simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [h3, hl]; field_simp
    have h4 : l a * ∑ c, k c * Y₁ c = lam⁻¹ * ∑ b, l a * (lam * k b * Y₁ b) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by field_simp
    rw [h4]
    nth_rewrite 1 [h2]
    rw [← Finset.mul_sum, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have h5 : ∀ b, |l b * (dy a b - lam * k b * Y₁ a) - l a * (dy b b - lam * k b * Y₁ b)| ≤ 2 * L * B := fun b => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h6 := mul_le_mul (hL b) (h a b) (abs_nonneg _) hL0
    have h7 := mul_le_mul (hL a) (h b b) (abs_nonneg _) hL0
    linarith
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hlam), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 hlam).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ => h5 b).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; linarith

/-- **E2b. The current at high frequency.** `β^{ab} = λ⁻¹ (Y^a l^b - l^a Y^b)(x, λℓ(x))`,
`√|g'| J' = √|g| J + ∂_b β^{ab}`, for large `λ` and all `g'` close to `g`. -/
theorem current_osc {Ω S : Set (Pt m)} (hΩ : IsOpen Ω) (hS : IsCompact S) (hSΩ : S ⊆ Ω) {g : Pt m → Mat4}
    {J : Pt m → Vec4} (hg : ContDiffOn ℝ ∞ g Ω) (hJ : ContDiffOn ℝ ∞ J Ω) (hlor : ∀ x ∈ Ω, IsLorentzian (g x))
    (ℓ : Pt m →L[ℝ] ℝ) {l : Vec4} (hl : kvec P ℓ ⬝ᵥ l = 1) {Y Y₁ : Fin 4 → Pt m × ℝ → ℝ}
    (hY : ∀ a, Profile S (Y a)) (h₁ : ∀ a x θ, HasDerivAt (fun s => Y a (x, s)) (Y₁ a (x, θ)) θ)
    {η : ℝ} (hη : 0 < η) :
    ∃ Λ δ : ℝ, 1 ≤ Λ ∧ 0 < δ ∧ ∀ lam, Λ ≤ lam → ∀ g' : Pt m → Mat4, ContDiffOn ℝ ∞ g' Ω →
      (∀ x ∈ Ω, IsLorentzian (g' x)) → (∀ x, x ∉ S → g' x = g x) → (∀ x ∈ Ω, MLe (g' x - g x) δ) →
      ∃ (J' : Pt m → Vec4) (β : Pt m → Mat4), ContDiffOn ℝ ∞ J' Ω ∧ (∀ x, x ∉ S → J' x = J x) ∧ ContDiff ℝ ∞ β ∧
        (∀ x a b, β x a b = -β x b a) ∧ (∀ x, x ∉ S → β x = 0) ∧ (∀ x, MLe (β x) η) ∧
        (∀ x ∈ Ω, ∀ a, dens g' J' x a = dens g J x a + ∑ b, pd P b (fun y => β y a b) x) ∧
        ∀ x ∈ Ω, ∀ a, |J' x a - (J x a + (√|(g x).det|)⁻¹ * (Y₁ a (x, lam * ℓ x)
          - l a * ∑ c, kvec P ℓ c * Y₁ c (x, lam * ℓ x)))| ≤ η := by
  classical
  set k := kvec P ℓ with hk
  have hdet : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (hlor x hx).isUnit_det.ne_zero
  have hY₁ : ∀ a, Profile S (Y₁ a) := fun a => E2b_deriv (hY a) (h₁ a)
  -- the oscillation lemma for `Y`
  have hosc : ∀ a, ∃ B, 0 ≤ B ∧ ∀ lam : ℝ, 1 ≤ lam → ContDiff ℝ ∞ (fun y => Y a (y, lam * ℓ y)) ∧ ∀ x,
      |Y a (x, lam * ℓ x)| ≤ B ∧
      ∀ b, |pd P b (fun y => Y a (y, lam * ℓ y)) x - lam * k b * Y₁ a (x, lam * ℓ x)| ≤ B := fun a => by
    have h2 : ∀ x θ, HasDerivAt (fun s => Y₁ a (x, s)) (deriv (fun s => Y₁ a (x, s)) θ) θ := fun x θ => by
      have h3 : ContDiff ℝ ∞ (fun s : ℝ => Y₁ a (x, s)) := (hY₁ a).smooth.comp (contDiff_const.prodMk contDiff_id)
      exact ((h3.differentiable (by simp)).differentiableAt).hasDerivAt
    obtain ⟨B, hB0, hB⟩ := osc_bounds P hS (hY a) (h₁ a) (W₂ := fun z => deriv (fun s => Y₁ a (z.1, s)) z.2) h2 ℓ
    exact ⟨B, hB0, fun lam hlam => ⟨(hB lam hlam).1, fun x => ⟨((hB lam hlam).2 x).1, ((hB lam hlam).2 x).2.1⟩⟩⟩
  choose B₀ hB₀ hosc using hosc
  obtain ⟨B, hB1, hBle⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ a, B₀ a ≤ B :=
    ⟨1 + ∑ a, B₀ a, by have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => hB₀ a; linarith,
      fun a => by have := Finset.single_le_sum (fun a _ => hB₀ a) (Finset.mem_univ a); linarith⟩
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℝ, 1 ≤ L ∧ VLe l L :=
    ⟨1 + ‖l‖, by have := norm_nonneg l; linarith, fun a => by have := norm_le_pi_norm l a; rw [Real.norm_eq_abs] at this; linarith⟩
  -- the ideal divergence is bounded
  have hD₀ : ∃ G, 0 ≤ G ∧ ∀ a z, |Y₁ a z - l a * ∑ c, k c * Y₁ c z| ≤ G := by
    choose G hG0 hG using fun a => (hY₁ a).bounded hS
    refine ⟨∑ a, (G a + |l a| * ∑ c, |k c| * G c), Finset.sum_nonneg fun a _ => by
      have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => mul_nonneg (abs_nonneg (k c)) (hG0 c)
      have := hG0 a; positivity, fun a z => ?_⟩
    have h2 : |Y₁ a z - l a * ∑ c, k c * Y₁ c z| ≤ G a + |l a| * ∑ c, |k c| * G c := by
      refine (abs_sub _ _).trans (add_le_add (hG a z) ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)) (abs_nonneg _)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hG c z) (abs_nonneg _)
    refine h2.trans (Finset.single_le_sum (f := fun a => G a + |l a| * ∑ c, |k c| * G c) (fun a _ => ?_) (Finset.mem_univ a))
    have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => mul_nonneg (abs_nonneg (k c)) (hG0 c)
    have := hG0 a; positivity
  obtain ⟨G, hG0, hG⟩ := hD₀
  -- bounds on `S`
  have hr0 : ∀ x ∈ Ω, √|(g x).det| ≠ 0 := fun x hx => (Real.sqrt_pos.2 (abs_pos.2 (hdet x hx))).ne'
  obtain ⟨R, hR1, hR⟩ := exists_bound hS (((contDiffOn_sqrtDet hg hdet).continuousOn.mono hSΩ).inv₀
    fun x hx => hr0 x (hSΩ hx))
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q, ∀ x ∈ S, ∀ a, |√|(g x).det| * J x a| ≤ Q := by
    choose q _ hq using fun a => exists_bound hS ((contDiffOn_dens hg hJ hdet a).continuousOn.mono hSΩ)
    exact ⟨∑ a, |q a|, fun x hx a => ((hq a x hx).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun a => |q a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a))⟩
  obtain ⟨Q, hQ1, hQ⟩ : ∃ Q : ℝ, 1 ≤ Q ∧ Q₀ + G ≤ Q := ⟨max 1 (Q₀ + G), le_max_left _ _, le_max_right _ _⟩
  set ε := min 1 (η / (2 * Q)) with hεd
  have hε0 : 0 < ε := by positivity
  have hεQ : ε * Q ≤ η / 2 := by
    have h2 : ε ≤ η / (2 * Q) := min_le_right _ _
    calc ε * Q ≤ η / (2 * Q) * Q := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = η / 2 := by have : Q ≠ 0 := by positivity
                      field_simp
  obtain ⟨δ, hδ, hnear⟩ := E2b_near hS (hg.continuousOn.mono hSΩ) (fun x hx => hdet x (hSΩ hx)) hε0
  refine ⟨1 + 16 * (R + 1) * L * B / η, δ, by have : 0 ≤ 16 * (R + 1) * L * B / η := by positivity
                                              linarith, hδ, ?_⟩
  intro lam hlam g' hg' hlor' hoff hclose
  have hlam1 : 1 ≤ lam := le_trans (by have : 0 ≤ 16 * (R + 1) * L * B / η := by positivity
                                       linarith) hlam
  have hlam0 : 0 < lam := by linarith
  have hsmall : 16 * (R + 1) * L * B * lam⁻¹ ≤ η := by
    have h2 : 16 * (R + 1) * L * B / η ≤ lam := by linarith
    rw [div_le_iff₀ hη] at h2
    rw [← div_eq_mul_inv, div_le_iff₀ hlam0]; linarith
  have hdet' : ∀ x ∈ Ω, (g' x).det ≠ 0 := fun x hx => (hlor' x hx).isUnit_det.ne_zero
  have hr0' : ∀ x ∈ Ω, √|(g' x).det| ≠ 0 := fun x hx => (Real.sqrt_pos.2 (abs_pos.2 (hdet' x hx))).ne'
  -- the potential
  let y : Fin 4 → Pt m → ℝ := fun a x => Y a (x, lam * ℓ x)
  have hy : ∀ a, ContDiff ℝ ∞ (y a) := fun a => (hosc a lam hlam1).1
  have hyd : ∀ a x, DifferentiableAt ℝ (y a) x := fun a x => ((hy a).differentiable (by simp)).differentiableAt
  let β : Pt m → Mat4 := fun x => Matrix.of fun a b => lam⁻¹ * (l b * y a x - l a * y b x)
  have hβe : ∀ x a b, β x a b = lam⁻¹ * (l b * y a x - l a * y b x) := fun x a b => rfl
  have hβs : ContDiff ℝ ∞ β := contDiffOn_univ.1 (contDiffOn_mat.2 fun a b => contDiffOn_univ.2
    (contDiff_const.mul ((contDiff_const.mul (hy a)).sub (contDiff_const.mul (hy b)))))
  have hβ0 : ∀ x, x ∉ S → β x = 0 := fun x hx => by
    ext a b
    rw [hβe]
    show lam⁻¹ * (l b * Y a (x, lam * ℓ x) - l a * Y b (x, lam * ℓ x)) = 0
    rw [(hY a).off x hx, (hY b).off x hx]; ring
  have hβd : ∀ x a b, pd P b (fun z => β z a b) x = lam⁻¹ * (l b * pd P b (y a) x - l a * pd P b (y b) x) :=
    fun x a b => by
      have h2 : (fun z => β z a b) = fun z => lam⁻¹ * (l b * y a z - l a * y b z) := rfl
      have h3 : DifferentiableAt ℝ (fun z => l b * y a z - l a * y b z) x :=
        ((hyd a x).const_mul _).fun_sub ((hyd b x).const_mul _)
      rw [h2, pd_const_mul P _ h3, pd_sub P ((hyd a x).const_mul _) ((hyd b x).const_mul _), pd_const_mul P _ (hyd a x),
        pd_const_mul P _ (hyd b x)]
  let D : Pt m → Fin 4 → ℝ := fun x a => ∑ b, pd P b (fun z => β z a b) x
  have hDs : ∀ a, ContDiff ℝ ∞ (fun x => D x a) := fun a => ContDiff.sum fun b _ =>
    contDiffOn_univ.1 (contDiffOn_pd P isOpen_univ (contDiffOn_entry (contDiffOn_univ.2 hβs) a b) b)
  have hD0 : ∀ x, x ∉ S → ∀ a, D x a = 0 := fun x hx a => by
    refine Finset.sum_eq_zero fun b _ => ?_
    have h2 : (fun z => β z a b) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with z hz
      rw [hβ0 z hz]; rfl
    rw [pd_congr P h2, pd_const]
  -- the current
  let J' : Pt m → Vec4 := fun x a => if x ∈ Ω then (√|(g' x).det|)⁻¹ * (√|(g x).det| * J x a + D x a) else J x a
  have hJ' : ∀ x ∈ Ω, ∀ a, J' x a = (√|(g' x).det|)⁻¹ * (√|(g x).det| * J x a + D x a) := fun x hx a => ite_eq_left hx
  have hJ'0 : ∀ x, x ∉ S → J' x = J x := fun x hx => by
    funext a
    by_cases h2 : x ∈ Ω
    · rw [hJ' x h2, hD0 x hx, hoff x hx, add_zero, ← mul_assoc, inv_mul_cancel₀ (hr0 x h2), one_mul]
    · exact ite_eq_right h2
  refine ⟨J', β, contDiffOn_vec.2 fun a => ?_, hJ'0, hβs, fun x a b => ?_, hβ0, fun x a b => ?_,
    fun x hx a => ?_, fun x hx a => ?_⟩
  · exact (((contDiffOn_sqrtDet hg' hdet').inv hr0').mul
      ((contDiffOn_dens hg hJ hdet a).add (hDs a).contDiffOn)).congr fun x hx => hJ' x hx a
  · rw [hβe, hβe]; ring
  · rw [hβe, abs_mul, abs_of_pos (inv_pos.2 hlam0)]
    have h2 : ∀ a, |y a x| ≤ B := fun a => ((hosc a lam hlam1).2 x).1.trans (hBle a)
    have h3 : |l b * y a x - l a * y b x| ≤ 2 * L * B := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h6 := mul_le_mul (hL b) (h2 a) (abs_nonneg _) (by linarith)
      have h7 := mul_le_mul (hL a) (h2 b) (abs_nonneg _) (by linarith)
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left h3 (inv_pos.2 hlam0).le) (le_trans ?_ hsmall)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 hlam0).le
    have h8 : 0 ≤ L * B := by positivity
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ R) h8]
  · show √|(g' x).det| * J' x a = √|(g x).det| * J x a + D x a
    rw [hJ' x hx, ← mul_assoc, mul_inv_cancel₀ (hr0' x hx), one_mul]
  · by_cases hxS : x ∈ S
    · rw [hJ' x hx]
      have h2 : |D x a - (Y₁ a (x, lam * ℓ x) - l a * ∑ c, k c * Y₁ c (x, lam * ℓ x))| ≤ 8 * L * B * lam⁻¹ := by
        have h3 := E2b_div (dy := fun a b => pd P b (y a) x) (Y₁ := fun a => Y₁ a (x, lam * ℓ x)) hl hL hlam0
          (fun a b => (((hosc a lam hlam1).2 x).2 b).trans (hBle a)) a
        have h4 : D x a = ∑ b, lam⁻¹ * (l b * pd P b (y a) x - l a * pd P b (y b) x) :=
          Finset.sum_congr rfl fun b _ => hβd x a b
        rw [h4]; exact h3
      have h5 := E2b_alg (j := J x a) (hr0 x hx)
        (((abs_add_le _ _).trans (add_le_add (hQ₀ x hxS a) (hG a (x, lam * ℓ x)))).trans hQ)
        (hR x hxS) (hnear x hxS (g' x) (hclose x hx)) (min_le_left _ _) h2
      refine h5.trans ?_
      have h6 : (R + 1) * (8 * L * B * lam⁻¹) = 16 * (R + 1) * L * B * lam⁻¹ / 2 := by ring
      rw [h6]; linarith
    · rw [hJ'0 x hxS]
      have h2 : ∀ c, Y₁ c (x, lam * ℓ x) = 0 := fun c => (hY₁ c).off x hxS _
      simp only [h2, mul_zero, Finset.sum_const_zero, add_zero, sub_self, abs_zero]
      exact hη.le

/-! ## E3. The pointwise estimate -/

/-! ### E3a: bounds for the symbol of `ampH` (`symbol_error`). -/

lemma E3a_const (n : ℕ) {c : ℝ} (hc : 1 ≤ c) : IsConst fun M => c * (max M 1) ^ n := by
  refine ⟨fun M M' h => ?_, fun M => ?_⟩
  · have h1 := max_le_max_right (1:ℝ) h
    have h5 : (0:ℝ) ≤ max M 1 := by positivity
    show c * (max M 1) ^ n ≤ c * (max M' 1) ^ n
    gcongr
  · have h1 : (1:ℝ) ≤ (max M 1) ^ n := one_le_pow₀ (le_max_right _ _)
    show 1 ≤ c * (max M 1) ^ n
    nlinarith

lemma E3a_mul_le {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma E3a_recip {M z : ℝ} (hM : 1 ≤ M) (hz : M⁻¹ ≤ z) : 0 < z ∧ |z⁻¹| ≤ M := by
  have h0 : 0 < M⁻¹ := inv_pos.2 (by linarith)
  have h1 : 0 < z := h0.trans_le hz
  refine ⟨h1, ?_⟩
  rw [abs_of_pos (inv_pos.2 h1)]
  exact inv_le_of_inv_le₀ (by linarith) hz

lemma E3a_ein {M q : ℝ} {g : Mat4} {k : Vec4} {X : Mat4} (hM : 1 ≤ M) (hs : g.IsSymm) (hd : IsUnit g.det)
    (hi : MLe g⁻¹ M) (hk : VLe k 1) (hk2 : M⁻¹ ≤ ip g⁻¹ k k) (hX : X.IsSymm) (htr : gtr g X = 0)
    (hq : VLe (X *ᵥ k) q) :
    MLe (einOfRic g (ricSymbol g k (ampH g k X)) - X) (12 * M ^ 2 * q) := by
  obtain ⟨h0, hr⟩ := E3a_recip hM hk2
  intro a b
  rw [Matrix.sub_apply, symbol_ampH hs hd h0.ne' hX htr a b]
  have hn : VLe (g⁻¹ *ᵥ k) (4 * (M * 1)) := hi.mulVec hk
  have hx : |k ⬝ᵥ (X *ᵥ k)| ≤ 4 * (1 * q) := hk.dot hq
  have e1 := E3a_mul_le (hn a) (hq b)
  have e2 := E3a_mul_le (hq a) (hn b)
  have e3 := E3a_mul_le (hi a b) hx
  have e4 : |g⁻¹ a b * (k ⬝ᵥ (X *ᵥ k)) - (g⁻¹ *ᵥ k) a * (X *ᵥ k) b - (X *ᵥ k) a * (g⁻¹ *ᵥ k) b| ≤ 12 * M * q := by
    rw [abs_le] at e1 e2 e3 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  have e5 := E3a_mul_le hr e4
  calc _ = |(ip g⁻¹ k k)⁻¹ * (g⁻¹ a b * (k ⬝ᵥ (X *ᵥ k)) - (g⁻¹ *ᵥ k) a * (X *ᵥ k) b
          - (X *ᵥ k) a * (g⁻¹ *ᵥ k) b)| := by congr 1; ring
    _ ≤ M * (12 * M * q) := e5
    _ = 12 * M ^ 2 * q := by ring

lemma E3a_amp {M y : ℝ} {g : Mat4} {k : Vec4} {X : Mat4} (hM : 1 ≤ M) (hg : MLe g M)
    (hk2 : M⁻¹ ≤ ip g⁻¹ k k) (hy : MLe X y) : MLe (ampH g k X) (1024 * M ^ 3 * y) := by
  obtain ⟨h0, hr⟩ := E3a_recip hM hk2
  have hy0 : 0 ≤ y := (abs_nonneg _).trans (hy 0 0)
  intro a b
  have h1 : |(g * X * g) a b| ≤ 4 * (4 * (M * y) * M) := (hg.mul hy).mul hg a b
  have h2 : |-(16 * Real.pi)| ≤ 64 := by
    rw [abs_neg, abs_of_pos (by positivity)]; linarith [Real.pi_le_four]
  have h3 := E3a_mul_le (E3a_mul_le h2 hr) h1
  calc _ = |-(16 * Real.pi) * (ip g⁻¹ k k)⁻¹ * (g * X * g) a b| := by
        simp only [ampH, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
    _ ≤ 64 * M * (4 * (4 * (M * y) * M)) := h3
    _ = 1024 * M ^ 3 * y := by ring

/-- **E3a. The symbol of `ampH`** with bounds: B5 says that the energy tensor changes by `X` up to terms with `X k`. -/
theorem symbol_error : ∃ K : ℝ → ℝ, IsConst K ∧ ∀ (M : ℝ) (g : Mat4) (k : Vec4) (X : Mat4) (q y : ℝ), 1 ≤ M →
    g.IsSymm → IsUnit g.det → MLe g M → MLe g⁻¹ M → ‖k‖ = 1 → M⁻¹ ≤ ip g⁻¹ k k → X.IsSymm → gtr g X = 0 →
    VLe (X *ᵥ k) q → MLe X y →
      MLe (einOfRic g (ricSymbol g k (ampH g k X)) - X) (K M * q) ∧
      |gtr g (einOfRic g (ricSymbol g k (ampH g k X)))| ≤ K M * q ∧ MLe (ampH g k X) (K M * y) := by
  refine ⟨fun M => 1024 * (max M 1) ^ 3, E3a_const 3 (by norm_num), ?_⟩
  intro M g k X q y hM hs hd hg hi hk hk2 hX htr hq hy
  simp only [max_eq_left hM]
  have hk1 : VLe k 1 := (vLe_iff zero_le_one).2 hk.le
  have hq0 : 0 ≤ q := (abs_nonneg _).trans (hq 0)
  have h1 := E3a_ein hM hs hd hi hk1 hk2 hX htr hq
  have h23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  have h2q : M ^ 2 * q ≤ M ^ 3 * q := mul_le_mul_of_nonneg_right h23 hq0
  have h3q : 0 ≤ M ^ 3 * q := by positivity
  refine ⟨h1.mono (by linarith), ?_, E3a_amp hM hg hk2 hy⟩
  have h2 := hg.gtr h1
  rw [gtr_sub, htr, sub_zero] at h2
  refine h2.trans ?_
  have h4 : 16 * (M * (12 * M ^ 2 * q)) = 192 * (M ^ 3 * q) := by ring
  rw [h4]; linarith

/-! ### E3: the pointwise estimate of one step (`patch_pointwise`). -/

lemma E3_mul_le {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma E3_add_le {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x + y| ≤ A + B :=
  (abs_add_le _ _).trans (add_le_add hx hy)

lemma E3_sub_le {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x - y| ≤ A + B :=
  (abs_sub _ _).trans (add_le_add hx hy)

/-- The tensor `A J J + B (J f + f J) + D f f`. -/
def E3_quad (A B D : ℝ) (J f : Vec4) : Mat4 :=
  A • dyad J + B • (Matrix.of fun a b => J a * f b + f a * J b) + D • dyad f

lemma E3_quad_apply (A B D : ℝ) (J f : Vec4) (a b : Fin 4) :
    E3_quad A B D J f a b = A * (J a * J b) + B * (J a * f b + f a * J b) + D * (f a * f b) := by
  simp [E3_quad]

lemma E3_quad_symm (A B D : ℝ) (J f : Vec4) : (E3_quad A B D J f).IsSymm := by
  ext a b; rw [Matrix.transpose_apply, E3_quad_apply, E3_quad_apply]; ring

lemma E3_quad_le {A B D p L : ℝ} {J f : Vec4} (hJ : VLe J L) (hf : VLe f L) (hA : |A| ≤ p) (hB : |B| ≤ p)
    (hD : |D| ≤ p) : MLe (E3_quad A B D J f) (4 * p * L ^ 2) := by
  intro a b
  rw [E3_quad_apply]
  have h1 := E3_mul_le hA (E3_mul_le (hJ a) (hJ b))
  have h2 := E3_mul_le hB (E3_add_le (E3_mul_le (hJ a) (hf b)) (E3_mul_le (hf a) (hJ b)))
  have h3 := E3_mul_le hD (E3_mul_le (hf a) (hf b))
  refine (E3_add_le (E3_add_le h1 h2) h3).trans (le_of_eq ?_)
  ring

lemma E3_quad_mulVec (A B D : ℝ) (J f k : Vec4) (a : Fin 4) :
    (E3_quad A B D J f *ᵥ k) a = (A * J a + B * f a) * (k ⬝ᵥ J) + (B * J a + D * f a) * (k ⬝ᵥ f) := by
  simp only [Matrix.mulVec, dotProduct, E3_quad_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

lemma E3_quad_mulVec_le {A B D p L : ℝ} {J f k : Vec4} (hJ : VLe J L) (hf : VLe f L) (hA : |A| ≤ p) (hB : |B| ≤ p)
    (hD : |D| ≤ p) : VLe (E3_quad A B D J f *ᵥ k) (2 * p * L * (|k ⬝ᵥ J| + |k ⬝ᵥ f|)) := by
  intro a
  rw [E3_quad_mulVec]
  have h1 := E3_mul_le (E3_add_le (E3_mul_le hA (hJ a)) (E3_mul_le hB (hf a))) (le_refl |k ⬝ᵥ J|)
  have h2 := E3_mul_le (E3_add_le (E3_mul_le hB (hJ a)) (E3_mul_le hD (hf a))) (le_refl |k ⬝ᵥ f|)
  refine (E3_add_le h1 h2).trans (le_of_eq ?_)
  ring

lemma E3_dyad_comb (α γ : ℝ) (J f : Vec4) :
    dyad (α • J + γ • f) = E3_quad (α ^ 2) (α * γ) (γ ^ 2) J f := by
  ext a b
  rw [E3_quad_apply]
  simp only [dyad_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma E3_quad_sub (A B D A' B' D' : ℝ) (J f : Vec4) :
    E3_quad A B D J f - E3_quad A' B' D' J f = E3_quad (A - A') (B - B') (D - D') J f := by
  ext a b
  rw [Matrix.sub_apply, E3_quad_apply, E3_quad_apply, E3_quad_apply]
  ring

lemma E3_quad_one (c : ℝ) (J f : Vec4) : dyad J + c • dyad f = E3_quad 1 0 c J f := by
  ext a b
  rw [E3_quad_apply]
  simp

lemma E3_gtr_sub_left (g g' A : Mat4) : gtr (g' - g) A = gtr g' A - gtr g A := by
  simp [gtr, sub_mul, Finset.sum_sub_distrib]

/-- `u u - v v` for close vectors. -/
lemma E3_dyad_sub {u v : Vec4} {r U V : ℝ} (h : VLe (u - v) r) (hu : VLe u U) (hv : VLe v V) :
    MLe (dyad u - dyad v) (r * (U + V)) := by
  intro a b
  have h1 := E3_mul_le (h a) (hu b)
  have h2 := E3_mul_le (h b) (hv a)
  have h3 : (dyad u - dyad v) a b = (u - v) a * u b + (u - v) b * v a := by
    simp only [Matrix.sub_apply, dyad_apply, Pi.sub_apply]; ring
  rw [h3]
  refine (E3_add_le h1 h2).trans (le_of_eq ?_)
  ring

lemma E3_comb_le {J f : Vec4} {α γ A G L : ℝ} (hJ : VLe J L) (hf : VLe f L) (hα : |α| ≤ A) (hγ : |γ| ≤ G) :
    VLe (α • J + γ • f) ((A + G) * L) := by
  intro a
  have h := E3_add_le (E3_mul_le hα (hJ a)) (E3_mul_le hγ (hf a))
  calc |(α • J + γ • f) a| = |α * J a + γ * f a| := by simp
    _ ≤ A * L + G * L := h
    _ = (A + G) * L := by ring

lemma E3_comb_sub (α γ : ℝ) (J f : Vec4) : α • J + γ • f - J = (α - 1) • J + γ • f := by
  ext a; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma E3_dot_comb (α γ : ℝ) (v J f : Vec4) : v ⬝ᵥ (α • J + γ • f) = α * (v ⬝ᵥ J) + γ * (v ⬝ᵥ f) := by
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- The estimate with all bounds given by two numbers `L` and `Q`; `w` bounds the coefficients of the loop. -/
lemma E3_core {L Q w ψ κ e b c α γ A₂ B₂ D₂ : ℝ} {g g' T T' : Mat4} {J f k l J' : Vec4} (hL : 1 ≤ L) (hQ : 1 ≤ Q)
    (hgL : MLe g L) (hJ : VLe J L) (hf : VLe f L) (hb : |b| ≤ L) (hk : VLe k 1) (hl : VLe l 1)
    (hκ : |k ⬝ᵥ J| + |k ⬝ᵥ f| = κ) (hκ1 : κ ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hw : w ≤ L * ψ) (hwL : 1 + w ≤ L)
    (hsym : ∀ (X : Mat4) (q y : ℝ), X.IsSymm → gtr g X = 0 → VLe (X *ᵥ k) q → MLe X y →
      MLe (einOfRic g (ricSymbol g k (ampH g k X)) - X) (Q * q) ∧
      |gtr g (einOfRic g (ricSymbol g k (ampH g k X)))| ≤ Q * q ∧ MLe (ampH g k X) (Q * y))
    (h1 : |α - 1| ≤ w) (h2 : |γ| ≤ w) (h3 : |A₂ - 1| ≤ w) (h4 : |B₂| ≤ w) (h5 : |D₂| ≤ w)
    (m1 : |A₂ - 1| ≤ e) (m2 : |B₂| ≤ e) (m3 : |D₂ - c| ≤ e)
    (hn : ip g (α • J + γ • f) (α • J + γ • f) = gtr g (E3_quad A₂ B₂ D₂ J f))
    (hg' : MLe (g' - g) e) (hgT : |gtr (g' - g) T| ≤ e)
    (hJ' : VLe (J' - (α • J + γ • f - (k ⬝ᵥ (α • J + γ • f - J)) • l)) e)
    (hT' : MLe (T' - (T + einOfRic g (ricSymbol g k (ampH g k
      (b • (dyad (α • J + γ • f) - E3_quad A₂ B₂ D₂ J f)))))) e) :
    MLe (T' - b • dyad J' - (T - b • dyad J - b • (c • dyad f))) (500 * (Q * L ^ 6) * (κ + e)) ∧
    |ip g' J' J' - (ip g J J + gtr g (c • dyad f))| ≤ 500 * (Q * L ^ 6) * (κ + e) ∧
    |gtr g' T' - gtr g T| ≤ 500 * (Q * L ^ 6) * (κ + e) ∧
    VLe (J' - J) (500 * (Q * L ^ 6) * (ψ + e)) ∧
    MLe (ampH g k (b • (dyad (α • J + γ • f) - E3_quad A₂ B₂ D₂ J f))) (500 * (Q * L ^ 6) * ψ) ∧
    ∀ v, VLe v 1 → |v ⬝ᵥ J'| ≤ 500 * (Q * L ^ 6) * (|v ⬝ᵥ J| + |v ⬝ᵥ f| + κ + e) := by
  have hL0 : 0 ≤ L := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hκ0 : 0 ≤ κ := by rw [← hκ]; positivity
  have hw0 : 0 ≤ w := (abs_nonneg _).trans h2
  have hψ0 : 0 ≤ ψ := by
    by_contra h; push Not at h; nlinarith
  -- powers of `L`
  have pw : ∀ i, i ≤ 6 → ∀ z, 0 ≤ z → L ^ i * z ≤ Q * L ^ 6 * z := fun i hi z hz => by
    have e1 : L ^ i ≤ L ^ 6 := pow_le_pow_right₀ hL hi
    have e2 : L ^ 6 ≤ Q * L ^ 6 := le_mul_of_one_le_left (by positivity) hQ
    exact mul_le_mul_of_nonneg_right (e1.trans e2) hz
  have pq : ∀ i, i ≤ 6 → ∀ z, 0 ≤ z → Q * L ^ i * z ≤ Q * L ^ 6 * z := fun i hi z hz => by
    have e1 : L ^ i ≤ L ^ 6 := pow_le_pow_right₀ hL hi
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hQ0) hz
  have hα : |α| ≤ L := by
    have := E3_add_le h1 (le_of_eq (abs_one (α := ℝ)))
    rw [sub_add_cancel] at this; linarith
  have hγ : |γ| ≤ L := by linarith
  set Γ := α • J + γ • f with hΓ
  set S := E3_quad A₂ B₂ D₂ J f with hS
  set X := b • (dyad Γ - S) with hX
  -- the loop
  have hΓL : VLe Γ (2 * L ^ 2) := (E3_comb_le hJ hf hα hγ).mono (le_of_eq (by ring))
  have hkΓ : |k ⬝ᵥ (Γ - J)| ≤ L * κ := by
    rw [hΓ, E3_comb_sub, E3_dot_comb]
    have e1 := E3_mul_le h1 (le_refl |k ⬝ᵥ J|)
    have e2 := E3_mul_le h2 (le_refl |k ⬝ᵥ f|)
    have e3 : w * κ ≤ L * κ := mul_le_mul_of_nonneg_right (by linarith) hκ0
    refine (E3_add_le e1 e2).trans ?_
    rw [← mul_add, hκ]; exact e3
  have hr : VLe (J' - Γ) (L * κ + e) := fun a => by
    have e1 := E3_mul_le hkΓ (hl a)
    have e2 := E3_sub_le (hJ' a) e1
    have e3 : (J' - Γ) a = (J' - (Γ - (k ⬝ᵥ (Γ - J)) • l)) a - (k ⬝ᵥ (Γ - J)) * l a := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e3]; linarith
  have hLκ : L * κ ≤ L := mul_le_of_le_one_right hL0 hκ1
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hJ'L : VLe J' (4 * L ^ 2) := fun a => by
    have e1 := E3_add_le (hr a) (hΓL a)
    rw [Pi.sub_apply, sub_add_cancel] at e1
    linarith
  have hdd : MLe (dyad J' - dyad Γ) (6 * L ^ 2 * (L * κ + e)) :=
    (E3_dyad_sub hr hJ'L hΓL).mono (le_of_eq (by ring))
  -- the moments
  have hSe : MLe (S - (dyad J + c • dyad f)) (4 * e * L ^ 2) := by
    rw [hS, E3_quad_one, E3_quad_sub]
    exact E3_quad_le hJ hf m1 (by rwa [sub_zero]) m3
  -- the tensor `X`
  have hXq : X = b • E3_quad (α ^ 2 - A₂) (α * γ - B₂) (γ ^ 2 - D₂) J f := by
    rw [hX, hΓ, E3_dyad_comb, hS, E3_quad_sub]
  have hww : w ≤ L * w := le_mul_of_one_le_left hw0 hL
  have q1 : |α ^ 2 - A₂| ≤ 3 * L * w := by
    have e1 : |α + 1| ≤ L + 1 := E3_add_le hα (le_of_eq (abs_one (α := ℝ)))
    have e2 := E3_sub_le (E3_mul_le h1 e1) h3
    have e3 : α ^ 2 - A₂ = (α - 1) * (α + 1) - (A₂ - 1) := by ring
    rw [e3]; linarith
  have q2 : |α * γ - B₂| ≤ 3 * L * w := by
    have e2 := E3_sub_le (E3_mul_le hα h2) h4
    linarith
  have q3 : |γ ^ 2 - D₂| ≤ 3 * L * w := by
    have e2 := E3_sub_le (E3_mul_le hγ h2) h5
    rw [pow_two]; linarith
  have hXs : X.IsSymm := by rw [hXq]; exact (E3_quad_symm _ _ _ _ _).smul b
  have hXt : gtr g X = 0 := by rw [hX, gtr_smul, gtr_sub, gtr_dyad, hn, sub_self, mul_zero]
  have hXw : MLe X (12 * L ^ 4 * w) := by
    intro a a'
    rw [hXq]
    refine (E3_mul_le hb (E3_quad_le hJ hf q1 q2 q3 a a')).trans (le_of_eq (by ring))
  have hwL2 : 3 * L * w ≤ 3 * L ^ 2 := by nlinarith
  have hXk : VLe (X *ᵥ k) (6 * L ^ 4 * κ) := by
    intro a
    rw [hXq, Matrix.smul_mulVec]
    refine (E3_mul_le hb (E3_quad_mulVec_le hJ hf (q1.trans hwL2) (q2.trans hwL2) (q3.trans hwL2) a)).trans
      (le_of_eq ?_)
    rw [hκ]; ring
  obtain ⟨s1, s2, s3⟩ := hsym X _ _ hXs hXt hXk hXw
  set N := einOfRic g (ricSymbol g k (ampH g k X)) with hN
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the energy tensor
    intro a a'
    have e1 : (T' - b • dyad J' - (T - b • dyad J - b • (c • dyad f))) a a'
        = (T' - (T + N)) a a' + (N - X) a a' - b * (dyad J' - dyad Γ) a a'
          - b * (S - (dyad J + c • dyad f)) a a' := by
      simp only [hX, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [e1]
    refine (E3_sub_le (E3_sub_le (E3_add_le (hT' a a') (s1 a a')) (E3_mul_le hb (hdd a a')))
      (E3_mul_le hb (hSe a a'))).trans ?_
    have z1 := pw 0 (by norm_num) e he0
    have z2 := pq 4 (by norm_num) κ hκ0
    have z3 := pw 4 (by norm_num) κ hκ0
    have z4 := pw 3 (by norm_num) e he0
    have z5 : 0 ≤ Q * L ^ 6 * κ := by positivity
    have z6 : 0 ≤ Q * L ^ 6 * e := by positivity
    linarith
  · -- the length of the current
    have e1 : ip g' J' J' - (ip g J J + gtr g (c • dyad f))
        = ip (g' - g) J' J' + gtr g (dyad J' - dyad Γ) + gtr g (S - (dyad J + c • dyad f)) := by
      rw [← gtr_dyad (g' - g), E3_gtr_sub_left, gtr_sub, gtr_sub, gtr_add, gtr_dyad, gtr_dyad, gtr_dyad, gtr_dyad,
        hn]
      ring
    rw [e1]
    refine (E3_add_le (E3_add_le (hg'.ip hJ'L hJ'L) (hgL.gtr hdd)) (hgL.gtr hSe)).trans ?_
    have z1 := pw 4 (by norm_num) e he0
    have z3 := pw 4 (by norm_num) κ hκ0
    have z4 := pw 3 (by norm_num) e he0
    have z5 : 0 ≤ Q * L ^ 6 * κ := by positivity
    have z6 : 0 ≤ Q * L ^ 6 * e := by positivity
    linarith
  · -- the trace
    have e0 : MLe (T' - T) (19 * (Q * L ^ 5)) := fun a a' => by
      have e1 : (T' - T) a a' = (T' - (T + N)) a a' + (N - X) a a' + X a a' := by
        simp only [Matrix.sub_apply, Matrix.add_apply]; ring
      rw [e1]
      refine (E3_add_le (E3_add_le (hT' a a') (s1 a a')) (hXw a a')).trans ?_
      have y1 : L ^ 4 * w ≤ L ^ 4 * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have y2 : Q * L ^ 4 * κ ≤ Q * L ^ 4 * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have y3 : 1 * L ^ 5 ≤ Q * L ^ 5 := mul_le_mul_of_nonneg_right hQ (by positivity)
      have y4 : 1 ≤ L ^ 5 := one_le_pow₀ hL
      linarith
    have e1 : gtr g' T' - gtr g T
        = gtr g N + gtr g (T' - (T + N)) + gtr (g' - g) T + gtr (g' - g) (T' - T) := by
      rw [E3_gtr_sub_left, E3_gtr_sub_left, gtr_sub, gtr_sub, gtr_sub, gtr_add]; ring
    rw [e1]
    refine (E3_add_le (E3_add_le (E3_add_le s2 (hgL.gtr hT')) hgT) (hg'.gtr e0)).trans ?_
    have z1 := pw 0 (by norm_num) e he0
    have z2 := pq 4 (by norm_num) κ hκ0
    have z3 := pw 1 (by norm_num) e he0
    have z4 := pq 5 (by norm_num) e he0
    have z5 : 0 ≤ Q * L ^ 6 * κ := by positivity
    have z6 : 0 ≤ Q * L ^ 6 * e := by positivity
    linarith
  · -- the size of the change of the current
    have hd : VLe (Γ - J) (2 * L * w) := by
      rw [hΓ, E3_comb_sub]
      exact (E3_comb_le hJ hf h1 h2).mono (le_of_eq (by ring))
    intro a
    have e1 : (J' - J) a = (J' - (Γ - (k ⬝ᵥ (Γ - J)) • l)) a + (Γ - J) a - (k ⬝ᵥ (Γ - J)) * l a := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e1]
    refine (E3_sub_le (E3_add_le (hJ' a) (hd a)) (E3_mul_le (hk.dot hd) (hl a))).trans ?_
    have y1 : L * w ≤ L * (L * ψ) := mul_le_mul_of_nonneg_left hw hL0
    have z1 := pw 0 (by norm_num) e he0
    have z2 := pw 2 (by norm_num) ψ hψ0
    have z5 : 0 ≤ Q * L ^ 6 * ψ := by positivity
    have z6 : 0 ≤ Q * L ^ 6 * e := by positivity
    linarith
  · -- the size of the change of the metric
    refine s3.mono ?_
    have y1 : Q * L ^ 4 * w ≤ Q * L ^ 4 * (L * ψ) := mul_le_mul_of_nonneg_left hw (by positivity)
    have z2 := pq 5 (by norm_num) ψ hψ0
    have z5 : 0 ≤ Q * L ^ 6 * ψ := by positivity
    linarith
  · -- the values of covectors on the new current
    intro v hv
    have e1 : v ⬝ᵥ J' = v ⬝ᵥ (J' - Γ) + (α * (v ⬝ᵥ J) + γ * (v ⬝ᵥ f)) := by
      rw [← E3_dot_comb, ← hΓ, dotProduct_sub]; ring
    rw [e1]
    refine (E3_add_le (hv.dot hr) (E3_add_le (E3_mul_le hα (le_refl |v ⬝ᵥ J|))
      (E3_mul_le hγ (le_refl |v ⬝ᵥ f|)))).trans ?_
    have z1 := pw 0 (by norm_num) e he0
    have z2 := pw 1 (by norm_num) κ hκ0
    have z3 := pw 1 (by norm_num) _ (abs_nonneg (v ⬝ᵥ J))
    have z4 := pw 1 (by norm_num) _ (abs_nonneg (v ⬝ᵥ f))
    have z5 : 0 ≤ Q * L ^ 6 * κ := by positivity
    have z6 : 0 ≤ Q * L ^ 6 * e := by positivity
    have z7 : 0 ≤ Q * L ^ 6 * |v ⬝ᵥ J| := by positivity
    have z8 : 0 ≤ Q * L ^ 6 * |v ⬝ᵥ f| := by positivity
    linarith

/-- A crude bound for `|g(J,f)| + √c`. -/
lemma E3_psi_le {M : ℝ} {g : Mat4} {J f : Vec4} {b c : ℝ} (h : Adm M g J f b c) (hM : 1 ≤ M) :
    |ip g J f| + √c ≤ 20 * M ^ 3 := by
  have hs : AdmN M g J b (fun _ : Unit => True) (fun _ => f) (fun _ => c) :=
    ⟨h.lor, h.g_le, h.inv_le, h.J_le, fun _ _ => h.f_le, fun _ _ => h.f_sp, h.b_ge, h.b_le,
      fun _ => h.c_nonneg, fun _ h => absurd trivial h, by simpa using h.room⟩
  exact hs.psi_le hM (l := ()) trivial

/-- **E3. Algebra at one point** (from (4.7) to (4.10) and Lemma 4.3). Data at a point: admissible `(g,J,f,b,c)`,
covector `k` with `κ = |k(J)| + |k(f)|` small, `Γ = α J + γ f`, the moments `A₂, B₂, D₂` of `(α,γ)`,
`S = A₂ J J + B₂ (J f + f J) + D₂ f f`, `X = b (Γ Γ - S)`; new values `g', T', J'` that differ by at most `e` from
the ideal ones. Conclusion: the errors of the step are `≤ K(M)(κ + e)`, its size is `≤ K(M)(ψ + e)`,
`ψ = |g(J,f)| + √c`. Proof: E3a (with `k² ≥ 1/K` by D3) for `X`, `X k = b (Γ k(Γ) - S k)`, `|k(Γ)| ≤ K κ`,
`|S k| ≤ K κ`, `|X| ≤ K ψ`; the rest is D1 and the triangle inequality. -/
theorem patch_pointwise {Kf : ℝ → ℝ} (hKf : IsConst Kf) : ∃ K : ℝ → ℝ, IsConst K ∧
    ∀ (M : ℝ) (g : Mat4) (J f : Vec4) (b c : ℝ) (k l : Vec4) (T g' T' : Mat4) (J' : Vec4) (α γ A₂ B₂ D₂ e : ℝ),
    1 ≤ M → Adm M g J f b c → ‖k‖ = 1 → VLe l 1 → K M * (|k ⬝ᵥ J| + |k ⬝ᵥ f|) ≤ 1 → 0 ≤ e → e ≤ 1 →
    let ψ := |ip g J f| + √c
    let κ := |k ⬝ᵥ J| + |k ⬝ᵥ f|
    let Γ := α • J + γ • f
    let S := A₂ • dyad J + B₂ • (Matrix.of fun a b => J a * f b + f a * J b) + D₂ • dyad f
    let X := b • (dyad Γ - S)
    |α - 1| ≤ Kf M * ψ → |γ| ≤ Kf M * ψ → |A₂ - 1| ≤ Kf M * ψ → |B₂| ≤ Kf M * ψ → |D₂| ≤ Kf M * ψ →
    |A₂ - 1| ≤ e → |B₂| ≤ e → |D₂ - c| ≤ e → ip g Γ Γ = gtr g S →
    MLe (g' - g) e → |gtr (g' - g) T| ≤ e → VLe (J' - (Γ - (k ⬝ᵥ (Γ - J)) • l)) e →
    MLe (T' - (T + einOfRic g (ricSymbol g k (ampH g k X)))) e →
      MLe (T' - b • dyad J' - (T - b • dyad J - b • (c • dyad f))) (K M * (κ + e)) ∧
      |ip g' J' J' - (ip g J J + gtr g (c • dyad f))| ≤ K M * (κ + e) ∧
      |gtr g' T' - gtr g T| ≤ K M * (κ + e) ∧
      VLe (J' - J) (K M * (ψ + e)) ∧
      MLe (ampH g k X) (K M * ψ) ∧
      ∀ v, VLe v 1 → |v ⬝ᵥ J'| ≤ K M * (|v ⬝ᵥ J| + |v ⬝ᵥ f| + κ + e) := by
  obtain ⟨Ks, hKs, hsymb⟩ := symbol_error
  obtain ⟨Kc, hKc, hcov⟩ := cov_lower
  let Lf : ℝ → ℝ := fun M => 21 * (Kf M * (max M 1) ^ 3) + Kc M
  have hKf0 : ∀ M, 0 ≤ Kf M := fun M => by have := hKf.2 M; linarith
  have hp3 : ∀ M : ℝ, (1:ℝ) ≤ (max M 1) ^ 3 := fun M => one_le_pow₀ (le_max_right _ _)
  have hLm : Monotone Lf := fun M M' h => by
    have h1 := max_le_max_right (1:ℝ) h
    have h2 := hKf.1 h
    have h3 := hKc.1 h
    have h4 := hKf0 M
    have h5 := hKf0 M'
    have h6 : (0:ℝ) ≤ max M 1 := by positivity
    show 21 * (Kf M * (max M 1) ^ 3) + Kc M ≤ 21 * (Kf M' * (max M' 1) ^ 3) + Kc M'
    gcongr
  have hKfp : ∀ M, Kf M ≤ Kf M * (max M 1) ^ 3 := fun M => le_mul_of_one_le_right (hKf0 M) (hp3 M)
  have hL1 : ∀ M, 1 ≤ Lf M := fun M => by
    have h1 := hKfp M
    have h2 := hKf.2 M
    have h3 := hKc.2 M
    show 1 ≤ 21 * (Kf M * (max M 1) ^ 3) + Kc M
    linarith
  have hKs0 : ∀ M, 0 ≤ Ks M := fun M => by have := hKs.2 M; linarith
  have hLQ : ∀ M, Lf M ≤ 500 * (Ks (Lf M) * (Lf M) ^ 6) := fun M => by
    have h1 := hL1 M
    have h2 : Lf M ≤ (Lf M) ^ 6 := le_self_pow₀ h1 (by norm_num)
    have h3 : (Lf M) ^ 6 ≤ Ks (Lf M) * (Lf M) ^ 6 := le_mul_of_one_le_left (by positivity) (hKs.2 _)
    linarith
  refine ⟨fun M => 500 * (Ks (Lf M) * (Lf M) ^ 6), ⟨fun M M' h => ?_, fun M => (hL1 M).trans (hLQ M)⟩, ?_⟩
  · have h1 := hLm h
    have h2 := hKs.1 h1
    have h3 := hKs0 (Lf M)
    have h4 := hKs0 (Lf M')
    have h5 : 0 ≤ Lf M := by have := hL1 M; linarith
    show 500 * (Ks (Lf M) * (Lf M) ^ 6) ≤ 500 * (Ks (Lf M') * (Lf M') ^ 6)
    gcongr
  intro M g J f b c k l T g' T' J' α γ A₂ B₂ D₂ e hM hadm hk hl hκ he0 he1 ψ κ Γ S X h1 h2 h3 h4 h5 m1 m2 m3 hn
    hg' hgT hJ' hT'
  have hLQM := hLQ M
  have hLM := hL1 M
  have hψ : ψ ≤ 20 * M ^ 3 := E3_psi_le hadm hM
  have hψ0 : 0 ≤ ψ := by positivity
  have hκ0 : 0 ≤ κ := by positivity
  have hLdef : Lf M = 21 * (Kf M * M ^ 3) + Kc M := by simp only [Lf, max_eq_left hM]
  have hM3 : M ≤ M ^ 3 := le_self_pow₀ hM (by norm_num)
  have hF1 := hKf.2 M
  have hC1 := hKc.2 M
  have hFM : M ^ 3 ≤ Kf M * M ^ 3 := le_mul_of_one_le_left (by positivity) hF1
  have hFF : Kf M ≤ Kf M * M ^ 3 := le_mul_of_one_le_right (hKf0 M) (hM.trans hM3)
  have hML : M ≤ Lf M := by rw [hLdef]; linarith
  have hKL : Kf M ≤ Lf M := by rw [hLdef]; linarith
  have hCL : Kc M ≤ Lf M := by rw [hLdef]; linarith
  have hwL : 1 + Kf M * ψ ≤ Lf M := by
    have := mul_le_mul_of_nonneg_left hψ (hKf0 M)
    rw [hLdef]; linarith
  have hw : Kf M * ψ ≤ Lf M * ψ := mul_le_mul_of_nonneg_right hKL hψ0
  have hκ' : 500 * (Ks (Lf M) * (Lf M) ^ 6) * κ ≤ 1 := hκ
  have hκL : Lf M * κ ≤ 1 := (mul_le_mul_of_nonneg_right hLQM hκ0).trans hκ'
  have hκ1 : κ ≤ 1 := (le_mul_of_one_le_left hκ0 hLM).trans hκL
  have hM0 : 0 < M⁻¹ := inv_pos.2 (by linarith)
  have hJJ : M⁻¹ ≤ -ip g J J := by
    have e1 := hadm.room
    have e2 : 0 ≤ c * ip g f f := mul_nonneg hadm.c_nonneg (hM0.le.trans hadm.f_sp)
    linarith
  have hkJ : Kc M * |k ⬝ᵥ J| ≤ 1 := by
    have e1 : |k ⬝ᵥ J| ≤ κ := le_add_of_nonneg_right (abs_nonneg _)
    exact (mul_le_mul hCL e1 (abs_nonneg _) (by linarith)).trans hκL
  have hk2 : (Lf M)⁻¹ ≤ ip g⁻¹ k k :=
    (inv_anti₀ (by linarith) hCL).trans (hcov M g J k hM hadm.lor hadm.g_le hadm.J_le hJJ hk hkJ)
  have hb : |b| ≤ Lf M := by
    rw [abs_of_nonneg (hM0.le.trans hadm.b_ge)]; exact hadm.b_le.trans hML
  exact E3_core hLM (hKs.2 (Lf M)) (hadm.g_le.mono hML) (hadm.J_le.mono hML) (hadm.f_le.mono hML) hb
    ((vLe_iff zero_le_one).2 hk.le) hl rfl hκ1 he0 he1 hw hwL
    (fun Y q y y1 y2 y3 y4 => hsymb (Lf M) g k Y q y hLM hadm.lor.symm hadm.lor.isUnit_det (hadm.g_le.mono hML)
      (hadm.inv_le.mono hML) hk hk2 y1 y2 y3 y4)
    h1 h2 h3 h4 h5 m1 m2 m3 hn hg' hgT hJ' hT'

/-- The second moments of `Γ = α J + γ f` in terms of those of `(α, γ)`. -/
theorem loopSec_eq {α γ : LPar × ℝ → ℝ} {g : Pt m → Mat4} {J f : Pt m → Vec4} {C : Pt m → ℝ} {x : Pt m}
    (hα : Continuous fun θ => α (lpar g J f C x, θ)) (hγ : Continuous fun θ => γ (lpar g J f C x, θ)) :
    loopSec α γ g J f C x = (∫ θ in (0:ℝ)..1, α (lpar g J f C x, θ) ^ 2) • dyad (J x)
      + (∫ θ in (0:ℝ)..1, α (lpar g J f C x, θ) * γ (lpar g J f C x, θ)) •
          (Matrix.of fun a b => J x a * f x b + f x a * J x b)
      + (∫ θ in (0:ℝ)..1, γ (lpar g J f C x, θ) ^ 2) • dyad (f x) := by
  ext a b
  have i1 : IntervalIntegrable (fun θ => α (lpar g J f C x, θ) ^ 2 * (J x a * J x b)) volume 0 1 :=
    ((hα.pow 2).mul continuous_const).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => α (lpar g J f C x, θ) * γ (lpar g J f C x, θ) *
      (J x a * f x b + f x a * J x b)) volume 0 1 :=
    ((hα.mul hγ).mul continuous_const).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ => γ (lpar g J f C x, θ) ^ 2 * (f x a * f x b)) volume 0 1 :=
    ((hγ.pow 2).mul continuous_const).intervalIntegrable _ _
  simp only [loopSec, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, dyad_apply, smul_eq_mul]
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add i1 i2,
    ← intervalIntegral.integral_add (i1.add i2) i3]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [loopVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The integral over `[0,1]` of a function bounded by `B` is bounded by `B`. -/
theorem E4a_int_le {F : ℝ → ℝ} {B : ℝ} (h : ∀ θ, |F θ| ≤ B) : |∫ θ in (0:ℝ)..1, F θ| ≤ B := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (f := F) (C := B)
    fun θ _ => by rw [Real.norm_eq_abs]; exact h θ
  simpa [Real.norm_eq_abs] using h1

/-- If `|α - 1|, |γ| ≤ a` on `[0,1]` then the second moments differ from `1, 0, 0` by at most `a (a + 2)`. -/
theorem moments_le {α γ : ℝ → ℝ} (hα : Continuous α) (hγ : Continuous γ) {a : ℝ} (h1 : ∀ θ, |α θ - 1| ≤ a)
    (h2 : ∀ θ, |γ θ| ≤ a) :
    |(∫ θ in (0:ℝ)..1, α θ ^ 2) - 1| ≤ a * (a + 2) ∧ |∫ θ in (0:ℝ)..1, α θ * γ θ| ≤ a * (a + 2) ∧
      |∫ θ in (0:ℝ)..1, γ θ ^ 2| ≤ a * (a + 2) := by
  have ha : 0 ≤ a := (abs_nonneg _).trans (h2 0)
  have h3 : ∀ θ, |α θ| ≤ a + 1 := fun θ => by
    have := abs_le.1 (h1 θ); rw [abs_le]; constructor <;> linarith
  refine ⟨?_, E4a_int_le fun θ => ?_, E4a_int_le fun θ => ?_⟩
  · have h4 : (∫ θ in (0:ℝ)..1, α θ ^ 2) - 1 = ∫ θ in (0:ℝ)..1, (α θ ^ 2 - 1) := by
      have i1 : IntervalIntegrable (fun θ => α θ ^ 2) volume 0 1 := (hα.pow 2).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 := continuous_const.intervalIntegrable _ _
      rw [intervalIntegral.integral_sub i1 i2]
      simp
    rw [h4]
    refine E4a_int_le fun θ => ?_
    have h5 : |α θ + 1| ≤ a + 2 := by
      have := abs_le.1 (h3 θ); rw [abs_le]; constructor <;> linarith
    calc |α θ ^ 2 - 1| = |α θ - 1| * |α θ + 1| := by rw [← abs_mul]; congr 1; ring
      _ ≤ a * (a + 2) := mul_le_mul (h1 θ) h5 (abs_nonneg _) ha
  · calc |α θ * γ θ| = |γ θ| * |α θ| := by rw [abs_mul, mul_comm]
      _ ≤ a * (a + 2) := mul_le_mul (h2 θ) ((h3 θ).trans (by linarith)) (abs_nonneg _) ha
  · calc |γ θ ^ 2| = |γ θ| * |γ θ| := by rw [← abs_mul]; congr 1; ring
      _ ≤ a * (a + 2) := mul_le_mul (h2 θ) ((h2 θ).trans (by linarith)) (abs_nonneg _) ha

/-- **E4. One term, one patch.** `K` is a universal function of the bound. Hypothesis: on the support of `C`
the values are admissible and `k = (ℓ(P a))` almost annihilates `J` and `f`. The errors at `x` are bounded by the
defect `κ(x) = |k(J)| + |k(f)|` at the same point.
Proof: C7, E1, E2, E3. -/
theorem patch_step : ∃ K : ℝ → ℝ, IsConst K ∧ ∀ (M : ℝ) (Ω : Set (Pt m)) (g : Pt m → Mat4) (J f : Pt m → Vec4)
    (b C : Pt m → ℝ) (ℓ : Pt m →L[ℝ] ℝ), 1 ≤ M → IsOpen Ω → ContDiffOn ℝ ∞ g Ω → ContDiffOn ℝ ∞ J Ω →
    ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ b Ω → ContDiffOn ℝ ∞ C Ω → (∀ x ∈ Ω, IsLorentzian (g x)) →
    IsCompact (tsupport C) → tsupport C ⊆ Ω → (∀ x ∈ tsupport C, Adm M (g x) (J x) (f x) (b x) (C x)) →
    ‖kvec P ℓ‖ = 1 → (∀ x ∈ tsupport C, K M * (|kvec P ℓ ⬝ᵥ J x| + |kvec P ℓ ⬝ᵥ f x|) ≤ 1) →
    ∀ η : ℝ, 0 < η → ∃ (g' : Pt m → Mat4) (J' : Pt m → Vec4), Move P Ω (tsupport C) η g J g' J' ∧
      ∀ x ∈ tsupport C, ∀ M₁, 1 ≤ M₁ → Adm M₁ (g x) (J x) (f x) (b x) (C x) →
        StepErr P g J g' J' (b x) (C x • dyad (f x)) x (K M₁ * (|kvec P ℓ ⬝ᵥ J x| + |kvec P ℓ ⬝ᵥ f x|) + η) ∧
        StepSize P g J g' J' x (K M₁ * (|ip (g x) (J x) (f x)| + √(C x)) + η) ∧
        ∀ v, VLe v 1 → |v ⬝ᵥ J' x| ≤
          K M₁ * (|v ⬝ᵥ J x| + |v ⬝ᵥ f x| + |kvec P ℓ ⬝ᵥ J x| + |kvec P ℓ ⬝ᵥ f x|) + η := by
  obtain ⟨Kf, hKf1, hKf2, hLoop⟩ := exists_loopCoeffs
  obtain ⟨Kc, hKc, hcov⟩ := cov_lower
  -- the size function in terms of the bound of the values
  let A : ℝ → ℝ := fun M => Kf (16 * (max M 1) ^ 3)
  have hA1 : ∀ M, 1 ≤ A M := fun M => hKf2 _
  have hAm : Monotone A := fun M M' h => hKf1 (by have := max_le_max_right 1 h; gcongr)
  let K₁ : ℝ → ℝ := fun M => A M * (A M * (20 * (max M 1) ^ 3) + 2)
  have hK₁A : ∀ M, A M ≤ K₁ M := fun M => by
    have h1 := hA1 M
    have h2 : 0 ≤ A M * (20 * (max M 1) ^ 3) := by positivity
    calc A M = A M * 1 := (mul_one _).symm
      _ ≤ K₁ M := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hK₁ : IsConst K₁ := by
    refine ⟨fun M M' h => ?_, fun M => (hA1 M).trans (hK₁A M)⟩
    have h1 := hAm h
    have h2 := max_le_max_right (1:ℝ) h
    have h3 := hA1 M
    have h4 := hA1 M'
    have h5 : (0:ℝ) ≤ max M 1 := by positivity
    show A M * (A M * (20 * (max M 1) ^ 3) + 2) ≤ A M' * (A M' * (20 * (max M' 1) ^ 3) + 2)
    gcongr
  obtain ⟨Kp, hKp, hpt⟩ := patch_pointwise hK₁
  refine ⟨fun M => Kp M + Kc M, ⟨hKp.1.add hKc.1, fun M => by have := hKp.2 M; have := hKc.2 M; linarith⟩, ?_⟩
  intro M Ω g J f b C ℓ hM hΩ hg hJ hf hb hC hlor hS hSΩ hadm hk1 hkap η hη
  set k := kvec P ℓ with hkdef
  set S := tsupport C with hSdef
  obtain ⟨l, hl1, hl⟩ := exists_dual hk1
  have hKp0 : ∀ M, 0 < Kp M := fun M => by have := hKp.2 M; linarith
  have hKc0 : ∀ M, 0 < Kc M := fun M => by have := hKc.2 M; linarith
  have hκ0 : ∀ x, 0 ≤ |k ⬝ᵥ J x| + |k ⬝ᵥ f x| := fun x => by positivity
  -- the energy tensor is bounded on `S`
  have hdet : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (hlor x hx).isUnit_det.ne_zero
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn ((contDiffOn_energy P hΩ hg hdet).1.continuousOn.mono hSΩ)
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hT : ∀ x ∈ S, MLe (energy P g x) (max B 0) := fun x hx =>
    (mLe_iff hB0).2 ((hB x hx).trans (le_max_left _ _))
  -- the accuracy `e`
  obtain ⟨e, he0, he1, he2, he3⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ η / 2 ∧ Kp M * e ≤ η / 2 := by
    refine ⟨min 1 (min (η / 2) (η / 2 / Kp M)), ?_, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    · have := hKp0 M; positivity
    · calc Kp M * min 1 (min (η / 2) (η / 2 / Kp M)) ≤ Kp M * (η / 2 / Kp M) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (hKp0 M).le
        _ = η / 2 := by have := (hKp0 M).ne'; field_simp
  have hM3 : (1:ℝ) ≤ 16 * M ^ 3 := by nlinarith [one_le_pow₀ hM (n := 3)]
  obtain ⟨α, γ, c₁, hL⟩ := hLoop (16 * M ^ 3) e hM3 he0
  have hdom : ∀ x ∈ S, LoopDom (16 * M ^ 3) (lpar g J f C x) := fun x hx => (hadm x hx).loopDom hM
  have hk2 : ∀ x ∈ S, 0 < ip (g x)⁻¹ k k := fun x hx => by
    have h := hadm x hx
    have h1 : M⁻¹ ≤ -ip (g x) (J x) (J x) := by
      have h2 := h.room
      have h3 : 0 ≤ C x * ip (g x) (f x) (f x) :=
        mul_nonneg h.c_nonneg ((inv_pos.2 (by linarith : (0:ℝ) < M)).le.trans h.f_sp)
      linarith
    have h4 : Kc M * |k ⬝ᵥ J x| ≤ 1 := by
      refine le_trans ?_ (hkap x hx)
      have h5 := abs_nonneg (k ⬝ᵥ J x)
      have h6 := abs_nonneg (k ⬝ᵥ f x)
      have h7 := (hKp0 M).le
      have h8 := (hKc0 M).le
      nlinarith [mul_nonneg h7 h5, mul_nonneg h7 h6, mul_nonneg h8 h6]
    exact (inv_pos.2 (hKc0 M)).trans_le (hcov M (g x) (J x) k hM h.lor h.g_le h.J_le h1 hk1 h4)
  obtain ⟨Y, H, H₁, hY, hH, hHs, hY1, hH1, hH2⟩ := exists_profiles hΩ hg hJ hf hb hC hS hSΩ hlor hM3 hL hdom hk2
  obtain ⟨Λ₂, δ, hΛ₂, hδ, hcur⟩ := current_osc P hΩ hS hSΩ hg hJ hlor ℓ hl hY
    (Y₁ := fun a z => √|(g z.1).det| * (loopVec α γ g J f C z.1 z.2 a - J z.1 a)) hY1 he0
  obtain ⟨Λ₁, hΛ₁, hmet⟩ := metric_osc P hΩ hS hSΩ hg hlor ℓ hH hHs hH1
    (H₂ := fun a b' z => ampH (g z.1) k (loopX α γ g J f b C z.1 z.2) a b') hH2
    (η := min e (min δ (e / (16 * (max B 0 + 1))))) (by positivity)
  set e' := min e (min δ (e / (16 * (max B 0 + 1)))) with he'
  have e'1 : e' ≤ e := min_le_left _ _
  have e'2 : e' ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have e'3 : e' ≤ e / (16 * (max B 0 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have e'0 : 0 < e' := by positivity
  set lam := max Λ₁ Λ₂
  obtain ⟨m1, m2, m3, m4⟩ := hmet lam (le_max_left _ _) _ rfl
  set g' : Pt m → Mat4 := fun x => g x + Matrix.of fun a b' => (lam ^ 2)⁻¹ * H a b' (x, lam * ℓ x) with hg'
  obtain ⟨J', β, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hcur lam (le_max_right _ _) g' m1 m2 m3
    (fun x hx => (m4 x hx).1.1.mono e'2)
  have hηe : e ≤ η := by linarith
  refine ⟨g', J', ⟨m1, c1, m2, fun x hx => ⟨m3 x hx, c2 x hx⟩,
    fun x hx => ⟨(m4 x hx).1.1.mono (e'1.trans hηe), fun c a b' => ((m4 x hx).1.2 c a b').trans (e'1.trans hηe)⟩,
    β, c3, c4, c5, fun x => (c6 x).mono hηe, c7⟩, ?_⟩
  intro x hx M₁ hM₁ hadm₁
  have hxΩ := hSΩ hx
  set θ := lam * ℓ x
  -- the statement for a bound `N ≤ M`
  have main : ∀ N, 1 ≤ N → N ≤ M → Adm N (g x) (J x) (f x) (b x) (C x) →
      StepErr P g J g' J' (b x) (C x • dyad (f x)) x (Kp N * (|k ⬝ᵥ J x| + |k ⬝ᵥ f x|) + η) ∧
      StepSize P g J g' J' x (Kp N * (|ip (g x) (J x) (f x)| + √(C x)) + η) ∧
      ∀ v, VLe v 1 → |v ⬝ᵥ J' x| ≤
        Kp N * (|v ⬝ᵥ J x| + |v ⬝ᵥ f x| + |k ⬝ᵥ J x| + |k ⬝ᵥ f x|) + η := by
    intro N hN hNM hN'
    have hN3 : (1:ℝ) ≤ 16 * N ^ 3 := by nlinarith [one_le_pow₀ hN (n := 3)]
    have hcon : ∀ F : LPar × ℝ → ℝ, ContDiffOn ℝ ∞ F (LoopOpen ×ˢ Set.univ) →
        Continuous fun s => F (lpar g J f C x, s) := fun F hF =>
      hF.continuousOn.comp_continuous (by fun_prop) fun s => ⟨(hdom x hx).mem_open hM3, Set.mem_univ _⟩
    have hα := hcon α hL.smooth.1
    have hγ := hcon γ hL.smooth.2
    have hmax : max N 1 = N := max_eq_left hN
    set ψ := |ip (g x) (J x) (f x)| + √(C x) with hψ
    have hψ0 : 0 ≤ ψ := by positivity
    have hsize : ∀ s, |α (lpar g J f C x, s) - 1| ≤ A N * ψ ∧ |γ (lpar g J f C x, s)| ≤ A N * ψ := fun s => by
      have := hL.size (16 * N ^ 3) (lpar g J f C x) hN3 (hN'.loopDom hN) (hdom x hx) s
      simpa only [A, hmax, lpar] using this
    have hψN : ψ ≤ 20 * N ^ 3 := by
      have hs : AdmN N (g x) (J x) (b x) (fun _ : Unit => True) (fun _ => f x) (fun _ => C x) :=
        ⟨hN'.lor, hN'.g_le, hN'.inv_le, hN'.J_le, fun _ _ => hN'.f_le, fun _ _ => hN'.f_sp, hN'.b_ge, hN'.b_le,
          fun _ => hN'.c_nonneg, fun _ h => absurd trivial h, by simpa using hN'.room⟩
      exact hs.psi_le hN (l := ()) trivial
    have hA0 : 0 ≤ A N := by have := hA1 N; linarith
    have hK₁N : A N * ψ * (A N * ψ + 2) ≤ K₁ N * ψ := by
      have h1 : A N * ψ ≤ A N * (20 * N ^ 3) := mul_le_mul_of_nonneg_left hψN hA0
      calc A N * ψ * (A N * ψ + 2) ≤ A N * ψ * (A N * (20 * N ^ 3) + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA0 hψ0)
        _ = K₁ N * ψ := by simp only [K₁, hmax]; ring
    have hAK : A N * ψ ≤ K₁ N * ψ := mul_le_mul_of_nonneg_right (hK₁A N) hψ0
    obtain ⟨q1, q2, q3⟩ := moments_le hα hγ (fun s => (hsize s).1) (fun s => (hsize s).2)
    obtain ⟨r1, r2, r3⟩ := hL.moments _ (hdom x hx)
    have hKpN : Kp N * e ≤ η / 2 := (mul_le_mul_of_nonneg_right (hKp.1 hNM) he0.le).trans he3
    have hκN : Kp N * (|k ⬝ᵥ J x| + |k ⬝ᵥ f x|) ≤ 1 := by
      refine le_trans ?_ (hkap x hx)
      exact mul_le_mul_of_nonneg_right (by have := hKp.1 hNM; have := hKc0 M; linarith) (hκ0 x)
    have hsec := loopSec_eq (g := g) (J := J) (f := f) (C := C) (x := x) hα hγ
    have hnorm : ip (g x) (α (lpar g J f C x, θ) • J x + γ (lpar g J f C x, θ) • f x)
        (α (lpar g J f C x, θ) • J x + γ (lpar g J f C x, θ) • f x) = gtr (g x) (loopSec α γ g J f C x) := by
      have h1 := hL.norm _ (hdom x hx) θ
      have h2 := ip_comm (hlor x hxΩ).symm (f x) (J x)
      have h3 : gtr (g x) (Matrix.of fun a b' => J x a * f x b' + f x a * J x b') = 2 * ip (g x) (J x) (f x) := by
        have h4 : (Matrix.of fun a b' => J x a * f x b' + f x a * J x b')
            = dyad (J x + f x) - dyad (J x) - dyad (f x) := by ext a b'; simp; ring
        rw [h4, gtr_sub, gtr_sub, gtr_dyad, gtr_dyad, gtr_dyad]
        simp only [ip_add_left, ip_add_right, h2]; ring
      rw [hsec, gtr_add, gtr_add, gtr_smul, gtr_smul, gtr_smul, gtr_dyad, gtr_dyad, h3]
      simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, h2]
      simp only [lpar] at h1 ⊢
      linear_combination h1
    have hgT : |gtr (g' x - g x) (energy P g x)| ≤ e := by
      refine ((m4 x hxΩ).1.1.gtr (hT x hx)).trans ?_
      have h1 : e' * (16 * (max B 0 + 1)) ≤ e := (le_div_iff₀ (by positivity)).1 e'3
      nlinarith [mul_nonneg e'0.le hB0]
    have hJ'x : VLe (J' x - (loopVec α γ g J f C x θ - (k ⬝ᵥ (loopVec α γ g J f C x θ - J x)) • l)) e := fun a => by
      have h1 := c8 x hxΩ a
      have h2 : √|(g x).det| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 (hdet x hxΩ))).ne'
      have h3 : ∑ c, k c * (√|(g x).det| * (loopVec α γ g J f C x θ c - J x c))
          = √|(g x).det| * (k ⬝ᵥ (loopVec α γ g J f C x θ - J x)) := by
        simp only [dotProduct, Finset.mul_sum, Pi.sub_apply]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [h3] at h1
      convert h1 using 2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    have := hpt N (g x) (J x) (f x) (b x) (C x) k l (energy P g x) (g' x) (energy P g' x) (J' x)
      (α (lpar g J f C x, θ)) (γ (lpar g J f C x, θ)) _ _ _ e hN hN' hk1 hl1 hκN he0.le he1
      ((hsize θ).1.trans hAK) ((hsize θ).2.trans hAK) (q1.trans hK₁N) (q2.trans hK₁N) (q3.trans hK₁N) r1 r2 r3
      (by rw [← hsec]; exact hnorm) ((m4 x hxΩ).1.1.mono e'1) hgT hJ'x
      (by rw [← hsec]; exact (m4 x hxΩ).2.2.mono e'1)
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := this
    have hfin : ∀ y, 0 ≤ y → Kp N * (y + e) ≤ Kp N * y + η := fun y _ => by rw [mul_add]; linarith
    refine ⟨⟨p1.mono (hfin _ (hκ0 x)), p2.trans (hfin _ (hκ0 x)), p3.trans (hfin _ (hκ0 x))⟩,
      ⟨p4.mono (hfin _ hψ0), fun c d a b' => ?_⟩, fun v hv => (p6 v hv).trans ?_⟩
    · have h1 := (m4 x hxΩ).2.1 c d a b'
      have h2 : ampH (g x) k (loopX α γ g J f b C x θ) a b' = _ := rfl
      have hk : ∀ a, |k a| ≤ 1 := fun a => by have := norm_le_pi_norm k a; rwa [hk1, Real.norm_eq_abs] at this
      rw [← hsec] at p5
      have h3 : |k c * k d * ampH (g x) k (loopX α γ g J f b C x θ) a b'| ≤ Kp N * ψ := by
        rw [abs_mul, abs_mul]
        calc |k c| * |k d| * |ampH (g x) k (loopX α γ g J f b C x θ) a b'|
            ≤ 1 * 1 * (Kp N * ψ) := by
              gcongr
              · exact hk c
              · exact hk d
              · exact p5 a b'
          _ = Kp N * ψ := by ring
      simp only [j2] at h1
      calc |pd P c (pd P d fun y => g' y a b') x - pd P c (pd P d fun y => g y a b') x|
          = |(pd P c (pd P d fun y => g' y a b') x - (pd P c (pd P d fun y => g y a b') x
              + k c * k d * ampH (g x) k (loopX α γ g J f b C x θ) a b'))
              + k c * k d * ampH (g x) k (loopX α γ g J f b C x θ) a b'| := by ring_nf
        _ ≤ e' + Kp N * ψ := (abs_add_le _ _).trans (add_le_add h1 h3)
        _ ≤ Kp N * ψ + η := by linarith
    · have : |v ⬝ᵥ J x| + |v ⬝ᵥ f x| + (|k ⬝ᵥ J x| + |k ⬝ᵥ f x|) + e
          = (|v ⬝ᵥ J x| + |v ⬝ᵥ f x| + |k ⬝ᵥ J x| + |k ⬝ᵥ f x|) + e := by ring
      rw [this]; exact hfin _ (by positivity)
  -- the bound `N = min M₁ M`
  have hKK : ∀ N, N ≤ M₁ → Kp N ≤ Kp M₁ + Kc M₁ := fun N h => by
    have := hKp.1 h; have := hKc0 M₁; linarith
  obtain ⟨N, hN1, hN2, hN3, hN4⟩ : ∃ N, 1 ≤ N ∧ N ≤ M ∧ N ≤ M₁ ∧ Adm N (g x) (J x) (f x) (b x) (C x) := by
    rcases le_total M₁ M with h | h
    · exact ⟨M₁, hM₁, h, le_rfl, hadm₁⟩
    · exact ⟨M, hM, le_rfl, h, hadm x hx⟩
  obtain ⟨s1, s2, s3⟩ := main N hN1 hN2 hN4
  have hup : ∀ y, 0 ≤ y → Kp N * y + η ≤ (Kp M₁ + Kc M₁) * y + η := fun y hy => by
    have := mul_le_mul_of_nonneg_right (hKK N hN3) hy; linarith
  refine ⟨⟨s1.tensor.mono (hup _ (hκ0 x)), s1.norm.trans (hup _ (hκ0 x)), s1.trace.trans (hup _ (hκ0 x))⟩,
    ⟨s2.cur.mono (hup _ (by positivity)), fun c d a b' => (s2.d2 c d a b').trans (hup _ (by positivity))⟩,
    fun v hv => (s3 v hv).trans (hup _ (by positivity))⟩

/-! ## E5. Moves -/

/-!
### E5: composition and locality of moves
-/

theorem E5_contDiff_entry {β : Pt m → Mat4} (h : ContDiff ℝ ∞ β) (a b : Fin 4) :
    ContDiff ℝ ∞ (fun y => β y a b) :=
  contDiffOn_univ.1 (contDiffOn_entry (contDiffOn_univ.2 h) a b)

theorem E5_contDiff_pd {F : Pt m → ℝ} (h : ContDiff ℝ ∞ F) (a : Fin 4) : ContDiff ℝ ∞ (pd P a F) :=
  contDiffOn_univ.1 (contDiffOn_pd P isOpen_univ (contDiffOn_univ.2 h) a)

theorem E5_differentiable {F : Pt m → ℝ} (h : ContDiff ℝ ∞ F) (x : Pt m) : DifferentiableAt ℝ F x :=
  (h.differentiable (by simp)).differentiableAt

theorem Move.trans {Ω S S' : Set (Pt m)} {e e' : ℝ} {g g' g'' : Pt m → Mat4} {J J' J'' : Pt m → Vec4}
    (h : Move P Ω S e g J g' J') (h' : Move P Ω S' e' g' J' g'' J'') (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) : Move P Ω (S ∪ S') (e + e') g J g'' J'' := by
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := h.current
  obtain ⟨β', c1, c2, c3, c4, c5⟩ := h'.current
  refine ⟨h'.smooth_g, h'.smooth_J, h'.lorentz, fun x hx => ?_, fun x hx => ⟨fun a b => ?_, fun c a b => ?_⟩,
    fun x => β x + β' x, b1.add c1, fun x a b => ?_, fun x hx => ?_, fun x a b => ?_, fun x hx a => ?_⟩
  · have h1 := h.off x fun h => hx (Or.inl h)
    have h2 := h'.off x fun h => hx (Or.inr h)
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  · have h1 := (h.close x hx).1 a b
    have h2 := (h'.close x hx).1 a b
    simp only [Matrix.sub_apply] at h1 h2 ⊢
    have := abs_sub_le (g'' x a b) (g' x a b) (g x a b)
    linarith
  · have h1 := (h.close x hx).2 c a b
    have h2 := (h'.close x hx).2 c a b
    have := abs_sub_le (pd P c (fun y => g'' y a b) x) (pd P c (fun y => g' y a b) x)
      (pd P c (fun y => g y a b) x)
    linarith
  · simp only [Matrix.add_apply]
    rw [b2 x a b, c2 x a b]; ring
  · show β x + β' x = 0
    rw [b3 x fun h => hx (Or.inl h), c3 x fun h => hx (Or.inr h), add_zero]
  · have h1 := b4 x a b
    have h2 := c4 x a b
    simp only [Matrix.add_apply]
    have := abs_add_le (β x a b) (β' x a b)
    linarith
  · rw [c5 x hx a, b5 x hx a, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.add_apply]
    exact (pd_add P (E5_differentiable (E5_contDiff_entry b1 a b) x)
      (E5_differentiable (E5_contDiff_entry c1 a b) x)).symm

theorem Move.mono {Ω S S' : Set (Pt m)} {e e' : ℝ} {g g' : Pt m → Mat4} {J J' : Pt m → Vec4}
    (h : Move P Ω S e g J g' J') (hS : S ⊆ S') (he : e ≤ e') : Move P Ω S' e' g J g' J' := by
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := h.current
  exact ⟨h.smooth_g, h.smooth_J, h.lorentz, fun x hx => h.off x fun h => hx (hS h),
    fun x hx => ⟨(h.close x hx).1.mono he, fun c a b => ((h.close x hx).2 c a b).trans he⟩,
    β, b1, b2, fun x hx => b3 x fun h => hx (hS h), fun x => (b4 x).mono he, b5⟩

theorem Move.refl {Ω S : Set (Pt m)} {e : ℝ} (he : 0 ≤ e) {g : Pt m → Mat4} {J : Pt m → Vec4}
    (hg : ContDiffOn ℝ ∞ g Ω) (hJ : ContDiffOn ℝ ∞ J Ω) (hl : ∀ x ∈ Ω, IsLorentzian (g x)) :
    Move P Ω S e g J g J := by
  refine ⟨hg, hJ, hl, fun _ _ => ⟨rfl, rfl⟩, fun x _ => ⟨fun a b => ?_, fun c a b => ?_⟩,
    fun _ => 0, contDiff_const, fun x a b => ?_, fun _ _ => rfl, fun x a b => ?_, fun x _ a => ?_⟩
  · simpa using he
  · simpa using he
  · simp
  · simpa using he
  · simp only [Matrix.zero_apply, pd_const, Finset.sum_const_zero, add_zero]

/-- Outside `S` nothing changes, derivatives included. -/
theorem Move.off_all {Ω S : Set (Pt m)} {e : ℝ} {g g' : Pt m → Mat4} {J J' : Pt m → Vec4}
    (h : Move P Ω S e g J g' J') (hS : IsClosed S) {x : Pt m} (hx : x ∉ S) :
    g' x = g x ∧ J' x = J x ∧ j1 P g' x = j1 P g x ∧ j2 P g' x = j2 P g x ∧ energy P g' x = energy P g x ∧
      trT P g' x = trT P g x := by
  have h1 : ∀ᶠ y in nhds x, g' y = g y := by
    filter_upwards [hS.isOpen_compl.mem_nhds hx] with y hy using (h.off y hy).1
  have h2 : ∀ a b : Fin 4, (fun y => g' y a b) =ᶠ[nhds x] fun y => g y a b := fun a b => by
    filter_upwards [h1] with y hy
    rw [hy]
  have h3 := energy_congr P (g := g') (g' := g) (x := x) h1
  refine ⟨(h.off x hx).1, (h.off x hx).2, ?_, ?_, h3.1, h3.2⟩
  · funext d a b
    exact pd_congr P (h2 a b)
  · funext c d a b
    refine pd_congr P ?_
    filter_upwards [(h2 a b).eventuallyEq_nhds] with y hy
    exact pd_congr P hy

/-- The conservation law is preserved: `∂_a ∂_b β^{ab} = 0`. -/
theorem Move.conserved {Ω S : Set (Pt m)} {e : ℝ} {g g' : Pt m → Mat4} {J J' : Pt m → Vec4}
    (h : Move P Ω S e g J g' J') (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω) (hJ : ContDiffOn ℝ ∞ J Ω)
    (hl : ∀ x ∈ Ω, IsLorentzian (g x)) (hc : ∀ x ∈ Ω, divDens P g J x = 0) : ∀ x ∈ Ω, divDens P g' J' x = 0 := by
  intro x hx
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := h.current
  have hd : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (hl x hx).isUnit_det.ne_zero
  have h1 : ∀ a, DifferentiableAt ℝ (fun y => dens g J y a) x := fun a =>
    ((contDiffOn_dens hg hJ hd a).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have h2 : ∀ a b, DifferentiableAt ℝ (pd P b fun y => β y a b) x := fun a b =>
    E5_differentiable (E5_contDiff_pd P (E5_contDiff_entry b1 a b) b) x
  have h3 : ∀ a, pd P a (fun y => dens g' J' y a) x
      = pd P a (fun y => dens g J y a) x + ∑ b, pd P a (pd P b fun y => β y a b) x := fun a => by
    have h4 : (fun y => dens g' J' y a) =ᶠ[nhds x]
        fun y => dens g J y a + ∑ b, pd P b (fun y => β y a b) y := by
      filter_upwards [hΩ.mem_nhds hx] with y hy using b5 y hy a
    rw [pd_congr P h4, pd_add P (h1 a) (DifferentiableAt.fun_sum fun b _ => h2 a b),
      pd_sum P Finset.univ fun b _ => h2 a b]
  have h5 : ∀ a b, pd P a (pd P b fun y => β y a b) x = -pd P b (pd P a fun y => β y b a) x := fun a b => by
    have h6 : (fun y => β y a b) = fun y => (-1) * β y b a := by
      funext y; rw [b2 y a b]; ring
    have h7 : (pd P b fun y => β y a b) = fun y => (-1) * pd P b (fun y => β y b a) y := by
      funext y
      rw [h6]
      exact pd_const_mul P (-1) (E5_differentiable (E5_contDiff_entry b1 b a) y)
    have h8 : ContDiffAt ℝ 2 (fun y => β y b a) x :=
      ((E5_contDiff_entry b1 b a).of_le (by exact WithTop.coe_le_coe.2 le_top)).contDiffAt
    rw [h7, pd_const_mul P (-1) (E5_differentiable (E5_contDiff_pd P (E5_contDiff_entry b1 b a) b) x),
      pd_comm P h8]
    ring
  have h9 : ∑ a, ∑ b, pd P a (pd P b fun y => β y a b) x = 0 := by
    have h10 : ∑ a, ∑ b, pd P a (pd P b fun y => β y a b) x
        = -∑ a, ∑ b, pd P a (pd P b fun y => β y a b) x := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => h5 b a
    linarith
  have h11 := hc x hx
  unfold divDens at h11 ⊢
  rw [Finset.sum_congr rfl fun a _ => h3 a, Finset.sum_add_distrib, h11, h9, add_zero]

end Flexibility
