import Flex.DataStatement

/-!
# Package 2 (Strict), part 2: the jets of a metric `η + α(4t/3) f(t, x¹/σ)`

`dop m c F` is defined by `∂_c (α(4t/3) t⁻ᵐ F(t, z)) = α(4t/3) t⁻⁽ᵐ⁺²⁾ (dop m c F)(t, z)`. The first derivatives of the metric are
`α t⁻² · dop 0 d f`, the second ones `α t⁻⁴ · dop 2 c (dop 0 d f)`. With `δ = α t⁻⁴` the energy tensor is `δ` times a function
that is continuous up to `t = 0` (`energy_form`).
-/

open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Data
namespace Strict

/-! ## 1. Scaling of `jetT` -/

lemma jetChr_scale (g : Mat4) (p : Jet1) (r : ℝ) (a b c : Fin 4) : jetChr g (r • p) a b c = r * jetChr g p a b c := by
  simp only [jetChr, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun d _ => by ring

lemma jetDChr_scale (g : Mat4) (p : Jet1) (s : Jet2) (r : ℝ) (e a b c : Fin 4) :
    jetDChr g (r • p) (r ^ 2 • s) e a b c = r ^ 2 * jetDChr g p s e a b c := by
  have h : ∀ d, ∑ m, ∑ n, g⁻¹ a m * (r * p e m n) * g⁻¹ n d = r * ∑ m, ∑ n, g⁻¹ a m * p e m n * g⁻¹ n d := fun d => by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
  simp only [jetDChr, Pi.smul_apply, smul_eq_mul, h]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- `T(g, r p, r² q) = r² T(g, p, q)`. -/
theorem jetT_scale (g : Mat4) (p : Jet1) (s : Jet2) (r : ℝ) : jetT g (r • p) (r ^ 2 • s) = r ^ 2 • jetT g p s := by
  have h : ∀ b c, jetRic g (r • p) (r ^ 2 • s) b c = r ^ 2 * jetRic g p s b c := fun b c => by
    have e : ∑ a, ∑ d, (r * jetChr g p a a d * (r * jetChr g p d b c) - r * jetChr g p a c d * (r * jetChr g p d b a))
        = r ^ 2 * ∑ a, ∑ d, (jetChr g p a a d * jetChr g p d b c - jetChr g p a c d * jetChr g p d b a) := by
      simp only [Finset.mul_sum (s := (Finset.univ : Finset (Fin 4)))]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring
    simp only [jetRic, jetDChr_scale, jetChr_scale]
    rw [e, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  ext a b
  simp only [jetT, einOfRic, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, h]
  rw [mul_left_comm]
  congr 1
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h2 : ∑ i, ∑ j, g⁻¹ i j * (r ^ 2 * jetRic g p s i j) = r ^ 2 * ∑ i, ∑ j, g⁻¹ i j * jetRic g p s i j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h2]; ring

/-! ## 2. The operators -/

/-- The strip on which `f` is defined. -/
def strip (τ : ℝ) : Set (ℝ × ℝ) := Set.Ioo (-τ) τ ×ˢ Set.Ioo (-2) 2

lemma isOpen_strip (τ : ℝ) : IsOpen (strip τ) := isOpen_Ioo.prod isOpen_Ioo

/-- `∂_c` on functions `α(4t/3) t⁻ᵐ F(t, z)`. -/
def dop (m : ℕ) (c : Fin 4) (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  if c = 0 then 3 / 4 * F q + q.1 ^ 2 * fderiv ℝ F q (1, 0) - m * q.1 * F q - 2 * q.1 * q.2 * fderiv ℝ F q (0, 1)
  else if c = 1 then 20 * fderiv ℝ F q (0, 1) else 0

lemma contDiffOn_dop {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F U) (m : ℕ) (c : Fin 4) :
    ContDiffOn ℝ ∞ (dop m c F) U := by
  have h1 : ∀ v, ContDiffOn ℝ ∞ (fun q => fderiv ℝ F q v) U := fun v =>
    (hF.fderiv_of_isOpen hU (by exact le_rfl)).clm_apply contDiffOn_const
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => q.1) U := contDiffOn_fst
  have h3 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => q.2) U := contDiffOn_snd
  unfold dop
  split_ifs
  · exact (((contDiffOn_const.mul hF).add ((h2.pow 2).mul (h1 _))).sub ((contDiffOn_const.mul h2).mul hF)).sub
      (((contDiffOn_const.mul h2).mul h3).mul (h1 _))
  · exact contDiffOn_const.mul (h1 _)
  · exact contDiffOn_const

/-- The point `(t, z)`. -/
def phi (x : Pt 4) : ℝ × ℝ := (x 0, zet x)

lemma isOpen_wedge : IsOpen wedge :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt (continuous_apply 1).abs (((continuous_apply 0).pow 2).div_const 20))

lemma sig_pos {t : ℝ} (ht : 0 < t) : 0 < sig t := by unfold sig; positivity

lemma zet_mem {x : Pt 4} (hx : x ∈ wedge) : zet x ∈ Set.Ioo (-1:ℝ) 1 := by
  have hs := sig_pos hx.1
  obtain ⟨h1, h2⟩ := abs_lt.1 hx.2
  exact ⟨by rw [zet, lt_div_iff₀ hs]; linarith, by rw [zet, div_lt_iff₀ hs]; linarith⟩

lemma phi_mem {x : Pt 4} (hx : x ∈ wedge) {τ : ℝ} (h : x 0 < τ) : phi x ∈ strip τ :=
  ⟨⟨by have := hx.1; show -τ < x 0; linarith, h⟩, ⟨by have := (zet_mem hx).1; show -2 < zet x; linarith,
    by have := (zet_mem hx).2; show zet x < 2; linarith⟩⟩

lemma hasDerivAt_al {t : ℝ} (ht : 0 < t) : HasDerivAt (fun s => al (4 / 3 * s)) (3 / 4 / t ^ 2 * al (4 / 3 * t)) t := by
  have h1 := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (4 / 3 * t)
  have h2 : HasDerivAt (fun s : ℝ => 4 / 3 * s) (4 / 3) t := by simpa using (hasDerivAt_id' t).const_mul (4 / 3 : ℝ)
  have h3 := h1.comp t h2
  refine (h3.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
  · simp [al]
  · simp only [al, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_one, sub_zero, mul_one]
    field_simp

lemma hasDerivAt_alpow {t : ℝ} (ht : 0 < t) (m : ℕ) : HasDerivAt (fun s => al (4 / 3 * s) / s ^ m)
    (al (4 / 3 * t) / t ^ (m + 2) * (3 / 4 - m * t)) t := by
  have h := (hasDerivAt_al ht).div (hasDerivAt_pow m t) (pow_ne_zero m ht.ne')
  refine h.congr_deriv ?_
  rcases m with _ | m
  · simp; field_simp
  · simp only [Nat.add_sub_cancel]
    field_simp; ring

lemma hasFDerivAt_zet {x : Pt 4} (hx : 0 < x 0) : HasFDerivAt zet
    ((20 / x 0 ^ 2) • (ContinuousLinearMap.proj 1 : Pt 4 →L[ℝ] ℝ)
      - (2 * zet x / x 0) • (ContinuousLinearMap.proj 0 : Pt 4 →L[ℝ] ℝ)) x := by
  have h1 : HasFDerivAt (fun y : Pt 4 => y 1) (ContinuousLinearMap.proj 1 : Pt 4 →L[ℝ] ℝ) x := hasFDerivAt_apply 1 x
  have h0 : HasFDerivAt (fun y : Pt 4 => y 0) (ContinuousLinearMap.proj 0 : Pt 4 →L[ℝ] ℝ) x := hasFDerivAt_apply 0 x
  have h2 : HasDerivAt (fun t : ℝ => 20 / t ^ 2) (-(40 / x 0 ^ 3)) (x 0) := by
    refine ((hasDerivAt_const (x 0) (20:ℝ)).div (hasDerivAt_pow 2 (x 0)) (by positivity)).congr_deriv ?_
    field_simp; ring
  have h3 := h1.mul (h2.comp_hasFDerivAt x h0)
  refine (h3.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_fderiv ?_
  · show y 1 / (y 0 ^ 2 / 20) = y 1 * (20 / y 0 ^ 2)
    rw [div_div_eq_mul_div]; ring
  · ext v
    simp only [zet, sig, _root_.add_apply, _root_.smul_apply, _root_.sub_apply, smul_eq_mul, Function.comp_apply,
      ContinuousLinearMap.proj_apply]
    field_simp; ring

/-- **The rule for `dop`.** -/
theorem pd_dop {x : Pt 4} (hx : x ∈ wedge) {F : ℝ × ℝ → ℝ} (hF : DifferentiableAt ℝ F (phi x)) (m : ℕ) (c : Fin 4) :
    DifferentiableAt ℝ (fun y => al (4 / 3 * y 0) / y 0 ^ m * F (phi y)) x ∧
    pd std c (fun y => al (4 / 3 * y 0) / y 0 ^ m * F (phi y)) x
      = al (4 / 3 * x 0) / x 0 ^ (m + 2) * dop m c F (phi x) := by
  have ht : 0 < x 0 := hx.1
  have h0 : HasFDerivAt (fun y : Pt 4 => y 0) (ContinuousLinearMap.proj 0 : Pt 4 →L[ℝ] ℝ) x := hasFDerivAt_apply 0 x
  have h1 : HasFDerivAt phi _ x := h0.prodMk (hasFDerivAt_zet ht)
  have h2 := hF.hasFDerivAt.comp x h1
  have h3 := (hasDerivAt_alpow ht m).comp_hasFDerivAt x h0
  have h4 := h3.mul h2
  change HasFDerivAt (fun y => al (4 / 3 * y 0) / y 0 ^ m * F (phi y)) _ x at h4
  refine ⟨h4.differentiableAt, ?_⟩
  have h5 : ∀ a b : ℝ, fderiv ℝ F (phi x) (a, b) = a * fderiv ℝ F (phi x) (1, 0) + b * fderiv ℝ F (phi x) (0, 1) := fun a b => by
    have : (a, b) = a • ((1:ℝ), (0:ℝ)) + b • ((0:ℝ), (1:ℝ)) := by simp
    rw [this, map_add, map_smul, map_smul]; rfl
  unfold pd
  rw [h4.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, smul_eq_mul, Function.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply]
  rw [h5]
  fin_cases c <;> simp [std, dop, phi] <;> field_simp <;> ring

/-! ## 3. The jets and the energy tensor -/

/-- The metric, the scaled first and second derivatives, and the scale `δ`, as functions of `(t, z)`. -/
def GG (f : ℝ × ℝ → Mat4) (q : ℝ × ℝ) : Mat4 := mink + al (4 / 3 * q.1) • f q
def PP (f : ℝ × ℝ → Mat4) (q : ℝ × ℝ) : Jet1 := √(al (4 / 3 * q.1)) • fun d a b => dop 0 d (fun q => f q a b) q
def QQ (f : ℝ × ℝ → Mat4) (q : ℝ × ℝ) : Jet2 := fun c d a b => dop 2 c (dop 0 d fun q => f q a b) q
def dl (t : ℝ) : ℝ := al (4 / 3 * t) / t ^ 4

lemma al_pos {p : ℝ} (hp : 0 < p) : 0 < al p := expNegInvGlue.pos_of_pos hp
lemma al_nonneg (p : ℝ) : 0 ≤ al p := expNegInvGlue.nonneg p
lemma continuous_al : Continuous al := (expNegInvGlue.contDiff (n := 0)).continuous
lemma dl_pos {t : ℝ} (ht : 0 < t) : 0 < dl t := div_pos (al_pos (by positivity)) (by positivity)

section form
variable {g : Pt 4 → Mat4} {f : ℝ × ℝ → Mat4} {τ : ℝ}

lemma isOpen_early (τ : ℝ) : IsOpen {x : Pt 4 | x ∈ wedge ∧ x 0 < τ} :=
  isOpen_wedge.inter (isOpen_lt (continuous_apply 0) continuous_const)

lemma contDiffOn_phi : ContDiffOn ℝ ∞ phi wedge := by
  have h : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun y : Pt 4 => y i) wedge := fun i =>
    (ContinuousLinearMap.proj i : Pt 4 →L[ℝ] ℝ).contDiff.contDiffOn
  exact (h 0).prodMk ((h 1).div (((h 0).pow 2).div_const 20) fun x hx => (sig_pos hx.1).ne')

lemma contDiffAt_form (hf : ContDiffOn ℝ ∞ f (strip τ)) (hg : ∀ x ∈ wedge, x 0 < τ → g x = GG f (phi x)) {x : Pt 4}
    (hx : x ∈ wedge) (ht : x 0 < τ) : ContDiffAt ℝ 2 g x := by
  have hV := isOpen_early τ
  have h1 : ContDiffOn ℝ ∞ (fun y => GG f (phi y)) {x : Pt 4 | x ∈ wedge ∧ x 0 < τ} := by
    have h2 : ContDiffOn ℝ ∞ (fun y => f (phi y)) {x : Pt 4 | x ∈ wedge ∧ x 0 < τ} :=
      hf.comp (contDiffOn_phi.mono fun y hy => hy.1) fun y hy => phi_mem hy.1 hy.2
    have h3 : ContDiff ℝ ∞ fun y : Pt 4 => al (4 / 3 * (phi y).1) :=
      (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.mul (ContinuousLinearMap.proj 0 : Pt 4 →L[ℝ] ℝ).contDiff)
    exact contDiffOn_const.add (h3.contDiffOn.smul h2)
  exact ((h1.congr fun y hy => hg y hy.1 hy.2).contDiffAt (hV.mem_nhds ⟨hx, ht⟩)).of_le (WithTop.coe_le_coe.2 le_top)

lemma contDiffOn_ent (hf : ContDiffOn ℝ ∞ f (strip τ)) (a b : Fin 4) : ContDiffOn ℝ ∞ (fun q => f q a b) (strip τ) :=
  contDiffOn_pi.1 (contDiffOn_pi.1 hf a) b

lemma diffAt {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (strip τ)) {q : ℝ × ℝ} (hq : q ∈ strip τ) : DifferentiableAt ℝ F q :=
  (hF.contDiffAt ((isOpen_strip τ).mem_nhds hq)).differentiableAt (by simp)

lemma jet1_form (hf : ContDiffOn ℝ ∞ f (strip τ)) (hg : ∀ x ∈ wedge, x 0 < τ → g x = GG f (phi x)) {x : Pt 4}
    (hx : x ∈ wedge) (ht : x 0 < τ) (d a b : Fin 4) :
    pd std d (fun y => g y a b) x = al (4 / 3 * x 0) / x 0 ^ 2 * dop 0 d (fun q => f q a b) (phi x) := by
  have h1 : (fun y => g y a b) =ᶠ[𝓝 x] fun y => mink a b + al (4 / 3 * y 0) / y 0 ^ 0 * f (phi y) a b := by
    filter_upwards [(isOpen_early τ).mem_nhds ⟨hx, ht⟩] with y hy
    rw [hg y hy.1 hy.2, pow_zero, div_one]; rfl
  have h2 := pd_dop hx (diffAt (contDiffOn_ent hf a b) (phi_mem hx ht)) 0 d
  rw [pd_congr std h1, pd_add std (differentiableAt_const _) h2.1, pd_const, zero_add, h2.2]

lemma jet2_form (hf : ContDiffOn ℝ ∞ f (strip τ)) (hg : ∀ x ∈ wedge, x 0 < τ → g x = GG f (phi x)) {x : Pt 4}
    (hx : x ∈ wedge) (ht : x 0 < τ) (c d a b : Fin 4) :
    pd std c (pd std d fun y => g y a b) x = dl (x 0) * QQ f (phi x) c d a b := by
  have h1 : (pd std d fun y => g y a b) =ᶠ[𝓝 x]
      fun y => al (4 / 3 * y 0) / y 0 ^ 2 * dop 0 d (fun q => f q a b) (phi y) := by
    filter_upwards [(isOpen_early τ).mem_nhds ⟨hx, ht⟩] with y hy
    exact jet1_form hf hg hy.1 hy.2 d a b
  have h2 := pd_dop hx (diffAt (contDiffOn_dop (isOpen_strip τ) (contDiffOn_ent hf a b) 0 d) (phi_mem hx ht)) 2 c
  rw [pd_congr std h1, h2.2]; rfl

/-- **The energy tensor is `δ` times a function of `(t, z)`** that has a limit for `t → 0`. -/
theorem energy_form (hf : ContDiffOn ℝ ∞ f (strip τ)) (hg : ∀ x ∈ wedge, x 0 < τ → g x = GG f (phi x)) {x : Pt 4}
    (hx : x ∈ wedge) (ht : x 0 < τ) (hd : (g x).det ≠ 0) :
    energy std g x = dl (x 0) • jetT (GG f (phi x)) (PP f (phi x)) (QQ f (phi x)) := by
  have h0 : 0 < x 0 := hx.1
  have ha : 0 ≤ al (4 / 3 * x 0) := al_nonneg _
  have hr : (√(al (4 / 3 * x 0)) / x 0 ^ 2) ^ 2 = dl (x 0) := by
    rw [div_pow, Real.sq_sqrt ha, dl]; ring
  rw [energy_eq_jet std (contDiffAt_form hf hg hx ht) hd, ← hr, ← jetT_scale, hg x hx ht]
  congr 1
  · funext d a b
    show pd std d (fun y => g y a b) x = √(al (4 / 3 * x 0)) / x 0 ^ 2 * (√(al (4 / 3 * x 0)) * dop 0 d (fun q => f q a b) (phi x))
    rw [jet1_form hf hg hx ht]
    calc _ = (√(al (4 / 3 * x 0)) * √(al (4 / 3 * x 0))) / x 0 ^ 2 * dop 0 d (fun q => f q a b) (phi x) := by rw [Real.mul_self_sqrt ha]
      _ = _ := by ring
  · funext c d a b
    show pd std c (pd std d fun y => g y a b) x = (√(al (4 / 3 * x 0)) / x 0 ^ 2) ^ 2 * QQ f (phi x) c d a b
    rw [jet2_form hf hg hx ht, hr]

/-! ## 4. The limits for `t → 0` -/

lemma fderiv_snd {F : ℝ × ℝ → ℝ} {z : ℝ} (hF : DifferentiableAt ℝ F (0, z)) :
    fderiv ℝ F (0, z) (0, 1) = deriv (fun y => F (0, y)) z :=
  ((hF.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z (0:ℝ)).prodMk (hasDerivAt_id' z))).deriv).symm

lemma QQ_zero (hτ : 0 < τ) (hf : ContDiffOn ℝ ∞ f (strip τ)) (h0 : ∀ z ∈ Set.Ioo (-2:ℝ) 2, f (0, z) = limf z) {z : ℝ}
    (hz : z ∈ Set.Ioo (-2:ℝ) 2) : QQ f (0, z) = limQ z := by
  have hm : ∀ y ∈ Set.Ioo (-2:ℝ) 2, ((0:ℝ), y) ∈ strip τ := fun y hy => ⟨⟨by simpa using hτ, hτ⟩, hy⟩
  funext c d a b
  have e1 : ∀ y ∈ Set.Ioo (-2:ℝ) 2, (fun y => f (0, y) a b) =ᶠ[𝓝 y] fun y => limf y a b := fun y hy => by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with w hw; rw [h0 w hw]
  have hF := contDiffOn_ent hf a b
  have e2 : ∀ y ∈ Set.Ioo (-2:ℝ) 2, fderiv ℝ (fun q => f q a b) (0, y) (0, 1) = deriv (fun y => limf y a b) y := fun y hy => by
    rw [fderiv_snd (diffAt hF (hm y hy)), (e1 y hy).deriv_eq]
  have e3 : ∀ y ∈ Set.Ioo (-2:ℝ) 2, dop 0 0 (fun q => f q a b) (0, y) = 3 / 4 * limf y a b := fun y hy => by
    simp [dop, h0 y hy]
  have e4 : ∀ y ∈ Set.Ioo (-2:ℝ) 2, dop 0 1 (fun q => f q a b) (0, y) = 20 * deriv (fun y => limf y a b) y := fun y hy => by
    simp [dop, e2 y hy]
  have e5 : ∀ d, d ≠ 0 → d ≠ 1 → dop 0 d (fun q => f q a b) = fun _ => 0 := fun d h h' => by
    funext q; simp [dop, h, h']
  have g3 : fderiv ℝ (dop 0 0 fun q => f q a b) (0, z) (0, 1) = 3 / 4 * deriv (fun y => limf y a b) z := by
    rw [fderiv_snd (diffAt (contDiffOn_dop (isOpen_strip τ) hF 0 0) (hm z hz)), ← deriv_const_mul_field]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw using e3 w hw
  have g4 : fderiv ℝ (dop 0 1 fun q => f q a b) (0, z) (0, 1) = 20 * deriv (deriv fun y => limf y a b) z := by
    rw [fderiv_snd (diffAt (contDiffOn_dop (isOpen_strip τ) hF 0 1) (hm z hz)), ← deriv_const_mul_field]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw using e4 w hw
  show dop 2 c (dop 0 d fun q => f q a b) (0, z) = _
  by_cases d0 : d = 0
  · subst d0
    by_cases c0 : c = 0
    · subst c0; simp [dop.eq_1 2, e3 z hz, limQ]; ring
    · by_cases c1 : c = 1
      · subst c1; simp [dop.eq_1 2, g3, limQ]; ring
      · simp [dop.eq_1 2, c0, c1, limQ]
  · by_cases d1 : d = 1
    · subst d1
      by_cases c0 : c = 0
      · subst c0; simp [dop.eq_1 2, e4 z hz, limQ]; ring
      · by_cases c1 : c = 1
        · subst c1; simp [dop.eq_1 2, g4, limQ]; ring
        · simp [dop.eq_1 2, c0, c1, limQ]
    · simp [e5 d d0 d1, dop, limQ, d0, d1]

lemma tendsto_al (z : ℝ) : Tendsto (fun q : ℝ × ℝ => al (4 / 3 * q.1)) (𝓝 (0, z)) (𝓝 0) := by
  have h : Continuous fun q : ℝ × ℝ => al (4 / 3 * q.1) := continuous_al.comp (continuous_const.mul continuous_fst)
  simpa [al] using h.tendsto ((0:ℝ), z)

/-- `(g, scaled first, scaled second derivatives) → (η, 0, limQ z)`. -/
theorem tendsto_jet (hτ : 0 < τ) (hf : ContDiffOn ℝ ∞ f (strip τ)) (h0 : ∀ z ∈ Set.Ioo (-2:ℝ) 2, f (0, z) = limf z) {z : ℝ}
    (hz : z ∈ Set.Ioo (-2:ℝ) 2) :
    Tendsto (fun q => (GG f q, PP f q, QQ f q)) (𝓝 (0, z)) (𝓝 (mink, 0, limQ z)) := by
  have hm : ((0:ℝ), z) ∈ strip τ := ⟨⟨by simpa using hτ, hτ⟩, hz⟩
  have hn := (isOpen_strip τ).mem_nhds hm
  have hc : ∀ {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ F (strip τ) → ContinuousAt F (0, z) := fun hF => (hF.contDiffAt hn).continuousAt
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
  · have h1 : Tendsto f (𝓝 (0, z)) (𝓝 (f (0, z))) := (hf.contDiffAt hn).continuousAt
    show Tendsto (fun q : ℝ × ℝ => mink + al (4 / 3 * q.1) • f q) _ _
    simpa using (tendsto_const_nhds (x := mink)).add ((tendsto_al z).smul h1)
  · have h2 : Tendsto (fun q : ℝ × ℝ => √(al (4 / 3 * q.1))) (𝓝 (0, z)) (𝓝 0) := by
      simpa using (tendsto_al z).sqrt
    refine tendsto_pi_nhds.2 fun d => tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have h3 := h2.mul (hc (contDiffOn_dop (isOpen_strip τ) (contDiffOn_ent hf a b) 0 d))
    rw [zero_mul] at h3
    exact h3
  · rw [← QQ_zero hτ hf h0 hz]
    refine tendsto_pi_nhds.2 fun c => tendsto_pi_nhds.2 fun d => tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    exact hc (contDiffOn_dop (isOpen_strip τ) (contDiffOn_dop (isOpen_strip τ) (contDiffOn_ent hf a b) 0 d) 2 c)

/-- `δ(t) → 0`. -/
lemma tendsto_dl : Tendsto dl (𝓝 0) (𝓝 0) := by
  have h1 := expNegInvGlue.tendsto_polynomial_inv_mul_zero (Polynomial.C ((4 / 3 : ℝ) ^ 4) * Polynomial.X ^ 4)
  have h2 : Tendsto (fun t : ℝ => 4 / 3 * t) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => 4 / 3 * t := by fun_prop
    simpa using this.tendsto 0
  refine (h1.comp h2).congr fun t => ?_
  simp only [Function.comp_apply, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, dl, al,
    mul_inv, mul_pow]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  rw [one_pow, one_mul, inv_pow]
  exact (div_eq_inv_mul _ _).symm

end form
end Strict

end Data
end Flexibility
