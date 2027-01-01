import Flex.Main
import Flex.Sanity

/-!
# The converse: limits of exact solutions (Theorems D and C)

The proof in the paper is in Section 8. All statements are for directions `P` (`P = std` is `ℝ⁴`), an open set `Ω`, and
sequences `g_n` of Lorentzian metrics of class `C²` with `g_n → g` in `C¹_loc(Ω)` (`C1Lim`), `g` Lorentzian of class `C²`.

* `limit_dust`: **Theorem D(a) for dust.** If `T^{ab}[g_n] = ε_n u_n^a u_n^b`, `ε_n ≥ 0`, then `T[g](ξ,ξ) ≥ 0` for all covectors `ξ`, and
  `-tr T[g] ≥ 0` if the `u_n` are unit timelike vectors. `limit_affine`, `limit_affine_law`: the same for `p = α t + β`.
* `limit_dust_pair`: **dust with the current** (part of Theorem D(b)). If also `ε_n u_n → J` as distributions, `J` continuous and timelike, then `t < 0`,
  `T - |t|⁻¹ J J ≥ 0` and `|J| ≥ |t|`. `limit_law_pair`: the same for every law, if `t_n → t` locally uniformly.
* `dust_characterisation`: for dust and smooth `(g, J)`, **strict subsolution ⟹ limit of exact dust solutions ⟹ non-strict
  subsolution**. `law_characterisation`: the same for every law, for limits with locally uniformly convergent traces.
* `theoremA4`: **Theorem C** for every law in the sense of `Law` (parameter `3p - ε`): weak compactness of the currents in `L²_loc` and the inequalities (2.5) almost everywhere.
  `weakL2_of_strictSub`, and `weakL2_oriented` in `ClosureOriented`: the solutions of Theorem A converge in this sense.

**The key step** (`C1Lim.energy`): the Ricci tensor is a sum of derivatives `∂_a Γ` of the Christoffel symbols and of products `Γ Γ`;
if `g_n → g` in `C¹_loc`, then `Γ_n → Γ` locally uniformly, so `∂_a Γ_n → ∂_a Γ` as distributions, also after multiplication by
functions of `g_n`, which converge in `C¹_loc` (`Wk.pd`, integration by parts). Hence `T[g_n] → T[g]` as distributions.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise ENNReal
noncomputable section
namespace Flexibility
namespace Closure

variable {m : ℕ} (P : Fin 4 → Pt m)

/-! ## 1. Locally uniform convergence -/

/-- `F n → F'` locally uniformly on `Ω`, and all these functions are continuous on `Ω`. For a continuous limit locally
uniform convergence is the convergence `F n y → F' x` for `n → ∞`, `y → x` (`LU.of_tlu`, `LU.tlu`). -/
structure LU {E : Type*} [TopologicalSpace E] (Ω : Set (Pt m)) (F : ℕ → Pt m → E) (F' : Pt m → E) : Prop where
  cont : ∀ n, ContinuousOn (F n) Ω
  cont' : ContinuousOn F' Ω
  lim : ∀ x ∈ Ω, Tendsto (fun y : ℕ × Pt m => F y.1 y.2) (atTop ×ˢ 𝓝[Ω] x) (𝓝 (F' x))

section LU
variable {Ω : Set (Pt m)} {F G : ℕ → Pt m → ℝ} {F' G' : Pt m → ℝ}

theorem LU.of_tlu (h : ∀ n, ContinuousOn (F n) Ω) (h' : ContinuousOn F' Ω)
    (hl : TendstoLocallyUniformlyOn F F' atTop Ω) : LU Ω F F' := by
  refine ⟨h, h', fun x hx => ?_⟩
  have h1 := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hl x hx
  have h2 : Tendsto (fun y : ℕ × Pt m => F' y.2) (atTop ×ˢ 𝓝[Ω] x) (𝓝 (F' x)) := (h' x hx).tendsto.comp tendsto_snd
  exact h2.congr_uniformity h1

theorem LU.tlu (h : LU Ω F F') : TendstoLocallyUniformlyOn F F' atTop Ω := by
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun x hx => ?_
  have h2 : Tendsto (fun y : ℕ × Pt m => F' y.2) (atTop ×ˢ 𝓝[Ω] x) (𝓝 (F' x)) :=
    (h.cont' x hx).tendsto.comp tendsto_snd
  exact (h2.prodMk_nhds (h.lim x hx)).mono_right (nhds_prod_eq.trans_le (nhds_prod_eq (x := F' x) (y := F' x) ▸
    nhds_le_uniformity (F' x)))

theorem LU.unif (hΩ : IsOpen Ω) (h : LU Ω F F') :
    ∀ S, IsCompact S → S ⊆ Ω → TendstoUniformlyOn F F' atTop S := fun S hS hSΩ =>
  (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).1 h.tlu S hSΩ hS

theorem LU.const (c : ℝ) : LU Ω (fun _ _ => c) (fun _ => c) :=
  ⟨fun _ => continuousOn_const, continuousOn_const, fun _ _ => tendsto_const_nhds⟩

theorem LU.fixed (h : ContinuousOn F' Ω) : LU Ω (fun _ => F') F' :=
  ⟨fun _ => h, h, fun x hx => (h x hx).tendsto.comp tendsto_snd⟩

theorem LU.add (h : LU Ω F F') (k : LU Ω G G') : LU Ω (fun n x => F n x + G n x) (fun x => F' x + G' x) :=
  ⟨fun n => (h.cont n).add (k.cont n), h.cont'.add k.cont', fun x hx => (h.lim x hx).add (k.lim x hx)⟩

theorem LU.sub (h : LU Ω F F') (k : LU Ω G G') : LU Ω (fun n x => F n x - G n x) (fun x => F' x - G' x) :=
  ⟨fun n => (h.cont n).sub (k.cont n), h.cont'.sub k.cont', fun x hx => (h.lim x hx).sub (k.lim x hx)⟩

theorem LU.mul (h : LU Ω F F') (k : LU Ω G G') : LU Ω (fun n x => F n x * G n x) (fun x => F' x * G' x) :=
  ⟨fun n => (h.cont n).mul (k.cont n), h.cont'.mul k.cont', fun x hx => (h.lim x hx).mul (k.lim x hx)⟩

theorem LU.neg (h : LU Ω F F') : LU Ω (fun n x => -F n x) (fun x => -F' x) :=
  ⟨fun n => (h.cont n).neg, h.cont'.neg, fun x hx => (h.lim x hx).neg⟩

theorem LU.const_mul (c : ℝ) (h : LU Ω F F') : LU Ω (fun n x => c * F n x) (fun x => c * F' x) :=
  (LU.const c).mul h

theorem LU.sum {ι : Type} (s : Finset ι) {F : ι → ℕ → Pt m → ℝ} {F' : ι → Pt m → ℝ} (h : ∀ i ∈ s, LU Ω (F i) (F' i)) :
    LU Ω (fun n x => ∑ i ∈ s, F i n x) (fun x => ∑ i ∈ s, F' i x) :=
  ⟨fun n => continuousOn_finsetSum _ fun i hi => (h i hi).cont n, continuousOn_finsetSum _ fun i hi => (h i hi).cont',
    fun x hx => tendsto_finsetSum _ fun i hi => (h i hi).lim x hx⟩

theorem LU.congr (h : LU Ω F F') (h1 : ∀ n, ∀ x ∈ Ω, G n x = F n x) (h2 : ∀ x ∈ Ω, G' x = F' x) : LU Ω G G' := by
  refine ⟨fun n => (h.cont n).congr (h1 n), h.cont'.congr h2, fun x hx => ?_⟩
  rw [h2 x hx]
  refine (h.lim x hx).congr' ?_
  have : ∀ᶠ y : ℕ × Pt m in atTop ×ˢ 𝓝[Ω] x, y.2 ∈ Ω := tendsto_snd.eventually self_mem_nhdsWithin
  exact this.mono fun y hy => (h1 y.1 y.2 hy).symm

/-- Composition with a function that is continuous on an open set that contains all values. -/
theorem LU.comp {I : Set ℝ} (hI : IsOpen I) {Φ : ℝ → ℝ} (hΦ : ContinuousOn Φ I) (h : LU Ω F F')
    (h1 : ∀ n, ∀ x ∈ Ω, F n x ∈ I) (h2 : ∀ x ∈ Ω, F' x ∈ I) : LU Ω (fun n x => Φ (F n x)) (fun x => Φ (F' x)) :=
  ⟨fun n => hΦ.comp (h.cont n) (h1 n), hΦ.comp h.cont' h2,
    fun x hx => (hΦ.continuousAt (hI.mem_nhds (h2 x hx))).tendsto.comp (h.lim x hx)⟩

theorem LU.comp_cont {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (h : LU Ω F F') : LU Ω (fun n x => Φ (F n x)) (fun x => Φ (F' x)) :=
  h.comp isOpen_univ hΦ.continuousOn (fun _ _ _ => trivial) fun _ _ => trivial

theorem LU.subseq (h : LU Ω F F') {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) : LU Ω (fun n => F (k n)) F' :=
  ⟨fun _ => h.cont _, h.cont', fun x hx => (h.lim x hx).comp ((hk.comp tendsto_fst).prodMk tendsto_snd)⟩

theorem LU.mono {U : Set (Pt m)} (h : LU Ω F F') (hU : U ⊆ Ω) : LU U F F' :=
  ⟨fun n => (h.cont n).mono hU, h.cont'.mono hU,
    fun x hx => (h.lim x (hU hx)).mono_left (prod_mono le_rfl (nhdsWithin_mono x hU))⟩

/-- A strict inequality for the limit on a compact set holds for almost all members of the sequence. -/
theorem LU.eventually_neg (hΩ : IsOpen Ω) (h : LU Ω F F') {S : Set (Pt m)} (hS : IsCompact S) (hSΩ : S ⊆ Ω)
    (h0 : ∀ x ∈ S, F' x < 0) : ∀ᶠ n in atTop, ∀ x ∈ S, F n x < 0 := by
  obtain ⟨c, hc, h1⟩ := exists_pos_lower hS (h.cont'.mono hSΩ).neg fun x hx => neg_pos.2 (h0 x hx)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h.unif hΩ S hS hSΩ) c hc] with n hn x hx
  have h2 := hn x hx
  rw [Real.dist_eq, abs_lt] at h2
  have h3 := h1 x hx
  simp only [Pi.neg_apply] at h3
  linarith [h2.1]

end LU

section matrices
variable {Ω : Set (Pt m)} {g : ℕ → Pt m → Mat4} {g' : Pt m → Mat4}

/-- The entries of the inverse matrix. -/
theorem LU.inv (h : ∀ a b, LU Ω (fun n x => g n x a b) (fun x => g' x a b)) (hd : ∀ n, ∀ x ∈ Ω, (g n x).det ≠ 0)
    (hd' : ∀ x ∈ Ω, (g' x).det ≠ 0) (a b : Fin 4) : LU Ω (fun n x => (g n x)⁻¹ a b) (fun x => (g' x)⁻¹ a b) := by
  have h1 : ∀ n, ContDiffOn ℝ 0 (g n) Ω → ContinuousOn (fun x => (g n x)⁻¹ a b) Ω := fun n h1 =>
    (contDiffOn_entry (contDiffOn_inv h1 (hd n)) a b).continuousOn
  refine ⟨fun n => h1 n (contDiffOn_mat.2 fun a b => contDiffOn_zero.2 ((h a b).cont n)), ?_, fun x hx => ?_⟩
  · exact (contDiffOn_entry (contDiffOn_inv (contDiffOn_mat.2 fun a b => contDiffOn_zero.2 ((h a b).cont')) hd')
      a b).continuousOn
  · exact tendsto_entry (tendsto_matInv (A := fun y : ℕ × Pt m => g y.1 y.2)
      (tendsto_mat.2 fun a b => (h a b).lim x hx) (hd' x hx)) a b

/-- The determinant. -/
theorem LU.det (h : ∀ a b, LU Ω (fun n x => g n x a b) (fun x => g' x a b)) :
    LU Ω (fun n x => (g n x).det) (fun x => (g' x).det) :=
  ⟨fun n => (contDiffOn_det (contDiffOn_mat.2 fun a b => contDiffOn_zero.2 ((h a b).cont n))).continuousOn,
    (contDiffOn_det (contDiffOn_mat.2 fun a b => contDiffOn_zero.2 ((h a b).cont'))).continuousOn,
    fun x hx => tendsto_det (A := fun y : ℕ × Pt m => g y.1 y.2) (tendsto_mat.2 fun a b => (h a b).lim x hx)⟩

end matrices

/-! ## 2. Weak convergence, stable under multiplication by functions that converge in `C¹` -/

/-! ### Helpers: functions that are continuous on `Ω` times functions with compact support in `Ω` -/

theorem cont_mul {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F ψ : Pt m → ℝ} (hF : ContinuousOn F Ω) (hψ : Continuous ψ)
    (hs : tsupport ψ ⊆ Ω) : Continuous fun x => F x * ψ x := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport ψ
  · exact (hF.continuousAt (hΩ.mem_nhds (hs hx))).mul hψ.continuousAt
  · have h : (fun y => F y * ψ y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      rw [hy]; simp
    exact continuousAt_const.congr h.symm

theorem int_mul {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F ψ : Pt m → ℝ} (hF : ContinuousOn F Ω) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) : Integrable fun x => F x * ψ x :=
  (cont_mul hΩ hF hψ hs).integrable_of_hasCompactSupport hc.mul_left

/-- The derivatives of a test function are continuous with compact support in `Ω`. -/
theorem test_pd {Ω : Set (Pt m)} {φ : Pt m → ℝ} (hφ : IsTest Ω φ) (a : Fin 4) :
    Continuous (pd P a φ) ∧ HasCompactSupport (pd P a φ) ∧ tsupport (pd P a φ) ⊆ Ω := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have hsub : tsupport (pd P a φ) ⊆ tsupport φ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
    by_contra hn
    refine hx ?_
    have h4 : φ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hn
    rw [pd_congr P h4, pd_const]
  refine ⟨?_, ?_, hsub.trans h3⟩
  · have h4 := contDiffOn_pd P isOpen_univ h1.contDiffOn a
    exact continuousOn_univ.1 h4.continuousOn
  · exact h2.of_isClosed_subset (isClosed_tsupport _) hsub

/-- Integration by parts against a test function for `F ∈ C¹`. -/
theorem integral_pd_mul {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F φ : Pt m → ℝ} (hF : ContDiffOn ℝ 1 F Ω)
    (hφ : IsTest Ω φ) (a : Fin 4) : ∫ x, pd P a F x * φ x = -∫ x, F x * pd P a φ x := by
  obtain ⟨h1, h2, h3⟩ := test_pd P hφ a
  have hpd : ContinuousOn (pd P a F) Ω := by
    have h : ContDiffOn ℝ ((0 : ℕ) + 1) F Ω := hF.of_le (by norm_num)
    exact (contDiffOn_pd_nat P hΩ 0 h a).continuousOn
  have h4 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Pt m))) (𝕜 := ℝ)
    (f := F) (g := φ) (v := P a)
    (int_mul hΩ hpd hφ.1.continuous hφ.2.1 hφ.2.2)
    (int_mul hΩ hF.continuousOn h1 h2 h3)
    (int_mul hΩ hF.continuousOn hφ.1.continuous hφ.2.1 hφ.2.2)
    (fun x hx => (hF.contDiffAt (hΩ.mem_nhds (hφ.2.2 hx))).differentiableAt one_ne_zero)
    (fun x _ => hφ.1.contDiffAt.differentiableAt (by simp))
  show ∫ x, fderiv ℝ F x (P a) * φ x = -∫ x, F x * fderiv ℝ φ x (P a)
  rw [h4, neg_neg]

/-- `C n → C'` together with the first derivatives, locally uniformly on `Ω`; all functions are `C¹`. -/
structure C1 (Ω : Set (Pt m)) (C : ℕ → Pt m → ℝ) (C' : Pt m → ℝ) : Prop where
  smooth : ∀ n, ContDiffOn ℝ 1 (C n) Ω
  smooth' : ContDiffOn ℝ 1 C' Ω
  lu : LU Ω C C'
  dlu : ∀ a, LU Ω (fun n => pd P a (C n)) (pd P a C')

/-- `F n → F'` in the sense of distributions, also after multiplication by functions that converge in `C¹`. -/
structure Wk (Ω : Set (Pt m)) (F : ℕ → Pt m → ℝ) (F' : Pt m → ℝ) : Prop where
  cont : ∀ n, ContinuousOn (F n) Ω
  cont' : ContinuousOn F' Ω
  lim : ∀ C C', C1 P Ω C C' → ∀ φ, IsTest Ω φ →
    Tendsto (fun n => ∫ x, C n x * F n x * φ x) atTop (𝓝 (∫ x, C' x * F' x * φ x))

section Wk
variable {P} {Ω : Set (Pt m)} {F G C D : ℕ → Pt m → ℝ} {F' G' C' D' : Pt m → ℝ}

theorem diffAt (hΩ : IsOpen Ω) {F : Pt m → ℝ} (hF : ContDiffOn ℝ 1 F Ω) {x : Pt m} (hx : x ∈ Ω) :
    DifferentiableAt ℝ F x := (hF.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero

theorem C1.const (c : ℝ) : C1 P Ω (fun _ _ => c) (fun _ => c) := by
  refine ⟨fun _ => contDiffOn_const, contDiffOn_const, LU.const c, fun a => ?_⟩
  exact (LU.const 0).congr (fun _ x _ => pd_const P a c x) fun x _ => pd_const P a c x

theorem C1.mul (hΩ : IsOpen Ω) (h : C1 P Ω C C') (k : C1 P Ω D D') :
    C1 P Ω (fun n x => C n x * D n x) (fun x => C' x * D' x) := by
  refine ⟨fun n => (h.smooth n).mul (k.smooth n), h.smooth'.mul k.smooth', h.lu.mul k.lu, fun a => ?_⟩
  refine (((h.dlu a).mul k.lu).add (h.lu.mul (k.dlu a))).congr (fun n x hx => ?_) fun x hx => ?_
  · exact pd_mul P (diffAt hΩ (h.smooth n) hx) (diffAt hΩ (k.smooth n) hx)
  · exact pd_mul P (diffAt hΩ h.smooth' hx) (diffAt hΩ k.smooth' hx)

/-- The convergence of the integrals against a test function. -/
theorem Wk.test (h : Wk P Ω F F') {φ : Pt m → ℝ} (hφ : IsTest Ω φ) :
    Tendsto (fun n => ∫ x, F n x * φ x) atTop (𝓝 (∫ x, F' x * φ x)) := by
  simpa using h.lim _ _ (C1.const 1) φ hφ

theorem LU.test (hΩ : IsOpen Ω) (h : LU Ω F F') {ψ : Pt m → ℝ} (h1 : Continuous ψ) (h2 : HasCompactSupport ψ)
    (h3 : tsupport ψ ⊆ Ω) : Tendsto (fun n => ∫ x, F n x * ψ x) atTop (𝓝 (∫ x, F' x * ψ x)) :=
  tendsto_integral_test hΩ h.cont h.cont' h1 h2 h3 (h.unif hΩ)

theorem Wk.of_lu (hΩ : IsOpen Ω) (h : LU Ω F F') : Wk P Ω F F' :=
  ⟨h.cont, h.cont', fun _ _ hC _ hφ => (hC.lu.mul h).test hΩ hφ.1.continuous hφ.2.1 hφ.2.2⟩

theorem Wk.congr (h : Wk P Ω F F') (h1 : ∀ n, ∀ x ∈ Ω, G n x = F n x) (h2 : ∀ x ∈ Ω, G' x = F' x) : Wk P Ω G G' := by
  refine ⟨fun n => (h.cont n).congr (h1 n), h.cont'.congr h2, fun C C' hC φ hφ => ?_⟩
  have e : ∀ {A B D : Pt m → ℝ}, (∀ x ∈ Ω, A x = B x) → ∫ x, D x * A x * φ x = ∫ x, D x * B x * φ x := fun {A B D} hAB =>
    integral_congr_ae (Eventually.of_forall fun x => by
      by_cases hx : x ∈ tsupport φ
      · simp only [hAB x (hφ.2.2 hx)]
      · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero])
  simp only [e (h1 _), e h2]
  exact h.lim C C' hC φ hφ

theorem Wk.add (hΩ : IsOpen Ω) (h : Wk P Ω F F') (k : Wk P Ω G G') :
    Wk P Ω (fun n x => F n x + G n x) (fun x => F' x + G' x) := by
  refine ⟨fun n => (h.cont n).add (k.cont n), h.cont'.add k.cont', fun C C' hC φ hφ => ?_⟩
  have e : ∀ {A B D : Pt m → ℝ}, ContinuousOn A Ω → ContinuousOn B Ω → ContinuousOn D Ω →
      ∫ x, D x * (A x + B x) * φ x = (∫ x, D x * A x * φ x) + ∫ x, D x * B x * φ x := fun {A B D} hA hB hD => by
    rw [← integral_add (int_mul hΩ (F := fun x => D x * A x) (hD.mul hA) hφ.1.continuous hφ.2.1 hφ.2.2)
      (int_mul hΩ (F := fun x => D x * B x) (hD.mul hB) hφ.1.continuous hφ.2.1 hφ.2.2)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only []; ring)
  simp only [e (h.cont _) (k.cont _) (hC.lu.cont _), e h.cont' k.cont' hC.lu.cont']
  exact (h.lim C C' hC φ hφ).add (k.lim C C' hC φ hφ)

theorem Wk.mul_c1 (hΩ : IsOpen Ω) (h : Wk P Ω F F') (hD : C1 P Ω D D') :
    Wk P Ω (fun n x => D n x * F n x) (fun x => D' x * F' x) := by
  refine ⟨fun n => (hD.lu.cont n).mul (h.cont n), hD.lu.cont'.mul h.cont', fun C C' hC φ hφ => ?_⟩
  simpa only [mul_assoc] using h.lim _ _ (hC.mul hΩ hD) φ hφ

theorem Wk.const_mul (hΩ : IsOpen Ω) (c : ℝ) (h : Wk P Ω F F') : Wk P Ω (fun n x => c * F n x) (fun x => c * F' x) :=
  h.mul_c1 hΩ (C1.const c)

theorem Wk.sub (hΩ : IsOpen Ω) (h : Wk P Ω F F') (k : Wk P Ω G G') :
    Wk P Ω (fun n x => F n x - G n x) (fun x => F' x - G' x) :=
  (h.add hΩ (k.const_mul hΩ (-1))).congr (fun _ _ _ => by ring) fun _ _ => by ring

theorem Wk.sum (hΩ : IsOpen Ω) {ι : Type} (s : Finset ι) {F : ι → ℕ → Pt m → ℝ} {F' : ι → Pt m → ℝ}
    (h : ∀ i, Wk P Ω (F i) (F' i)) : Wk P Ω (fun n x => ∑ i ∈ s, F i n x) (fun x => ∑ i ∈ s, F' i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Wk.of_lu (P := P) hΩ (LU.const (Ω := Ω) 0)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add hΩ ih

/-- **The key step.** If `H n → H'` locally uniformly, then `∂_a H n → ∂_a H'` weakly, also after multiplication by
functions that converge in `C¹`: `∫ C ∂_a H φ = -∫ H ∂_a C φ - ∫ C H ∂_a φ`. -/
theorem Wk.pd (hΩ : IsOpen Ω) {H : ℕ → Pt m → ℝ} {H' : Pt m → ℝ} (h1 : ∀ n, ContDiffOn ℝ 1 (H n) Ω)
    (h2 : ContDiffOn ℝ 1 H' Ω) (h : LU Ω H H') (a : Fin 4) : Wk P Ω (fun n => pd P a (H n)) (pd P a H') := by
  have hpd : ∀ {H : Pt m → ℝ}, ContDiffOn ℝ 1 H Ω → ContinuousOn (Flexibility.pd P a H) Ω := fun {H} hH => by
    have h : ContDiffOn ℝ ((0 : ℕ) + 1) H Ω := hH.of_le (by norm_num)
    exact (contDiffOn_pd_nat P hΩ 0 h a).continuousOn
  refine ⟨fun n => hpd (h1 n), hpd h2, fun C C' hC φ hφ => ?_⟩
  obtain ⟨t1, t2, t3⟩ := test_pd P hφ a
  have e : ∀ {H C : Pt m → ℝ}, ContDiffOn ℝ 1 H Ω → ContDiffOn ℝ 1 C Ω →
      ∫ x, C x * Flexibility.pd P a H x * φ x
        = (-∫ x, C x * H x * Flexibility.pd P a φ x) - ∫ x, Flexibility.pd P a C x * H x * φ x := fun {H C} hH hC => by
    rw [← integral_pd_mul P hΩ (F := fun x => C x * H x) (hC.mul hH) hφ a, ← integral_sub
      (int_mul hΩ (hpd (H := fun x => C x * H x) (hC.mul hH)) hφ.1.continuous hφ.2.1 hφ.2.2)
      (int_mul hΩ (F := fun x => Flexibility.pd P a C x * H x) ((hpd hC).mul hH.continuousOn)
        hφ.1.continuous hφ.2.1 hφ.2.2)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · simp only [pd_mul P (diffAt hΩ hC (hφ.2.2 hx)) (diffAt hΩ hH (hφ.2.2 hx))]; ring
    · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero, sub_zero]
  simp only [e (h1 _) (hC.smooth _), e h2 hC.smooth']
  exact ((hC.lu.mul h).test hΩ t1 t2 t3).neg.sub (((hC.dlu a).mul h).test hΩ hφ.1.continuous hφ.2.1 hφ.2.2)

end Wk

/-! ## 3. The energy tensor -/

/-- **`g n → g'` in `C¹_loc(Ω)`:** all components and all their derivatives in the directions `P` (for `P = std`: all first partial
derivatives) converge locally uniformly on `Ω`. -/
def C1Lim (Ω : Set (Pt m)) (g : ℕ → Pt m → Mat4) (g' : Pt m → Mat4) : Prop :=
  ∀ a b, TendstoLocallyUniformlyOn (fun n x => g n x a b) (fun x => g' x a b) atTop Ω ∧
    ∀ c, TendstoLocallyUniformlyOn (fun n => pd P c fun y => g n y a b) (pd P c fun y => g' y a b) atTop Ω

section energy
variable {P} {Ω : Set (Pt m)} {g : ℕ → Pt m → Mat4} {g' : Pt m → Mat4}

theorem pd_entry_C1 (hΩ : IsOpen Ω) {g : Pt m → Mat4} (hg : ContDiffOn ℝ 2 g Ω) (e a b : Fin 4) :
    ContDiffOn ℝ 1 (pd P e fun y => g y a b) Ω := by
  have h : ContDiffOn ℝ ((1 : ℕ) + 1) (fun y => g y a b) Ω := (contDiffOn_entry hg a b).of_le (by norm_num)
  simpa using contDiffOn_pd_nat P hΩ 1 h e

/-- The components of the metric. -/
theorem C1Lim.entry (hΩ : IsOpen Ω) (hg : ∀ n, ContDiffOn ℝ 2 (g n) Ω) (hg' : ContDiffOn ℝ 2 g' Ω)
    (h : C1Lim P Ω g g') (a b : Fin 4) : C1 P Ω (fun n x => g n x a b) (fun x => g' x a b) := by
  have h1 : ∀ n, ContDiffOn ℝ 1 (fun x => g n x a b) Ω := fun n => (contDiffOn_entry (hg n) a b).of_le (by norm_num)
  have h2 : ContDiffOn ℝ 1 (fun x => g' x a b) Ω := (contDiffOn_entry hg' a b).of_le (by norm_num)
  exact ⟨h1, h2, LU.of_tlu (fun n => (h1 n).continuousOn) h2.continuousOn (h a b).1,
    fun c => LU.of_tlu (fun n => (pd_entry_C1 hΩ (hg n) c a b).continuousOn) (pd_entry_C1 hΩ hg' c a b).continuousOn
      ((h a b).2 c)⟩

variable (hΩ : IsOpen Ω) (hg : ∀ n, ContDiffOn ℝ 2 (g n) Ω) (hg' : ContDiffOn ℝ 2 g' Ω)
  (hd : ∀ n, ∀ x ∈ Ω, (g n x).det ≠ 0) (hd' : ∀ x ∈ Ω, (g' x).det ≠ 0) (h : C1Lim P Ω g g')
include hΩ hg hg' hd hd' h

/-- The components of the inverse metric: `∂g⁻¹ = -g⁻¹ ∂g g⁻¹`. -/
theorem C1Lim.inv (a b : Fin 4) : C1 P Ω (fun n x => (g n x)⁻¹ a b) (fun x => (g' x)⁻¹ a b) := by
  have he := h.entry hΩ hg hg'
  have hi := LU.inv (fun a b => (he a b).lu) hd hd'
  have hC : ∀ {g : Pt m → Mat4}, ContDiffOn ℝ 2 g Ω → (∀ x ∈ Ω, (g x).det ≠ 0) →
      ContDiffOn ℝ 1 (fun x => (g x)⁻¹ a b) Ω := fun hg hd =>
    (contDiffOn_entry (contDiffOn_inv hg hd) a b).of_le (by norm_num)
  refine ⟨fun n => hC (hg n) (hd n), hC hg' hd', hi a b, fun e => ?_⟩
  refine LU.congr (LU.neg (LU.sum Finset.univ fun k _ => LU.sum Finset.univ fun l _ =>
    ((hi a k).mul ((he k l).dlu e)).mul (hi l b))) (fun n x hx => ?_) fun x hx => ?_
  · exact (pd_inv P (((hg n).contDiffAt (hΩ.mem_nhds hx)).differentiableAt two_ne_zero) (hd n x hx) e a b).2
  · exact (pd_inv P ((hg'.contDiffAt (hΩ.mem_nhds hx)).differentiableAt two_ne_zero) (hd' x hx) e a b).2

/-- The Christoffel symbols converge locally uniformly. -/
theorem C1Lim.christoffel (a b c : Fin 4) :
    LU Ω (fun n x => christoffel P (g n) x a b c) (fun x => christoffel P g' x a b c) := by
  have he := h.entry hΩ hg hg'
  have hi := h.inv hΩ hg hg' hd hd'
  unfold Flexibility.christoffel
  exact LU.const_mul _ (LU.sum Finset.univ fun d _ => (hi a d).lu.mul
    ((((he d c).dlu b).add ((he d b).dlu c)).sub ((he b c).dlu d)))

/-- The Ricci tensor: derivatives of the Christoffel symbols and products of Christoffel symbols. -/
theorem C1Lim.ricci (b c : Fin 4) : Wk P Ω (fun n x => ricci P (g n) x b c) (fun x => ricci P g' x b c) := by
  have hc := h.christoffel hΩ hg hg' hd hd'
  have hC : ∀ {g : Pt m → Mat4}, ContDiffOn ℝ 2 g Ω → (∀ x ∈ Ω, (g x).det ≠ 0) → ∀ a b c,
      ContDiffOn ℝ 1 (fun x => Flexibility.christoffel P g x a b c) Ω := fun {g} hg hd a b c => by
    have hp := fun e a b => pd_entry_C1 (P := P) hΩ hg e a b
    unfold Flexibility.christoffel
    exact contDiffOn_const.mul (ContDiffOn.sum fun d _ =>
      ((contDiffOn_entry (contDiffOn_inv hg hd) a d).of_le (by norm_num)).mul
        (((hp b d c).add (hp c d b)).sub (hp d b c)))
  have hpd : ∀ e a b c, Wk P Ω (fun n => pd P e fun x => Flexibility.christoffel P (g n) x a b c)
      (pd P e fun x => Flexibility.christoffel P g' x a b c) := fun e a b c =>
    Wk.pd hΩ (fun n => hC (hg n) (hd n) a b c) (hC hg' hd' a b c) (hc a b c) e
  unfold Flexibility.ricci
  exact ((Wk.sum hΩ _ fun a => hpd a a b c).sub hΩ (Wk.sum hΩ _ fun a => hpd c a b a)).add hΩ
    (Wk.of_lu hΩ (LU.sum Finset.univ fun a _ => LU.sum Finset.univ fun d _ =>
      ((hc a a d).mul (hc d b c)).sub ((hc a c d).mul (hc d b a))))

/-- **Convergence of the energy tensor.** If `g n → g'` in `C¹_loc`, then `T^{ab}[g n] → T^{ab}[g']` in the sense of
distributions. -/
theorem C1Lim.energy (a b : Fin 4) : Wk P Ω (fun n x => energy P (g n) x a b) (fun x => energy P g' x a b) := by
  have he := h.entry hΩ hg hg'
  have hi := h.inv hΩ hg hg' hd hd'
  have hr := h.ricci hΩ hg hg' hd hd'
  have hs : Wk P Ω (fun n x => scalarCurv P (g n) x) (fun x => scalarCurv P g' x) := by
    unfold scalarCurv
    exact Wk.sum hΩ _ fun a => Wk.sum hΩ _ fun b => (hr a b).mul_c1 hΩ (hi a b)
  have hl : ∀ a b, Wk P Ω (fun n x => einsteinLow P (g n) x a b) (fun x => einsteinLow P g' x a b) := fun a b => by
    refine ((hr a b).sub hΩ ((hs.const_mul hΩ (1 / 2)).mul_c1 hΩ (he a b))).congr (fun n x _ => ?_) fun x _ => ?_ <;>
    · unfold einsteinLow; ring
  refine Wk.congr (Wk.const_mul hΩ (8 * Real.pi)⁻¹ (Wk.sum hΩ Finset.univ fun c => Wk.sum hΩ Finset.univ fun d =>
    (hl c d).mul_c1 hΩ ((hi a c).mul hΩ (hi b d)))) (fun n x _ => rfl) fun x _ => rfl

/-- The trace `t = g_ab T^{ab}` converges in the sense of distributions. -/
theorem C1Lim.trT : Wk P Ω (fun n x => trT P (g n) x) (fun x => trT P g' x) := by
  have he := h.entry hΩ hg hg'
  have hT := h.energy hΩ hg hg' hd hd'
  unfold Flexibility.trT gtr
  exact Wk.sum hΩ _ fun a => Wk.sum hΩ _ fun b => (hT a b).mul_c1 hΩ (he a b)

end energy

/-! ## 4. Signs of limits -/

/-- A continuous function whose integrals against all test functions `≥ 0` are `≥ 0` is `≥ 0`. -/
theorem nonneg_of_test {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F : Pt m → ℝ} (hF : ContinuousOn F Ω)
    (h : ∀ φ, IsTest Ω φ → (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x, F x * φ x) : ∀ x ∈ Ω, 0 ≤ F x := by
  intro x₀ hx₀
  by_contra hneg
  rw [not_le] at hneg
  have hV : IsOpen (Ω ∩ F ⁻¹' Set.Iio 0) := hF.isOpen_inter_preimage hΩ isOpen_Iio
  obtain ⟨θ, h1, h2, h3, h4, V, -, h6, h7⟩ := exists_cutoff (isCompact_singleton (x := x₀)) hV
    (Set.singleton_subset_iff.2 ⟨hx₀, hneg⟩)
  have h8 : tsupport θ ⊆ Ω := h4.trans Set.inter_subset_left
  have h9 := h θ ⟨h1, h3, h8⟩ fun x => (h2 x).1
  have h10 : Continuous fun x => -F x * θ x := cont_mul hΩ hF.neg h1.continuous h8
  have h11 : 0 < ∫ x, -F x * θ x := by
    refine h10.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.mul_left h3) (fun x => ?_)
      (x := x₀) ?_
    · by_cases hx : x ∈ tsupport θ
      · have h12 : F x < 0 := (h4 hx).2
        exact mul_nonneg (neg_nonneg.2 h12.le) (h2 x).1
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · rw [h7 x₀ (h6 rfl), mul_one]; exact (neg_pos.2 hneg).ne'
  have h13 : ∫ x, -F x * θ x = -∫ x, F x * θ x := by
    rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  linarith

/-- Integrable on the compact subsets of `Ω`. -/
def LI (Ω : Set (Pt m)) (f : Pt m → ℝ) : Prop := ∀ S, IsCompact S → S ⊆ Ω → IntegrableOn f S volume

section LI
variable {Ω : Set (Pt m)} {f g : Pt m → ℝ}

theorem LI.of_cont (h : ContinuousOn f Ω) : LI Ω f := fun _ hS hSΩ => (h.mono hSΩ).integrableOn_compact hS

theorem LI.mul_cont {C : Pt m → ℝ} (hC : ContinuousOn C Ω) (h : LI Ω f) : LI Ω (fun x => C x * f x) :=
  fun S hS hSΩ => (h S hS hSΩ).continuousOn_mul (hC.mono hSΩ) hS

theorem LI.add (h : LI Ω f) (k : LI Ω g) : LI Ω (fun x => f x + g x) := fun S hS hSΩ => (h S hS hSΩ).add (k S hS hSΩ)

theorem LI.mono {U : Set (Pt m)} (h : LI Ω f) (hU : U ⊆ Ω) : LI U f := fun S hS hSΩ => h S hS (hSΩ.trans hU)

theorem LI.int_mul (h : LI Ω f) {ψ : Pt m → ℝ} (hψ : ContinuousOn ψ Ω) {S : Set (Pt m)} (hS : IsCompact S)
    (hSΩ : S ⊆ Ω) (h0 : ∀ x, x ∉ S → ψ x = 0) : Integrable fun x => f x * ψ x := by
  have h1 : IntegrableOn (fun x => f x * ψ x) S := by
    simpa only [mul_comm] using h.mul_cont hψ S hS hSΩ
  exact h1.integrable_of_forall_notMem_eq_zero fun x hx => by rw [h0 x hx, mul_zero]

theorem LI.int_test (h : LI Ω f) {ψ : Pt m → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ω) : Integrable fun x => f x * ψ x :=
  h.int_mul hψ.continuousOn hc hs fun _ hx => image_eq_zero_of_notMem_tsupport hx

/-- The integrals of `f` against two functions that differ by at most `δ` and vanish outside `S`. -/
theorem close_int {ψ χ : Pt m → ℝ} {S : Set (Pt m)} (hS : IsCompact S) (h1 : Integrable fun x => f x * ψ x)
    (h2 : Integrable fun x => f x * χ x) (hf : IntegrableOn f S) {δ : ℝ} (h3 : ∀ x ∈ S, |ψ x - χ x| ≤ δ)
    (h4 : ∀ x, x ∉ S → ψ x = χ x) : |(∫ x, f x * ψ x) - ∫ x, f x * χ x| ≤ δ * ∫ x in S, |f x| := by
  rw [← integral_sub h1 h2, ← integral_const_mul, ← integral_indicator hS.measurableSet, ← Real.norm_eq_abs]
  have h5 : IntegrableOn (fun x => δ * |f x|) S := Integrable.const_mul (Integrable.abs hf) δ
  refine norm_integral_le_of_norm_le ((integrable_indicator_iff hS.measurableSet).2 h5)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, ← mul_sub, Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h3 x hx) (abs_nonneg _)
  · rw [Set.indicator_of_notMem hx, h4 x hx, sub_self, norm_zero]

/-- A locally integrable function whose integrals against all test functions `≥ 0` are `≥ 0` is `≥ 0` almost
everywhere: mollify, and use Lebesgue's differentiation theorem. -/
theorem ae_nonneg_of_test (hΩ : IsOpen Ω) (hf : LI Ω f)
    (h : ∀ φ, IsTest Ω φ → (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x, f x * φ x) : ∀ᵐ x, x ∈ Ω → 0 ≤ f x := by
  obtain ⟨Ks, -, hKc, -, hKΩ, hex⟩ := exists_exhaustion hΩ
  let b : ℕ → ContDiffBump (0 : Pt m) := fun i => ⟨1 / (i + 1 : ℝ), 2 * (1 / (i + 1 : ℝ)), by positivity, by
    have : (0:ℝ) < 1 / (i + 1 : ℝ) := by positivity
    linarith⟩
  have hb : Tendsto (fun i => (b i).rOut) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rw [mul_zero] at this
    exact this
  have key : ∀ q, ∀ᵐ x, x ∈ Ks q → 0 ≤ f x := by
    intro q
    obtain ⟨θ, h1, h2, h3, h4, V, -, h6, h7⟩ := exists_cutoff (hKc q) hΩ (hKΩ q)
    have hint : Integrable fun x => f x * θ x := hf.int_test h1.continuous h3 h4
    have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := (volume : Measure (Pt m)))
      (φ := b) (K := 2) hb (Eventually.of_forall fun i => le_rfl) hint.locallyIntegrable
    filter_upwards [hae] with x hx hxK
    have h8 : 0 ≤ f x * θ x := by
      refine ge_of_tendsto' hx fun i => ?_
      rw [convolution_eq_swap]
      have h9 : IsTest Ω fun y => (b i).normed volume (x - y) * θ y := by
        refine ⟨((b i).contDiff_normed.comp (contDiff_const.sub contDiff_id)).mul h1, HasCompactSupport.mul_left h3, ?_⟩
        exact (tsupport_mul_subset_right).trans h4
      have h10 := h _ h9 fun y => mul_nonneg ((b i).nonneg_normed _) (h2 y).1
      refine h10.trans_eq (integral_congr_ae (Eventually.of_forall fun y => ?_))
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]; ring
    rwa [h7 x (h6 hxK), mul_one] at h8
  filter_upwards [ae_all_iff.2 key] with x hx hxΩ
  obtain ⟨q, hq⟩ := hex x hxΩ
  exact hx q (interior_subset hq)

end LI

/-- A continuous function that is `≥ 0` almost everywhere in the open set `Ω` is `≥ 0` in `Ω`. -/
theorem nonneg_of_ae {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F : Pt m → ℝ} (hF : ContinuousOn F Ω)
    (h : ∀ᵐ x, x ∈ Ω → 0 ≤ F x) : ∀ x ∈ Ω, 0 ≤ F x :=
  nonneg_of_test hΩ hF fun φ hφ h0 => integral_nonneg_of_ae (by
    filter_upwards [h] with x hx
    by_cases hx' : x ∈ tsupport φ
    · exact mul_nonneg (hx (hφ.2.2 hx')) (h0 x)
    · simp [image_eq_zero_of_notMem_tsupport hx'])

/-! ## 5. Theorem D(a): what is necessary without the current -/

section A3
variable {P} {Ω : Set (Pt m)}

theorem Wk.nonneg (hΩ : IsOpen Ω) {F : ℕ → Pt m → ℝ} {F' : Pt m → ℝ} (h : Wk P Ω F F')
    (h0 : ∀ n, ∀ x ∈ Ω, 0 ≤ F n x) : ∀ x ∈ Ω, 0 ≤ F' x :=
  nonneg_of_test hΩ h.cont' fun φ hφ h1 => ge_of_tendsto' (h.test hφ) fun n => integral_nonneg fun x => by
    by_cases hx : x ∈ tsupport φ
    · exact mul_nonneg (h0 n x (hφ.2.2 hx)) (h1 x)
    · simp [image_eq_zero_of_notMem_tsupport hx]

theorem Wk.quad (hΩ : IsOpen Ω) {A : ℕ → Pt m → Mat4} {A' : Pt m → Mat4}
    (h : ∀ a b, Wk P Ω (fun n x => A n x a b) (fun x => A' x a b)) (ξ : Vec4) :
    Wk P Ω (fun n x => ip (A n x) ξ ξ) (fun x => ip (A' x) ξ ξ) := by
  simp only [ip_eq_sum]
  refine Wk.sum hΩ _ fun a => Wk.sum hΩ _ fun b => ?_
  exact ((h a b).const_mul hΩ (ξ a * ξ b)).congr (fun _ _ _ => mul_comm _ _) fun _ _ => mul_comm _ _

theorem dyad_quad (v ξ : Vec4) : ip (dyad v) ξ ξ = (v ⬝ᵥ ξ) ^ 2 := by
  rw [ip_eq_sum, dotProduct, sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [dyad_apply]; ring

theorem ip_matSub (A B : Mat4) (ξ : Vec4) : ip (A - B) ξ ξ = ip A ξ ξ - ip B ξ ξ := by
  simp only [ip, Matrix.sub_mulVec, dotProduct_sub]

theorem ip_matAdd (A B : Mat4) (ξ : Vec4) : ip (A + B) ξ ξ = ip A ξ ξ + ip B ξ ξ := by
  simp only [ip, Matrix.add_mulVec, dotProduct_add]

theorem ip_matSmul (c : ℝ) (A : Mat4) (ξ : Vec4) : ip (c • A) ξ ξ = c * ip A ξ ξ := by
  simp only [ip, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem posSemidef_of_ip {A : Mat4} (hA : A.IsSymm) (h : ∀ ξ, 0 ≤ ip A ξ ξ) : A.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA)
    fun ξ => by simpa [ip] using h ξ

/-- The energy tensor of a `C²` Lorentzian metric is symmetric. -/
theorem energy_symm (hΩ : IsOpen Ω) {g : Pt m → Mat4} (hg : ContDiffOn ℝ 2 g Ω) (hl : ∀ x ∈ Ω, IsLorentzian (g x))
    {x : Pt m} (hx : x ∈ Ω) : (energy P g x).IsSymm :=
  energy_isSymm P (hg.contDiffAt (hΩ.mem_nhds hx))
    ((hΩ.mem_nhds hx : Ω ∈ 𝓝 x) |> fun h => Filter.mem_of_superset h fun y hy => (hl y hy).symm)
    (hl x hx).isUnit_det.ne_zero

/-- **Theorem D(a), affine laws.** Let `g_n ∈ C²(Ω)` be Lorentzian metrics whose energy tensor is that of a perfect fluid
with pressure `p = α t + β`, `t` its trace, and `w = ε + p ≥ 0`: `T^{ab}[g_n] = w_n u_n^a u_n^b + (α t_n + β) g_n^{ab}` at
every point of `Ω`, with *any* functions `w_n ≥ 0`, `u_n`. If `g_n → g` in `C¹_loc(Ω)` with a Lorentzian `g ∈ C²(Ω)`, then
`T - p(t) g⁻¹` is positive semidefinite at every point of `Ω`. If the `u_n` are causal (`g_n(u_n,u_n) ≤ 0`; for unit timelike
vectors this is `-1`), then also `-tr (T - p(t) g⁻¹) ≥ 0`. -/
theorem limit_affine (hΩ : IsOpen Ω) (α β : ℝ) {g : ℕ → Pt m → Mat4} {w : ℕ → Pt m → ℝ} {u : ℕ → Pt m → Vec4}
    {g' : Pt m → Mat4} (hg : ∀ n, ContDiffOn ℝ 2 (g n) Ω) (hl : ∀ n, ∀ x ∈ Ω, IsLorentzian (g n x))
    (hw : ∀ n, ∀ x ∈ Ω, 0 ≤ w n x)
    (hT : ∀ n, ∀ x ∈ Ω, energy P (g n) x = w n x • dyad (u n x) + (α * trT P (g n) x + β) • (g n x)⁻¹)
    (hg' : ContDiffOn ℝ 2 g' Ω) (hl' : ∀ x ∈ Ω, IsLorentzian (g' x)) (h : C1Lim P Ω g g') :
    (∀ x ∈ Ω, (energy P g' x - (α * trT P g' x + β) • (g' x)⁻¹).PosSemidef) ∧
    ((∀ n, ∀ x ∈ Ω, ip (g n x) (u n x) (u n x) ≤ 0) →
      ∀ x ∈ Ω, 0 ≤ -gtr (g' x) (energy P g' x - (α * trT P g' x + β) • (g' x)⁻¹)) := by
  have hd : ∀ n, ∀ x ∈ Ω, (g n x).det ≠ 0 := fun n x hx => (hl n x hx).isUnit_det.ne_zero
  have hd' : ∀ x ∈ Ω, (g' x).det ≠ 0 := fun x hx => (hl' x hx).isUnit_det.ne_zero
  have he := h.entry hΩ hg hg'
  have hi := h.inv hΩ hg hg' hd hd'
  have hE := h.energy hΩ hg hg' hd hd'
  have ht := h.trT hΩ hg hg' hd hd'
  have hp : Wk P Ω (fun n x => α * trT P (g n) x + β) (fun x => α * trT P g' x + β) :=
    (ht.const_mul hΩ α).add hΩ (Wk.of_lu hΩ (LU.const β))
  have hA : ∀ a b, Wk P Ω (fun n x => (energy P (g n) x - (α * trT P (g n) x + β) • (g n x)⁻¹) a b)
      (fun x => (energy P g' x - (α * trT P g' x + β) • (g' x)⁻¹) a b) := fun a b =>
    ((hE a b).sub hΩ (hp.mul_c1 hΩ (hi a b))).congr
      (fun n x _ => by rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_comm])
      fun x _ => by rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hS : ∀ n, ∀ x ∈ Ω, energy P (g n) x - (α * trT P (g n) x + β) • (g n x)⁻¹ = w n x • dyad (u n x) :=
    fun n x hx => by rw [sub_eq_iff_eq_add]; exact hT n x hx
  refine ⟨fun x hx => posSemidef_of_ip ?_ fun ξ => ?_, fun hu => ?_⟩
  · exact (energy_symm hΩ hg' hl' hx).sub ((inv_isSymm (hl' x hx).symm).smul _)
  · refine (Wk.quad hΩ hA ξ).nonneg hΩ (fun n x hx => ?_) x hx
    rw [hS n x hx, ip_matSmul, dyad_quad]
    exact mul_nonneg (hw n x hx) (sq_nonneg _)
  · have htr : Wk P Ω (fun n x => gtr (g n x) (energy P (g n) x - (α * trT P (g n) x + β) • (g n x)⁻¹))
        (fun x => gtr (g' x) (energy P g' x - (α * trT P g' x + β) • (g' x)⁻¹)) := by
      unfold gtr
      exact Wk.sum hΩ _ fun a => Wk.sum hΩ _ fun b => (hA a b).mul_c1 hΩ (he a b)
    refine fun x hx => (Wk.nonneg hΩ (htr.const_mul hΩ (-1)) (fun n x hx => ?_) x hx).trans_eq (neg_one_mul _)
    rw [hS n x hx, gtr_smul, gtr_dyad]
    nlinarith [mul_nonneg (hw n x hx) (neg_nonneg.2 (hu n x hx))]

/-- **Theorem D(a), dust.** Let `g_n ∈ C²(Ω)` be Lorentzian metrics that solve Einstein's equations for dust,
`T^{ab}[g_n] = ε_n u_n^a u_n^b` with any functions `ε_n ≥ 0`, `u_n`, and let `g_n → g` in `C¹_loc(Ω)`, `g ∈ C²(Ω)` Lorentzian.
Then `T[g](ξ,ξ) ≥ 0` for all covectors `ξ` at every point of `Ω`, and if the `u_n` are unit timelike vectors, then
`-tr T[g] ≥ 0`. -/
theorem limit_dust (hΩ : IsOpen Ω) {g : ℕ → Pt m → Mat4} {ε : ℕ → Pt m → ℝ} {u : ℕ → Pt m → Vec4}
    {g' : Pt m → Mat4} (hg : ∀ n, ContDiffOn ℝ 2 (g n) Ω) (hl : ∀ n, ∀ x ∈ Ω, IsLorentzian (g n x))
    (hε : ∀ n, ∀ x ∈ Ω, 0 ≤ ε n x) (hT : ∀ n, ∀ x ∈ Ω, ∀ a b, energy P (g n) x a b = ε n x * (u n x a * u n x b))
    (hg' : ContDiffOn ℝ 2 g' Ω) (hl' : ∀ x ∈ Ω, IsLorentzian (g' x)) (h : C1Lim P Ω g g') :
    (∀ x ∈ Ω, ∀ ξ : Vec4, 0 ≤ ∑ a, ∑ b, energy P g' x a b * (ξ a * ξ b)) ∧
    ((∀ n, ∀ x ∈ Ω, ip (g n x) (u n x) (u n x) = -1) → ∀ x ∈ Ω, 0 ≤ -trT P g' x) := by
  have h1 := limit_affine hΩ 0 0 hg hl hε (fun n x hx => by
    ext a b
    simp only [zero_mul, add_zero, zero_smul, Matrix.smul_apply, dyad_apply, smul_eq_mul]; exact hT n x hx a b) hg' hl' h
  simp only [zero_mul, add_zero, zero_smul, sub_zero] at h1
  refine ⟨fun x hx ξ => ?_, fun hu => h1.2 fun n x hx => by rw [hu n x hx]; norm_num⟩
  rw [← ip_eq_sum]
  simpa [ip] using (h1.1 x hx).dotProduct_mulVec_nonneg ξ

end A3

/-! ## 6. Weak convergence with bounds in `L¹_loc` -/

/-- `f n → F` in the sense of distributions on `Ω`, and `f n` is bounded in `L¹(S)` for large `n` for every compact
`S ⊆ Ω`. This is the vague convergence of the measures `f n dx`. -/
structure D0 (Ω : Set (Pt m)) (f : ℕ → Pt m → ℝ) (F : Pt m → ℝ) : Prop where
  li : ∀ n, LI Ω (f n)
  li' : LI Ω F
  bdd : ∀ S, IsCompact S → S ⊆ Ω → ∃ M, ∀ᶠ n in atTop, ∫ x in S, |f n x| ≤ M
  lim : ∀ φ, IsTest Ω φ → Tendsto (fun n => ∫ x, f n x * φ x) atTop (𝓝 (∫ x, F x * φ x))

section D0
variable {Ω : Set (Pt m)} {f k C : ℕ → Pt m → ℝ} {F K C' : Pt m → ℝ}

/-- The integrals converge for all continuous functions with compact support in `Ω`. -/
theorem D0.cts (hΩ : IsOpen Ω) (h : D0 Ω f F) {ψ : Pt m → ℝ} (h1 : Continuous ψ) (h2 : HasCompactSupport ψ)
    (h3 : tsupport ψ ⊆ Ω) : Tendsto (fun n => ∫ x, f n x * ψ x) atTop (𝓝 (∫ x, F x * ψ x)) := by
  obtain ⟨θ, t1, t2, t3, t4, V, -, t6, t7⟩ := exists_cutoff h2 hΩ h3
  obtain ⟨M, hM⟩ := h.bdd _ t3 t4
  set M' := ∫ x in tsupport θ, |F x| with hM'
  have hM'0 : 0 ≤ M' := integral_nonneg fun _ => abs_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  set B := |M| + M' + 1 with hB
  have hB0 : 0 < B := by positivity
  set δ := ε / (4 * B) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδB : δ * B = ε / 4 := by rw [hδ]; field_simp
  obtain ⟨χ, c1, c2⟩ := (h2.uniformContinuous_of_continuous h1).exists_contDiff_dist_le hδ0
  have hψθ : ∀ x, ψ x = ψ x * θ x := fun x => by
    by_cases hx : x ∈ tsupport ψ
    · rw [t7 x (t6 hx), mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hφ : IsTest Ω fun x => χ x * θ x :=
    ⟨c1.mul t1, HasCompactSupport.mul_left t3, tsupport_mul_subset_right.trans t4⟩
  have hcl : ∀ x ∈ tsupport θ, |ψ x - χ x * θ x| ≤ δ := fun x _ => by
    rw [hψθ x, ← sub_mul, abs_mul, abs_of_nonneg (t2 x).1]
    have h5 := (c2 x).le
    rw [dist_comm, Real.dist_eq] at h5
    calc |ψ x - χ x| * θ x ≤ δ * 1 := mul_le_mul h5 (t2 x).2 (t2 x).1 hδ0.le
      _ = δ := mul_one _
  have hof : ∀ x, x ∉ tsupport θ → ψ x = χ x * θ x := fun x hx => by
    rw [hψθ x, image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  have e : ∀ {f : Pt m → ℝ}, LI Ω f → |(∫ x, f x * ψ x) - ∫ x, f x * (χ x * θ x)| ≤ δ * ∫ x in tsupport θ, |f x| :=
    fun {f} hf => close_int t3 (hf.int_test h1 h2 h3) (hf.int_test hφ.1.continuous hφ.2.1 hφ.2.2) (hf _ t3 t4) hcl hof
  filter_upwards [hM, Metric.tendsto_nhds.1 (h.lim _ hφ) (ε / 4) (by positivity)] with n hn1 hn2
  rw [Real.dist_eq] at hn2 ⊢
  have e1 := (e (h.li n)).trans (mul_le_mul_of_nonneg_left (hn1.trans (le_abs_self M)) hδ0.le)
  have e2 := e h.li'
  rw [← hM'] at e2
  have e3 : δ * |M| + δ * M' ≤ ε / 4 := by
    rw [← hδB, ← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hδ0.le
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have a3 := abs_lt.1 hn2
  rw [abs_lt]
  constructor <;> nlinarith [mul_nonneg hδ0.le hM'0, mul_nonneg hδ0.le (abs_nonneg M)]

theorem int_abs_mono {S : Set (Pt m)} (hS : IsCompact S) {f k : Pt m → ℝ} (hf : IntegrableOn f S)
    (hk : IntegrableOn k S) (h : ∀ x ∈ S, |f x| ≤ k x) : ∫ x in S, |f x| ≤ ∫ x in S, k x :=
  setIntegral_mono_on (Integrable.abs hf) hk hS.measurableSet h

/-- Multiplication by locally uniformly convergent functions. -/
theorem D0.mul_lu (hΩ : IsOpen Ω) (h : D0 Ω f F) (hC : LU Ω C C') :
    D0 Ω (fun n x => C n x * f n x) (fun x => C' x * F x) := by
  refine ⟨fun n => (h.li n).mul_cont (hC.cont n), h.li'.mul_cont hC.cont', fun S hS hSΩ => ?_, fun φ hφ => ?_⟩
  · obtain ⟨M, hM⟩ := h.bdd S hS hSΩ
    obtain ⟨B, hB1, hB⟩ := exists_bound hS (hC.cont'.mono hSΩ)
    refine ⟨(B + 1) * M, ?_⟩
    filter_upwards [hM, Metric.tendstoUniformlyOn_iff.1 (hC.unif hΩ S hS hSΩ) 1 one_pos] with n hn1 hn2
    refine (int_abs_mono hS ((h.li n).mul_cont (hC.cont n) S hS hSΩ)
      (k := fun x => (B + 1) * |f n x|) ((Integrable.abs (h.li n S hS hSΩ)).const_mul _) fun x hx => ?_).trans ?_
    · have h1 := hn2 x hx
      rw [dist_comm, Real.dist_eq] at h1
      have h2 : |C n x| ≤ B + 1 := by
        have h3 := abs_add_le (C n x - C' x) (C' x)
        rw [sub_add_cancel] at h3
        linarith [hB x hx]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hn1 (by linarith)
  · set S := tsupport φ with hSdef
    have hS : IsCompact S := hφ.2.1
    have hcφ : Continuous φ := hφ.1.continuous
    obtain ⟨M, hM⟩ := h.bdd S hS hφ.2.2
    obtain ⟨B, hB1, hB⟩ := exists_bound hS hcφ.continuousOn
    have c1 : Continuous fun x => C' x * φ x := cont_mul hΩ hC.cont' hcφ hφ.2.2
    have h0 : ∀ x, x ∉ S → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
    have c2 := h.cts hΩ c1 hφ.2.1.mul_left (tsupport_mul_subset_right.trans hφ.2.2)
    have c3 : ∫ x, C' x * F x * φ x = ∫ x, F x * (C' x * φ x) :=
      integral_congr_ae (Eventually.of_forall fun x => by simp only []; ring)
    have c4 : ∀ n, ∫ x, C n x * f n x * φ x = ∫ x, f n x * (C n x * φ x) := fun n =>
      integral_congr_ae (Eventually.of_forall fun x => by simp only []; ring)
    simp only [c3, c4]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < ε / (2 * (B * (|M| + 1))) := by positivity
    filter_upwards [hM, Metric.tendstoUniformlyOn_iff.1 (hC.unif hΩ S hS hφ.2.2) _ hδ,
      Metric.tendsto_nhds.1 c2 (ε / 2) (by positivity)] with n hn1 hn2 hn3
    have e1 := close_int (f := f n) (ψ := fun x => C n x * φ x) (χ := fun x => C' x * φ x) hS
      ((h.li n).int_mul ((hC.cont n).mul hcφ.continuousOn) hS hφ.2.2 fun x hx => by rw [h0 x hx, mul_zero])
      ((h.li n).int_mul (hC.cont'.mul hcφ.continuousOn) hS hφ.2.2 fun x hx => by rw [h0 x hx, mul_zero])
      (h.li n S hS hφ.2.2) (δ := ε / (2 * (B * (|M| + 1))) * B) (fun x hx => by
        have h1 := (hn2 x hx).le
        rw [dist_comm, Real.dist_eq] at h1
        rw [← sub_mul, abs_mul]
        exact mul_le_mul h1 (hB x hx) (abs_nonneg _) hδ.le)
      (fun x hx => by rw [h0 x hx, mul_zero, mul_zero])
    have e2 : ε / (2 * (B * (|M| + 1))) * B * ∫ x in S, |f n x| ≤ ε / 2 := by
      have h5 : ε / (2 * (B * (|M| + 1))) * B * (|M| + 1) = ε / 2 := by field_simp
      rw [← h5]
      exact mul_le_mul_of_nonneg_left (hn1.trans ((le_abs_self M).trans (by linarith))) (by positivity)
    rw [Real.dist_eq] at hn3 ⊢
    have a1 := abs_le.1 (e1.trans e2)
    have a2 := abs_lt.1 hn3
    rw [abs_lt]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

theorem D0.congr (h : D0 Ω f F) (h1 : ∀ n, ∀ x ∈ Ω, k n x = f n x) (h2 : ∀ x ∈ Ω, K x = F x) : D0 Ω k K := by
  have e : ∀ {A B : Pt m → ℝ}, (∀ x ∈ Ω, A x = B x) → ∀ {φ : Pt m → ℝ}, IsTest Ω φ → ∫ x, A x * φ x = ∫ x, B x * φ x :=
    fun {A B} hAB {φ} hφ => integral_congr_ae (Eventually.of_forall fun x => by
      by_cases hx : x ∈ tsupport φ
      · simp only [hAB x (hφ.2.2 hx)]
      · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero])
  refine ⟨fun n S hS hSΩ => (h.li n S hS hSΩ).congr_fun (fun x hx => (h1 n x (hSΩ hx)).symm) hS.measurableSet,
    fun S hS hSΩ => (h.li' S hS hSΩ).congr_fun (fun x hx => (h2 x (hSΩ hx)).symm) hS.measurableSet,
    fun S hS hSΩ => ?_, fun φ hφ => ?_⟩
  · obtain ⟨M, hM⟩ := h.bdd S hS hSΩ
    refine ⟨M, hM.mono fun n hn => ?_⟩
    have h5 : ∫ x in S, |k n x| = ∫ x in S, |f n x| :=
      setIntegral_congr_fun hS.measurableSet fun x hx => by simp only [h1 n x (hSΩ hx)]
    rwa [h5]
  · simp only [e (h1 _) hφ, e h2 hφ]; exact h.lim φ hφ

theorem D0.one : D0 Ω (fun _ _ => 1) (fun _ => 1) :=
  ⟨fun _ => LI.of_cont continuousOn_const, LI.of_cont continuousOn_const,
    fun S _ _ => ⟨∫ _ in S, |(1:ℝ)|, Eventually.of_forall fun _ => le_rfl⟩, fun _ _ => tendsto_const_nhds⟩

theorem D0.of_lu (hΩ : IsOpen Ω) (hC : LU Ω C C') : D0 Ω C C' :=
  (D0.one.mul_lu hΩ hC).congr (fun _ _ _ => (mul_one _).symm) fun _ _ => (mul_one _).symm

theorem D0.add (h : D0 Ω f F) (h' : D0 Ω k K) : D0 Ω (fun n x => f n x + k n x) (fun x => F x + K x) := by
  refine ⟨fun n => (h.li n).add (h'.li n), h.li'.add h'.li', fun S hS hSΩ => ?_, fun φ hφ => ?_⟩
  · obtain ⟨M, hM⟩ := h.bdd S hS hSΩ
    obtain ⟨M', hM'⟩ := h'.bdd S hS hSΩ
    refine ⟨M + M', ?_⟩
    filter_upwards [hM, hM'] with n h1 h2
    refine (int_abs_mono hS (((h.li n).add (h'.li n)) S hS hSΩ) (k := fun x => |f n x| + |k n x|)
      ((Integrable.abs (h.li n S hS hSΩ)).add (Integrable.abs (h'.li n S hS hSΩ))) fun x _ => abs_add_le _ _).trans ?_
    rw [integral_add (Integrable.abs (h.li n S hS hSΩ)) (Integrable.abs (h'.li n S hS hSΩ))]
    linarith
  · have e : ∀ {A B : Pt m → ℝ}, LI Ω A → LI Ω B →
        ∫ x, (A x + B x) * φ x = (∫ x, A x * φ x) + ∫ x, B x * φ x := fun {A B} hA hB => by
      rw [← integral_add (hA.int_test hφ.1.continuous hφ.2.1 hφ.2.2) (hB.int_test hφ.1.continuous hφ.2.1 hφ.2.2)]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only []; ring)
    simp only [e (h.li _) (h'.li _), e h.li' h'.li']
    exact (h.lim φ hφ).add (h'.lim φ hφ)

theorem D0.const_mul (hΩ : IsOpen Ω) (c : ℝ) (h : D0 Ω f F) : D0 Ω (fun n x => c * f n x) (fun x => c * F x) :=
  h.mul_lu hΩ (LU.const c)

theorem D0.sum (hΩ : IsOpen Ω) {ι : Type} (s : Finset ι) {f : ι → ℕ → Pt m → ℝ} {F : ι → Pt m → ℝ}
    (h : ∀ i, D0 Ω (f i) (F i)) : D0 Ω (fun n x => ∑ i ∈ s, f i n x) (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D0.of_lu hΩ (LU.const (Ω := Ω) 0)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-- Domination: `|f n| ≤ h n` with convergent `h n` gives the bounds. -/
theorem D0.of_dom (h : D0 Ω k K) (h1 : ∀ n, LI Ω (f n)) (h2 : LI Ω F) (h3 : ∀ n, ∀ x ∈ Ω, |f n x| ≤ k n x)
    (h4 : ∀ φ, IsTest Ω φ → Tendsto (fun n => ∫ x, f n x * φ x) atTop (𝓝 (∫ x, F x * φ x))) : D0 Ω f F := by
  refine ⟨h1, h2, fun S hS hSΩ => ?_, h4⟩
  obtain ⟨M, hM⟩ := h.bdd S hS hSΩ
  refine ⟨M, hM.mono fun n hn => ?_⟩
  refine (int_abs_mono hS (h1 n S hS hSΩ) (Integrable.abs (h.li n S hS hSΩ)) fun x hx => ?_).trans hn
  exact (h3 n x (hSΩ hx)).trans (le_abs_self _)

/-- For functions `≥ 0` the bounds follow from the convergence. -/
theorem Wk.d0 {P : Fin 4 → Pt m} (hΩ : IsOpen Ω) (h : Wk P Ω f F) (h0 : ∀ n, ∀ x ∈ Ω, 0 ≤ f n x) : D0 Ω f F := by
  refine ⟨fun n => LI.of_cont (h.cont n), LI.of_cont h.cont', fun S hS hSΩ => ?_, fun φ hφ => h.test hφ⟩
  obtain ⟨θ, t1, t2, t3, t4, V, -, t6, t7⟩ := exists_cutoff hS hΩ hSΩ
  refine ⟨(∫ x, F x * θ x) + 1, ?_⟩
  filter_upwards [(h.test ⟨t1, t3, t4⟩).eventually (gt_mem_nhds (lt_add_one _))] with n hn
  refine le_trans ?_ hn.le
  have hint := int_mul hΩ (h.cont n) t1.continuous t3 t4
  have h5 : ∫ x in S, |f n x| = ∫ x in S, f n x * θ x := setIntegral_congr_fun hS.measurableSet fun x hx => by
    simp only [abs_of_nonneg (h0 n x (hSΩ hx)), t7 x (t6 hx), mul_one]
  rw [h5]
  refine setIntegral_le_integral hint (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport θ
  · exact mul_nonneg (h0 n x (t4 hx)) (t2 x).1
  · simp [image_eq_zero_of_notMem_tsupport hx]

theorem D0.mono {U : Set (Pt m)} (h : D0 Ω f F) (hU : U ⊆ Ω) : D0 U f F :=
  ⟨fun n => (h.li n).mono hU, h.li'.mono hU, fun S hS hSU => h.bdd S hS (hSU.trans hU),
    fun φ hφ => h.lim φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hU⟩⟩

theorem D0.subseq (h : D0 Ω f F) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) : D0 Ω (fun n => f (s n)) F :=
  ⟨fun _ => h.li _, h.li', fun S hS hSΩ => (h.bdd S hS hSΩ).imp fun _ hM => hs.eventually hM,
    fun φ hφ => (h.lim φ hφ).comp hs⟩

/-- If `f n ≥ 0` on every compact set for large `n`, then the limit is `≥ 0` almost everywhere. -/
theorem D0.ae_nonneg (hΩ : IsOpen Ω) (h : D0 Ω f F)
    (h0 : ∀ S, IsCompact S → S ⊆ Ω → ∀ᶠ n in atTop, ∀ x ∈ S, 0 ≤ f n x) : ∀ᵐ x, x ∈ Ω → 0 ≤ F x := by
  refine ae_nonneg_of_test hΩ h.li' fun φ hφ h1 => ge_of_tendsto (h.lim φ hφ) ?_
  filter_upwards [h0 _ hφ.2.1 hφ.2.2] with n hn
  refine integral_nonneg fun x => ?_
  by_cases hx : x ∈ tsupport φ
  · exact mul_nonneg (hn x hx) (h1 x)
  · simp [image_eq_zero_of_notMem_tsupport hx]

end D0

/-! ## 7. The current -/

section algebra
variable {ι : Type*} [Fintype ι]

/-- The reversed Cauchy-Schwarz inequality: `g(u,u) g(v,v) ≤ g(u,v)²` for timelike `u` and any `v`. -/
theorem rev_cs {g : Matrix ι ι ℝ} (hg : IsLorentzian g) {u : ι → ℝ} (hu : ip g u u < 0) (v : ι → ℝ) :
    ip g u u * ip g v v ≤ ip g u v ^ 2 := by
  have hc := ip_comm hg.symm
  set w := ip g u u • v - ip g u v • u with hw
  have h1 : ip g u w = 0 := by rw [hw, ip_sub_right, ip_smul_right, ip_smul_right]; ring
  have h2 : 0 ≤ ip g w w := by
    by_cases h : w = 0
    · rw [h]; simp
    · exact (hg.pos_of_orthogonal hu h1 h).le
  have h3 : ip g w w = ip g u u * (ip g u u * ip g v v - ip g u v ^ 2) := by
    rw [hw]; simp only [ip_sub_right, ip_smul_right, ip_sub_left, ip_smul_left, hc v u]; ring
  rw [h3] at h2
  nlinarith [nonpos_of_mul_nonneg_right h2 hu]

/-- Two timelike vectors `u, v` in the cone of the timelike vector `θ` (`g(u,θ) < 0`, `g(v,θ) < 0`) satisfy `g(u,v) < 0`. -/
theorem same_cone {g : Matrix ι ι ℝ} (hg : IsLorentzian g) {u v θ : ι → ℝ} (hu : ip g u u < 0) (hv : ip g v v < 0)
    (hθ : ip g θ θ < 0) (h1 : ip g u θ < 0) (h2 : ip g v θ < 0) : ip g u v < 0 := by
  have hc := ip_comm hg.symm
  by_contra hcon
  rw [not_lt] at hcon
  set w := ip g v θ • u - ip g u θ • v with hw
  have h3 : ip g θ w = 0 := by rw [hw, ip_sub_right, ip_smul_right, ip_smul_right, hc θ u, hc θ v]; ring
  have h4 : 0 ≤ ip g w w := by
    by_cases h : w = 0
    · rw [h]; simp
    · exact (hg.pos_of_orthogonal hθ h3 h).le
  have h5 : ip g w w = ip g v θ ^ 2 * ip g u u - 2 * (ip g v θ * ip g u θ) * ip g u v + ip g u θ ^ 2 * ip g v v := by
    rw [hw]; simp only [ip_sub_right, ip_smul_right, ip_sub_left, ip_smul_left, hc v u]; ring
  have h6 : 0 < ip g v θ ^ 2 := sq_pos_iff.2 h2.ne
  have h7 : 0 ≤ ip g u θ ^ 2 * -ip g v v := mul_nonneg (sq_nonneg _) (neg_nonneg.2 hv.le)
  have h8 : 0 < ip g v θ ^ 2 * -ip g u u := mul_pos h6 (neg_pos.2 hu)
  have h9 : 0 ≤ (ip g v θ * ip g u θ) * ip g u v := mul_nonneg (mul_pos_of_neg_of_neg h2 h1).le hcon
  linarith

end algebra

section pairs
variable {P} {Ω : Set (Pt m)}

/-- From `w (u(ξ) - c)² ≥ 0`: the inequality for the stress in the limit, for one covector `ξ` and one number `c`. -/
theorem stress_ae (hΩ : IsOpen Ω) {w N q : ℕ → Pt m → ℝ} {w' q' S' : Pt m → ℝ} {u : ℕ → Pt m → Vec4}
    {J' : Pt m → Vec4} (ξ : Vec4) (hw : D0 Ω w w') (hq : LU Ω q q') (hwq : ∀ n, ∀ x ∈ Ω, w n x = q n x * N n x)
    (h0 : ∀ n, ∀ x ∈ Ω, 0 ≤ w n x) (hS : D0 Ω (fun n x => w n x * (u n x ⬝ᵥ ξ) ^ 2) S')
    (hJ : ∀ a, D0 Ω (fun n x => N n x * u n x a) (fun x => J' x a)) (c : ℝ) :
    ∀ᵐ x, x ∈ Ω → 0 ≤ S' x - 2 * c * (q' x * (J' x ⬝ᵥ ξ)) + c ^ 2 * w' x := by
  have h1 : D0 Ω (fun n x => ∑ a, ξ a * (N n x * u n x a)) (fun x => ∑ a, ξ a * J' x a) :=
    D0.sum hΩ _ fun a => (hJ a).const_mul hΩ (ξ a)
  have h2 := (hS.add ((h1.mul_lu hΩ hq).const_mul hΩ (-(2 * c)))).add (hw.const_mul hΩ (c ^ 2))
  refine (h2.congr (K := fun x => S' x - 2 * c * (q' x * (J' x ⬝ᵥ ξ)) + c ^ 2 * w' x)
    (k := fun n x => w n x * (u n x ⬝ᵥ ξ - c) ^ 2) (fun n x hx => ?_) fun x _ => ?_).ae_nonneg hΩ
    fun S _ hSΩ => Eventually.of_forall fun n x hx => mul_nonneg (h0 n x (hSΩ hx)) (sq_nonneg _)
  · have h3 : ∑ a, ξ a * (N n x * u n x a) = N n x * (u n x ⬝ᵥ ξ) := by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [h3]
    have h4 := hwq n x hx
    linear_combination (2 * c * (u n x ⬝ᵥ ξ)) * (-h4)
  · have h3 : ∑ a, ξ a * J' x a = J' x ⬝ᵥ ξ := by
      rw [dotProduct]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [h3]; ring

/-- `x ↦ g(x)(u(x), v(x))` is continuous. -/
theorem cont_ip {g : Pt m → Mat4} {u v : Pt m → Vec4} (hg : ∀ a b, ContinuousOn (fun x => g x a b) Ω)
    (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω) : ContinuousOn (fun x => ip (g x) (u x) (v x)) Ω :=
  (contDiffOn_ip (contDiffOn_mat.2 fun a b => contDiffOn_zero.2 (hg a b)) (contDiffOn_zero.2 hu)
    (contDiffOn_zero.2 hv)).continuousOn

theorem LU.ip {g : ℕ → Pt m → Mat4} {g' : Pt m → Mat4} (h : ∀ a b, LU Ω (fun n x => g n x a b) (fun x => g' x a b))
    {u v : Pt m → Vec4} (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω) :
    LU Ω (fun n x => ip (g n x) (u x) (v x)) (fun x => ip (g' x) (u x) (v x)) := by
  simp only [ip_eq_sum]
  exact LU.sum _ fun a _ => LU.sum _ fun b _ => (h a b).mul (LU.fixed ((continuousOn_pi.1 hu a).mul (continuousOn_pi.1 hv b)))

/-- `g_n(N_n u_n, v) → g(J, v)` weakly. -/
theorem D0.ip (hΩ : IsOpen Ω) {g : ℕ → Pt m → Mat4} {g' : Pt m → Mat4}
    (h : ∀ a b, LU Ω (fun n x => g n x a b) (fun x => g' x a b)) {N : ℕ → Pt m → ℝ} {u : ℕ → Pt m → Vec4}
    {J' v : Pt m → Vec4} (hJ : ∀ a, D0 Ω (fun n x => N n x * u n x a) (fun x => J' x a)) (hv : ContinuousOn v Ω) :
    D0 Ω (fun n x => N n x * ip (g n x) (u n x) (v x)) (fun x => ip (g' x) (J' x) (v x)) := by
  have h1 : D0 Ω (fun n x => ∑ a, ∑ b, (g n x a b * v x b) * (N n x * u n x a))
      (fun x => ∑ a, ∑ b, (g' x a b * v x b) * J' x a) :=
    D0.sum hΩ _ fun a => D0.sum hΩ _ fun b => (hJ a).mul_lu hΩ ((h a b).mul (LU.fixed (continuousOn_pi.1 hv b)))
  refine h1.congr (fun n x _ => ?_) fun x _ => ?_
  · rw [ip_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  · rw [ip_eq_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **The flow condition in the limit.** Let `N_n u_n → J` weakly with continuous unit timelike `u_n`, `N_n → N` weakly,
`N_n ≥ 0`, and `J` continuous and timelike. Then `|J| ≥ N`. The `u_n` may point to the future or to the past: near a point
the sign of `g_n(u_n, J)` is constant for large `n`, since `J` is timelike for `g_n` there. -/
theorem flow_pair (hΩ : IsOpen Ω) {g : ℕ → Pt m → Mat4} {g' : Pt m → Mat4}
    (h : ∀ a b, LU Ω (fun n x => g n x a b) (fun x => g' x a b)) (hl : ∀ n, ∀ x ∈ Ω, IsLorentzian (g n x))
    {N : ℕ → Pt m → ℝ} {N' : Pt m → ℝ} {u : ℕ → Pt m → Vec4} {J' : Pt m → Vec4} (hu : ∀ n, ContinuousOn (u n) Ω)
    (hu1 : ∀ n, ∀ x ∈ Ω, ip (g n x) (u n x) (u n x) = -1) (hN0 : ∀ n, ∀ x ∈ Ω, 0 ≤ N n x) (hN : D0 Ω N N')
    (hN' : ContinuousOn N' Ω) (hJ : ∀ a, D0 Ω (fun n x => N n x * u n x a) (fun x => J' x a))
    (hJ' : ContinuousOn J' Ω) (hJt : ∀ x ∈ Ω, ip (g' x) (J' x) (J' x) < 0) :
    ∀ x ∈ Ω, N' x ≤ tlen (g' x) (J' x) := by
  intro x₀ hx₀
  obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hx₀)
  have hBc : IsCompact (Metric.closedBall x₀ r) := isCompact_closedBall x₀ r
  have hUΩ : Metric.ball x₀ r ⊆ Ω := Metric.ball_subset_closedBall.trans hrΩ
  have h1 := LU.ip h hJ' hJ'
  -- `|J|` for the metrics `g n`
  have h2 : LU Ω (fun n x => √(-ip (g n x) (J' x) (J' x))) (fun x => √(-ip (g' x) (J' x) (J' x))) :=
    h1.neg.comp_cont Real.continuous_sqrt
  have h3 := (hN.mul_lu hΩ h2).mono hUΩ
  have h4 := (D0.ip hΩ h hJ hJ').mono hUΩ
  have hcF : ContinuousOn (fun x => -ip (g' x) (J' x) (J' x) - √(-ip (g' x) (J' x) (J' x)) * N' x)
      (Metric.ball x₀ r) := (h1.cont'.neg.sub (h2.cont'.mul hN')).mono hUΩ
  have key : 0 ≤ -ip (g' x₀) (J' x₀) (J' x₀) - √(-ip (g' x₀) (J' x₀) (J' x₀)) * N' x₀ := by
    refine nonneg_of_test Metric.isOpen_ball hcF (fun φ hφ h0 => ?_) x₀ (Metric.mem_ball_self hr)
    have hev : ∀ᶠ n in atTop, ∫ x, √(-ip (g n x) (J' x) (J' x)) * N n x * φ x
        ≤ |∫ x, N n x * ip (g n x) (u n x) (J' x) * φ x| := by
      filter_upwards [h1.eventually_neg hΩ hBc hrΩ fun x hx => hJt x (hrΩ hx)] with n hn
      -- the sign of `g_n(u_n, J)` is constant on the ball
      have hcs : ∀ x ∈ Metric.closedBall x₀ r, -ip (g n x) (J' x) (J' x) ≤ ip (g n x) (u n x) (J' x) ^ 2 := fun x hx => by
        have h5 := rev_cs (hl n x (hrΩ hx)) (u := u n x) (by rw [hu1 n x (hrΩ hx)]; norm_num) (J' x)
        rw [hu1 n x (hrΩ hx)] at h5; linarith
      have hf : ContinuousOn (fun x => ip (g n x) (u n x) (J' x)) (Metric.closedBall x₀ r) :=
        (cont_ip (fun a b => (h a b).cont n) (hu n) hJ').mono hrΩ
      have hpos : ∀ x ∈ Metric.closedBall x₀ r, 0 < ip (g n x) (u n x) (J' x) ^ 2 := fun x hx =>
        (neg_pos.2 (hn x hx)).trans_le (hcs x hx)
      have hsign : ∃ s : ℝ, |s| = 1 ∧ ∀ x ∈ Metric.closedBall x₀ r,
          s * ip (g n x) (u n x) (J' x) = |ip (g n x) (u n x) (J' x)| := by
        have h6 := (convex_closedBall x₀ r).isPreconnected.eq_or_eq_neg_of_sq_eq hf hf.abs
          (fun x _ => by simp only [Pi.pow_apply, sq_abs]) fun {x} hx h7 => by
            have h8 := hpos x hx
            rw [abs_eq_zero] at h7
            rw [h7] at h8; norm_num at h8
        rcases h6 with h6 | h6
        · exact ⟨1, abs_one, fun x hx => by rw [one_mul]; exact h6 hx⟩
        · refine ⟨-1, by rw [abs_neg, abs_one], fun x hx => ?_⟩
          have h7 := h6 hx
          simp only [Pi.neg_apply] at h7
          linarith
      obtain ⟨s, hs1, hs⟩ := hsign
      have i1 := (h3.li n).int_test hφ.1.continuous hφ.2.1 hφ.2.2
      have i2 := (h4.li n).int_test hφ.1.continuous hφ.2.1 hφ.2.2
      calc ∫ x, √(-ip (g n x) (J' x) (J' x)) * N n x * φ x
          ≤ ∫ x, s * (N n x * ip (g n x) (u n x) (J' x) * φ x) := by
            refine integral_mono i1 (i2.const_mul s) fun x => ?_
            by_cases hx : x ∈ tsupport φ
            · have hx' := Metric.ball_subset_closedBall (hφ.2.2 hx)
              have h5 : √(-ip (g n x) (J' x) (J' x)) ≤ |ip (g n x) (u n x) (J' x)| :=
                Real.sqrt_le_iff.2 ⟨abs_nonneg _, by rw [sq_abs]; exact hcs x hx'⟩
              have h6 : s * (N n x * ip (g n x) (u n x) (J' x) * φ x)
                  = |ip (g n x) (u n x) (J' x)| * N n x * φ x := by rw [← hs x hx']; ring
              show _ ≤ s * (N n x * ip (g n x) (u n x) (J' x) * φ x)
              rw [h6]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 (hN0 n x (hrΩ hx'))) (h0 x)
            · simp [image_eq_zero_of_notMem_tsupport hx]
        _ = s * ∫ x, N n x * ip (g n x) (u n x) (J' x) * φ x := integral_const_mul _ _
        _ ≤ |s * ∫ x, N n x * ip (g n x) (u n x) (J' x) * φ x| := le_abs_self _
        _ = |∫ x, N n x * ip (g n x) (u n x) (J' x) * φ x| := by rw [abs_mul, hs1, one_mul]
    have h5 := le_of_tendsto_of_tendsto (h3.lim φ hφ) (h4.lim φ hφ).abs hev
    have h6 : ∫ x, ip (g' x) (J' x) (J' x) * φ x ≤ 0 := integral_nonpos fun x => by
      by_cases hx : x ∈ tsupport φ
      · exact mul_nonpos_of_nonpos_of_nonneg (hJt x (hUΩ (hφ.2.2 hx))).le (h0 x)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [abs_of_nonpos h6] at h5
    have i1 := h3.li'.int_test hφ.1.continuous hφ.2.1 hφ.2.2
    have i2 := h4.li'.int_test hφ.1.continuous hφ.2.1 hφ.2.2
    have h7 : ∫ x, (-ip (g' x) (J' x) (J' x) - √(-ip (g' x) (J' x) (J' x)) * N' x) * φ x
        = (-∫ x, ip (g' x) (J' x) (J' x) * φ x) - ∫ x, √(-ip (g' x) (J' x) (J' x)) * N' x * φ x := by
      have i3 : Integrable fun x => -(ip (g' x) (J' x) (J' x) * φ x) := i2.neg
      rw [← integral_neg, ← integral_sub i3 i1]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only []; ring)
    rw [h7]; linarith
  have h8 : 0 < tlen (g' x₀) (J' x₀) := tlen_pos (hJt x₀ hx₀)
  have h9 : tlen (g' x₀) (J' x₀) ^ 2 = -ip (g' x₀) (J' x₀) (J' x₀) := tlen_sq (hJt x₀ hx₀)
  rw [← h9] at key
  rw [Real.sqrt_sq h8.le] at key
  nlinarith

end pairs

/-! ## 8. Exact solutions, limits, non-strict subsolutions -/

/-- **Exact solution for the law `L`:** `(g, u)` has the properties 1 and 2 of Theorem A, without the continuity of `u`:
`g ∈ C²(Ω)` is Lorentzian, `g(u,u) = -1`, `t = tr T[g] ∈ I`, Einstein's equations
`G^{ab}[g] = 8π [(ε(t)+p(t)) u^a u^b + p(t) g^{ab}]` hold at every point of `Ω`, and `∇_a (n(t) u^a) = 0` in the sense of
distributions. (`conserved` has this meaning for measurable `u`; wherever it matters, `u` is assumed measurable or continuous.) -/
structure IsFluid (L : Law) (Ω : Set (Pt m)) (g : Pt m → Mat4) (u : Pt m → Vec4) : Prop where
  metric_C2 : ContDiffOn ℝ 2 g Ω
  lorentz : ∀ x ∈ Ω, IsLorentzian (g x)
  unit : ∀ x ∈ Ω, ip (g x) (u x) (u x) = -1
  trace_mem : ∀ x ∈ Ω, trT P g x ∈ L.I
  einstein_eq : ∀ x ∈ Ω, ∀ a b, einstein P g x a b
    = 8 * Real.pi * ((L.ε (trT P g x) + L.p (trT P g x)) * (u x a * u x b) + L.p (trT P g x) * (g x)⁻¹ a b)
  conserved : ∀ φ, IsTest Ω φ → ∫ x, ∑ a, dens g (current P L g u) x a * pd P a φ x = 0

/-- **Limit of exact solutions.** There are exact solutions `(g_n, u_n)` for the law `L` with continuous velocities `u_n` such
that `g_n → g` in `C¹_loc(Ω)` and the particle currents `n(t_n) u_n` converge to `J` in the sense of distributions.
Nothing is assumed on the traces `t_n`. -/
def IsLimit (L : Law) (Ω : Set (Pt m)) (g : Pt m → Mat4) (J : Pt m → Vec4) : Prop :=
  ∃ (gs : ℕ → Pt m → Mat4) (us : ℕ → Pt m → Vec4), (∀ n, IsFluid P L Ω (gs n) (us n) ∧ ContinuousOn (us n) Ω) ∧
    C1Lim P Ω gs g ∧
    ∀ φ, IsTest Ω φ → ∀ a, Tendsto (fun n => ∫ x, current P L (gs n) (us n) x a * φ x) atTop (𝓝 (∫ x, J x a * φ x))

/-- **Limit of exact solutions with convergent traces:** as `IsLimit`, and `t_n → t` locally uniformly. -/
def IsLimitT (L : Law) (Ω : Set (Pt m)) (g : Pt m → Mat4) (J : Pt m → Vec4) : Prop :=
  ∃ (gs : ℕ → Pt m → Mat4) (us : ℕ → Pt m → Vec4), (∀ n, IsFluid P L Ω (gs n) (us n) ∧ ContinuousOn (us n) Ω) ∧
    C1Lim P Ω gs g ∧ TendstoLocallyUniformlyOn (fun n => trT P (gs n)) (trT P g) atTop Ω ∧
    ∀ φ, IsTest Ω φ → ∀ a, Tendsto (fun n => ∫ x, current P L (gs n) (us n) x a * φ x) atTop (𝓝 (∫ x, J x a * φ x))

theorem IsLimitT.isLimit {P : Fin 4 → Pt m} {L : Law} {Ω : Set (Pt m)} {g : Pt m → Mat4} {J : Pt m → Vec4}
    (h : IsLimitT P L Ω g J) : IsLimit P L Ω g J := by
  obtain ⟨gs, us, h1, h2, -, h4⟩ := h
  exact ⟨gs, us, h1, h2, h4⟩

/-- `(g, J)` is a **non-strict subsolution** on `Ω` for the law `L`: the definition `StrictSub` with `≥` in place of `>` in
the two inequalities (2.3): `A = T - p(t) g⁻¹ - κ(t) J J` is positive semidefinite and `|J| ≥ n(t)`. -/
structure NonstrictSub (L : Law) (Ω : Set (Pt m)) (g : Pt m → Mat4) (J : Pt m → Vec4) : Prop where
  smooth_g : ContDiffOn ℝ ∞ g Ω
  smooth_J : ContDiffOn ℝ ∞ J Ω
  lorentz : ∀ x ∈ Ω, IsLorentzian (g x)
  conserved : ∀ x ∈ Ω, divDens P g J x = 0
  timelike : ∀ x ∈ Ω, ip (g x) (J x) (J x) < 0
  mem : ∀ x ∈ Ω, trT P g x ∈ L.I
  posSemidef : ∀ x ∈ Ω, (L.A (g x) (energy P g x) (J x)).PosSemidef
  flow : ∀ x ∈ Ω, L.n (trT P g x) ≤ tlen (g x) (J x)

section limits
variable {P} {L : Law} {Ω : Set (Pt m)}

theorem IsFluid.energy_eq {g : Pt m → Mat4} {u : Pt m → Vec4} (h : IsFluid P L Ω g u) {x : Pt m} (hx : x ∈ Ω) :
    energy P g x = L.w (trT P g x) • dyad (u x) + L.p (trT P g x) • (g x)⁻¹ := by
  ext a b
  have h1 := h.einstein_eq x hx a b
  have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [energy, Matrix.smul_apply, smul_eq_mul, h1, inv_mul_cancel_left₀ h8]
  rfl

theorem continuousOn_law {Φ : ℝ → ℝ} (h : ContDiffOn ℝ ∞ Φ L.I) : ContinuousOn Φ L.I := h.continuousOn

theorem cont_w (L : Law) : ContinuousOn L.w L.I := L.smooth_ε.continuousOn.add L.smooth_p.continuousOn

theorem isTest_pd {φ : Pt m → ℝ} (hφ : IsTest Ω φ) (a : Fin 4) : IsTest Ω (pd P a φ) :=
  ⟨contDiffOn_univ.1 (contDiffOn_pd P isOpen_univ hφ.1.contDiffOn a), (test_pd P hφ a).2.1, (test_pd P hφ a).2.2⟩

/-- The density factor `√|det g_n|` converges locally uniformly. -/
theorem lu_sqrtDet {g : ℕ → Pt m → Mat4} {g' : Pt m → Mat4}
    (h : ∀ a b, LU Ω (fun n x => g n x a b) (fun x => g' x a b)) :
    LU Ω (fun n x => √|(g n x).det|) (fun x => √|(g' x).det|) :=
  (LU.det h).comp_cont (Φ := fun t => √|t|) (Real.continuous_sqrt.comp continuous_abs)

/-- Conservation of the current in the limit. -/
theorem conserved_limit (hΩ : IsOpen Ω) {g : ℕ → Pt m → Mat4} {g' : Pt m → Mat4}
    (h : ∀ a b, LU Ω (fun n x => g n x a b) (fun x => g' x a b)) {J : ℕ → Pt m → Vec4} {J' : Pt m → Vec4}
    (hJ : ∀ a, D0 Ω (fun n x => J n x a) (fun x => J' x a))
    (hc : ∀ n, ∀ φ, IsTest Ω φ → ∫ x, ∑ a, dens (g n) (J n) x a * pd P a φ x = 0) (φ : Pt m → ℝ) (hφ : IsTest Ω φ) :
    ∫ x, ∑ a, dens g' J' x a * pd P a φ x = 0 := by
  have h1 : ∀ a, D0 Ω (fun n x => dens (g n) (J n) x a) (fun x => dens g' J' x a) := fun a =>
    (hJ a).mul_lu hΩ (lu_sqrtDet h)
  have ht := fun a => isTest_pd (P := P) hφ a
  have e : ∀ {F : Pt m → Fin 4 → ℝ}, (∀ a, LI Ω fun x => F x a) →
      ∫ x, ∑ a, F x a * pd P a φ x = ∑ a, ∫ x, F x a * pd P a φ x := fun {F} hF =>
    integral_finsetSum _ fun a _ => (hF a).int_test (ht a).1.continuous (ht a).2.1 (ht a).2.2
  have h2 : Tendsto (fun n => ∑ a, ∫ x, dens (g n) (J n) x a * pd P a φ x) atTop
      (𝓝 (∑ a, ∫ x, dens g' J' x a * pd P a φ x)) := tendsto_finsetSum _ fun a _ => (h1 a).lim _ (ht a)
  simp only [← e fun a => (h1 a).li _, ← e fun a => (h1 a).li', hc _ φ hφ] at h2
  exact tendsto_nhds_unique h2 tendsto_const_nhds

/-- For smooth `g`, `J` conservation in the sense of distributions is `∇_a J^a = 0` at every point. -/
theorem divDens_zero (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J : Pt m → Vec4} (hg : ContDiffOn ℝ ∞ g Ω)
    (hJ : ContDiffOn ℝ ∞ J Ω) (hd : ∀ x ∈ Ω, (g x).det ≠ 0)
    (hc : ∀ φ, IsTest Ω φ → ∫ x, ∑ a, dens g J x a * pd P a φ x = 0) : ∀ x ∈ Ω, divDens P g J x = 0 := by
  have hs : ∀ a, ContDiffOn ℝ ∞ (fun x => dens g J x a) Ω := contDiffOn_dens hg hJ hd
  have hp : ∀ a, ContinuousOn (pd P a fun x => dens g J x a) Ω := fun a => (contDiffOn_pd P hΩ (hs a) a).continuousOn
  have hcd : ContinuousOn (divDens P g J) Ω := by
    unfold divDens; exact continuousOn_finsetSum _ fun a _ => hp a
  have h0 : ∀ φ, IsTest Ω φ → ∫ x, divDens P g J x * φ x = 0 := fun φ hφ => by
    have ht := fun a => isTest_pd (P := P) hφ a
    have h1 : ∫ x, divDens P g J x * φ x = ∑ a, ∫ x, pd P a (fun y => dens g J y a) x * φ x := by
      rw [← integral_finsetSum _ fun a _ => int_mul hΩ (hp a) hφ.1.continuous hφ.2.1 hφ.2.2]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [divDens, Finset.sum_mul])
    have h2 : ∫ x, ∑ a, dens g J x a * pd P a φ x = ∑ a, ∫ x, dens g J x a * pd P a φ x :=
      integral_finsetSum _ fun a _ => int_mul hΩ (hs a).continuousOn (ht a).1.continuous (ht a).2.1 (ht a).2.2
    rw [h1, Finset.sum_congr rfl fun a _ => integral_pd_mul P hΩ ((hs a).of_le (by norm_cast)) hφ a,
      Finset.sum_neg_distrib, ← h2, hc φ hφ, neg_zero]
  intro x hx
  refine le_antisymm ?_ (nonneg_of_test hΩ hcd (fun φ hφ _ => (h0 φ hφ).ge) x hx)
  have h3 := nonneg_of_test hΩ (F := fun x => -divDens P g J x) hcd.neg (fun φ hφ _ => by
    have h4 : ∫ x, -divDens P g J x * φ x = -∫ x, divDens P g J x * φ x := by
      rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun x => by simp only []; ring)
    rw [h4, h0 φ hφ, neg_zero]) x hx
  linarith

theorem dot_eq (u : Vec4) (a : Fin 4) : u ⬝ᵥ (Pi.single a 1 : Vec4) = u a := by simp

/-- From the inequalities for all numbers `c` to the inequality for the stress. -/
theorem quad_min {s q j w : ℝ} (hw : 0 < w) (h : ∀ c : ℝ, 0 ≤ s - 2 * c * (q * j) + c ^ 2 * w) : q ^ 2 / w * j ^ 2 ≤ s := by
  have h1 := h (q * j / w)
  have h2 : s - 2 * (q * j / w) * (q * j) + (q * j / w) ^ 2 * w = s - q ^ 2 / w * j ^ 2 := by field_simp; ring
  linarith

/-- The proof of `limit_dust_pair`; it also gives the convergence of the currents with bounds in `L¹_loc`. -/
theorem limit_dust_pair_aux (hΩ : IsOpen Ω) {g : ℕ → Pt m → Mat4} {ε : ℕ → Pt m → ℝ} {u : ℕ → Pt m → Vec4}
    {g' : Pt m → Mat4} {J' : Pt m → Vec4} (hg : ∀ n, ContDiffOn ℝ 2 (g n) Ω)
    (hl : ∀ n, ∀ x ∈ Ω, IsLorentzian (g n x)) (hε : ∀ n, ∀ x ∈ Ω, 0 ≤ ε n x) (hu : ∀ n, ContinuousOn (u n) Ω)
    (hu1 : ∀ n, ∀ x ∈ Ω, ip (g n x) (u n x) (u n x) = -1)
    (hT : ∀ n, ∀ x ∈ Ω, ∀ a b, energy P (g n) x a b = ε n x * (u n x a * u n x b))
    (hg' : ContDiffOn ℝ 2 g' Ω) (hl' : ∀ x ∈ Ω, IsLorentzian (g' x)) (h : C1Lim P Ω g g')
    (hJ' : ContinuousOn J' Ω) (hJt : ∀ x ∈ Ω, ip (g' x) (J' x) (J' x) < 0)
    (hJ : ∀ φ, IsTest Ω φ → ∀ a, Tendsto (fun n => ∫ x, ε n x * u n x a * φ x) atTop (𝓝 (∫ x, J' x a * φ x))) :
    (∀ a, D0 Ω (fun n x => ε n x * u n x a) (fun x => J' x a)) ∧ ∀ x ∈ Ω, trT P g' x < 0 ∧ (Law.dust.A (g' x) (energy P g' x) (J' x)).PosSemidef ∧
      -trT P g' x ≤ tlen (g' x) (J' x) := by
  have hd : ∀ n, ∀ x ∈ Ω, (g n x).det ≠ 0 := fun n x hx => (hl n x hx).isUnit_det.ne_zero
  have hd' : ∀ x ∈ Ω, (g' x).det ≠ 0 := fun x hx => (hl' x hx).isUnit_det.ne_zero
  have he := h.entry hΩ hg hg'
  have hE := h.energy hΩ hg hg' hd hd'
  have ht := h.trT hΩ hg hg' hd hd'
  have hTm : ∀ n, ∀ x ∈ Ω, energy P (g n) x = ε n x • dyad (u n x) := fun n x hx => by
    ext a b; rw [hT n x hx a b]; rfl
  have htr : ∀ n, ∀ x ∈ Ω, ε n x = -1 * trT P (g n) x := fun n x hx => by
    rw [trT, hTm n x hx, gtr_smul, gtr_dyad, hu1 n x hx]; ring
  have hq : ∀ (ξ : Vec4) n, ∀ x ∈ Ω, ε n x * (u n x ⬝ᵥ ξ) ^ 2 = ip (energy P (g n) x) ξ ξ := fun ξ n x hx => by
    rw [hTm n x hx, ip_matSmul, dyad_quad]
  have hS : ∀ ξ : Vec4, D0 Ω (fun n x => ε n x * (u n x ⬝ᵥ ξ) ^ 2) (fun x => ip (energy P g' x) ξ ξ) := fun ξ =>
    ((Wk.quad hΩ hE ξ).congr (hq ξ) fun _ _ => rfl).d0 hΩ fun n x hx => mul_nonneg (hε n x hx) (sq_nonneg _)
  have hN : D0 Ω ε (fun x => -1 * trT P g' x) :=
    ((ht.const_mul hΩ (-1)).congr htr fun _ _ => rfl).d0 hΩ hε
  have hεc : ∀ n, ContinuousOn (ε n) Ω := fun n => ((ht.cont n).const_smul (-1 : ℝ)).congr (htr n)
  have hJD : ∀ a, D0 Ω (fun n x => ε n x * u n x a) (fun x => J' x a) := fun a => by
    refine (hN.add (hS (Pi.single a 1))).of_dom (fun n => LI.of_cont ((hεc n).mul (continuousOn_pi.1 (hu n) a)))
      (LI.of_cont (continuousOn_pi.1 hJ' a)) (fun n x hx => ?_) fun φ hφ => hJ φ hφ a
    rw [dot_eq, abs_mul, abs_of_nonneg (hε n x hx)]
    have h1 : |u n x a| ≤ 1 + u n x a ^ 2 := by
      rw [← sq_abs]; nlinarith [sq_nonneg (|u n x a| - 1), abs_nonneg (u n x a)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (hε n x hx)]
  -- the inequality for the stress
  have hst : ∀ ξ : Vec4, ∀ c : ℝ, ∀ x ∈ Ω,
      0 ≤ ip (energy P g' x) ξ ξ - 2 * c * (1 * (J' x ⬝ᵥ ξ)) + c ^ 2 * (-1 * trT P g' x) := fun ξ c => by
    refine nonneg_of_ae hΩ ?_ (stress_ae hΩ ξ hN (LU.const 1) (fun n x _ => (one_mul _).symm) hε (hS ξ) hJD c)
    exact (((Wk.quad hΩ hE ξ).cont').sub (continuousOn_const.mul (continuousOn_const.mul
      (contDiffOn_dotProduct (contDiffOn_zero.2 hJ') contDiffOn_const).continuousOn))).add
      (continuousOn_const.mul (continuousOn_const.mul ht.cont'))
  have hfl := flow_pair hΩ (fun a b => (he a b).lu) hl hu hu1 hε hN (continuousOn_const.mul ht.cont') hJD hJ' hJt
  refine ⟨hJD, fun x hx => ?_⟩
  have ht0 : trT P g' x ≤ 0 := by
    have h1 := (ht.const_mul hΩ (-1)).nonneg hΩ (fun n x hx => by rw [← htr n x hx]; exact hε n x hx) x hx
    linarith
  have hneg : trT P g' x < 0 := by
    refine lt_of_le_of_ne ht0 fun h0 => ?_
    -- if `t = 0`, then `J(ξ) = 0` for all `ξ`
    have h1 : J' x = 0 := by
      ext a
      by_contra hne
      have h2 := hst (Pi.single a 1) ((ip (energy P g' x) (Pi.single a 1) (Pi.single a 1) + 1) / (2 * J' x a)) x hx
      rw [dot_eq, h0] at h2
      have hne' : J' x a ≠ 0 := hne
      have h3 : 2 * ((ip (energy P g' x) (Pi.single a 1) (Pi.single a 1) + 1) / (2 * J' x a)) * (1 * J' x a)
          = ip (energy P g' x) (Pi.single a 1) (Pi.single a 1) + 1 := by field_simp
      rw [h3] at h2; linarith
    have h4 := hJt x hx
    rw [h1] at h4; simp at h4
  refine ⟨hneg, ?_, by simpa using hfl x hx⟩
  refine posSemidef_of_ip ?_ fun ξ => ?_
  · have h1 : (Law.dust.A (g' x) (energy P g' x) (J' x)) = energy P g' x - Law.dust.κ (trT P g' x) • dyad (J' x) := by
      unfold Law.A
      have : Law.dust.p (gtr (g' x) (energy P g' x)) = 0 := rfl
      rw [this, zero_smul, sub_zero]; rfl
    rw [h1]
    exact (energy_symm hΩ hg' hl' hx).sub ((dyad_isSymm _).smul _)
  · have h1 : ip (Law.dust.A (g' x) (energy P g' x) (J' x)) ξ ξ
        = ip (energy P g' x) ξ ξ - Law.dust.κ (trT P g' x) * (J' x ⬝ᵥ ξ) ^ 2 := by
      unfold Law.A
      have : Law.dust.p (gtr (g' x) (energy P g' x)) = 0 := rfl
      rw [this, zero_smul, sub_zero, ip_matSub, ip_matSmul, dyad_quad]; rfl
    have h2 := quad_min (w := -1 * trT P g' x) (by linarith) fun c => hst ξ c x hx
    have h3 : Law.dust.κ (trT P g' x) = 1 ^ 2 / (-1 * trT P g' x) := by
      have h4 : Law.dust.κ (trT P g' x) = (-trT P g' x + 0) / (-trT P g' x) ^ 2 := rfl
      have h5 : trT P g' x ≠ 0 := hneg.ne
      rw [h4]; field_simp; ring
    rw [h1, h3]; linarith

/-- **Dust with the current: what is necessary.** Let `g_n ∈ C²(Ω)` be Lorentzian metrics that solve Einstein's equations for
dust, `T^{ab}[g_n] = ε_n u_n^a u_n^b`, `ε_n ≥ 0`, `u_n` continuous, `g_n(u_n,u_n) = -1`. Let `g_n → g` in `C¹_loc(Ω)`,
`g ∈ C²(Ω)` Lorentzian, and let the currents `ε_n u_n` converge in the sense of distributions to a continuous vector field `J`
that is timelike for `g`. Then at every point of `Ω`: `t = tr T[g] < 0`, `T - κ(t) J J ≥ 0` with `κ(t) = 1/|t|`, and
`|J| ≥ n(t) = |t|`. (Nothing is assumed on the convergence of the densities `ε_n`.) -/
theorem limit_dust_pair (hΩ : IsOpen Ω) {g : ℕ → Pt m → Mat4} {ε : ℕ → Pt m → ℝ} {u : ℕ → Pt m → Vec4}
    {g' : Pt m → Mat4} {J' : Pt m → Vec4} (hg : ∀ n, ContDiffOn ℝ 2 (g n) Ω)
    (hl : ∀ n, ∀ x ∈ Ω, IsLorentzian (g n x)) (hε : ∀ n, ∀ x ∈ Ω, 0 ≤ ε n x) (hu : ∀ n, ContinuousOn (u n) Ω)
    (hu1 : ∀ n, ∀ x ∈ Ω, ip (g n x) (u n x) (u n x) = -1)
    (hT : ∀ n, ∀ x ∈ Ω, ∀ a b, energy P (g n) x a b = ε n x * (u n x a * u n x b))
    (hg' : ContDiffOn ℝ 2 g' Ω) (hl' : ∀ x ∈ Ω, IsLorentzian (g' x)) (h : C1Lim P Ω g g')
    (hJ' : ContinuousOn J' Ω) (hJt : ∀ x ∈ Ω, ip (g' x) (J' x) (J' x) < 0)
    (hJ : ∀ φ, IsTest Ω φ → ∀ a, Tendsto (fun n => ∫ x, ε n x * u n x a * φ x) atTop (𝓝 (∫ x, J' x a * φ x))) :
    ∀ x ∈ Ω, trT P g' x < 0 ∧ (Law.dust.A (g' x) (energy P g' x) (J' x)).PosSemidef ∧
      -trT P g' x ≤ tlen (g' x) (J' x) :=
  (limit_dust_pair_aux hΩ hg hl hε hu hu1 hT hg' hl' h hJ' hJt hJ).2

end limits

section law
variable {P} {L : Law} {Ω : Set (Pt m)}

/-- What is known for a sequence of exact solutions for the law `L` with `g_n → g'` in `C¹_loc` and `t_n → t` locally
uniformly. -/
structure Conv (P : Fin 4 → Pt m) (L : Law) (Ω : Set (Pt m)) (g : ℕ → Pt m → Mat4) (u : ℕ → Pt m → Vec4)
    (g' : Pt m → Mat4) : Prop where
  sol : ∀ n, IsFluid P L Ω (g n) (u n)
  smooth : ContDiffOn ℝ 2 g' Ω
  lorentz : ∀ x ∈ Ω, IsLorentzian (g' x)
  lim : C1Lim P Ω g g'
  tr : TendstoLocallyUniformlyOn (fun n => trT P (g n)) (trT P g') atTop Ω
  mem : ∀ x ∈ Ω, trT P g' x ∈ L.I

namespace Conv
variable {g : ℕ → Pt m → Mat4} {u : ℕ → Pt m → Vec4} {g' : Pt m → Mat4} (H : Conv P L Ω g u g') (hΩ : IsOpen Ω)
include H

theorem det (n : ℕ) : ∀ x ∈ Ω, (g n x).det ≠ 0 := fun x hx => ((H.sol n).lorentz x hx).isUnit_det.ne_zero
theorem det' : ∀ x ∈ Ω, (g' x).det ≠ 0 := fun x hx => (H.lorentz x hx).isUnit_det.ne_zero

include hΩ

theorem entry (a b : Fin 4) : LU Ω (fun n x => g n x a b) (fun x => g' x a b) :=
  (H.lim.entry hΩ (fun n => (H.sol n).metric_C2) H.smooth a b).lu

theorem lu_t : LU Ω (fun n => trT P (g n)) (trT P g') :=
  LU.of_tlu (fun n => (continuousOn_energy P hΩ (H.sol n).metric_C2 (H.det n)).2)
    (continuousOn_energy P hΩ H.smooth H.det').2 H.tr

/-- Functions of the trace converge locally uniformly. -/
theorem lu {Φ : ℝ → ℝ} (hΦ : ContinuousOn Φ L.I) :
    LU Ω (fun n x => Φ (trT P (g n) x)) (fun x => Φ (trT P g' x)) :=
  (H.lu_t hΩ).comp L.isOpen_I hΦ (fun n => (H.sol n).trace_mem) H.mem

omit hΩ in
theorem stress_eq (n : ℕ) {x : Pt m} (hx : x ∈ Ω) (ξ : Vec4) :
    L.w (trT P (g n) x) * (u n x ⬝ᵥ ξ) ^ 2 = ip (energy P (g n) x) ξ ξ - L.p (trT P (g n) x) * ip (g n x)⁻¹ ξ ξ := by
  rw [(H.sol n).energy_eq hx, ip_matAdd, ip_matSmul, ip_matSmul, dyad_quad]; ring

/-- `w_n u_n(ξ)² → (T - p g⁻¹)(ξ,ξ)` weakly. -/
theorem stress (ξ : Vec4) : D0 Ω (fun n x => L.w (trT P (g n) x) * (u n x ⬝ᵥ ξ) ^ 2)
    (fun x => ip (energy P g' x) ξ ξ - L.p (trT P g' x) * ip (g' x)⁻¹ ξ ξ) := by
  have hC2 := fun n => (H.sol n).metric_C2
  have hE := H.lim.energy hΩ hC2 H.smooth H.det H.det'
  have hi := LU.inv (H.entry hΩ) H.det H.det'
  have h1 := (Wk.quad hΩ hE ξ).sub hΩ (Wk.of_lu hΩ ((H.lu hΩ L.smooth_p.continuousOn).mul
    (LU.ip hi (u := fun _ => ξ) (v := fun _ => ξ) continuousOn_const continuousOn_const)))
  refine (h1.congr (fun n x hx => H.stress_eq n hx ξ) fun _ _ => rfl).d0 hΩ fun n x hx => ?_
  exact mul_nonneg (L.w_pos ((H.sol n).trace_mem x hx)).le (sq_nonneg _)

theorem stress_cont (ξ : Vec4) :
    ContinuousOn (fun x => ip (energy P g' x) ξ ξ - L.p (trT P g' x) * ip (g' x)⁻¹ ξ ξ) Ω := by
  have hE := (continuousOn_energy P hΩ H.smooth H.det').1
  refine (cont_ip (fun a b => ?_) continuousOn_const continuousOn_const).sub
    ((L.smooth_p.continuousOn.comp (H.lu_t hΩ).cont' H.mem).mul
      (cont_ip (fun a b => (LU.inv (H.entry hΩ) H.det H.det' a b).cont') continuousOn_const continuousOn_const))
  exact (contDiffOn_entry (contDiffOn_zero.2 hE) a b).continuousOn

theorem lu_quot : LU Ω (fun n x => L.n (trT P (g n) x) / L.w (trT P (g n) x)) (fun x => L.n (trT P g' x) / L.w (trT P g' x)) :=
  H.lu hΩ (Φ := fun t => L.n t / L.w t) (L.smooth_n.continuousOn.div (cont_w L) fun _ ht => (L.w_pos ht).ne')

/-- A bound for the currents: `n |u^a| ≤ n + (n/w) w (u^a)²`. -/
theorem dom (a : Fin 4) : D0 Ω (fun n x => L.n (trT P (g n) x) + L.n (trT P (g n) x) / L.w (trT P (g n) x)
      * (L.w (trT P (g n) x) * (u n x ⬝ᵥ (Pi.single a 1 : Vec4)) ^ 2))
    (fun x => L.n (trT P g' x) + L.n (trT P g' x) / L.w (trT P g' x)
      * (ip (energy P g' x) (Pi.single a 1) (Pi.single a 1) - L.p (trT P g' x) * ip (g' x)⁻¹ (Pi.single a 1) (Pi.single a 1))) :=
  (D0.of_lu hΩ (H.lu hΩ L.smooth_n.continuousOn)).add ((H.stress hΩ (Pi.single a 1)).mul_lu hΩ (H.lu_quot hΩ))

omit hΩ in
theorem dom_le (a : Fin 4) (n : ℕ) {x : Pt m} (hx : x ∈ Ω) : |L.n (trT P (g n) x) * u n x a|
    ≤ L.n (trT P (g n) x) + L.n (trT P (g n) x) / L.w (trT P (g n) x)
      * (L.w (trT P (g n) x) * (u n x ⬝ᵥ (Pi.single a 1 : Vec4)) ^ 2) := by
  have hm := (H.sol n).trace_mem x hx
  have hn := L.n_pos _ hm
  have hw := L.w_pos hm
  have h2 : L.n (trT P (g n) x) / L.w (trT P (g n) x) * (L.w (trT P (g n) x) * (u n x ⬝ᵥ (Pi.single a 1 : Vec4)) ^ 2)
      = L.n (trT P (g n) x) * u n x a ^ 2 := by rw [dot_eq]; field_simp
  rw [h2, abs_mul, abs_of_pos hn]
  have h1 : |u n x a| ≤ 1 + u n x a ^ 2 := by
    rw [← sq_abs]; nlinarith [sq_nonneg (|u n x a| - 1), abs_nonneg (u n x a)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hn.le]

omit H hΩ in
theorem A_quad {J' : Pt m → Vec4} (ξ : Vec4) (x : Pt m) : ip (L.A (g' x) (energy P g' x) (J' x)) ξ ξ
    = ip (energy P g' x) ξ ξ - L.p (trT P g' x) * ip (g' x)⁻¹ ξ ξ - L.κ (trT P g' x) * (J' x ⬝ᵥ ξ) ^ 2 := by
  unfold Law.A
  rw [ip_matSub, ip_matSub, ip_matSmul, ip_matSmul, dyad_quad]; rfl

theorem A_symm {J' : Pt m → Vec4} {x : Pt m} (hx : x ∈ Ω) : (L.A (g' x) (energy P g' x) (J' x)).IsSymm :=
  ((energy_symm hΩ H.smooth H.lorentz hx).sub ((inv_isSymm (H.lorentz x hx).symm).smul _)).sub ((dyad_isSymm _).smul _)

omit hΩ in
theorem kappa_eq {x : Pt m} (hx : x ∈ Ω) :
    L.κ (trT P g' x) = (L.w (trT P g' x) / L.n (trT P g' x)) ^ 2 / L.w (trT P g' x) := by
  have hw := L.w_pos (H.mem x hx)
  have hn := L.n_pos _ (H.mem x hx)
  unfold Law.κ; field_simp

end Conv

/-- **Every law, with the current and convergent traces: what is necessary.** Let `(g_n, u_n)` be exact solutions for the law
`L` with continuous `u_n`, `g_n → g` in `C¹_loc(Ω)`, `g ∈ C²(Ω)` Lorentzian, `t_n → t = tr T[g]` locally uniformly, `t(Ω) ⊆ I`,
and let the currents `n(t_n) u_n` converge in the sense of distributions to a continuous vector field `J` that is timelike for
`g`. Then `T - p(t) g⁻¹ - κ(t) J J ≥ 0` and `|J| ≥ n(t)` at every point of `Ω`. (The first part of the conclusion is technical: the
currents are bounded in `L¹_loc`, see `D0`.) -/
theorem limit_law_pair (hΩ : IsOpen Ω) {g : ℕ → Pt m → Mat4} {u : ℕ → Pt m → Vec4} {g' : Pt m → Mat4}
    (H : Conv P L Ω g u g') (hu : ∀ n, ContinuousOn (u n) Ω) {J' : Pt m → Vec4}
    (hJ' : ContinuousOn J' Ω) (hJt : ∀ x ∈ Ω, ip (g' x) (J' x) (J' x) < 0)
    (hJ : ∀ φ, IsTest Ω φ → ∀ a, Tendsto (fun n => ∫ x, current P L (g n) (u n) x a * φ x) atTop (𝓝 (∫ x, J' x a * φ x))) :
    (∀ a, D0 Ω (fun n x => current P L (g n) (u n) x a) (fun x => J' x a)) ∧
    ∀ x ∈ Ω, (L.A (g' x) (energy P g' x) (J' x)).PosSemidef ∧ L.n (trT P g' x) ≤ tlen (g' x) (J' x) := by
  have hn := H.lu hΩ L.smooth_n.continuousOn
  have hw := H.lu hΩ (cont_w L)
  have hq := H.lu hΩ (Φ := fun t => L.w t / L.n t) ((cont_w L).div L.smooth_n.continuousOn fun _ ht => (L.n_pos _ ht).ne')
  have hJD : ∀ a, D0 Ω (fun n x => L.n (trT P (g n) x) * u n x a) (fun x => J' x a) := fun a =>
    (H.dom hΩ a).of_dom (fun n => LI.of_cont ((hn.cont n).mul (continuousOn_pi.1 (hu n) a)))
      (LI.of_cont (continuousOn_pi.1 hJ' a)) (fun n x hx => H.dom_le a n hx) fun φ hφ => hJ φ hφ a
  have hfl := flow_pair hΩ (H.entry hΩ) (fun n => (H.sol n).lorentz) hu (fun n => (H.sol n).unit)
    (fun n x hx => (L.n_pos _ ((H.sol n).trace_mem x hx)).le) (D0.of_lu hΩ hn) hn.cont' hJD hJ' hJt
  refine ⟨hJD, fun x hx => ⟨posSemidef_of_ip (H.A_symm hΩ hx) fun ξ => ?_, hfl x hx⟩⟩
  have hst : ∀ c : ℝ, 0 ≤ (ip (energy P g' x) ξ ξ - L.p (trT P g' x) * ip (g' x)⁻¹ ξ ξ)
      - 2 * c * (L.w (trT P g' x) / L.n (trT P g' x) * (J' x ⬝ᵥ ξ)) + c ^ 2 * L.w (trT P g' x) := fun c => by
    refine nonneg_of_ae hΩ ?_ (stress_ae hΩ ξ (D0.of_lu hΩ hw) hq (fun n x hx => ?_)
      (fun n x hx => (L.w_pos ((H.sol n).trace_mem x hx)).le) (H.stress hΩ ξ) hJD c) x hx
    · exact ((H.stress_cont hΩ ξ).sub (continuousOn_const.mul (hq.cont'.mul
        (contDiffOn_dotProduct (contDiffOn_zero.2 hJ') contDiffOn_const).continuousOn))).add (continuousOn_const.mul hw.cont')
    · exact (div_mul_cancel₀ _ (L.n_pos _ ((H.sol n).trace_mem x hx)).ne').symm
  have h2 := quad_min (L.w_pos (H.mem x hx)) hst
  rw [Conv.A_quad, H.kappa_eq hx]; linarith

end law

/-! ## 9. Strict subsolution ⟹ limit of exact solutions ⟹ non-strict subsolution -/

section sandwich
variable {P} {L : Law} {Ω : Set (Pt m)}

theorem Conclusion.isFluid {g₀ g : Pt m → Mat4} {J₀ u : Pt m → Vec4} {η : Pt m → ℝ} {B : Pt m → Mat4}
    (h : Conclusion P L Ω g₀ J₀ η g u B) : IsFluid P L Ω g u :=
  ⟨h.metric_C2, h.lorentz, h.unit, h.trace_mem, h.einstein_eq, h.conserved⟩

theorem tlu_of_le {F : ℕ → Pt m → ℝ} {F' : Pt m → ℝ} (h : ∀ n, ∀ x ∈ Ω, |F n x - F' x| ≤ 1 / ((n : ℝ) + 1)) :
    TendstoLocallyUniformlyOn F F' atTop Ω := by
  refine TendstoUniformlyOn.tendstoLocallyUniformlyOn (Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_)
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)] with n hn x hx
  rw [dist_comm, Real.dist_eq]; exact (h n x hx).trans_lt hn

/-- **A strict subsolution is a limit of exact solutions** (from Theorem A), for every law, with locally uniform convergence of
the traces. -/
theorem isLimitT_of_strictSub (hP : Dirs P) (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J : Pt m → Vec4}
    (h : StrictSub P L Ω g J) : IsLimitT P L Ω g J := by
  choose gs us B hC using fun n : ℕ => flexibility P hP L hΩ h (η := fun _ => 1 / ((n : ℝ) + 1)) continuousOn_const
    fun _ _ => by positivity
  have hlim : C1Lim P Ω gs g := fun a b => ⟨tlu_of_le fun n x hx => (hC n).close_g x hx a b,
    fun c => tlu_of_le fun n x hx => (hC n).close_dg x hx c a b⟩
  have htr : TendstoLocallyUniformlyOn (fun n => trT P (gs n)) (trT P g) atTop Ω :=
    tlu_of_le fun n x hx => (hC n).close_t x hx
  have hC2 : ContDiffOn ℝ 2 g Ω := h.smooth_g.of_le (by norm_cast)
  have H : Conv P L Ω gs us g :=
    ⟨fun n => Conclusion.isFluid (hC n), hC2, h.lorentz, hlim, htr, fun x hx => (h.strict x hx).mem⟩
  refine ⟨gs, us, fun n => ⟨Conclusion.isFluid (hC n), (hC n).velocity_cont⟩, hlim, htr, fun φ hφ a => ?_⟩
  have hn := H.lu hΩ L.smooth_n.continuousOn
  have hsq := lu_sqrtDet (H.entry hΩ)
  have hcJ : ∀ n, ContinuousOn (fun x => current P L (gs n) (us n) x a) Ω := fun n =>
    (hn.cont n).mul (continuousOn_pi.1 (hC n).velocity_cont a)
  have hcd : ContinuousOn (fun x => dens g J x a) Ω := hsq.cont'.mul (continuousOn_pi.1 h.smooth_J.continuousOn a)
  -- the densities converge
  have h1 : D0 Ω (fun n x => dens (gs n) (current P L (gs n) (us n)) x a) (fun x => dens g J x a) := by
    refine ((H.dom hΩ a).mul_lu hΩ hsq).of_dom (fun n => LI.of_cont ((hsq.cont n).mul (hcJ n))) (LI.of_cont hcd)
      (fun n x hx => ?_) fun φ hφ => ?_
    · rw [dens, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (H.dom_le a n hx) (Real.sqrt_nonneg _)
    · have hB : ∀ b, LU Ω (fun n x => B n x a b) (fun _ => 0) := fun b =>
        LU.of_tlu (fun n => (contDiffOn_entry (contDiffOn_zero.2 (hC n).potential_cont) a b).continuousOn)
          continuousOn_const (tlu_of_le fun n x hx => by rw [sub_zero]; exact (hC n).potential_small x hx a b)
      have h2 : Tendsto (fun n => ∫ x, ∑ b, B n x a b * pd P b φ x) atTop (𝓝 0) := by
        have h3 : ∀ n, ∫ x, ∑ b, B n x a b * pd P b φ x = ∑ b, ∫ x, B n x a b * pd P b φ x := fun n =>
          integral_finsetSum _ fun b _ => int_mul hΩ ((hB b).cont n) (test_pd P hφ b).1 (test_pd P hφ b).2.1
            (test_pd P hφ b).2.2
        simp only [h3]
        have h4 := tendsto_finsetSum Finset.univ fun b _ =>
          (hB b).test hΩ (test_pd P hφ b).1 (test_pd P hφ b).2.1 (test_pd P hφ b).2.2
        simpa using h4
      have h5 : ∀ n, ∫ x, dens (gs n) (current P L (gs n) (us n)) x a * φ x
          = (∫ x, dens g J x a * φ x) - ∫ x, ∑ b, B n x a b * pd P b φ x := fun n => by
        have h6 := (hC n).potential_eq φ hφ a
        have h7 : ∫ x, (dens (gs n) (current P L (gs n) (us n)) x a - dens g J x a) * φ x
            = (∫ x, dens (gs n) (current P L (gs n) (us n)) x a * φ x) - ∫ x, dens g J x a * φ x := by
          rw [← integral_sub (int_mul hΩ (F := fun x => dens (gs n) (current P L (gs n) (us n)) x a)
              ((hsq.cont n).mul (hcJ n)) hφ.1.continuous hφ.2.1 hφ.2.2)
            (int_mul hΩ hcd hφ.1.continuous hφ.2.1 hφ.2.2)]
          exact integral_congr_ae (Eventually.of_forall fun x => by simp only [dens]; ring)
        rw [h7] at h6; linarith
      simp only [h5]
      simpa using (tendsto_const_nhds (x := ∫ x, dens g J x a * φ x)).sub h2
  -- division by `√|det g_n|`
  have hpos : ∀ {M : Mat4}, M.det ≠ 0 → √|M.det| ≠ 0 := fun hd => (Real.sqrt_pos.2 (abs_pos.2 hd)).ne'
  have hinv : LU Ω (fun n x => (√|(gs n x).det|)⁻¹) (fun x => (√|(g x).det|)⁻¹) :=
    ⟨fun n => (hsq.cont n).inv₀ fun x hx => hpos (H.det n x hx), hsq.cont'.inv₀ fun x hx => hpos (H.det' x hx),
      fun x hx => (hsq.lim x hx).inv₀ (hpos (H.det' x hx))⟩
  refine ((h1.mul_lu hΩ hinv).congr (fun n x hx => ?_) fun x hx => ?_).lim φ hφ
  · rw [dens, inv_mul_cancel_left₀ (hpos (H.det n x hx))]
  · rw [dens, inv_mul_cancel_left₀ (hpos (H.det' x hx))]

/-- **A limit of exact solutions with convergent traces is a non-strict subsolution**, for every law, if the limits `g`, `J` are
smooth, `g` is Lorentzian, `J` timelike and `t = tr T[g] ∈ I`. -/
theorem nonstrictSub_of_isLimitT (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J : Pt m → Vec4} (hg : ContDiffOn ℝ ∞ g Ω)
    (hJ : ContDiffOn ℝ ∞ J Ω) (hl : ∀ x ∈ Ω, IsLorentzian (g x)) (hJt : ∀ x ∈ Ω, ip (g x) (J x) (J x) < 0)
    (hI : ∀ x ∈ Ω, trT P g x ∈ L.I) (h : IsLimitT P L Ω g J) : NonstrictSub P L Ω g J := by
  obtain ⟨gs, us, h1, h2, h3, h4⟩ := h
  have H : Conv P L Ω gs us g := ⟨fun n => (h1 n).1, hg.of_le (by norm_cast), hl, h2, h3, hI⟩
  obtain ⟨h5, h6⟩ := limit_law_pair hΩ H (fun n => (h1 n).2) hJ.continuousOn hJt h4
  refine ⟨hg, hJ, hl, divDens_zero hΩ hg hJ H.det' (conserved_limit hΩ (H.entry hΩ) h5 fun n => (h1 n).1.conserved), hJt, hI,
    fun x hx => (h6 x hx).1, fun x hx => (h6 x hx).2⟩

/-- **For dust the convergence of the traces is not needed:** a limit of exact dust solutions in `C¹_loc` with distributional
convergence of the currents to a smooth timelike `J` is a non-strict subsolution. In particular `t < 0`. -/
theorem nonstrictSub_of_isLimit_dust (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J : Pt m → Vec4} (hg : ContDiffOn ℝ ∞ g Ω)
    (hJ : ContDiffOn ℝ ∞ J Ω) (hl : ∀ x ∈ Ω, IsLorentzian (g x)) (hJt : ∀ x ∈ Ω, ip (g x) (J x) (J x) < 0)
    (h : IsLimit P Law.dust Ω g J) : NonstrictSub P Law.dust Ω g J := by
  obtain ⟨gs, us, h1, h2, h3⟩ := h
  have hC2 : ContDiffOn ℝ 2 g Ω := hg.of_le (by norm_cast)
  have hT : ∀ n, ∀ x ∈ Ω, ∀ a b, energy P (gs n) x a b = -trT P (gs n) x * (us n x a * us n x b) := fun n x hx a b => by
    rw [(h1 n).1.energy_eq hx]
    have e1 : Law.dust.w (trT P (gs n) x) = -trT P (gs n) x := by
      show -trT P (gs n) x + 0 = _; ring
    have e2 : Law.dust.p (trT P (gs n) x) = 0 := rfl
    rw [e1, e2, zero_smul, add_zero]; rfl
  obtain ⟨h5, h6⟩ := limit_dust_pair_aux hΩ (ε := fun n x => -trT P (gs n) x) (fun n => (h1 n).1.metric_C2)
    (fun n => (h1 n).1.lorentz) (fun n x hx => (neg_pos.2 ((h1 n).1.trace_mem x hx)).le) (fun n => (h1 n).2)
    (fun n => (h1 n).1.unit) hT hC2 hl h2 hJ.continuousOn hJt h3
  have hd : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (hl x hx).isUnit_det.ne_zero
  have he := fun a b => (h2.entry hΩ (fun n => (h1 n).1.metric_C2) hC2 a b).lu
  exact ⟨hg, hJ, hl, divDens_zero hΩ hg hJ hd (conserved_limit hΩ he h5 fun n => (h1 n).1.conserved), hJt,
    fun x hx => (h6 x hx).1, fun x hx => (h6 x hx).2.1, fun x hx => (h6 x hx).2.2⟩

/-- **Necessary and sufficient conditions for dust that differ only in strict and non-strict inequalities.** (Whether every
non-strict subsolution is a limit is not decided here.) Let `Ω ⊆ ℝ⁴` be
open, `g` a smooth Lorentzian metric and `J` a smooth timelike vector field on `Ω`.

* If `(g, J)` is a strict subsolution for dust (`∇_a J^a = 0`, `t = tr T[g] < 0`, `T - |t|⁻¹ J J > 0`, `|J| > |t|`), then it is a
  limit of exact dust solutions: there are `C²` metrics `g_n` and continuous unit timelike `u_n` with
  `G[g_n] = 8π ε_n u_n u_n` at every point, `∇(ε_n u_n) = 0`, `g_n → g` in `C¹_loc`, `ε_n u_n → J` as distributions.
* If `(g, J)` is a limit of exact dust solutions in this sense, then it is a non-strict subsolution (`∇_a J^a = 0`, `t < 0`,
  `T - |t|⁻¹ J J ≥ 0`, `|J| ≥ |t|`). -/
theorem dust_characterisation {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) {g : Pt 4 → Mat4} {J : Pt 4 → Vec4}
    (hg : ContDiffOn ℝ ∞ g Ω) (hJ : ContDiffOn ℝ ∞ J Ω) (hl : ∀ x ∈ Ω, IsLorentzian (g x))
    (hJt : ∀ x ∈ Ω, ip (g x) (J x) (J x) < 0) :
    (StrictSub std Law.dust Ω g J → IsLimit std Law.dust Ω g J) ∧
    (IsLimit std Law.dust Ω g J → NonstrictSub std Law.dust Ω g J) :=
  ⟨fun h => (isLimitT_of_strictSub dirs_std hΩ h).isLimit, nonstrictSub_of_isLimit_dust hΩ hg hJ hl hJt⟩

/-- **The same for every law**, for limits with locally uniformly convergent traces `t_n → t` (Theorem A gives such limits), under
the assumption `t = tr T[g] ∈ I` for the second part. -/
theorem law_characterisation (L : Law) {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) {g : Pt 4 → Mat4} {J : Pt 4 → Vec4}
    (hg : ContDiffOn ℝ ∞ g Ω) (hJ : ContDiffOn ℝ ∞ J Ω) (hl : ∀ x ∈ Ω, IsLorentzian (g x))
    (hJt : ∀ x ∈ Ω, ip (g x) (J x) (J x) < 0) (hI : ∀ x ∈ Ω, trT std g x ∈ L.I) :
    (StrictSub std L Ω g J → IsLimitT std L Ω g J) ∧ (IsLimitT std L Ω g J → NonstrictSub std L Ω g J) :=
  ⟨isLimitT_of_strictSub dirs_std hΩ, nonstrictSub_of_isLimitT hΩ hg hJ hl hJt hI⟩

end sandwich

/-! ## 10. Weak compactness in `L²_loc` -/

/-- **Weak convergence in `L²_loc(Ω)`:** `∫ f_n ψ → ∫ F ψ` for all `ψ ∈ L²` that vanish outside a compact subset of `Ω`. -/
def WeakL2loc (Ω : Set (Pt m)) (f : ℕ → Pt m → ℝ) (F : Pt m → ℝ) : Prop :=
  ∀ ψ : Pt m → ℝ, MemLp ψ 2 volume → (∃ S, IsCompact S ∧ S ⊆ Ω ∧ ∀ x, x ∉ S → ψ x = 0) →
    Tendsto (fun n => ∫ x, f n x * ψ x) atTop (𝓝 (∫ x, F x * ψ x))

theorem inner_eq_mul (a b : ℝ) : inner ℝ a b = a * b := by simp [mul_comm]

/-- A bounded sequence in `L²` has a weakly convergent subsequence (Banach and Alaoglu). -/
theorem weak_compact {f : ℕ → Lp ℝ 2 (volume : Measure (Pt m))} {R : ℝ} (hf : ∀ n, ‖f n‖ ≤ R) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ F : Lp ℝ 2 (volume : Measure (Pt m)), ∀ ψ : Lp ℝ 2 (volume : Measure (Pt m)),
      Tendsto (fun k => inner ℝ (f (s k)) ψ) atTop (𝓝 (inner ℝ F ψ)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let D := InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure (Pt m)))
  have h1 := WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 2 (volume : Measure (Pt m))) 0 R
  obtain ⟨a, -, s, hs, ha⟩ := h1 (x := fun n => StrongDual.toWeakDual (D (f n))) fun n => by
    show D (f n) ∈ Metric.closedBall 0 R
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]; exact hf n
  refine ⟨s, hs, D.symm (WeakDual.toStrongDual a), fun ψ => ?_⟩
  have h2 := ((WeakDual.eval_continuous ψ).tendsto a).comp ha
  have h3 : inner ℝ (D.symm (WeakDual.toStrongDual a)) ψ = a ψ := InnerProductSpace.toDual_symm_apply
  rw [h3]
  exact h2

/-- A compact subset of `Ω` lies in one of the sets of an exhaustion. -/
theorem sub_exhaust {Ω : Set (Pt m)} {Ks : ℕ → Set (Pt m)} (hK : ∀ q, Ks q ⊆ interior (Ks (q + 1)))
    (hex : ∀ x ∈ Ω, ∃ q, x ∈ interior (Ks q)) {S : Set (Pt m)} (hS : IsCompact S) (hSΩ : S ⊆ Ω) : ∃ q, S ⊆ Ks q := by
  have hmono : Monotone Ks := monotone_nat_of_le_succ fun q => (hK q).trans interior_subset
  obtain ⟨N, hN⟩ := hS.elim_directed_cover (fun q => interior (Ks q)) (fun _ => isOpen_interior)
    (fun x hx => Set.mem_iUnion.2 (hex x (hSΩ hx))) (Monotone.directed_le fun _ _ h => interior_mono (hmono h))
  exact ⟨N, hN.trans interior_subset⟩

/-- **Weak compactness in `L²_loc(Ω)`.** A sequence that is bounded in `L²(S)` for every compact `S ⊆ Ω` has a subsequence that
converges weakly in `L²_loc(Ω)`. Proof: multiply by a weight `r > 0` such that `r f_n` is bounded in `L²`. -/
theorem weak_compact_loc {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {f : ℕ → Pt m → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (f n) (volume.restrict Ω))
    (hb : ∀ S, IsCompact S → S ⊆ Ω → ∃ M : NNReal, ∀ n, ∫⁻ x in S, ‖f n x‖ₑ ^ 2 ≤ M) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ F : Pt m → ℝ, AEStronglyMeasurable F volume ∧
      (∀ S, IsCompact S → S ⊆ Ω → MemLp F 2 (volume.restrict S)) ∧ WeakL2loc Ω (fun k => f (s k)) F := by
  obtain ⟨Ks, -, hKc, hKi, hKΩ, hex⟩ := exists_exhaustion hΩ
  choose M hM using fun q => hb (Ks q) (hKc q) (hKΩ q)
  -- the weight
  let c : ℕ → NNReal := fun q => (1 / 2) ^ q / (M q + 1)
  have hc : ∀ q, 0 < c q := fun q => by positivity
  have hcM : ∀ q, (c q : ℝ≥0∞) * M q ≤ (1 / 2) ^ q := fun q => by
    have h1 : c q * M q ≤ (1 / 2) ^ q := by
      have h2 : c q * (M q + 1) = (1 / 2) ^ q := div_mul_cancel₀ _ (by positivity)
      rw [← h2]; exact mul_le_mul_right (le_add_of_nonneg_right zero_le_one) (c q)
    calc (c q : ℝ≥0∞) * M q = ((c q * M q : NNReal) : ℝ≥0∞) := by push_cast; rfl
      _ ≤ (((1 / 2) ^ q : NNReal) : ℝ≥0∞) := ENNReal.coe_le_coe.2 h1
      _ = (1 / 2) ^ q := by push_cast; simp
  have hgeo : ∑' q : ℕ, ((1 : ℝ≥0∞) / 2) ^ q = 2 := by
    rw [ENNReal.tsum_geometric, one_div, ENNReal.one_sub_inv_two, inv_inv]
  let W : Pt m → ℝ≥0∞ := fun x => ∑' q, (Ks q).indicator (fun _ => (c q : ℝ≥0∞)) x
  have hWm : Measurable W := Measurable.tsum fun q => measurable_const.indicator (hKc q).measurableSet
  have hcle : ∀ q, (c q : ℝ≥0∞) ≤ (1 / 2) ^ q := fun q => by
    have h1 : c q ≤ (1 / 2) ^ q := div_le_self (by positivity) (le_add_of_nonneg_left zero_le)
    calc (c q : ℝ≥0∞) ≤ (((1 / 2) ^ q : NNReal) : ℝ≥0∞) := ENNReal.coe_le_coe.2 h1
      _ = (1 / 2) ^ q := by push_cast; simp
  have hWle : ∀ x, W x ≤ 2 := fun x => by
    rw [← hgeo]
    refine ENNReal.tsum_le_tsum fun q => ?_
    by_cases hx : x ∈ Ks q
    · rw [Set.indicator_of_mem hx]; exact hcle q
    · rw [Set.indicator_of_notMem hx]; exact zero_le
  have hWt : ∀ x, W x ≠ ⊤ := fun x => ((hWle x).trans_lt ENNReal.ofNat_lt_top).ne
  have hWq : ∀ q, ∀ x ∈ Ks q, (c q : ℝ≥0∞) ≤ W x := fun q x hx => by
    have h1 := ENNReal.le_tsum (f := fun q => (Ks q).indicator (fun _ => (c q : ℝ≥0∞)) x) q
    rwa [Set.indicator_of_mem hx] at h1
  let r : Pt m → ℝ := fun x => √(W x).toReal
  have hrm : Measurable r := hWm.ennreal_toReal.sqrt
  have hrsq : ∀ x, ENNReal.ofReal (r x ^ 2) = W x := fun x => by
    rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hWt x)]
  have hrq : ∀ q, ∀ x ∈ Ks q, √(c q : ℝ) ≤ r x := fun q x hx => Real.sqrt_le_sqrt (by
    have := ENNReal.toReal_mono (hWt x) (hWq q x hx); simpa using this)
  have hcs : ∀ q, 0 < √(c q : ℝ) := fun q => Real.sqrt_pos.2 (hc q)
  -- the weighted functions
  let h : ℕ → Pt m → ℝ := fun n => Ω.indicator fun x => r x * f n x
  have hhm : ∀ n, AEStronglyMeasurable (h n) volume := fun n =>
    (aestronglyMeasurable_indicator_iff hΩ.measurableSet).2 (hrm.aestronglyMeasurable.mul (hm n))
  have hh2 : ∀ n, ∫⁻ x, ENNReal.ofReal (h n x ^ 2) ≤ 2 := fun n => by
    have e1 : ∀ x, ENNReal.ofReal (h n x ^ 2) = Ω.indicator (fun x => W x * ‖f n x‖ₑ ^ 2) x := fun x => by
      by_cases hx : x ∈ Ω
      · simp only [h, Set.indicator_of_mem hx]
        rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), hrsq, ← sq_abs (f n x), ENNReal.ofReal_pow (abs_nonneg _),
          Real.enorm_eq_ofReal_abs]
      · simp only [h, Set.indicator_of_notMem hx]; simp
    simp only [e1]
    rw [lintegral_indicator hΩ.measurableSet]
    have hae : AEMeasurable (fun x => ‖f n x‖ₑ ^ 2) (volume.restrict Ω) := (hm n).enorm.pow_const 2
    have e2 : ∀ x, W x * ‖f n x‖ₑ ^ 2 = ∑' q, (Ks q).indicator (fun x => (c q : ℝ≥0∞) * ‖f n x‖ₑ ^ 2) x := fun x => by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun q => ?_
      by_cases hx : x ∈ Ks q
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
    simp only [e2]
    rw [lintegral_tsum fun q => (hae.const_mul _).indicator (hKc q).measurableSet, ← hgeo]
    refine ENNReal.tsum_le_tsum fun q => ?_
    rw [lintegral_indicator (hKc q).measurableSet, Measure.restrict_restrict (hKc q).measurableSet,
      Set.inter_eq_self_of_subset_left (hKΩ q), lintegral_const_mul'' _ (hae.mono_measure (Measure.restrict_mono (hKΩ q) le_rfl))]
    exact (mul_le_mul_right (hM q n) _).trans (hcM q)
  have hhint : ∀ n, Integrable fun x => h n x ^ 2 := fun n => by
    refine ⟨(hhm n).pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)]
    exact (hh2 n).trans_lt ENNReal.ofNat_lt_top
  have hhL : ∀ n, MemLp (h n) 2 volume := fun n => (memLp_two_iff_integrable_sq (hhm n)).2 (hhint n)
  have hnorm : ∀ n, ‖(hhL n).toLp (h n)‖ ≤ √2 := fun n => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have e1 : ∫ x, inner ℝ ((hhL n).toLp (h n) x) ((hhL n).toLp (h n) x) = ∫ x, h n x ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(hhL n).coeFn_toLp] with x hx
      rw [hx]; simp [sq]
    rw [e1, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _) ((hhm n).pow 2)]
    have := ENNReal.toReal_mono (by norm_num) (hh2 n)
    simpa using this
  obtain ⟨s, hs, G, hG⟩ := weak_compact hnorm
  have hGm : AEStronglyMeasurable G volume := Lp.aestronglyMeasurable G
  have hinvm : AEStronglyMeasurable (fun x => (r x)⁻¹) (volume : Measure (Pt m)) := hrm.inv.aestronglyMeasurable
  have hinvq : ∀ q, ∀ x ∈ Ks q, |(r x)⁻¹| ≤ (√(c q : ℝ))⁻¹ := fun q x hx => by
    rw [abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact inv_anti₀ (hcs q) (hrq q x hx)
  refine ⟨s, hs, fun x => (r x)⁻¹ * G x, hinvm.mul hGm, fun S hS hSΩ => ?_, fun ψ hψ hψS => ?_⟩
  · obtain ⟨q, hq⟩ := sub_exhaust hKi hex hS hSΩ
    refine MemLp.of_le_mul (g := G) (c := (√(c q : ℝ))⁻¹) ((Lp.memLp G).restrict S) (hinvm.mul hGm).restrict
      (ae_restrict_of_forall_mem hS.measurableSet fun x hx => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hinvq q x (hq hx)) (abs_nonneg _)
  · obtain ⟨S, hS, hSΩ, h0⟩ := hψS
    obtain ⟨q, hq⟩ := sub_exhaust hKi hex hS hSΩ
    have hψ' : MemLp (fun x => (r x)⁻¹ * ψ x) 2 volume := by
      refine MemLp.of_le_mul (g := ψ) (c := (√(c q : ℝ))⁻¹) hψ (hinvm.mul hψ.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      by_cases hx : x ∈ S
      · exact mul_le_mul_of_nonneg_right (hinvq q x (hq hx)) (abs_nonneg _)
      · rw [h0 x hx]; simp
    have h1 := hG (hψ'.toLp _)
    have e1 : ∀ n, inner ℝ ((hhL n).toLp (h n)) (hψ'.toLp _) = ∫ x, f n x * ψ x := fun n => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hhL n).coeFn_toLp, hψ'.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
      by_cases hx : x ∈ S
      · have hr : r x ≠ 0 := ((hcs q).trans_le (hrq q x (hq hx))).ne'
        simp only [h, Set.indicator_of_mem (hSΩ hx)]
        rw [inner_eq_mul]
        field_simp
      · rw [h0 x hx]; simp
    have e2 : inner ℝ G (hψ'.toLp _) = ∫ x, (r x)⁻¹ * G x * ψ x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hψ'.coeFn_toLp] with x hx2
      rw [hx2, inner_eq_mul]; ring
    simp only [e1, e2] at h1
    exact h1

/-- The same for finitely many sequences. -/
theorem weak_compact_vec {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {f : ℕ → Pt m → Vec4}
    (hm : ∀ a n, AEStronglyMeasurable (fun x => f n x a) (volume.restrict Ω))
    (hb : ∀ a S, IsCompact S → S ⊆ Ω → ∃ M : NNReal, ∀ n, ∫⁻ x in S, ‖f n x a‖ₑ ^ 2 ≤ M) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ F : Pt m → Vec4, ∀ a, AEStronglyMeasurable (fun x => F x a) volume ∧
      (∀ S, IsCompact S → S ⊆ Ω → MemLp (fun x => F x a) 2 (volume.restrict S)) ∧
      WeakL2loc Ω (fun k x => f (s k) x a) (fun x => F x a) := by
  have key : ∀ t : Finset (Fin 4), ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ a ∈ t, ∃ F : Pt m → ℝ, AEStronglyMeasurable F volume ∧
      (∀ S, IsCompact S → S ⊆ Ω → MemLp F 2 (volume.restrict S)) ∧ WeakL2loc Ω (fun k x => f (s k) x a) F := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | insert a t _ ih =>
      obtain ⟨s, hs, h1⟩ := ih
      obtain ⟨s', hs', F, h2, h3, h4⟩ := weak_compact_loc hΩ (f := fun n x => f (s n) x a) (fun n => hm a (s n))
        fun S hS hSΩ => (hb a S hS hSΩ).imp fun M hM n => hM (s n)
      refine ⟨s ∘ s', hs.comp hs', fun b hb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact ⟨F, h2, h3, h4⟩
      · obtain ⟨F', k1, k2, k3⟩ := h1 b hb
        exact ⟨F', k1, k2, fun ψ hψ hS => (k3 ψ hψ hS).comp hs'.tendsto_atTop⟩
  obtain ⟨s, hs, h1⟩ := key Finset.univ
  choose F hF using fun a => h1 a (Finset.mem_univ a)
  exact ⟨s, hs, fun x a => F a x, hF⟩

/-! ## 11. Theorem C -/

/-- **A vector whose product with every vector `v` of the future cone is at least `n |v|` in absolute value is timelike, points to
the future and has length at least `n`.** The future cone is the set of timelike `v` with `g(v,θ) < 0`. -/
theorem cone_dual {ι : Type*} [Fintype ι] {g : Matrix ι ι ℝ} (hg : g.IsSymm) {θ J : ι → ℝ} (hθ : ip g θ θ < 0) {n : ℝ}
    (hn : 0 < n) (h : ∀ v, ip g v v < 0 → ip g v θ < 0 → n * √(-ip g v v) ≤ -ip g J v) :
    ip g J J < 0 ∧ ip g J θ < 0 ∧ n ≤ tlen g J := by
  have hc := ip_comm hg
  set T2 := -ip g θ θ with hT2
  set b := -ip g J θ with hb
  set q := -ip g J J with hq
  have hT : 0 < T2 := by rw [hT2]; linarith
  have hb0 : 0 < b := (mul_pos hn (Real.sqrt_pos.2 hT)).trans_le (h θ hθ hθ)
  -- the vectors `J + μ θ`
  have hv : ∀ μ : ℝ, 0 ≤ μ → 0 < q + 2 * μ * b + μ ^ 2 * T2 → n * √(q + 2 * μ * b + μ ^ 2 * T2) ≤ q + μ * b := by
    intro μ hμ hpos
    have e1 : ip g (J + μ • θ) (J + μ • θ) = -(q + 2 * μ * b + μ ^ 2 * T2) := by
      simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, hc θ J, hq, hb, hT2]; ring
    have e2 : ip g (J + μ • θ) θ = -(b + μ * T2) := by
      simp only [ip_add_left, ip_smul_left, hb, hT2]; ring
    have e3 : ip g J (J + μ • θ) = -(q + μ * b) := by
      simp only [ip_add_right, ip_smul_right, hq, hb]; ring
    have h1 := h (J + μ • θ) (by rw [e1]; linarith) (by rw [e2]; nlinarith [mul_nonneg hμ hT.le])
    rwa [e1, e3, neg_neg, neg_neg] at h1
  have hqpos : 0 < q := by
    by_contra hcon
    rw [not_lt] at hcon
    set R := √(b ^ 2 - q * T2) with hR
    have hR2 : R ^ 2 = b ^ 2 - q * T2 := Real.sq_sqrt (by nlinarith [mul_nonneg (neg_nonneg.2 hcon) hT.le])
    have hRb : b ≤ R := Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg (neg_nonneg.2 hcon) hT.le])
    have hR0 : 0 < R := hb0.trans_le hRb
    set k := n ^ 2 / R with hk
    have hk0 : 0 < k := by positivity
    have hkR : k * R = n ^ 2 := div_mul_cancel₀ _ hR0.ne'
    set μ := (R - b) / T2 + k with hμ
    have hμT : μ * T2 = R - b + k * T2 := by rw [hμ]; field_simp
    have hμ0 : 0 ≤ μ := add_nonneg (div_nonneg (by linarith) hT.le) hk0.le
    -- `|v|² = k (k T² + 2 R)`
    have e1 : q + 2 * μ * b + μ ^ 2 * T2 = k * (k * T2 + 2 * R) := by
      have h1 : (q + 2 * μ * b + μ ^ 2 * T2) * T2 = k * (k * T2 + 2 * R) * T2 := by
        have : (q + 2 * μ * b + μ ^ 2 * T2) * T2 = q * T2 + 2 * (μ * T2) * b + (μ * T2) ^ 2 := by ring
        rw [this, hμT]; linear_combination hR2
      exact mul_right_cancel₀ hT.ne' h1
    have e2 : q + μ * b ≤ k * R := by
      have h1 : (q + μ * b) * T2 ≤ k * R * T2 := by
        have : (q + μ * b) * T2 = q * T2 + (μ * T2) * b := by ring
        rw [this, hμT]
        nlinarith [mul_nonneg hR0.le (sub_nonneg.2 hRb), mul_nonneg (mul_nonneg hk0.le hT.le) (sub_nonneg.2 hRb)]
      exact le_of_mul_le_mul_right h1 hT
    have hpos : 0 < q + 2 * μ * b + μ ^ 2 * T2 := by rw [e1]; positivity
    have h1 := (hv μ hμ0 hpos).trans e2
    rw [e1] at h1
    have h2 : (n * √(k * (k * T2 + 2 * R))) ^ 2 ≤ (k * R) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
    have h3 : n ^ 2 * (k * (k * T2 + 2 * R)) = n ^ 2 * k ^ 2 * T2 + 2 * n ^ 2 * (k * R) := by ring
    rw [h3, hkR] at h2
    have h4 : 0 < n ^ 2 * k ^ 2 * T2 := by positivity
    nlinarith [sq_nonneg n, mul_pos (pow_pos hn 2) (pow_pos hn 2)]
  have hJ : ip g J J < 0 := by rw [hq] at hqpos; linarith
  have hJθ : ip g J θ < 0 := by rw [hb] at hb0; linarith
  refine ⟨hJ, hJθ, ?_⟩
  have h1 := h J hJ hJθ
  have h2 := tlen_pos hJ
  have h3 := tlen_sq hJ
  rw [← h3, Real.sqrt_sq h2.le] at h1
  nlinarith

section A4
variable {P} {L : Law} {Ω : Set (Pt m)} {g : ℕ → Pt m → Mat4} {u : ℕ → Pt m → Vec4} {g' : Pt m → Mat4}

/-- The inequality for the stress, almost everywhere, for currents that converge weakly. -/
theorem stress_all (hΩ : IsOpen Ω) (H : Conv P L Ω g u g') {J : Pt m → Vec4}
    (hJ : ∀ a, D0 Ω (fun n x => L.n (trT P (g n) x) * u n x a) (fun x => J x a)) :
    ∀ᵐ x, x ∈ Ω → ∀ ξ : Vec4, 0 ≤ ip (L.A (g' x) (energy P g' x) (J x)) ξ ξ := by
  have hw := H.lu hΩ (cont_w L)
  have hq := H.lu hΩ (Φ := fun t => L.w t / L.n t) ((cont_w L).div L.smooth_n.continuousOn fun _ ht => (L.n_pos _ ht).ne')
  have h1 := ae_all_iff.2 fun k : ℕ => stress_ae hΩ (TopologicalSpace.denseSeq (Vec4 × ℝ) k).1 (D0.of_lu hΩ hw) hq
    (fun n x hx => (div_mul_cancel₀ _ (L.n_pos _ ((H.sol n).trace_mem x hx)).ne').symm)
    (fun n x hx => (L.w_pos ((H.sol n).trace_mem x hx)).le) (H.stress hΩ _) hJ (TopologicalSpace.denseSeq (Vec4 × ℝ) k).2
  filter_upwards [h1] with x hx hxΩ ξ
  -- by continuity the inequality holds for all `(ξ, c)`
  let F : Vec4 × ℝ → ℝ := fun z => (ip (energy P g' x) z.1 z.1 - L.p (trT P g' x) * ip (g' x)⁻¹ z.1 z.1)
    - 2 * z.2 * (L.w (trT P g' x) / L.n (trT P g' x) * (J x ⬝ᵥ z.1)) + z.2 ^ 2 * L.w (trT P g' x)
  have hF : Continuous F := by
    simp only [F, ip_eq_sum, dotProduct]
    fun_prop
  have hcl : IsClosed {z | 0 ≤ F z} := isClosed_le continuous_const hF
  have hall : ∀ z, 0 ≤ F z := fun z => by
    have h2 : closure (Set.range (TopologicalSpace.denseSeq (Vec4 × ℝ))) ⊆ {z | 0 ≤ F z} :=
      closure_minimal (by rintro _ ⟨k, rfl⟩; exact hx k hxΩ) hcl
    exact h2 (TopologicalSpace.denseRange_denseSeq (Vec4 × ℝ) z)
  have h2 := quad_min (s := ip (energy P g' x) ξ ξ - L.p (trT P g' x) * ip (g' x)⁻¹ ξ ξ)
    (q := L.w (trT P g' x) / L.n (trT P g' x)) (j := J x ⬝ᵥ ξ) (L.w_pos (H.mem x hxΩ)) fun c => hall (ξ, c)
  rw [Conv.A_quad, H.kappa_eq hxΩ]; linarith

/-- The flow condition, almost everywhere, for future directed velocities. `θ` is a continuous timelike field that defines the
future. -/
theorem flow_all (hΩ : IsOpen Ω) (H : Conv P L Ω g u g') {J : Pt m → Vec4}
    (hJ : ∀ a, D0 Ω (fun n x => L.n (trT P (g n) x) * u n x a) (fun x => J x a)) {θ : Pt m → Vec4}
    (hθ : ContinuousOn θ Ω) (hθt : ∀ x ∈ Ω, ip (g' x) (θ x) (θ x) < 0)
    (hfut : ∀ n, ∀ x ∈ Ω, ip (g n x) (θ x) (θ x) < 0 → ip (g n x) (u n x) (θ x) < 0) :
    ∀ᵐ x, x ∈ Ω → ip (g' x) (J x) (J x) < 0 ∧ ip (g' x) (J x) (θ x) < 0 ∧ L.n (trT P g' x) ≤ tlen (g' x) (J x) := by
  have he := H.entry hΩ
  have hn := H.lu hΩ L.smooth_n.continuousOn
  have hθθ := LU.ip he hθ hθ
  -- one constant vector `v`
  have key : ∀ v : Vec4, ∀ᵐ x, x ∈ Ω → ip (g' x) v v < 0 → ip (g' x) v (θ x) < 0 →
      L.n (trT P g' x) * √(-ip (g' x) v v) ≤ -ip (g' x) (J x) v := by
    intro v
    have hvv := LU.ip he (u := fun _ => v) (v := fun _ => v) continuousOn_const continuousOn_const
    have hvθ := LU.ip he (u := fun _ => v) (v := θ) continuousOn_const hθ
    let U : Set (Pt m) := (Ω ∩ (fun x => ip (g' x) v v) ⁻¹' Set.Iio 0) ∩ (Ω ∩ (fun x => ip (g' x) v (θ x)) ⁻¹' Set.Iio 0)
    have hU : IsOpen U := (hvv.cont'.isOpen_inter_preimage hΩ isOpen_Iio).inter
      (hvθ.cont'.isOpen_inter_preimage hΩ isOpen_Iio)
    have hUΩ : U ⊆ Ω := fun x hx => hx.1.1
    have h1 : D0 Ω (fun n x => -1 * (L.n (trT P (g n) x) * ip (g n x) (u n x) v)
        + -1 * (L.n (trT P (g n) x) * √(-ip (g n x) v v)))
        (fun x => -1 * ip (g' x) (J x) v + -1 * (L.n (trT P g' x) * √(-ip (g' x) v v))) :=
      ((D0.ip hΩ he hJ (v := fun _ => v) continuousOn_const).const_mul hΩ (-1)).add
        ((D0.of_lu hΩ (hn.mul (hvv.neg.comp_cont Real.continuous_sqrt))).const_mul hΩ (-1))
    have h2 := (h1.mono hUΩ).ae_nonneg hU fun S hS hSU => by
      have hSΩ := hSU.trans hUΩ
      filter_upwards [hvv.eventually_neg hΩ hS hSΩ fun x hx => (hSU hx).1.2,
        hvθ.eventually_neg hΩ hS hSΩ fun x hx => (hSU hx).2.2,
        hθθ.eventually_neg hΩ hS hSΩ fun x hx => hθt x (hSΩ hx)] with n k1 k2 k3 x hx
      have hxΩ := hSΩ hx
      have hl := (H.sol n).lorentz x hxΩ
      have hu1 := (H.sol n).unit x hxΩ
      have hu0 : ip (g n x) (u n x) (u n x) < 0 := by rw [hu1]; norm_num
      have k4 := same_cone hl hu0 (k1 x hx) (k3 x hx) (hfut n x hxΩ (k3 x hx)) (k2 x hx)
      have k5 := rev_cs hl hu0 v
      rw [hu1] at k5
      have k6 : √(-ip (g n x) v v) ≤ -ip (g n x) (u n x) v :=
        Real.sqrt_le_iff.2 ⟨by linarith, by rw [neg_sq]; linarith⟩
      have k7 := mul_le_mul_of_nonneg_left k6 (L.n_pos _ ((H.sol n).trace_mem x hxΩ)).le
      linarith
    filter_upwards [h2] with x hx hxΩ h3 h4
    have := hx ⟨⟨hxΩ, h3⟩, ⟨hxΩ, h4⟩⟩
    linarith
  have h1 := ae_all_iff.2 fun k : ℕ => key (TopologicalSpace.denseSeq Vec4 k)
  filter_upwards [h1] with x hx hxΩ
  refine cone_dual (H.lorentz x hxΩ).symm (hθt x hxΩ) (L.n_pos _ (H.mem x hxΩ)) fun v hv1 hv2 => ?_
  have c1 : Continuous fun v : Vec4 => ip (g' x) v v := by simp only [ip_eq_sum]; fun_prop
  have c2 : Continuous fun v : Vec4 => ip (g' x) v (θ x) := by simp only [ip_eq_sum]; fun_prop
  have c3 : Continuous fun v : Vec4 => -ip (g' x) (J x) v := by simp only [ip_eq_sum]; fun_prop
  have hO : IsOpen {v : Vec4 | ip (g' x) v v < 0 ∧ ip (g' x) v (θ x) < 0} :=
    (isOpen_lt c1 continuous_const).inter (isOpen_lt c2 continuous_const)
  have hC : IsClosed {v : Vec4 | L.n (trT P g' x) * √(-ip (g' x) v v) ≤ -ip (g' x) (J x) v} :=
    isClosed_le (continuous_const.mul c1.neg.sqrt) c3
  have h2 := (TopologicalSpace.denseRange_denseSeq Vec4).open_subset_closure_inter hO
  refine closure_minimal ?_ hC (h2 ⟨hv1, hv2⟩)
  rintro _ ⟨⟨h3, h4⟩, k, rfl⟩
  exact hx k hxΩ h3 h4

/-- The currents are bounded in `L²(S)` for every compact `S ⊆ Ω`: `|J^a|² = (n²/w) w (u^a)²`, and `w (u^a)²` converges. -/
theorem current_L2 (hΩ : IsOpen Ω) (H : Conv P L Ω g u g') (a : Fin 4) (S : Set (Pt m)) (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    ∃ M : NNReal, ∀ n, ∫⁻ x in S, ‖L.n (trT P (g n) x) * u n x a‖ₑ ^ 2 ≤ M := by
  have h1 : D0 Ω (fun n x => L.n (trT P (g n) x) ^ 2 / L.w (trT P (g n) x)
      * (L.w (trT P (g n) x) * (u n x ⬝ᵥ (Pi.single a 1 : Vec4)) ^ 2)) _ :=
    (H.stress hΩ (Pi.single a 1)).mul_lu hΩ (H.lu hΩ (Φ := fun t => L.n t ^ 2 / L.w t)
      ((L.smooth_n.continuousOn.pow 2).div (cont_w L) fun _ ht => (L.w_pos ht).ne'))
  obtain ⟨M, hM⟩ := h1.bdd S hS hSΩ
  have h2 : BddAbove (Set.range fun n => ∫ x in S, |L.n (trT P (g n) x) ^ 2 / L.w (trT P (g n) x)
      * (L.w (trT P (g n) x) * (u n x ⬝ᵥ (Pi.single a 1 : Vec4)) ^ 2)|) :=
    IsBoundedUnder.bddAbove_range ⟨M, hM⟩
  obtain ⟨M', hM'⟩ := h2
  refine ⟨M'.toNNReal, fun n => ?_⟩
  have h3 := hM' ⟨n, rfl⟩
  have h4 : ∫⁻ x in S, ‖L.n (trT P (g n) x) * u n x a‖ₑ ^ 2 = ∫⁻ x in S, ENNReal.ofReal
      |L.n (trT P (g n) x) ^ 2 / L.w (trT P (g n) x) * (L.w (trT P (g n) x) * (u n x ⬝ᵥ (Pi.single a 1 : Vec4)) ^ 2)| := by
    refine setLIntegral_congr_fun hS.measurableSet fun x hx => ?_
    have hw := (L.w_pos ((H.sol n).trace_mem x (hSΩ hx))).ne'
    have h5 : L.n (trT P (g n) x) ^ 2 / L.w (trT P (g n) x) * (L.w (trT P (g n) x) * (u n x ⬝ᵥ (Pi.single a 1 : Vec4)) ^ 2)
        = (L.n (trT P (g n) x) * u n x a) ^ 2 := by rw [dot_eq]; field_simp
    simp only [h5]
    rw [abs_of_nonneg (sq_nonneg _), Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [h4, ← ofReal_integral_eq_lintegral_ofReal (Integrable.abs (h1.li n S hS hSΩ))
    (Eventually.of_forall fun _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h3

/-- The currents of solutions with measurable velocities are measurable on `Ω`. -/
theorem current_meas (hΩ : IsOpen Ω) (H : Conv P L Ω g u g') {n : ℕ} (hm : AEMeasurable (u n) (volume.restrict Ω)) (a : Fin 4) :
    AEStronglyMeasurable (fun x => L.n (trT P (g n) x) * u n x a) (volume.restrict Ω) :=
  (((H.lu hΩ L.smooth_n.continuousOn).cont n).aestronglyMeasurable hΩ.measurableSet).mul
    ((aemeasurable_pi_iff.1 hm a).aestronglyMeasurable)

/-- Test functions are allowed in `WeakL2loc`. -/
theorem WeakL2loc.test {f : ℕ → Pt m → ℝ} {F : Pt m → ℝ} (h : WeakL2loc Ω f F) {φ : Pt m → ℝ} (hφ : IsTest Ω φ) :
    Tendsto (fun n => ∫ x, f n x * φ x) atTop (𝓝 (∫ x, F x * φ x)) :=
  h φ (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1)
    ⟨tsupport φ, hφ.2.1, hφ.2.2, fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩

/-- Weak convergence of the currents in `L²_loc` gives convergence with bounds in `L¹_loc`. -/
theorem current_d0 (hΩ : IsOpen Ω) (H : Conv P L Ω g u g') (hm : ∀ n, AEMeasurable (u n) (volume.restrict Ω)) {F : Pt m → ℝ}
    (a : Fin 4) (hF : LI Ω F)
    (h : ∀ φ, IsTest Ω φ → Tendsto (fun n => ∫ x, L.n (trT P (g n) x) * u n x a * φ x) atTop (𝓝 (∫ x, F x * φ x))) :
    D0 Ω (fun n x => L.n (trT P (g n) x) * u n x a) F := by
  refine (H.dom hΩ a).of_dom (fun n S hS hSΩ => ?_) hF (fun n x hx => H.dom_le a n hx) h
  refine Integrable.mono' ((H.dom hΩ a).li n S hS hSΩ)
    ((current_meas hΩ H (hm n) a).mono_measure (Measure.restrict_mono hSΩ le_rfl))
    (ae_restrict_of_forall_mem hS.measurableSet fun x hx => ?_)
  rw [Real.norm_eq_abs]; exact H.dom_le a n (hSΩ hx)

/-- **Theorem C (converse, with the current), for every law in the sense of `Law`.** Let `(g_n, u_n)` be exact solutions for the law `L` on `Ω`
(properties 1 and 2 of Theorem A) with measurable `u_n`, let `g_n → g` in `C¹_loc(Ω)` with a Lorentzian `g ∈ C²(Ω)`, and
`t_n → t = tr T[g]` locally uniformly with `t(Ω) ⊆ I` (these are the hypotheses `H : Conv P L Ω g u g'`; in
`theoremC_text`, file `ClosureText.lean`, the limit of the `t_n` is any continuous function, and `t = tr T[g]` is proved). Let `θ` be a continuous
vector field on `Ω`, timelike for `g`, that defines the future, and let the `u_n` be future directed: `g_n(u_n, θ) < 0` where `θ`
is timelike for `g_n`. Then there are a subsequence and a measurable vector field `J`, bounded almost everywhere on compact subsets of `Ω`, such that

* the currents `n(t_n) u_n` of the subsequence converge to `J` weakly in `L²_loc(Ω)`;
* `∇_a J^a = 0` in the sense of distributions;
* almost everywhere in `Ω`: `T - p(t) g⁻¹ - κ(t) J J ≥ 0`, `J` is timelike and future directed, and `|J| ≥ n(t)`. -/
theorem theoremA4 (hΩ : IsOpen Ω) (H : Conv P L Ω g u g') (hm : ∀ n, AEMeasurable (u n) (volume.restrict Ω))
    {θ : Pt m → Vec4} (hθ : ContinuousOn θ Ω) (hθt : ∀ x ∈ Ω, ip (g' x) (θ x) (θ x) < 0)
    (hfut : ∀ n, ∀ x ∈ Ω, ip (g n x) (θ x) (θ x) < 0 → ip (g n x) (u n x) (θ x) < 0) :
    ∃ (s : ℕ → ℕ) (J : Pt m → Vec4), StrictMono s ∧
      (∀ a, AEStronglyMeasurable (fun x => J x a) (volume.restrict Ω)) ∧
      (∀ S, IsCompact S → S ⊆ Ω → ∃ M : ℝ, ∀ᵐ x, x ∈ S → ∀ a, |J x a| ≤ M) ∧
      (∀ a, WeakL2loc Ω (fun k x => current P L (g (s k)) (u (s k)) x a) (fun x => J x a)) ∧
      (∀ φ, IsTest Ω φ → ∫ x, ∑ a, dens g' J x a * pd P a φ x = 0) ∧
      ∀ᵐ x, x ∈ Ω → (L.A (g' x) (energy P g' x) (J x)).PosSemidef ∧ ip (g' x) (J x) (J x) < 0 ∧
        ip (g' x) (J x) (θ x) < 0 ∧ L.n (trT P g' x) ≤ tlen (g' x) (J x) := by
  obtain ⟨s, hs, J, hJ⟩ := weak_compact_vec hΩ (f := fun n x a => L.n (trT P (g n) x) * u n x a)
    (fun a n => current_meas hΩ H (hm n) a) (current_L2 hΩ H)
  have hsa := hs.tendsto_atTop
  have H' : Conv P L Ω (fun k => g (s k)) (fun k => u (s k)) g' := by
    refine ⟨fun k => H.sol (s k), H.smooth, H.lorentz, fun a b => ⟨?_, fun c => ?_⟩, ?_, H.mem⟩
    · exact fun U hU x hx => ((H.lim a b).1 U hU x hx).imp fun t ht => ⟨ht.1, hsa.eventually ht.2⟩
    · exact fun U hU x hx => ((H.lim a b).2 c U hU x hx).imp fun t ht => ⟨ht.1, hsa.eventually ht.2⟩
    · exact fun U hU x hx => (H.tr U hU x hx).imp fun t ht => ⟨ht.1, hsa.eventually ht.2⟩
  have hLI : ∀ a, LI Ω fun x => J x a := fun a S hS hSΩ => by
    have : IsFiniteMeasure (volume.restrict S : Measure (Pt m)) := ⟨by simpa using hS.measure_lt_top⟩
    exact ((hJ a).2.1 S hS hSΩ).integrable one_le_two
  have hD : ∀ a, D0 Ω (fun k x => L.n (trT P (g (s k)) x) * u (s k) x a) (fun x => J x a) := fun a =>
    current_d0 hΩ H' (fun k => hm (s k)) a (hLI a) fun φ hφ => (hJ a).2.2.test hφ
  have h1 := stress_all hΩ H' hD
  have h2 := flow_all hΩ H' hD hθ hθt fun k => hfut (s k)
  refine ⟨s, J, hs, fun a => (hJ a).1.restrict, fun S hS hSΩ => ?_, fun a => (hJ a).2.2,
    conserved_limit hΩ (H'.entry hΩ) hD fun k => (H.sol (s k)).conserved, ?_⟩
  · -- `κ (J^a)² ≤ (T - p g⁻¹)^{aa}`
    have hB : ∀ a : Fin 4, ∃ B, 1 ≤ B ∧ ∀ x ∈ S, |1 + (ip (energy P g' x) (Pi.single a 1) (Pi.single a 1)
        - L.p (trT P g' x) * ip (g' x)⁻¹ (Pi.single a 1) (Pi.single a 1)) / L.κ (trT P g' x)| ≤ B := fun a => by
      refine exists_bound hS ((continuousOn_const.add ((H.stress_cont hΩ _).div ?_ fun x hx =>
        (L.κ_pos (H.mem x hx)).ne')).mono hSΩ)
      exact (H.lu hΩ (Φ := L.κ) ((cont_w L).div (L.smooth_n.continuousOn.pow 2) fun t ht =>
        (pow_pos (L.n_pos t ht) 2).ne')).cont'
    choose B hB1 hB2 using hB
    refine ⟨∑ a, B a, ?_⟩
    filter_upwards [h1] with x hx hxS a
    have hxΩ := hSΩ hxS
    have h3 := hx hxΩ (Pi.single a 1)
    rw [Conv.A_quad, dot_eq] at h3
    have hκ := L.κ_pos (H.mem x hxΩ)
    have h4 : J x a ^ 2 ≤ (ip (energy P g' x) (Pi.single a 1) (Pi.single a 1)
        - L.p (trT P g' x) * ip (g' x)⁻¹ (Pi.single a 1) (Pi.single a 1)) / L.κ (trT P g' x) := by
      rw [le_div_iff₀ hκ]; linarith
    have h5 : |J x a| ≤ 1 + J x a ^ 2 := by
      rw [← sq_abs]; nlinarith [sq_nonneg (|J x a| - 1), abs_nonneg (J x a)]
    have h6 : B a ≤ ∑ a, B a := Finset.single_le_sum (fun a _ => zero_le_one.trans (hB1 a)) (Finset.mem_univ a)
    exact (h5.trans (by linarith)).trans (((le_abs_self _).trans (hB2 a x hxS)).trans h6)
  · filter_upwards [h1, h2] with x h3 h4 hx
    exact ⟨posSemidef_of_ip (H.A_symm hΩ hx) (h3 hx), h4 hx⟩

/-- **The convergence in Theorem A is of the kind of Theorem C:** if the currents converge as distributions to a continuous `J`,
then they converge weakly in `L²_loc(Ω)` (they are bounded in `L²_loc`, and every weak limit is `J`). -/
theorem weakL2_of_limit (hΩ : IsOpen Ω) (H : Conv P L Ω g u g') (hm : ∀ n, AEMeasurable (u n) (volume.restrict Ω))
    {J : Pt m → Vec4} (hJ : ContinuousOn J Ω)
    (h : ∀ φ, IsTest Ω φ → ∀ a, Tendsto (fun n => ∫ x, current P L (g n) (u n) x a * φ x) atTop (𝓝 (∫ x, J x a * φ x)))
    (a : Fin 4) : WeakL2loc Ω (fun n x => current P L (g n) (u n) x a) (fun x => J x a) := by
  intro ψ hψ hS
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨s, hs, F, -, h2, h3⟩ := weak_compact_loc hΩ (f := fun k x => L.n (trT P (g (ns k)) x) * u (ns k) x a)
    (fun k => current_meas hΩ H (hm (ns k)) a) fun S hS hSΩ => (current_L2 hΩ H a S hS hSΩ).imp fun M hM k => hM (ns k)
  refine ⟨s, ?_⟩
  have hFI : LI Ω F := fun S hS hSΩ => by
    have : IsFiniteMeasure (volume.restrict S : Measure (Pt m)) := ⟨by simpa using hS.measure_lt_top⟩
    exact (h2 S hS hSΩ).integrable one_le_two
  have hJI : LI Ω fun x => J x a := LI.of_cont (continuousOn_pi.1 hJ a)
  have hD : LI Ω fun x => F x - J x a := fun S hS hSΩ => (hFI S hS hSΩ).sub (hJI S hS hSΩ)
  have h4 : ∀ᵐ x, x ∈ Ω → F x - J x a = 0 := by
    refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((locallyIntegrableOn_iff hΩ.isLocallyClosed).2 fun S hSΩ hS => hD S hS hSΩ) fun φ k1 k2 k3 => ?_
    have hφ : IsTest Ω φ := ⟨k1, k2, k3⟩
    have h5 : ∫ x, F x * φ x = ∫ x, J x a * φ x :=
      tendsto_nhds_unique (h3.test hφ) ((h φ hφ a).comp (hns.comp hs.tendsto_atTop))
    have h6 : ∫ x, φ x • (F x - J x a) = (∫ x, F x * φ x) - ∫ x, J x a * φ x := by
      rw [← integral_sub (hFI.int_test k1.continuous k2 k3) (hJI.int_test k1.continuous k2 k3)]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [smul_eq_mul]; ring)
    rw [h6, h5, sub_self]
  have h7 : ∫ x, J x a * ψ x = ∫ x, F x * ψ x := by
    obtain ⟨S, -, hSΩ, h0⟩ := hS
    refine integral_congr_ae ?_
    filter_upwards [h4] with x hx
    by_cases hxS : x ∈ S
    · rw [sub_eq_zero.1 (hx (hSΩ hxS))]
    · rw [h0 x hxS, mul_zero, mul_zero]
  rw [h7]
  exact h3 ψ hψ hS

/-- **A strict subsolution is a limit of exact solutions with weakly convergent currents**, for every law (for the direction of
time, which Theorem C also needs, see `weakL2_oriented` in `ClosureOriented`): there are exact solutions
`(g_n, u_n)` with continuous `u_n`, `g_n → g` in `C¹_loc`, `t_n → t` locally uniformly and `n(t_n) u_n → J` weakly in `L²_loc`. -/
theorem weakL2_of_strictSub (hP : Dirs P) (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J : Pt m → Vec4} (h : StrictSub P L Ω g J) :
    ∃ (gs : ℕ → Pt m → Mat4) (us : ℕ → Pt m → Vec4), Conv P L Ω gs us g ∧ (∀ n, ContinuousOn (us n) Ω) ∧
      ∀ a, WeakL2loc Ω (fun n x => current P L (gs n) (us n) x a) (fun x => J x a) := by
  obtain ⟨gs, us, h1, h2, h3, h4⟩ := isLimitT_of_strictSub hP hΩ h
  have H : Conv P L Ω gs us g :=
    ⟨fun n => (h1 n).1, h.smooth_g.of_le (by norm_cast), h.lorentz, h2, h3, fun x hx => (h.strict x hx).mem⟩
  exact ⟨gs, us, H, fun n => (h1 n).2,
    weakL2_of_limit hΩ H (fun n => ((h1 n).2.aestronglyMeasurable hΩ.measurableSet).aemeasurable) h.smooth_J.continuousOn h4⟩

end A4

/-- **Theorem D(a) for a law with affine pressure.** If `p(t) = α t + β` on `I` and `(g_n, u_n)` are exact solutions for the law `L`
with any `u_n`, `g_n → g` in `C¹_loc(Ω)`, then `T - (α t + β) g⁻¹` is positive semidefinite and `-tr (T - (α t + β) g⁻¹) ≥ 0` on `Ω`,
where `t = tr T[g]` (this number may lie outside of `I`). -/
theorem limit_affine_law {P : Fin 4 → Pt m} (L : Law) {α β : ℝ} (hp : ∀ t ∈ L.I, L.p t = α * t + β) {Ω : Set (Pt m)}
    (hΩ : IsOpen Ω) {g : ℕ → Pt m → Mat4} {u : ℕ → Pt m → Vec4} {g' : Pt m → Mat4} (h : ∀ n, IsFluid P L Ω (g n) (u n))
    (hg' : ContDiffOn ℝ 2 g' Ω) (hl' : ∀ x ∈ Ω, IsLorentzian (g' x)) (hlim : C1Lim P Ω g g') :
    ∀ x ∈ Ω, (energy P g' x - (α * trT P g' x + β) • (g' x)⁻¹).PosSemidef ∧
      0 ≤ -gtr (g' x) (energy P g' x - (α * trT P g' x + β) • (g' x)⁻¹) := by
  have h1 := limit_affine hΩ α β (w := fun n x => L.w (trT P (g n) x)) (u := u) (fun n => (h n).metric_C2)
    (fun n => (h n).lorentz) (fun n x hx => (L.w_pos ((h n).trace_mem x hx)).le)
    (fun n x hx => by rw [← hp _ ((h n).trace_mem x hx)]; exact (h n).energy_eq hx) hg' hl' hlim
  exact fun x hx => ⟨h1.1 x hx, h1.2 (fun n x hx => by rw [(h n).unit x hx]; norm_num) x hx⟩

/-- The notions are not empty: the Friedmann universe with pressure of `Sanity` is a limit of exact dust solutions. -/
example : exΩ.Nonempty ∧ IsLimit std Law.dust exΩ exg exJ :=
  ⟨strictSub_frw.2.1, (isLimitT_of_strictSub dirs_std strictSub_frw.1 strictSub_frw.2.2).isLimit⟩

end Closure
end Flexibility
