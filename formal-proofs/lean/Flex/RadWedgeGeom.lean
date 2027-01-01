import Flex.RadShockStatement
import Flex.ExactOriented

/-!
# The wedge behind a radiation shock: geometry near the shock point

Package 4 of `RadShockStatement.lean`, preparations.

* `RadSolution.mono`, `RadSolution.weakDiv`, `RadSolution.einstein_all`: restriction, the entropy current, and Einstein's equations at
  every point of an open set where the solution is smooth.
* `exists_direction`: the time direction `V` and the slope `κ` of the second wall.
* `WedgeData`, `exists_wedgeData`: in a small ball around the shock point all signs are fixed, with constants.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
open Exact Shock Loc

variable {Λ : ℝ} {M M' : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4}

/-! ## 1. Radiation solutions on open subsets -/

/-- A radiation solution on `M` is one on every subset. -/
theorem RadSolution.mono (h : RadSolution Λ M g p u) (hs : M' ⊆ M) : RadSolution Λ M' g p u where
  c11 a b := ⟨(h.c11 a b).diff.mono hs, (h.c11 a b).lip.mono hs⟩
  lorentz x hx := h.lorentz x (hs hx)
  unit x hx := h.unit x (hs hx)
  nonneg x hx := h.nonneg x (hs hx)
  meas_p := h.meas_p.mono_measure (Measure.restrict_mono hs le_rfl)
  meas_u := h.meas_u.mono_measure (Measure.restrict_mono hs le_rfl)
  bdd x hx := by
    obtain ⟨K, r, hr, h1⟩ := h.bdd x (hs hx)
    exact ⟨K, r, hr, fun y hy hyM => h1 y hy (hs hyM)⟩
  einstein_eq := h.einstein_eq.mono fun x hx hxM => hx (hs hxM)
  entropy φ hφ := h.entropy φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hs⟩

lemma RadSolution.contDiffOn (h : RadSolution Λ M g p u) (hM : IsOpen M) : ContDiffOn ℝ 1 g M :=
  contDiffOn_mat.2 fun a b => (h.c11 a b).contDiffOn hM

lemma continuous_rpow34 : Continuous fun t : ℝ => t ^ (3 / 4 : ℝ) := Real.continuous_rpow_const (by norm_num)

/-- The entropy current as a density is locally integrable and has nonnegative divergence. -/
theorem RadSolution.weakDiv (h : RadSolution Λ M g p u) (hM : IsOpen M) : WeakDivNonneg M (dens g (entropyVec p u)) := by
  refine ⟨?_, fun φ hφ hφ0 => ?_⟩
  · have h1 : ∀ a, LocallyIntegrableOn (fun x => dens g (entropyVec p u) x a) M := fun a => by
      refine dens_locInt hM (h.contDiffOn hM).continuousOn ((continuous_rpow34.comp_aestronglyMeasurable h.meas_p).smul h.meas_u)
        (fun x hx => ?_) a
      obtain ⟨K, r, hr, hK⟩ := h.bdd x hx
      refine ⟨K ^ (3 / 4 : ℝ) * K, r, hr, fun y hy hyM => ?_⟩
      obtain ⟨h2, h3⟩ := hK y hy hyM
      have h4 := h.nonneg y hyM
      show ‖(p y) ^ (3 / 4 : ℝ) • u y‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h4 _)]
      exact mul_le_mul (Real.rpow_le_rpow h4 h2 (by norm_num)) h3 (norm_nonneg _) (Real.rpow_nonneg (h4.trans h2) _)
    intro x hx
    choose t ht hi using fun a => h1 a x hx
    refine ⟨⋂ a, t a, (Filter.iInter_mem).2 ht, ?_⟩
    exact Integrable.of_eval fun a => (hi a).mono_set (Set.iInter_subset _ _)
  · simp only [Shock.fderiv_eq_sum_pd]
    exact h.entropy φ hφ hφ0

/-- Only the values in the open set `A` matter. -/
theorem weakDiv_congr {A : Set (Pt 4)} (hA : IsOpen A) {w w' : Pt 4 → Pt 4} (h : WeakDivNonneg A w)
    (he : ∀ x ∈ A, w' x = w x) : WeakDivNonneg A w' := by
  refine ⟨fun x hx => ?_, fun φ hφ hφ0 => ?_⟩
  · obtain ⟨t, ht, hi⟩ := h.locInt x hx
    refine ⟨t ∩ A, inter_mem ht self_mem_nhdsWithin, (hi.mono_set Set.inter_subset_left).congr ?_⟩
    refine ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right ?_
    exact (ae_restrict_iff' hA.measurableSet).2 (Eventually.of_forall fun y hy => (he y hy).symm)
  · have h1 := h.le φ hφ hφ0
    have h2 : ∀ x, fderiv ℝ φ x (w' x) = fderiv ℝ φ x (w x) := fun x => by
      by_cases hx : x ∈ tsupport φ
      · rw [he x (hφ.2.2 hx)]
      · rw [fderiv_of_notMem_tsupport ℝ hx]; simp
    simp only [h2]; exact h1

/-- On an open set where the solution is smooth Einstein's equations hold at every point. -/
theorem RadSolution.einstein_all (h : RadSolution Λ M g p u) {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) (hs : Ω ⊆ M)
    (hg : ContDiffOn ℝ ∞ g Ω) (hp : ContinuousOn p Ω) (hu : ContinuousOn u Ω) : ∀ x ∈ Ω, ∀ a b, einstein std g x a b
      = 8 * Real.pi * (4 * p x * (u x a * u x b) + p x * (g x)⁻¹ a b) - Λ * (g x)⁻¹ a b := by
  have hdet : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (h.lorentz x (hs hx)).isUnit_det.ne_zero
  have hE := (contDiffOn_energy std hΩ hg hdet).1
  have hi := contDiffOn_inv hg hdet
  have hpi : (8 * Real.pi : ℝ) ≠ 0 := by positivity
  intro x hx a b
  have huc : ∀ a, ContinuousOn (fun x => u x a) Ω := fun a => (continuous_apply a).comp_continuousOn hu
  have hic := (contDiffOn_entry hi a b).continuousOn
  refine eq_of_ae hΩ (A := fun x => einstein std g x a b) (B := fun x => 8 * Real.pi * (4 * p x * (u x a * u x b)
    + p x * (g x)⁻¹ a b) - Λ * (g x)⁻¹ a b) ?_ ?_ (h.einstein_eq.mono fun y hy hyΩ => hy (hs hyΩ) a b) x hx
  · refine ((contDiffOn_entry hE a b).continuousOn.const_mul (8 * Real.pi)).congr fun y _ => ?_
    show einstein std g y a b = 8 * Real.pi * energy std g y a b
    rw [energy, Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hpi]
  · exact (continuousOn_const.mul (((continuousOn_const.mul hp).mul ((huc a).mul (huc b))).add (hp.mul hic))).sub
      (continuousOn_const.mul hic)

/-! ## 2. Tools -/

/-- A function that is smooth near `q` is equal near `q` to a function that is smooth everywhere. -/
lemma exists_smooth_ext {F : Pt 4 → ℝ} {U : Set (Pt 4)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {q : Pt 4} (hq : q ∈ U) :
    ∃ F' : Pt 4 → ℝ, ContDiff ℝ ∞ F' ∧ F' =ᶠ[𝓝 q] F := by
  obtain ⟨θ, h1, -, -, h2, V, hV, hqV, h3⟩ := exists_cutoff isCompact_singleton hU (Set.singleton_subset_iff.2 hq)
  refine ⟨fun x => θ x • F x, contDiff_cutoff_smul hU h1 h2 hF, ?_⟩
  filter_upwards [hV.mem_nhds (hqV rfl)] with x hx
  rw [h3 x hx, one_smul]

/-- A function increases along a line in a convex set where its derivative in this direction is positive. -/
lemma le_ray {f : Pt 4 → ℝ} (hf : ContDiff ℝ ∞ f) {B : Set (Pt 4)} (hB : Convex ℝ B) {v : Pt 4}
    (hv : ∀ x ∈ B, 0 < fderiv ℝ f x v) {x : Pt 4} {s : ℝ} (hx : x ∈ B) (hs : 0 ≤ s) (hxs : x + s • v ∈ B) :
    f x ≤ f (x + s • v) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f (x + t • v) v) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v t := by simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h1
  have hm : ∀ t ∈ Set.Icc (0:ℝ) s, x + t • v ∈ B := fun t ht => by
    rcases hs.eq_or_lt with h0 | h0
    · have : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1
      rw [this, zero_smul, add_zero]; exact hx
    · have h1 := hB hx hxs (a := 1 - t / s) (b := t / s) (by rw [sub_nonneg, div_le_one h0]; exact ht.2) (div_nonneg ht.1 hs)
        (by ring)
      have h2 : (1 - t / s) • x + (t / s) • (x + s • v) = x + t • v := by
        rw [smul_add, smul_smul, div_mul_cancel₀ _ h0.ne', ← add_assoc, ← add_smul]; simp
      rwa [h2] at h1
  have h3 : MonotoneOn (fun t : ℝ => f (x + t • v)) (Set.Icc 0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hd t).deriv]
    exact (hv _ (hm t (interior_subset ht))).le
  simpa using h3 (Set.left_mem_Icc.2 hs) (Set.right_mem_Icc.2 hs) hs

/-- The linear form `v ↦ -g(V, v)`. -/
def timeL (G : Mat4) (V : Vec4) : Pt 4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun v => -ip G V v
    map_add' := fun v w => by rw [ip_add_right]; ring
    map_smul' := fun c v => by rw [ip_smul_right]; simp }

@[simp] lemma timeL_apply (G : Mat4) (V : Vec4) (v : Pt 4) : timeL G V v = -ip G V v := rfl

lemma ip_e0 {G : Mat4} (hN : NullG G) (v : Vec4) : ip G (std 0) v = -v 1 := by
  rw [ip_eq_sum]
  simp only [std, Pi.single_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_zero]
  rw [Finset.sum_comm]
  simp [hN _]

/-- **The time direction and the slope of the second wall.** `A` is the derivative of `F` at the shock
point. With `t(x) = -g(V, x - q)`: `t` is a time function, `u` crosses `F = κ t` as it crosses `F = 0`, `∂_0` in the other sense. -/
theorem exists_direction {G : Mat4} {v : Vec4} {A : Pt 4 →L[ℝ] ℝ} (hG : IsLorentzian G) (hN : NullG G) (hv : ip G v v = -1)
    (hA : 0 < A v) (h0 : 0 < A (std 0)) (h1 : A (std 0) < 2 * v 1 * A v) :
    ∃ (V : Vec4) (κ : ℝ), 0 < κ ∧ ip G V V < 0 ∧ 0 < timeL G V v ∧ κ * timeL G V v < A v ∧
      A (std 0) < κ * timeL G V (std 0) := by
  set c := A v with hc
  set m := A (std 0) with hm
  set μ := v 1 with hμ
  have hμ0 : 0 < μ := by
    by_contra h
    have := mul_nonneg (neg_nonneg.2 (not_lt.1 h)) hA.le
    nlinarith
  have e1 : ip G (std 0) v = -μ := ip_e0 hN v
  have e2 : ip G v (std 0) = -μ := by rw [ip_comm hG.symm]; exact e1
  have e3 : ip G (std 0) (std 0) = 0 := by rw [ip_e0 hN]; simp [std]
  have hmc : 0 < μ * c := mul_pos hμ0 hA
  set β := max (1 / 2) (m / (2 * (μ * c))) with hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hβ1 : β < 1 := max_lt (by norm_num) (by rw [div_lt_one (by positivity)]; linarith)
  have hβ2 : m ≤ 2 * (β * (μ * c)) := by
    have h2 : m / (2 * (μ * c)) ≤ β := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at h2; linarith
  set V : Vec4 := (1 + β) • v - (β / μ) • std 0 with hV
  have hVl : ∀ w, ip G V w = (1 + β) * ip G v w - β / μ * ip G (std 0) w := fun w => by
    rw [hV, ip_sub_left, ip_smul_left, ip_smul_left]
  have hdiv : β / μ * μ = β := div_mul_cancel₀ _ hμ0.ne'
  have f1 : ip G V v = -1 := by rw [hVl, hv, e1]; linear_combination hdiv
  have f2 : ip G V (std 0) = -((1 + β) * μ) := by rw [hVl, e2, e3]; ring
  have f3 : ip G V V = β ^ 2 - 1 := by
    have h2 : ip G V V = (1 + β) * ip G V v - β / μ * ip G V (std 0) := by
      conv_lhs => rw [hV]
      rw [← hV, ip_sub_right, ip_smul_right, ip_smul_right]
    rw [h2, f1, f2]; linear_combination (1 + β) * hdiv
  set k := (1 + β) * μ with hk
  have hk0 : 0 < k := by positivity
  have hkc : m / k < c := by
    rw [div_lt_iff₀ hk0]
    nlinarith
  refine ⟨V, (m / k + c) / 2, by positivity, by rw [f3]; nlinarith, by rw [timeL_apply, f1]; norm_num, ?_, ?_⟩
  · rw [timeL_apply, f1]; linarith
  · rw [timeL_apply, f2, neg_neg]
    have h2 : m / k * k = m := div_mul_cancel₀ _ hk0.ne'
    have h3 : m < c * k := (div_lt_iff₀ hk0).1 hkc
    nlinarith

/-! ## 3. The data near the shock point -/

/-- **The situation in the ball `|x - q| < r`** (maximum norm). `F'` is smooth everywhere and equal to `F` in the ball; the time
function is `t(x) = L(x - q)`; the wedge is `0 < F' < κ t`. `B` bounds the values behind the shock; `c, θ₀` are the constants for the
flux ahead of the shock. -/
structure WedgeData (M N : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) (F : Pt 4 → ℝ) (U : Set (Pt 4))
    (gb : Pt 4 → Mat4) (pb : Pt 4 → ℝ) (ub : Pt 4 → Vec4) (q : Pt 4) (F' : Pt 4 → ℝ) (L : Pt 4 →L[ℝ] ℝ)
    (κ r c θ₀ B : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F'
  κ_pos : 0 < κ
  r_pos : 0 < r
  c_pos : 0 < c
  θ_pos : 0 < θ₀
  B_ge : 1 ≤ B
  mem : ∀ x ∈ Metric.ball q r, x ∈ U ∩ M ∩ N ∧ F' x = F x
  up : ∀ x ∈ Metric.ball q r, 0 < fderiv ℝ F' x (std 0)
  down : ∀ x ∈ Metric.ball q r, fderiv ℝ F' x (std 0) < κ * L (std 0)
  leave : ∀ x ∈ Metric.ball q r, κ * L (ub x) < fderiv ℝ F' x (ub x)
  time_u : ∀ x ∈ Metric.ball q r, 0 < L (ub x)
  time : ∀ x ∈ Metric.ball q r, ip (g x)⁻¹ (fun a => L (std a)) (fun a => L (std a)) < 0
  det : ∀ x ∈ Metric.ball q r, (gb x).det ≠ 0
  bound : ∀ x ∈ Metric.ball q r, B⁻¹ ≤ pb x ∧ pb x ≤ B ∧ MLe (gb x) B ∧ MLe (gb x)⁻¹ B ∧ VLe (ub x) B
  ahead : ∀ x ∈ Metric.ball q r, F x < 0 → ∀ θ, |θ| < θ₀ →
    fderiv ℝ F' x (dens g (entropyVec p u) x - (1 - θ) • dens gb (entropyVec pb ub) x)
      ≤ -(c * ‖dens g (entropyVec p u) x - (1 - θ) • dens gb (entropyVec pb ub) x‖)

lemma dens_eq_smul (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) (x : Pt 4) :
    dens g (entropyVec p u) x = (√|(g x).det| * p x ^ (3 / 4 : ℝ)) • u x := by
  ext a; simp only [dens, entropyVec, Pi.smul_apply, smul_eq_mul]; ring

/-- `t(x) = L(x - q)` has the derivative `L`. -/
lemma time_hasFDerivAt (L : Pt 4 →L[ℝ] ℝ) (q x : Pt 4) : HasFDerivAt (fun x => L (x - q)) L x := by
  have h := L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const q)
  rwa [ContinuousLinearMap.comp_id] at h

variable {F : Pt 4 → ℝ} {U N : Set (Pt 4)} {gb : Pt 4 → Mat4} {pb : Pt 4 → ℝ} {ub : Pt 4 → Vec4} {pa : Pt 4 → ℝ}
  {ua : Pt 4 → Vec4} {q : Pt 4}

/-- **The values behind the shock at the shock point itself**, by continuity. (In every coordinate system.) -/
theorem RadShockPoint.at_q (h : RadShockPoint g p u F U gb pb ub pa ua q) (hM : IsOpen M) (hS : RadSolution Λ M g p u)
    (hq : q ∈ M) : gb q = g q ∧ IsLorentzian (gb q) ∧ ip (gb q) (ub q) (ub q) = -1 := by
  have hUq := h.isOpen_U.mem_nhds h.mem_U
  have hMq := hM.mem_nhds hq
  obtain ⟨F', hF', hFF⟩ := exists_smooth_ext h.isOpen_U h.smooth_F h.mem_U
  have hdF : fderiv ℝ F' q = fderiv ℝ F q := hFF.fderiv_eq
  have hF0 : F' q = 0 := hFF.self_of_nhds.trans h.F_q
  have cg : ContinuousAt gb q := h.smooth_g.continuousOn.continuousAt hUq
  have cg' : ContinuousAt g q := (hS.contDiffOn hM).continuousOn.continuousAt hMq
  have cu : ContinuousAt ub q := h.smooth_u.continuousOn.continuousAt hUq
  have hr0 : Tendsto (fun t : ℝ => q + t • ub q) (𝓝[>] 0) (𝓝 q) := by
    have h1 : Continuous fun t : ℝ => q + t • ub q := by fun_prop
    simpa using (h1.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hrF : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < F' (q + t • ub q) :=
    eventually_pos_ray hF' hF0 (by rw [hdF]; exact h.cross)
  have hray : ∀ᶠ t in 𝓝[>] (0:ℝ), q + t • ub q ∈ U ∩ M ∧ 0 < F (q + t • ub q) := by
    filter_upwards [hrF, hr0.eventually hUq, hr0.eventually hMq, hr0.eventually hFF] with t a1 a2 a3 a4
    exact ⟨⟨a2, a3⟩, by rw [← a4]; exact a1⟩
  have hgq : gb q = g q := by
    refine tendsto_nhds_unique ((cg.tendsto.comp hr0).congr' ?_) (cg'.tendsto.comp hr0)
    filter_upwards [hray] with t ht using ((h.eq_b _ ht.1.1 ht.2).1).symm
  refine ⟨hgq, hgq ▸ hS.lorentz q hq, ?_⟩
  refine tendsto_nhds_unique ((tendsto_ip cg.tendsto cu.tendsto cu.tendsto).comp hr0) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hray] with t ht
  have h2 := hS.unit _ ht.1.2
  obtain ⟨e1, -, e3⟩ := h.eq_b _ ht.1.1 ht.2
  rw [e1, e3] at h2
  exact h2.symm

/-- **The first step.** The data exist at every radiation shock point in null coordinates with `0 < ∂_0F < 2 u¹ u(F)`. -/
theorem exists_wedgeData (hM : IsOpen M) (hS : RadSolution Λ M g p u) (hq : q ∈ M)
    (h : RadShockPoint g p u F U gb pb ub pa ua q) (hN : ∀ x ∈ U, NullG (gb x)) (h0 : 0 < pd std 0 F q)
    (h1 : pd std 0 F q < 2 * ub q 1 * fderiv ℝ F q (ub q)) (hNq : N ∈ 𝓝 q) :
    ∃ (F' : Pt 4 → ℝ) (L : Pt 4 →L[ℝ] ℝ) (κ r c θ₀ B : ℝ), WedgeData M N g p u F U gb pb ub q F' L κ r c θ₀ B := by
  have hUq := h.isOpen_U.mem_nhds h.mem_U
  have hMq := hM.mem_nhds hq
  obtain ⟨F', hF', hFF⟩ := exists_smooth_ext h.isOpen_U h.smooth_F h.mem_U
  have hdF : fderiv ℝ F' q = fderiv ℝ F q := hFF.fderiv_eq
  have hF0 : F' q = 0 := hFF.self_of_nhds.trans h.F_q
  have cg : ContinuousAt gb q := h.smooth_g.continuousOn.continuousAt hUq
  have cg' : ContinuousAt g q := (hS.contDiffOn hM).continuousOn.continuousAt hMq
  have cp : ContinuousAt pb q := h.smooth_p.continuousOn.continuousAt hUq
  have cu : ContinuousAt ub q := h.smooth_u.continuousOn.continuousAt hUq
  have cpa : ContinuousAt pa q := h.cont_pa.continuousAt hUq
  have cua : ContinuousAt ua q := h.cont_ua.continuousAt hUq
  obtain ⟨hgq, hl, huq⟩ := h.at_q hM hS hq
  have hdq : (gb q).det ≠ 0 := hl.isUnit_det.ne_zero
  -- the direction
  obtain ⟨V, κ, hκ, k1, k2, k3, k4⟩ := exists_direction hl (hN q h.mem_U) huq h.cross h0 h1
  set L := timeL (gb q) V with hL
  have hξ : (fun a => L (std a)) = -(gb q *ᵥ V) := by
    funext a
    rw [hL, timeL_apply, ip_comm hl.symm]
    simp [ip, std]
  have hξ0 : ip (g q)⁻¹ (fun a => L (std a)) (fun a => L (std a)) < 0 := by
    have h2 : ip (gb q)⁻¹ (gb q *ᵥ V) (gb q *ᵥ V) = ip (gb q) V V := by
      rw [ip, inv_mulVec_mulVec hl.isUnit_det, dotProduct_comm]; rfl
    rw [← hgq, hξ, ip_neg_left, ip_neg_right, neg_neg, h2]
    exact k1
  -- continuity
  have cd : Continuous (fderiv ℝ F') := hF'.continuous_fderiv (by simp)
  have cd0 : Tendsto (fun x => fderiv ℝ F' x (std 0)) (𝓝 q) (𝓝 (fderiv ℝ F q (std 0))) := by
    rw [← hdF]; exact (cd.clm_apply continuous_const).tendsto q
  have cd1 : Tendsto (fun x => fderiv ℝ F' x (ub x)) (𝓝 q) (𝓝 (fderiv ℝ F q (ub q))) := by
    rw [← hdF]; exact (cd.continuousAt.clm_apply cu).tendsto
  have cL : Tendsto (fun x => L (ub x)) (𝓝 q) (𝓝 (L (ub q))) := (L.continuous.tendsto _).comp cu.tendsto
  have ci : Tendsto (fun x => ip (g x)⁻¹ (fun a => L (std a)) (fun a => L (std a))) (𝓝 q)
      (𝓝 (ip (g q)⁻¹ (fun a => L (std a)) (fun a => L (std a)))) :=
    tendsto_ip (tendsto_matInv cg'.tendsto (hgq ▸ hdq)) tendsto_const_nhds tendsto_const_nhds
  -- the bounds
  have hB1 : ∀ᶠ x in 𝓝 q, ‖gb x‖ < ‖gb q‖ + 1 := cg.tendsto.norm.eventually (gt_mem_nhds (by linarith))
  have hB2 : ∀ᶠ x in 𝓝 q, ‖(gb x)⁻¹‖ < ‖(gb q)⁻¹‖ + 1 :=
    (tendsto_matInv cg.tendsto hdq).norm.eventually (gt_mem_nhds (by linarith))
  have hB3 : ∀ᶠ x in 𝓝 q, ‖ub x‖ < ‖ub q‖ + 1 := cu.tendsto.norm.eventually (gt_mem_nhds (by linarith))
  have hB4 : ∀ᶠ x in 𝓝 q, pb x < pb q + 1 := cp.tendsto.eventually (gt_mem_nhds (by linarith))
  have hB5 : ∀ᶠ x in 𝓝 q, pb q / 2 < pb x := cp.tendsto.eventually (lt_mem_nhds (half_lt_self h.pos))
  set B := ‖gb q‖ + ‖(gb q)⁻¹‖ + ‖ub q‖ + pb q + 2 / pb q + 1 with hB
  have n1 := norm_nonneg (gb q); have n2 := norm_nonneg (gb q)⁻¹; have n3 := norm_nonneg (ub q); have n4 := h.pos
  have n5 : 0 < 2 / pb q := by positivity
  have hBpos : 0 < B := by positivity
  -- the flux ahead of the shock
  let W : Pt 4 × ℝ → Pt 4 := fun z => (√|(g z.1).det| * pa z.1 ^ (3 / 4 : ℝ)) • ua z.1
    - (1 - z.2) • ((√|(gb z.1).det| * pb z.1 ^ (3 / 4 : ℝ)) • ub z.1)
  have cW : ContinuousAt W (q, 0) := by
    have s1 : Continuous fun A : Mat4 => √|A.det| := (continuous_id.matrix_det.abs).sqrt
    have f1 : ContinuousAt (Prod.fst : Pt 4 × ℝ → Pt 4) (q, 0) := continuous_fst.continuousAt
    have cc : ∀ {E : Type} [TopologicalSpace E] {f : Pt 4 → E}, ContinuousAt f q →
        ContinuousAt (fun z : Pt 4 × ℝ => f z.1) (q, 0) := fun {E} _ {f} hf => ContinuousAt.comp (g := f) (f := Prod.fst) hf f1
    refine ((((s1.continuousAt.comp (cc cg')).mul (continuous_rpow34.continuousAt.comp (cc cpa))).smul (cc cua))).sub ?_
    exact (continuousAt_const.sub continuous_snd.continuousAt).smul
      (((s1.continuousAt.comp (cc cg)).mul (continuous_rpow34.continuousAt.comp (cc cp))).smul (cc cu))
  set S := √|(gb q).det| with hSdef
  have hS0 : 0 < S := Real.sqrt_pos.2 (abs_pos.2 hdq)
  have hW0 : fderiv ℝ F' q (W (q, 0)) < 0 := by
    have h2 : W (q, 0) = S • (pa q ^ (3 / 4 : ℝ) • ua q - pb q ^ (3 / 4 : ℝ) • ub q) := by
      simp only [W, ← hgq, sub_zero, one_smul, mul_smul, smul_sub, ← hSdef]
    rw [h2, map_smul, map_sub, map_smul, map_smul, hdF, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hS0 (by have := h.jump; linarith)
  set c := -(fderiv ℝ F' q (W (q, 0))) / (2 * (‖W (q, 0)‖ + 1)) with hc
  have hW1 := norm_nonneg (W (q, 0))
  have hc0 : 0 < c := div_pos (by linarith) (by positivity)
  have hc1 : fderiv ℝ F' q (W (q, 0)) + c * ‖W (q, 0)‖ < 0 := by
    have h2 : c * (2 * (‖W (q, 0)‖ + 1)) = -(fderiv ℝ F' q (W (q, 0))) := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hWev : ∀ᶠ z : Pt 4 × ℝ in 𝓝 (q, 0), fderiv ℝ F' z.1 (W z) + c * ‖W z‖ < 0 := by
    have h2 : ContinuousAt (fun z : Pt 4 × ℝ => fderiv ℝ F' z.1 (W z) + c * ‖W z‖) (q, 0) :=
      ((cd.comp continuous_fst).continuousAt.clm_apply cW).add (cW.norm.const_mul c)
    exact h2.tendsto.eventually (gt_mem_nhds hc1)
  obtain ⟨δ, hδ, hδW⟩ := Metric.eventually_nhds_iff_ball.1 hWev
  -- all together
  have ev : ∀ᶠ x in 𝓝 q, (x ∈ U ∩ M ∩ N ∧ F' x = F x) ∧ 0 < fderiv ℝ F' x (std 0) ∧ fderiv ℝ F' x (std 0) < κ * L (std 0) ∧
      κ * L (ub x) < fderiv ℝ F' x (ub x) ∧ 0 < L (ub x) ∧
      ip (g x)⁻¹ (fun a => L (std a)) (fun a => L (std a)) < 0 ∧ (gb x).det ≠ 0 ∧
      (B⁻¹ ≤ pb x ∧ pb x ≤ B ∧ MLe (gb x) B ∧ MLe (gb x)⁻¹ B ∧ VLe (ub x) B) := by
    filter_upwards [hUq, hMq, hNq, hFF, cd0.eventually (lt_mem_nhds h0), cd0.eventually (gt_mem_nhds k4),
      (cL.const_mul κ).eventually_lt cd1 k3, cL.eventually (lt_mem_nhds k2), ci.eventually (gt_mem_nhds hξ0),
      (tendsto_det cg.tendsto).eventually_ne hdq, hB1, hB2, hB3, hB4, hB5]
      with x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b1 b2 b3 b4 b5
    refine ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5, a6, a7, a8, a9, a10, ?_, by linarith, (mLe_iff hBpos.le).2 (by linarith),
      (mLe_iff hBpos.le).2 (by linarith), (vLe_iff hBpos.le).2 (by linarith)⟩
    rw [inv_le_comm₀ hBpos (by linarith)]
    calc (pb x)⁻¹ ≤ (pb q / 2)⁻¹ := inv_anti₀ (by positivity) b5.le
      _ = 2 / pb q := by rw [inv_div]
      _ ≤ B := by linarith
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 ev
  refine ⟨F', L, κ, min r δ, c, δ, B, hF', hκ, lt_min hr hδ, hc0, hδ, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro x hx; have hx1 := hr' x (Metric.ball_subset_ball (min_le_left _ _) hx)
  · exact hx1.1
  · exact hx1.2.1
  · exact hx1.2.2.1
  · exact hx1.2.2.2.1
  · exact hx1.2.2.2.2.1
  · exact hx1.2.2.2.2.2.1
  · exact hx1.2.2.2.2.2.2.1
  · exact hx1.2.2.2.2.2.2.2
  · intro hFx θ hθ
    have h2 : (x, θ) ∈ Metric.ball (q, (0:ℝ)) δ := by
      rw [← ball_prod_same]
      exact ⟨Metric.ball_subset_ball (min_le_right _ _) hx, by simpa using hθ⟩
    have h3 := hδW _ h2
    obtain ⟨e1, e2⟩ := h.eq_a x hx1.1.1.1.1 hFx
    have h4 : dens g (entropyVec p u) x - (1 - θ) • dens gb (entropyVec pb ub) x = W (x, θ) := by
      rw [dens_eq_smul, dens_eq_smul, e1, e2]
    rw [h4]; linarith

end RadShock
end Flexibility
