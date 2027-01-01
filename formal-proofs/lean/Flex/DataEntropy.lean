import Flex.DataAssemblySol
import Flex.DataMetric

/-!
# The entropy of the futures

The definition of a solution uses the entropy variable `s = (ε - n) n^{-4/3}`, because the usual entropy per particle `3 log s` is `-∞` for cold
gas. This choice does not matter:

* `StreamsMeet.entropy_formula`: for every function `F`, `∫ F(s) n u·∂φ = (F(K) - F(0)) ∫_W n u·∂φ`, `W` the mixing region;
* `StreamsMeet.entropy_every`: the production of `F(s)` is `≥ 0` for **every** function with `F(0) ≤ F(K)`, so for every nondecreasing one;
* `StreamsMeet.entropy_strict`: it is not zero if `F(0) < F(K)`. The futures are irreversible.

All three follow from the fields of `StreamsMeet`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Data
open Shock Loc
namespace Ent

variable {b : ℝ} {g : ℝ → Pt 4 → Mat4} {f : ℝ → Fluid} {K : ℝ}

/-- The integrand of the conservation law. -/
def G (g : Pt 4 → Mat4) (f : Fluid) (φ : Pt 4 → ℝ) (x : Pt 4) : ℝ := ∑ a, dens g f.J x a * pd std a φ x

lemma G_off {g : Pt 4 → Mat4} {f : Fluid} {φ : Pt 4 → ℝ} {x : Pt 4} (hx : x ∉ tsupport φ) : G g f φ x = 0 := by
  simp only [G, pd_eq_zero_of_notMem std hx, mul_zero, Finset.sum_const_zero]

lemma G_vac {g : Pt 4 → Mat4} {f : Fluid} {φ : Pt 4 → ℝ} {x : Pt 4} (hx : f.n x = 0) : G g f φ x = 0 := by
  simp [G, dens, Fluid.J, hx]

lemma G_int (h : StreamsMeet b g f) (hK : K ∈ Set.Ioc (0:ℝ) 1) {φ : Pt 4 → ℝ} (hφ : IsTest (slab b) φ) : Integrable (G (g K) (f K) φ) :=
  integrable_finsetSum _ fun a _ =>
    have h1 := isTest_pd std hφ a
    locInt_mul ((h.sol K hK).particles.locInt a) h1.1.continuous h1.2.1 h1.2.2

lemma ae_edge : ∀ᵐ x : Pt 4, x ∈ wedge ∨ x ∉ wedgeC := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 edge_null] with x hx
  by_cases hw : x ∈ wedge
  · exact Or.inl hw
  · exact Or.inr fun hc => hx ⟨hc, hw⟩

/-- Off the boundary of the mixing region the entropy is `K` or `0`, or there is no matter. -/
lemma split (h : StreamsMeet b g f) (hK : K ∈ Set.Ioc (0:ℝ) 1) {φ : Pt 4 → ℝ} (hφ : IsTest (slab b) φ) (F : ℝ → ℝ) {x : Pt 4}
    (hx : x ∈ wedge ∨ x ∉ wedgeC) :
    F ((f K).s x) * G (g K) (f K) φ x = F 0 * G (g K) (f K) φ x + (F K - F 0) * wedge.indicator (G (g K) (f K) φ) x := by
  by_cases hs : x ∈ tsupport φ
  · have hb := hφ.2.2 hs
    rcases hx with hx | hx
    · rw [Set.indicator_of_mem hx, (h.hot K hK x ⟨hb, hx⟩).2.2]; ring
    · rw [Set.indicator_of_notMem fun hw => hx (wedge_subset hw), mul_zero, add_zero]
      rcases le_or_gt (5 * |x 1| + 4 * x 0) 0 with h1 | h1
      · rw [G_vac (h.gap K hK x hb h1).2.2.2, mul_zero, mul_zero]
      · rw [(h.clouds K hK x hb hx h1).2.2.2.1]
  · have h0 := G_off (g := g K) (f := f K) hs
    have h1 : wedge.indicator (G (g K) (f K) φ) x = 0 := by
      by_cases hw : x ∈ wedge
      · rw [Set.indicator_of_mem hw, h0]
      · exact Set.indicator_of_notMem hw _
    rw [h0, h1]; ring

end Ent
open Ent

section
variable {b : ℝ} {g : ℝ → Pt 4 → Mat4} {f : ℝ → Fluid} {K : ℝ}

/-- **The production of every function of the entropy**: only the values `F(0)` and `F(K)` matter. -/
theorem StreamsMeet.entropy_formula (h : StreamsMeet b g f) (hK : K ∈ Set.Ioc (0:ℝ) 1) (F : ℝ → ℝ) {φ : Pt 4 → ℝ}
    (hφ : IsTest (slab b) φ) : ∫ x, F ((f K).s x) * ∑ a, dens (g K) (f K).J x a * pd std a φ x
      = (F K - F 0) * ∫ x in wedge, ∑ a, dens (g K) (f K).J x a * pd std a φ x := by
  have hi := G_int h hK hφ
  have hm := Asm.isOpen_wedge.measurableSet
  have h1 : ∫ x, F ((f K).s x) * G (g K) (f K) φ x
      = ∫ x, (F 0 * G (g K) (f K) φ x + (F K - F 0) * wedge.indicator (G (g K) (f K) φ) x) :=
    integral_congr_ae (by filter_upwards [ae_edge] with x hx using split h hK hφ F hx)
  rw [integral_add (hi.const_mul _) ((hi.indicator hm).const_mul _), integral_const_mul, integral_const_mul, integral_indicator hm] at h1
  have h2 : ∫ x, G (g K) (f K) φ x = 0 := (h.sol K hK).particles.eq φ hφ
  rw [h2, mul_zero, zero_add] at h1
  exact h1

/-- The particles flow into the mixing region. -/
lemma StreamsMeet.inflow (h : StreamsMeet b g f) (hK : K ∈ Set.Ioc (0:ℝ) 1) {φ : Pt 4 → ℝ} (hφ : IsTest (slab b) φ)
    (h0 : ∀ x, 0 ≤ φ x) : ∫ x in wedge, ∑ a, dens (g K) (f K).J x a * pd std a φ x ≤ 0 := by
  have h1 := (h.sol K hK).entropy φ hφ h0
  have h2 := h.entropy_formula hK (fun s => s) hφ
  simp only [sub_zero] at h2
  rw [h2] at h1
  exact nonpos_of_mul_nonpos_right h1 hK.1

/-- **The production of `F(s)` is `≥ 0`** for every function `F` with `F(0) ≤ F(K)`, for example every nondecreasing one. -/
theorem StreamsMeet.entropy_every (h : StreamsMeet b g f) (hK : K ∈ Set.Ioc (0:ℝ) 1) {F : ℝ → ℝ} (hF : F 0 ≤ F K) {φ : Pt 4 → ℝ}
    (hφ : IsTest (slab b) φ) (h0 : ∀ x, 0 ≤ φ x) : ∫ x, F ((f K).s x) * ∑ a, dens (g K) (f K).J x a * pd std a φ x ≤ 0 := by
  rw [h.entropy_formula hK F hφ]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hF) (h.inflow hK hφ h0)
end

/-! ## The production is not zero -/

namespace Ent
open Real (smoothTransition)

/-- `Σ_a v^a ∂_a φ` is the derivative along the line `x + s v`. -/
lemma dir {φ : Pt 4 → ℝ} {x v : Pt 4} (hφ : DifferentiableAt ℝ φ x) {d : ℝ} (h : HasDerivAt (fun s : ℝ => φ (x + s • v)) d 0) :
    ∑ a, v a * pd std a φ x = d := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have h2 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0:ℝ) • v) := by simpa using hφ.hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0:ℝ) h1
  rw [← Loc.fderiv_eq_sum]
  exact h3.unique h

/-- A smooth function that is `0` for `|s| ≥ 2` and positive for `|s| < 2`. -/
def B (s : ℝ) : ℝ := smoothTransition (2 + s) * smoothTransition (2 - s)

lemma B_smooth : ContDiff ℝ ∞ B :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
lemma B_nonneg (s : ℝ) : 0 ≤ B s := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
lemma B_pos {s : ℝ} (h : |s| < 2) : 0 < B s := by
  have := abs_lt.1 h
  exact mul_pos (Real.smoothTransition.pos_of_pos (by linarith)) (Real.smoothTransition.pos_of_pos (by linarith))
lemma B_supp {s : ℝ} (h : B s ≠ 0) : |s| ≤ 2 := by
  by_contra hc
  rw [not_le, lt_abs] at hc
  refine h ?_
  rcases hc with hc | hc
  · rw [B, Real.smoothTransition.zero_of_nonpos (show 2 - s ≤ 0 by linarith), mul_zero]
  · rw [B, Real.smoothTransition.zero_of_nonpos (show 2 + s ≤ 0 by linarith), zero_mul]

/-- The step up between `T/4` and `T/2`, and the step down between `T - ρ` and `T + ρ`. -/
def up (T t : ℝ) : ℝ := smoothTransition ((t - T / 4) / (T / 4))
def dn (T ρ t : ℝ) : ℝ := smoothTransition ((T + ρ - t) / (2 * ρ))

lemma up_smooth (T : ℝ) : ContDiff ℝ ∞ (up T) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
lemma dn_smooth (T ρ : ℝ) : ContDiff ℝ ∞ (dn T ρ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
lemma up_mono {T : ℝ} (hT : 0 < T) : Monotone (up T) := fun s t hst =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
lemma up_supp {T t : ℝ} (hT : 0 < T) (h : up T t ≠ 0) : T / 4 ≤ t := by
  by_contra hc
  exact h (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
lemma dn_supp {T ρ t : ℝ} (hρ : 0 < ρ) (h : dn T ρ t ≠ 0) : t ≤ T + ρ := by
  by_contra hc
  exact h (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
lemma dn_one {T ρ t : ℝ} (hρ : 0 < ρ) (h : t ≤ T - ρ) : dn T ρ t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The step up has somewhere a positive slope. -/
lemma up_slope {T : ℝ} (hT : 0 < T) : ∃ t ∈ Set.Ioo (T / 4) (T / 2), 0 < deriv (up T) t := by
  obtain ⟨t, ht, h1⟩ := exists_deriv_eq_slope (up T) (show T / 4 < T / 2 by linarith) (up_smooth T).continuous.continuousOn
    ((up_smooth T).differentiable (by simp)).differentiableOn
  refine ⟨t, ht, ?_⟩
  have h2 : up T (T / 4) = 0 := Real.smoothTransition.zero_of_nonpos (by simp)
  have h3 : up T (T / 2) = 1 := Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  rw [h1, h2, h3]
  exact div_pos (by norm_num) (by linarith)

/-- The test function: it grows along the streamlines of the right cloud and falls to `0` only in the mixing region. -/
def tst (T ρ : ℝ) (x : Pt 4) : ℝ := up T (x 0) * dn T ρ (x 0) * (B ((5 * x 1 + 4 * x 0 - 4 * T) * (2 / ρ)) * (B (x 2) * B (x 3)))

lemma tst_smooth (T ρ : ℝ) : ContDiff ℝ ∞ (tst T ρ) := by
  have c : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : Pt 4 => x i := fun i => contDiff_pi.1 contDiff_id i
  exact (((up_smooth T).comp (c 0)).mul ((dn_smooth T ρ).comp (c 0))).mul
    ((B_smooth.comp ((((contDiff_const.mul (c 1)).add (contDiff_const.mul (c 0))).sub contDiff_const).mul contDiff_const)).mul
      ((B_smooth.comp (c 2)).mul (B_smooth.comp (c 3))))

lemma tst_nonneg (T ρ : ℝ) (x : Pt 4) : 0 ≤ tst T ρ x :=
  mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    (mul_nonneg (B_nonneg _) (mul_nonneg (B_nonneg _) (B_nonneg _)))

/-- A compact set that contains the support. -/
def box (T ρ : ℝ) : Set (Pt 4) := {x | (T / 4 ≤ x 0 ∧ x 0 ≤ T + ρ) ∧ |5 * x 1 + 4 * x 0 - 4 * T| ≤ ρ ∧ |x 2| ≤ 2 ∧ |x 3| ≤ 2}

lemma isClosed_box (T ρ : ℝ) : IsClosed (box T ρ) := by
  have c : ∀ i : Fin 4, Continuous fun x : Pt 4 => x i := continuous_apply
  exact ((isClosed_le continuous_const (c 0)).inter (isClosed_le (c 0) continuous_const)).inter
    ((isClosed_le (((continuous_const.mul (c 1)).add (continuous_const.mul (c 0))).sub continuous_const).abs continuous_const).inter
      ((isClosed_le (c 2).abs continuous_const).inter (isClosed_le (c 3).abs continuous_const)))

lemma isCompact_box {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) : IsCompact (box T ρ) := by
  refine (isCompact_Icc (a := fun _ : Fin 4 => -(4 * T + 4 * ρ + 2)) (b := fun _ => 4 * T + 4 * ρ + 2)).of_isClosed_subset
    (isClosed_box T ρ) fun x hx => ?_
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hx
  have h3 := abs_le.1 h3
  have h4 := abs_le.1 h4
  have h5 := abs_le.1 h5
  constructor <;> intro i <;> fin_cases i <;> simp <;> linarith

lemma tst_supp {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) : tsupport (tst T ρ) ⊆ box T ρ := by
  refine closure_minimal (fun x hx => ?_) (isClosed_box T ρ)
  have hx' : tst T ρ x ≠ 0 := hx
  unfold tst at hx'
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hx'
  obtain ⟨h1, h1'⟩ := mul_ne_zero_iff.1 h1
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 h2
  obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h3
  refine ⟨⟨up_supp hT h1, dn_supp hρ h1'⟩, ?_, B_supp h3, B_supp h4⟩
  have h5 := B_supp h2
  have h6 : 0 < 2 / ρ := by positivity
  rw [abs_mul, abs_of_pos h6, mul_div_assoc', div_le_iff₀ hρ] at h5
  linarith

end Ent
open Ent

/-- **The entropy production is not zero**, for every function `F` of the entropy with `F(0) < F(K)`. -/
theorem StreamsMeet.entropy_strict {b : ℝ} (hb : 0 < b) {g : ℝ → Pt 4 → Mat4} {f : ℝ → Fluid} (h : StreamsMeet b g f) {K : ℝ}
    (hK : K ∈ Set.Ioc (0:ℝ) 1) {F : ℝ → ℝ} (hF : F 0 < F K) :
    ∃ φ, IsTest (slab b) φ ∧ (∀ x, 0 ≤ φ x) ∧ ∫ x, F ((f K).s x) * ∑ a, dens (g K) (f K).J x a * pd std a φ x < 0 := by
  set T : ℝ := min (b / 2) 1 with hTdef
  have hT : 0 < T := lt_min (by linarith) one_pos
  have hTb : T ≤ b / 2 := min_le_left _ _
  have hT1 : T ≤ 1 := min_le_right _ _
  set ρ : ℝ := T ^ 2 / 100 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρT : ρ ≤ T / 100 := by rw [hρdef]; nlinarith
  have hbox : box T ρ ⊆ slab b := by
    rintro x ⟨⟨h1, h2⟩, h3, -, -⟩
    have h3 := abs_le.1 h3
    refine ⟨by rw [abs_of_nonneg (by linarith)]; linarith, ?_⟩
    have h4 : |x 1| ≤ T := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hts := (tst_supp hT hρ).trans hbox
  have hφ : IsTest (slab b) (tst T ρ) :=
    ⟨tst_smooth T ρ, (isCompact_box hT hρ).of_isClosed_subset (isClosed_tsupport _) (tst_supp hT hρ), hts⟩
  -- outside the mixing region the support lies in the right cloud, before the step down
  have hreg : ∀ x ∈ box T ρ, x ∉ wedge → x 0 < T - ρ ∧ 0 < x 1 := by
    rintro x ⟨⟨h1, h2⟩, h3, -, -⟩ hw
    have h3 := abs_le.1 h3
    have h4 : x 0 < T - ρ := by
      by_contra hc
      rw [not_lt] at hc
      refine hw ⟨by linarith, ?_⟩
      have h5 : |x 1| ≤ ρ := abs_le.2 ⟨by linarith, by linarith⟩
      have h6 : (99 / 100 * T) ^ 2 ≤ x 0 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h7 : 0 < T ^ 2 := by positivity
      show |x 1| < x 0 ^ 2 / 20
      rw [hρdef] at h5
      linarith
    exact ⟨h4, by linarith⟩
  -- the integrand there
  have hval : ∀ x ∈ box T ρ, x ∉ wedgeC → ∃ c > 0, G (g K) (f K) (tst T ρ) x
      = c * deriv (up T) (x 0) * (B ((5 * x 1 + 4 * x 0 - 4 * T) * (2 / ρ)) * (B (x 2) * B (x 3))) := by
    intro x hx hw
    obtain ⟨h1, h2⟩ := hreg x hx fun hc => hw (wedge_subset hc)
    have hxb := hbox hx
    have hx0 : 0 < x 0 := by have := hx.1.1; linarith
    obtain ⟨n1, -, -, -, n5⟩ := h.clouds K hK x hxb hw (by have := abs_nonneg (x 1); linarith)
    rw [sgn, sign_pos h2] at n5
    set c : ℝ := √|(g K x).det| * (f K).n x with hc
    have hc0 : 0 < c := mul_pos (Real.sqrt_pos.2 (abs_pos.2 ((h.sol K hK).lorentz x hxb).isUnit_det.ne_zero)) n1
    set k : ℝ := B ((5 * x 1 + 4 * x 0 - 4 * T) * (2 / ρ)) * (B (x 2) * B (x 3)) with hk
    refine ⟨5 / 3 * c, by positivity, ?_⟩
    have hv : dens (g K) (f K).J x = c • ![5 / 3, -(4 / 3), 0, 0] := by
      ext a
      simp only [dens, Fluid.J, n5, Pi.smul_apply, smul_eq_mul, hc]
      fin_cases a <;> simp <;> ring
    rw [G]
    refine dir ((tst_smooth T ρ).differentiable (by simp) x) ?_
    rw [hv]
    have e1 : HasDerivAt (fun s : ℝ => x 0 + s * (5 / 3 * c)) (5 / 3 * c) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (5 / 3 * c)).const_add (x 0)
    have e2 : HasDerivAt (up T) (deriv (up T) (x 0)) (x 0 + 0 * (5 / 3 * c)) := by
      rw [zero_mul, add_zero]; exact ((up_smooth T).differentiable (by simp) _).hasDerivAt
    have e3 : HasDerivAt (fun s : ℝ => up T (x 0 + s * (5 / 3 * c)) * k) (deriv (up T) (x 0) * (5 / 3 * c) * k) 0 :=
      (HasDerivAt.comp (0:ℝ) (h₂ := up T) e2 e1).mul_const k
    have e4 : ∀ᶠ s in 𝓝 (0:ℝ), x 0 + s * (5 / 3 * c) < T - ρ :=
      e1.continuousAt.eventually_lt continuousAt_const (by simpa using h1)
    have e5 : (fun s : ℝ => tst T ρ (x + s • c • (![5 / 3, -(4 / 3), 0, 0] : Vec4))) =ᶠ[𝓝 0] fun s => up T (x 0 + s * (5 / 3 * c)) * k := by
      filter_upwards [e4] with s hs
      have q0 : (x + s • c • (![5 / 3, -(4 / 3), 0, 0] : Vec4)) 0 = x 0 + s * (5 / 3 * c) := by
        show x 0 + s * (c * (5 / 3)) = _; ring
      have q1 : (x + s • c • (![5 / 3, -(4 / 3), 0, 0] : Vec4)) 1 = x 1 - s * (4 / 3 * c) := by
        show x 1 + s * (c * (-(4 / 3))) = _; ring
      have q2 : (x + s • c • (![5 / 3, -(4 / 3), 0, 0] : Vec4)) 2 = x 2 := by
        show x 2 + s * (c * 0) = _; ring
      have q3 : (x + s • c • (![5 / 3, -(4 / 3), 0, 0] : Vec4)) 3 = x 3 := by
        show x 3 + s * (c * 0) = _; ring
      rw [tst, q0, q1, q2, q3, dn_one hρ hs.le, mul_one, hk]
      congr 3
      ring
    rw [show 5 / 3 * c * deriv (up T) (x 0) * k = deriv (up T) (x 0) * (5 / 3 * c) * k by ring]
    exact e3.congr_of_eventuallyEq e5
  have hd0 : ∀ t, 0 ≤ deriv (up T) t := fun t => (up_mono hT).deriv_nonneg
  have hi := G_int h hK hφ
  -- the integral over the outside is positive
  have hpos : 0 < ∫ x in wedgeᶜ, G (g K) (f K) (tst T ρ) x := by
    have hm := Asm.isOpen_wedge.measurableSet.compl
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hi.integrableOn).2 ?_
    · refine (ae_restrict_iff' hm).2 ?_
      filter_upwards [ae_edge] with x hx hxw
      by_cases hs : x ∈ tsupport (tst T ρ)
      · obtain ⟨c, hc, e⟩ := hval x (tst_supp hT hρ hs) (hx.resolve_left hxw)
        rw [e]
        exact mul_nonneg (mul_nonneg hc.le (hd0 _)) (mul_nonneg (B_nonneg _) (mul_nonneg (B_nonneg _) (B_nonneg _)))
      · exact (G_off hs).ge
    · obtain ⟨t, ht, hdt⟩ := up_slope hT
      set V : Set (Pt 4) := {x | (T / 4 < x 0 ∧ x 0 < T / 2) ∧ 0 < deriv (up T) (x 0) ∧ |5 * x 1 + 4 * x 0 - 4 * T| < ρ ∧ |x 2| < 2 ∧
        |x 3| < 2} \ wedgeC with hV
      have cc : ∀ i : Fin 4, Continuous fun x : Pt 4 => x i := continuous_apply
      have hVo : IsOpen V := by
        refine IsOpen.sdiff ?_ Asm.isClosed_wedgeC
        exact ((isOpen_lt continuous_const (cc 0)).inter (isOpen_lt (cc 0) continuous_const)).inter
          ((isOpen_lt continuous_const (((up_smooth T).continuous_deriv (by simp)).comp (cc 0))).inter
            ((isOpen_lt (((continuous_const.mul (cc 1)).add (continuous_const.mul (cc 0))).sub continuous_const).abs continuous_const).inter
              ((isOpen_lt (cc 2).abs continuous_const).inter (isOpen_lt (cc 3).abs continuous_const))))
      have hVn : V.Nonempty := by
        refine ⟨![t, 4 * (T - t) / 5, 0, 0], ⟨⟨by simpa using ht.1, by simpa using ht.2⟩, by simpa using hdt, ?_, by simp, by simp⟩, ?_⟩
        · have : (5 * (4 * (T - t) / 5) + 4 * t - 4 * T : ℝ) = 0 := by ring
          simpa [this] using hρ
        · rintro ⟨-, hc⟩
          have h1 : |4 * (T - t) / 5| ≤ t ^ 2 / 20 := by simpa [sig] using hc
          have h2 := ht.1
          have h3 := ht.2
          rw [abs_of_nonneg (by linarith)] at h1
          nlinarith
      refine (hVo.measure_pos volume hVn).trans_le (measure_mono fun x hx => ?_)
      obtain ⟨⟨⟨h1, h1'⟩, h2, h3, h4, h5⟩, h6⟩ := hx
      obtain ⟨c, hc, e⟩ := hval x ⟨⟨h1.le, by linarith⟩, h3.le, h4.le, h5.le⟩ h6
      refine ⟨?_, fun hw => h6 (wedge_subset hw)⟩
      rw [Function.mem_support, e]
      have h7 : |(5 * x 1 + 4 * x 0 - 4 * T) * (2 / ρ)| < 2 := by
        rw [abs_mul, abs_of_pos (show 0 < 2 / ρ by positivity), mul_div_assoc', div_lt_iff₀ hρ]; linarith
      have := B_pos h7
      have := B_pos h4
      have := B_pos h5
      positivity
  refine ⟨tst T ρ, hφ, tst_nonneg T ρ, ?_⟩
  rw [h.entropy_formula hK F hφ]
  refine mul_neg_of_pos_of_neg (sub_pos.2 hF) ?_
  have h1 := integral_add_compl Asm.isOpen_wedge.measurableSet hi
  have h2 : ∫ x, G (g K) (f K) (tst T ρ) x = 0 := (h.sol K hK).particles.eq _ hφ
  rw [h2] at h1
  show ∫ x in wedge, G (g K) (f K) (tst T ρ) x < 0
  linarith

end Data
end Flexibility
