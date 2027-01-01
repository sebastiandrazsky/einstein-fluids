import Flex.RadWedgeGeom

/-!
# The wedge: loss of determinism in null coordinates (Package 4, first part)

`wedge : Wedge`. Exact solutions with bounded second derivatives, conservation of the entropy current, the start, the flux
through the two walls and the gluing give `RadShockNull`.

The wedge is `O = {|x - q| < r, 0 < F < κ t, x⁰ < q⁰ + r/2}` (`WedgeData` in `RadWedgeGeom.lean`).
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
open Exact Shock Loc

/-! ## 1. The constants -/

lemma fac_pos {y : ℝ} (h0 : 0 < y) : 0 < fac y := by unfold fac; positivity

lemma fac_le_one {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) : fac y ≤ 1 := by
  unfold fac
  rw [div_le_one (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  have h2 : y ^ 6 ≤ y ^ 4 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  have h3 : y ^ 4 ≤ 1 := pow_le_one₀ h0.le h1
  nlinarith

lemma fac_one : fac 1 = 1 := by
  unfold fac
  rw [show (1 + 3 * (1:ℝ) ^ 4) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

lemma continuous_fac : Continuous fac := by
  unfold fac
  exact Continuous.div (by fun_prop) (by fun_prop) fun y => by positivity

/-- For `y` near `1`: `θ = 1 - fac y` is small and `K √((1-y⁴) B) ≤ 1`. -/
lemma exists_y₀ (θ₀ K B : ℝ) (hθ : 0 < θ₀) : ∃ y₀ : ℝ, 1 / 2 ≤ y₀ ∧ y₀ < 1 ∧ ∀ y, y₀ < y → y < 1 →
    |1 - fac y| < θ₀ ∧ K * √((1 - y ^ 4) * B) ≤ 1 := by
  have h1 : Tendsto (fun y => |1 - fac y|) (𝓝 1) (𝓝 0) := by
    have := ((continuous_const.sub continuous_fac).abs).tendsto (1:ℝ) (f := fun y => |(1:ℝ) - fac y|)
    simpa [fac_one] using this
  have h2 : Tendsto (fun y : ℝ => K * √((1 - y ^ 4) * B)) (𝓝 1) (𝓝 0) := by
    have hc : Continuous fun y : ℝ => K * √((1 - y ^ 4) * B) := by fun_prop
    simpa using hc.tendsto 1
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 ((h1.eventually (gt_mem_nhds hθ)).and (h2.eventually (gt_mem_nhds one_pos)))
  refine ⟨max (1 / 2) (1 - δ), le_max_left _ _, max_lt (by norm_num) (by linarith), fun y hy hy1 => ?_⟩
  have h4 := (le_max_right _ _).trans_lt hy
  obtain ⟨h5, h6⟩ := @h3 y (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  exact ⟨h5, h6.le⟩

/-- **The values at the start** are bounded independently of `y ∈ (1/2, 1)`. -/
lemma pval_start {Λ B y p : ℝ} {G : Mat4} {v : Vec4} (hB : 1 ≤ B) (hy : 1 / 2 ≤ y) (hy1 : y < 1) (h1 : B⁻¹ ≤ p) (h2 : p ≤ B)
    (hG : MLe G B) (hi : MLe G⁻¹ B) (hv : VLe v B) :
    PVal (16 * B ^ 2 + |Λ / (8 * Real.pi)|) (y ^ 4 * p - Λ / (8 * Real.pi)) (4 * (y ^ 4 * p)) ((y ^ 4 * p) ^ (3 / 4 : ℝ)) G
      (fac y • (p ^ (3 / 4 : ℝ) • v)) := by
  have hy0 : 0 < y := by linarith
  have hB0 : 0 < B := by linarith
  have hBi : 0 < B⁻¹ := inv_pos.2 hB0
  have hp : 0 < p := hBi.trans_le h1
  have hΛ := abs_nonneg (Λ / (8 * Real.pi))
  have hBB : B ≤ B ^ 2 := by nlinarith
  set A := 16 * B ^ 2 + |Λ / (8 * Real.pi)| with hA
  have hA1 : 16 * B ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  have hAi : A⁻¹ ≤ B⁻¹ / 16 := by
    calc A⁻¹ ≤ (16 * B)⁻¹ := inv_anti₀ (by positivity) hA1
      _ = B⁻¹ / 16 := by rw [mul_inv]; ring
  have y4 : (1 / 16 : ℝ) ≤ y ^ 4 := by
    calc (1 / 16 : ℝ) = (1 / 2) ^ 4 := by norm_num
      _ ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy 4
  have y4' : y ^ 4 ≤ 1 := pow_le_one₀ hy0.le hy1.le
  have P1 : B⁻¹ / 16 ≤ y ^ 4 * p := by nlinarith
  have P2 : y ^ 4 * p ≤ B := by nlinarith
  have P0 : 0 < y ^ 4 * p := by positivity
  have hr : ∀ z : ℝ, 0 ≤ z → z ≤ B → z ^ (3 / 4 : ℝ) ≤ B := fun z hz hzB => by
    calc z ^ (3 / 4 : ℝ) ≤ B ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hz hzB (by norm_num)
      _ ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
      _ = B := Real.rpow_one B
  refine ⟨hG.mono (by linarith), hi.mono (by linarith), fun a => ?_, ?_, by linarith, by linarith, ?_, (hr _ P0.le P2).trans (by linarith)⟩
  · have h3 := hr p hp.le h2
    have h4 : 0 ≤ p ^ (3 / 4 : ℝ) := Real.rpow_nonneg hp.le _
    show |fac y * (p ^ (3 / 4 : ℝ) * v a)| ≤ A
    rw [abs_mul, abs_mul, abs_of_pos (fac_pos hy0), abs_of_nonneg h4]
    calc fac y * (p ^ (3 / 4 : ℝ) * |v a|) ≤ 1 * (B * B) :=
          mul_le_mul (fac_le_one hy0 hy1.le) (mul_le_mul h3 (hv a) (abs_nonneg _) hB0.le) (by positivity) zero_le_one
      _ ≤ A := by nlinarith
  · calc |y ^ 4 * p - Λ / (8 * Real.pi)| ≤ |y ^ 4 * p| + |Λ / (8 * Real.pi)| := abs_sub _ _
      _ ≤ A := by rw [abs_of_pos P0]; linarith
  · have h3 : B⁻¹ / 16 ≤ (B⁻¹ / 16) ^ (3 / 4 : ℝ) := by
      have h4 : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB
      calc B⁻¹ / 16 = (B⁻¹ / 16) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (B⁻¹ / 16) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) (by norm_num)
    exact hAi.trans (h3.trans (Real.rpow_le_rpow (by positivity) P1 (by norm_num)))

/-! ## 2. The geometry of the wedge -/

namespace WedgeData
variable {Λ : ℝ} {M N : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} {F : Pt 4 → ℝ} {U : Set (Pt 4)}
  {gb : Pt 4 → Mat4} {pb : Pt 4 → ℝ} {ub : Pt 4 → Vec4} {q : Pt 4} {F' : Pt 4 → ℝ} {L : Pt 4 →L[ℝ] ℝ} {κ r c θ₀ B : ℝ}

/-- The wedge in the whole ball. -/
def Om (_ : WedgeData M N g p u F U gb pb ub q F' L κ r c θ₀ B) : Set (Pt 4) :=
  Metric.ball q r ∩ {x | 0 < F' x ∧ F' x < κ * L (x - q)}

variable (D : WedgeData M N g p u F U gb pb ub q F' L κ r c θ₀ B)
include D

set_option linter.unusedSectionVars false in
lemma smooth_h : ContDiff ℝ ∞ fun x : Pt 4 => κ * L (x - q) :=
  contDiff_const.mul (L.contDiff.comp (contDiff_id.sub contDiff_const))

set_option linter.unusedSectionVars false in
lemma fderiv_h (x v : Pt 4) : fderiv ℝ (fun x : Pt 4 => κ * L (x - q)) x v = κ * L v := by
  rw [((time_hasFDerivAt L q x).const_mul κ).fderiv]; rfl

lemma isOpen_Om : IsOpen D.Om :=
  Metric.isOpen_ball.inter ((isOpen_lt continuous_const D.smooth.continuous).inter
    (isOpen_lt D.smooth.continuous D.smooth_h.continuous))

lemma fderiv_φ (x v : Pt 4) : fderiv ℝ (fun x : Pt 4 => κ * L (x - q) - F' x) x v = κ * L v - fderiv ℝ F' x v := by
  rw [fderiv_fun_sub (D.smooth_h.differentiable (by simp) x) (D.smooth.differentiable (by simp) x), _root_.sub_apply, D.fderiv_h]

/-- The wedge is invariant under `∂_0` as long as `x⁰ < q⁰ + r`. -/
lemma flow : ∀ x ∈ D.Om, ∀ s : ℝ, 0 ≤ s → x 0 + s < q 0 + r → x + s • std 0 ∈ D.Om := by
  intro x hx s hs hxs
  have hr := D.r_pos
  have hb : x + s • std 0 ∈ Metric.ball q r := by
    have h1 := hx.1
    rw [Metric.mem_ball, dist_pi_lt_iff hr] at h1 ⊢
    intro i
    have h2 := h1 i
    rw [Real.dist_eq, abs_lt] at h2 ⊢
    by_cases hi : i = 0
    · subst hi
      simp only [Pi.add_apply, Pi.smul_apply, std, Pi.single_eq_same, smul_eq_mul, mul_one]
      constructor <;> linarith
    · simpa [std, hi] using h2
  have hc : Convex ℝ (Metric.ball q r) := convex_ball q r
  have h1 := le_ray D.smooth hc D.up hx.1 hs hb
  have h2 := le_ray (D.smooth_h.sub D.smooth) hc (v := std 0) (fun y hy => by
    rw [D.fderiv_φ]; have := D.down y hy; linarith) hx.1 hs hb
  have h3 := hx.2.1; have h4 := hx.2.2
  exact ⟨hb, h3.trans_le h1, by linarith⟩

/-- `q` is in the closure of the part of the wedge with `x⁰ < b`, for every `b > q⁰`. -/
lemma mem_closure (hF0 : F' q = 0) {b : ℝ} (hb : q 0 < b) : q ∈ closure (D.Om ∩ {x | x 0 < b}) := by
  have hq : q ∈ Metric.ball q r := Metric.mem_ball_self D.r_pos
  have h1 := eventually_pos_ray D.smooth hF0 (D.up q hq)
  have h2 := eventually_pos_ray (D.smooth_h.sub D.smooth) (x := q) (v := std 0) (by simp [hF0]) (by
    rw [D.fderiv_φ]; have := D.down q hq; linarith)
  have h3 : Tendsto (fun t : ℝ => q + t • std 0) (𝓝[>] 0) (𝓝 q) := by
    have h1 : Continuous fun t : ℝ => q + t • (std 0 : Pt 4) := by fun_prop
    simpa using (h1.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine mem_closure_of_tendsto h3 ?_
  filter_upwards [h1, h2, h3.eventually (Metric.isOpen_ball.mem_nhds hq), h3.eventually ((isOpen_level b).mem_nhds hb)]
    with t a1 a2 a3 a4
  exact ⟨⟨a3, a1, by linarith⟩, a4⟩

/-- The surface `F = 0` has measure zero in the ball. -/
lemma ae_ne : ∀ᵐ x, x ∈ Metric.ball q r → F' x ≠ 0 := level_null D.smooth Metric.isOpen_ball (convex_ball q r) D.up

end WedgeData

/-! ## 3. The theorem in null coordinates from the packages -/

/-- `C¹`-closeness of the glued metric. -/
lemma mix_close {O : Set (Pt 4)} (hO : IsOpen O) {g g' : Pt 4 → Mat4} {x : Pt 4} {e : ℝ} (hx : x ∈ O)
    (h : C1Le std g g' x e) : C1Le std g (mix O g' g) x e := by
  refine ⟨by rw [mix_on hx]; exact h.1, fun c a b => ?_⟩
  have h1 : (fun y => mix O g' g y a b) =ᶠ[𝓝 x] fun y => g' y a b := by
    filter_upwards [hO.mem_nhds hx] with y hy
    rw [mix_on hy]
  rw [pd_congr std h1]
  exact h.2 c a b

/-- **Package 4a.** -/
theorem wedge : Wedge := by
  intro hBE hEC hRS hWF hRG Λ M g p u F U gb pb ub pa ua q hM hS hq h hN h0 h1 N hNq
  obtain ⟨K, hK, H⟩ := hBE
  obtain ⟨F', L, κ, r, c, θ₀, B, D⟩ := exists_wedgeData hM hS hq h hN h0 h1 hNq
  have hr := D.r_pos
  have hκ := D.κ_pos
  have hB := D.B_ge
  have hqB : q ∈ Metric.ball q r := Metric.mem_ball_self hr
  have hF0 : F' q = 0 := (D.mem q hqB).2.trans h.F_q
  set A := 16 * B ^ 2 + |Λ / (8 * Real.pi)| with hA
  have hA1 : 1 ≤ A := by have := abs_nonneg (Λ / (8 * Real.pi)); nlinarith
  obtain ⟨y₀, hy0, hy1, hy⟩ := exists_y₀ θ₀ (K A) B D.θ_pos
  set Ω := D.Om with hΩdef
  have hΩ : IsOpen Ω := D.isOpen_Om
  set T' := q 0 + r / 2 with hT'
  set M' := Metric.ball q r ∩ {x : Pt 4 | x 0 < T'} with hM'def
  set O := Ω ∩ {x : Pt 4 | x 0 < T'} with hOdef
  have hM' : IsOpen M' := Metric.isOpen_ball.inter (isOpen_level _)
  have hO : IsOpen O := hΩ.inter (isOpen_level _)
  have hOM : O ⊆ M' := fun x hx => ⟨hx.1.1, hx.2⟩
  have hM'M : M' ⊆ M := fun x hx => (D.mem x hx.1).1.1.2
  have hS' := hS.mono hM'M
  -- the region behind the surface
  have heq : ∀ x ∈ Metric.ball q r, 0 < F' x → g x = gb x ∧ p x = pb x ∧ u x = ub x := fun x hx hF =>
    h.eq_b x (D.mem x hx).1.1.1 (by rw [← (D.mem x hx).2]; exact hF)
  set R := Metric.ball q r ∩ {x : Pt 4 | 0 < F' x} with hR
  have hRo : IsOpen R := Metric.isOpen_ball.inter (isOpen_lt continuous_const D.smooth.continuous)
  have hRU : R ⊆ U := fun x hx => (D.mem x hx.1).1.1.1
  have hRM : R ⊆ M := fun x hx => (D.mem x hx.1).1.1.2
  have hΩR : Ω ⊆ R := fun x hx => ⟨hx.1, hx.2.1⟩
  have hgR : ContDiffOn ℝ ∞ g R := (h.smooth_g.mono hRU).congr fun x hx => (heq x hx.1 hx.2).1
  have hpR : ContDiffOn ℝ ∞ p R := (h.smooth_p.mono hRU).congr fun x hx => (heq x hx.1 hx.2).2.1
  have huR : ContDiffOn ℝ ∞ u R := (h.smooth_u.mono hRU).congr fun x hx => (heq x hx.1 hx.2).2.2
  have hE := hS.einstein_all hRo hRM hgR hpR.continuousOn huR.continuousOn
  have hpb : ∀ x ∈ Metric.ball q r, 0 < pb x := fun x hx =>
    (inv_pos.2 (by linarith : 0 < B)).trans_le (D.bound x hx).1
  have hp0 : ∀ x ∈ R, 0 < p x := fun x hx => by rw [(heq x hx.1 hx.2).2.1]; exact hpb x hx.1
  have hdiv := hEC Λ R g p u hRo hgR hpR huR fun x hx => ⟨hS.lorentz x (hRM hx), hS.unit x (hRM hx), hp0 x hx, hE x hx⟩
  have hOR : O ⊆ R := fun x hx => hΩR hx.1
  have hdt : ∀ x, fderiv ℝ (fun x : Pt 4 => L (x - q)) x = L := fun x => (time_hasFDerivAt L q x).fderiv
  refine ⟨M', O, fun x => L (x - q), y₀, hM', ⟨hqB, by show q 0 < q 0 + r / 2; linarith⟩,
    fun x hx => ⟨hM'M hx, (D.mem x hx.1).1.2⟩, hO, hOM, D.mem_closure hF0 (by linarith), ⟨?_, fun x hx => ?_⟩, by simp,
    fun x hx => ⟨?_, ?_, hp0 x (hOR hx), ?_⟩, by linarith, hy1, fun y hy2 hy3 η hη => ?_⟩
  · exact (L.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  · simp only [pd, hdt]; exact D.time x hx.1
  · rw [← (D.mem x hx.1.1).2]; exact hx.1.2.1
  · exact pos_of_mul_pos_right (hx.1.2.1.trans hx.1.2.2) hκ.le
  · rw [hdt, (heq x hx.1.1 hx.1.2.1).2.2]; exact D.time_u x hx.1.1
  -- the start
  obtain ⟨hθ, hKy⟩ := hy y hy2 hy3
  have hyp : 0 < y := by linarith
  have hy4 : 0 < 1 - y ^ 4 := by have := pow_lt_one₀ hyp.le hy3 (n := 4) (by norm_num); linarith
  obtain ⟨hsub, hdev⟩ := hRS Λ Ω g p u y hΩ (hgR.mono hΩR) (hpR.mono hΩR) (huR.mono hΩR) hyp hy3 fun x hx =>
    ⟨hS.lorentz x (hRM (hΩR hx)), by rw [(heq x hx.1 hx.2.1).1]; exact hN x (hRU (hΩR hx)), hS.unit x (hRM (hΩR hx)),
      hp0 x (hΩR hx), hE x (hΩR hx)⟩
  -- the size of the change
  have hne : (Ωᶜ).Nonempty := ⟨q, fun hq' => by have := hq'.2.1; rw [hF0] at this; exact lt_irrefl _ this⟩
  have hη1c : ContinuousOn (fun x => min η (Metric.infDist x Ωᶜ ^ 2)) Ω :=
    (continuous_const.min ((Metric.continuous_infDist_pt _).pow 2)).continuousOn
  have hη10 : ∀ x ∈ Ω, 0 < min η (Metric.infDist x Ωᶜ ^ 2) := fun x hx =>
    lt_min hη (pow_pos ((hΩ.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h hx) 2)
  obtain ⟨η₂, c1, c2, c3⟩ := exact_orientation hΩ T' hsub hη1c hη10
  obtain ⟨g', u', B', C, hb⟩ := H A (q 0 + r) T' Ω _ _ _ (fun x => (1 - y ^ 4) * p x) g _ η₂ hA1 hΩ D.flow
    (by linarith) hsub (contDiffOn_const.mul (hpR.mono hΩR)) (fun x hx => by
      obtain ⟨e1, e2, e3⟩ := heq x hx.1 hx.2.1
      obtain ⟨b1, b2, b3, b4, b5⟩ := D.bound x hx.1
      have hv := pval_start (Λ := Λ) hB (by linarith : 1 / 2 ≤ y) hy3 b1 b2 b3 b4 b5
      refine ⟨mul_pos hy4 (hp0 x (hΩR hx)), ?_, ?_, hdev x hx⟩
      · refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by have := hK.2 A; linarith)) hKy
        rw [e2]; exact mul_le_mul_of_nonneg_left b2 hy4.le
      · simp only [entropyVec, e1, e2, e3]; exact hv) c1 fun x hx => (c2 x hx).1
  have hsc := c3 g' u' B' C
  -- the entropy flux
  have hdetb : ∀ x ∈ Metric.ball q r, (gb x).det ≠ 0 := D.det
  have hM'U : M' ⊆ U := fun x hx => (D.mem x hx.1).1.1.1
  have hSb : ContDiffOn ℝ 1 (dens gb (entropyVec pb ub)) M' := by
    have h2 : ContDiffOn ℝ ∞ (entropyVec pb ub) M' :=
      ((h.smooth_p.mono hM'U).rpow_const_of_ne fun x hx => (hpb x hx.1).ne').smul (h.smooth_u.mono hM'U)
    exact (contDiffOn_pi.2 fun a => contDiffOn_dens (h.smooth_g.mono hM'U) h2 (fun x hx => hdetb x hx.1) a).of_le (by simp)
  have hSeq : ∀ x ∈ Metric.ball q r, 0 < F' x → dens g (entropyVec p u) x = dens gb (entropyVec pb ub) x := fun x hx hF => by
    obtain ⟨e1, e2, e3⟩ := heq x hx hF
    rw [dens_eq_smul, dens_eq_smul, e1, e2, e3]
  have hθ' : 1 - (1 - fac y) = fac y := by ring
  have hfl := hWF M' F' (fun x => κ * L (x - q)) (dens g (entropyVec p u)) (dens gb (entropyVec pb ub)) (1 - fac y) c ‖κ • L‖
    hM' D.smooth D.smooth_h (by have := fac_le_one hyp hy3.le; linarith) (by have := fac_pos hyp; linarith) D.c_pos
    (hS'.weakDiv hM') hSb (fun x hx hF => ⟨hSeq x hx.1 hF, ?_⟩) (D.ae_ne.mono fun x hx hxM => hx hxM.1)
    (fun x _ => by rw [((time_hasFDerivAt L q x).const_mul κ).fderiv])
    (fun x hx hF => D.ahead x hx.1 (by rw [← (D.mem x hx.1).2]; exact hF) _ hθ) (fun x hx _ => ?_)
  rotate_left
  · have h2 := hdiv x ⟨hx.1, hF⟩
    rw [divDens] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun a _ => pd_congr std ?_
    filter_upwards [hRo.mem_nhds ⟨hx.1, hF⟩] with z hz
    rw [hSeq z hz.1 hz.2]
  · rw [dens_eq_smul, map_smul, map_smul, D.fderiv_h]
    exact smul_le_smul_of_nonneg_left (D.leave x hx.1).le
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (hpb x hx.1).le _))
  have hflux : WeakDivNonneg M' (mix O (dens g fun x => fac y • entropyVec p u x) (dens g (entropyVec p u))) := by
    refine weakDiv_congr hM' hfl fun x hx => ?_
    by_cases hxO : x ∈ O
    · rw [mix_on hxO, mix_on (show x ∈ {x | 0 < F' x ∧ F' x < κ * L (x - q)} from hxO.1.2), hθ', ← hSeq x hx.1 hxO.1.2.1]
      ext a; simp only [dens, Pi.smul_apply, smul_eq_mul]; ring
    · rw [mix_off hxO, mix_off fun h3 => hxO ⟨⟨hx.1, h3⟩, hx.2⟩]
  -- gluing
  have hbr : BdryRel M' O η₂ := fun x hx z hz hzO => by
    have h2 : z ∈ Ωᶜ := fun h3 => hzO ⟨h3, hz.2⟩
    have h3 := Metric.infDist_le_dist_of_mem (x := x) h2
    rw [dist_eq_norm] at h3
    exact ((c2 x hx.1).2.trans (min_le_right _ _)).trans (pow_le_pow_left₀ Metric.infDist_nonneg h3 2)
  have hKA : ∀ x ∈ O, 0 < y ^ 4 * p x ∧ y ^ 4 * p x ≤ max (K A) B := fun x hx => by
    have h2 := hp0 x (hOR hx)
    have h3 : p x ≤ B := by rw [(heq x hx.1.1 hx.1.2.1).2.1]; exact (D.bound x hx.1.1).2.1
    exact ⟨by positivity, (by nlinarith : y ^ 4 * p x ≤ B).trans (le_max_right _ _)⟩
  obtain ⟨hsol, hC0⟩ := hRG Λ M' O g p u (fun x => y ^ 4 * p x) η₂ (fun x => fac y • entropyVec p u x) g' u' B'
    (max (K A) B) hM' hS' hO hOM ((hgR.mono hOR).of_le (by simp)) (contDiffOn_const.mul (hpR.mono hOR)) hKA C hbr
    (fun x hx => ⟨fun c d a b => ((hb x hx.1 hx.2).1 c d a b).trans (le_max_left _ _),
      (hb x hx.1 hx.2).2.mono (le_max_left _ _)⟩) hflux
  refine ⟨mix O g' g, mix O (fun x => y ^ 4 * p x) p, mix O u' u, hsol, fun x hx => ⟨mix_off hx, mix_off hx, mix_off hx⟩,
    fun x hx => ?_, ⟨C.metric_C2.congr fun x hx => mix_on hx, C.velocity_cont.congr fun x hx => mix_on hx⟩, fun x hx => ?_⟩
  · by_cases hxO : x ∈ O
    · have h2 : η₂ x ≤ η := (c2 x hxO.1).2.trans (min_le_left _ _)
      exact mix_close hO hxO ⟨fun a b => (C.close_g x hxO a b).trans h2, fun d a b => (C.close_dg x hxO d a b).trans h2⟩
    · have h2 := hC0 x hx hxO
      exact ⟨fun a b => (h2.1 a b).trans hη.le, fun d a b => (h2.2 d a b).trans hη.le⟩
  · refine ⟨mix_on hx, ?_⟩
    rw [mix_on hx, mix_on hx]
    have h2 := (hsc x hx).2.1
    have h3 : (fun x => fac y • entropyVec p u x) x = (fac y * p x ^ (3 / 4 : ℝ)) • u x := by
      simp only [entropyVec, smul_smul]
    rw [h3, ip_smul_right] at h2
    exact neg_of_mul_neg_right h2 (mul_pos (fac_pos hyp) (Real.rpow_pos_of_pos (hp0 x (hOR hx)) _)).le

end RadShock
end Flexibility
