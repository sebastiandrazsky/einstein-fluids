import Flex.DataMetricForm
import Flex.DataMetricGlue

/-!
# `Data.MetricStatement`: the pieces of the background metric fit together

Every entry of the background metric is a constant plus a function `Gg U w ρ` of `(x⁰, x¹)`. The plane is covered by three closed sets:
right cloud with the gap, left cloud with the gap, closed mixing region. On each of them the entry is a function that is smooth near
all points with `|x⁰| < 1/2` (in the mixing region by `fl_contDiff`, the contact point included), and the first derivatives agree
at common points. `C11On.paste` gives `C^{1,1}`. Main theorem: `metricStatement`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Data

/-! ## 1. One entry as a function of `(t, x)` -/

/-- The mixing region in the `(t,x)`-plane. -/
def wd : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ |p.2| < sig p.1}

/-- The value inside, and the function. -/
def Gin (U : ℝ × ℝ → ℝ) (w ρ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  U (p.1, (p.2 ^ 2 + sig p.1 ^ 2) / (2 * sig p.1)) * w (p.2 / sig p.1)
    + (1 - (p.2 / sig p.1) ^ 2) * ((1 - (p.2 / sig p.1) ^ 2) * ρ (p.2 / sig p.1) * mA p.1)
def Gg (U : ℝ × ℝ → ℝ) (w ρ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  open Classical in if p ∈ wd then Gin U w ρ p else U (p.1, |p.2|) * w (sgn p.2)
/-- The value outside, on the side `e = ±1`. -/
def Gout (U : ℝ × ℝ → ℝ) (w : ℝ → ℝ) (e : ℝ) (p : ℝ × ℝ) : ℝ := U (p.1, e * p.2) * w e

structure Entry (U u : ℝ × ℝ → ℝ) (w ρ : ℝ → ℝ) : Prop where
  hU : ContDiff ℝ ∞ U
  hU0 : ∀ t S, 5 * S + 4 * t ≤ 0 → U (t, S) = 0
  hu : ContDiffOn ℝ ∞ u strip
  hUu : ∀ t z, 0 < t → (t, z) ∈ strip → U (t, mS t z) = mA t * u (t, z)
  hw : ContDiff ℝ ∞ w
  hw1 : HasDerivAt w 0 1
  hw2 : HasDerivAt w 0 (-1)
  hρ : ContDiff ℝ ∞ ρ

lemma sig_pos {t : ℝ} (ht : 0 < t) : 0 < sig t := by unfold sig; positivity
lemma sig_nonneg (t : ℝ) : 0 ≤ sig t := by unfold sig; positivity

/-! ## 2. The smooth extension of the inner value -/

def b1 : ContDiffBump (0:ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
def b2 : ContDiffBump (0:ℝ) := ⟨3 / 2, 7 / 4, by norm_num, by norm_num⟩

/-- `f(t,z)` for this entry, cut off. -/
def cutf (u : ℝ × ℝ → ℝ) (w ρ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  b1 q.1 * b2 q.2 * (u q * w q.2 + (1 - q.2 ^ 2) * ((1 - q.2 ^ 2) * ρ q.2))

lemma cutf_zero (u : ℝ × ℝ → ℝ) (w ρ : ℝ → ℝ) {q : ℝ × ℝ} (hq : q ∉ Metric.closedBall (0:ℝ) (3 / 4) ×ˢ Metric.closedBall (0:ℝ) (7 / 4)) :
    cutf u w ρ q = 0 := by
  rw [Set.mem_prod, not_and_or, Metric.mem_closedBall, Metric.mem_closedBall, not_le, not_le] at hq
  unfold cutf
  rcases hq with h | h
  · rw [b1.zero_of_le_dist h.le]; ring
  · rw [b2.zero_of_le_dist h.le]; ring

lemma cutf_supp (u : ℝ × ℝ → ℝ) (w ρ : ℝ → ℝ) : HasCompactSupport (cutf u w ρ) :=
  HasCompactSupport.intro ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) fun _ hq => cutf_zero u w ρ hq

section entry
variable {U u : ℝ × ℝ → ℝ} {w ρ : ℝ → ℝ} (H : Entry U u w ρ)
include H

lemma cutf_smooth : ContDiff ℝ ∞ (cutf u w ρ) := contDiff_iff_contDiffAt.2 fun q => by
  by_cases hq : q ∈ Metric.closedBall (0:ℝ) (3 / 4) ×ˢ Metric.closedBall (0:ℝ) (7 / 4)
  · have h1 : q ∈ strip := by
      have h2 := hq.1
      have h3 := hq.2
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at h2 h3
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have h4 := H.hu.contDiffAt (isOpen_strip.mem_nhds h1)
    have h5 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => w q.2) q := (H.hw.comp contDiff_snd).contDiffAt
    have h6 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => ρ q.2) q := (H.hρ.comp contDiff_snd).contDiffAt
    have h7 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => 1 - q.2 ^ 2) q := ContDiff.contDiffAt (by fun_prop)
    have h8 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => b1 q.1 * b2 q.2) q :=
      ((b1.contDiff.comp contDiff_fst).mul (b2.contDiff.comp contDiff_snd)).contDiffAt
    exact h8.mul ((h4.mul h5).add (h7.mul (h7.mul h6)))
  · have h1 : IsClosed (Metric.closedBall (0:ℝ) (3 / 4) ×ˢ Metric.closedBall (0:ℝ) (7 / 4)) :=
      Metric.isClosed_closedBall.prod Metric.isClosed_closedBall
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h1.isOpen_compl.mem_nhds hq] with p hp using cutf_zero u w ρ hp

/-- Inside, also a little beyond the boundary, the value is the flat function. -/
lemma Gin_eq {p : ℝ × ℝ} (h1 : 0 < p.1) (h2 : p.1 ≤ 1 / 2) (h3 : |p.2 / sig p.1| ≤ 3 / 2) :
    Gin U w ρ p = fl 0 (cutf u w ρ) p := by
  have hs := sig_pos h1
  have h4 := abs_le.1 h3
  have h5 : (p.1, p.2 / sig p.1) ∈ strip := ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith, by simp only; linarith⟩
  have h6 : (p.2 ^ 2 + sig p.1 ^ 2) / (2 * sig p.1) = mS p.1 (p.2 / sig p.1) := by unfold mS; field_simp; ring
  have h7 : b1 p.1 = 1 := b1.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_pos h1]; exact h2)
  have h8 : b2 (p.2 / sig p.1) = 1 := b2.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact h3)
  have h9 : wt 0 p.1 = mA p.1 := by unfold wt mA; rw [pow_zero, one_mul]
  unfold Gin fl cutf
  rw [h6, H.hUu _ _ h1 h5, h9]
  simp only [h7, h8]; ring

/-! ## 3. First derivatives at the common points -/

/-- In the gap, its boundary included, the outer value has derivative zero. -/
lemma Gout_gap {e : ℝ} {p : ℝ × ℝ} (hp : 5 * (e * p.2) + 4 * p.1 ≤ 0) : HasFDerivAt (Gout U w e) (0 : ℝ × ℝ →L[ℝ] ℝ) p := by
  have h1 : ContDiff ℝ ∞ (Gout U w e) :=
    (H.hU.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))).mul contDiff_const
  have h2 := ((h1.differentiable (by simp)) p).hasFDerivAt
  let l : ℝ × ℝ →L[ℝ] ℝ := (5 * e) • ContinuousLinearMap.snd ℝ ℝ ℝ + (4:ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hl : ∀ q, l q = 5 * (e * q.2) + 4 * q.1 := fun q => by simp [l]; ring
  have h3 : Convex ℝ {q | l q ≤ 0} := convex_halfSpace_le l.toLinearMap.isLinear 0
  have h4 : (interior {q | l q ≤ 0}).Nonempty := by
    refine ⟨(-1, 0), mem_interior.2 ⟨{q | l q < 0}, fun q hq => show l q ≤ 0 from le_of_lt (show l q < 0 from hq), isOpen_lt l.continuous continuous_const, ?_⟩⟩
    show l (-1, 0) < 0
    rw [hl]; norm_num
  have h5 : p ∈ {q | l q ≤ 0} := by show l p ≤ 0; rw [hl]; exact hp
  have h6 : HasFDerivWithinAt (Gout U w e) (0 : ℝ × ℝ →L[ℝ] ℝ) {q | l q ≤ 0} p := by
    refine (hasFDerivWithinAt_const (0:ℝ) p _).congr (fun q hq => ?_) ?_
    · have h7 : l q ≤ 0 := hq
      rw [hl] at h7
      unfold Gout; rw [H.hU0 _ _ h7, zero_mul]
    · unfold Gout; rw [H.hU0 _ _ hp, zero_mul]
  rw [← (uniqueDiffWithinAt_convex h3 h4 (subset_closure h5)).eq h2.hasFDerivWithinAt h6]
  exact h2

/-- At the edge of the mixing region the values inside and outside have the same first derivative. -/
lemma match_edge {e : ℝ} (he : e = 1 ∨ e = -1) {p : ℝ × ℝ} (h1 : 0 < p.1) (h2 : p.1 < 1 / 2) (h3 : e * p.2 = sig p.1) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (Gout U w e) L p ∧ HasFDerivAt (fl 0 (cutf u w ρ)) L p := by
  have hs := sig_pos h1
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have h4 : p.2 = e * sig p.1 := by rw [← h3, ← mul_assoc, hee, one_mul]
  have hz : p.2 / sig p.1 = e := by rw [h4]; field_simp
  have hwe : HasDerivAt w 0 (p.2 / sig p.1) := by rw [hz]; rcases he with rfl | rfl; exacts [H.hw1, H.hw2]
  set M : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ) with hM
  have hU' : HasFDerivAt U (fderiv ℝ U (p.1, sig p.1)) (p.1, sig p.1) := ((H.hU.differentiable (by simp)) _).hasFDerivAt
  refine ⟨w e • (fderiv ℝ U (p.1, sig p.1)).comp M, ?_, ?_⟩
  · have a1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1, e * q.2)) M p :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul e)
    have a2 := HasFDerivAt.comp p (by simp only [h3]; exact hU') a1
    exact a2.mul_const (w e)
  · -- the derivative of `S`
    have a1 := hasFDerivAt_zet h1
    have a2 : HasFDerivAt (fun q : ℝ × ℝ => sig q.1) ((p.1 / 10) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have : HasDerivAt sig (p.1 / 10) p.1 := by
        refine ((hasDerivAt_pow 2 p.1).div_const 20).congr_deriv ?_
        norm_num; ring
      exact this.comp_hasFDerivAt p hasFDerivAt_fst
    have a3 : HasFDerivAt (fun q : ℝ × ℝ => (q.2 ^ 2 + sig q.1 ^ 2) / (2 * sig q.1)) (e • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have b1 := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).mul a1).add a2 |>.const_mul (1 / 2 : ℝ)
      have b2 : (fun q : ℝ × ℝ => (q.2 ^ 2 + sig q.1 ^ 2) / (2 * sig q.1)) = fun q => 1 / 2 * (q.2 * (q.2 / sig q.1) + sig q.1) := by
        ext q
        rcases eq_or_ne (sig q.1) 0 with h | h
        · simp [h]
        · field_simp
      rw [b2]
      refine b1.congr_fderiv ?_
      have hp' := h1.ne'
      ext
      · simp [hz]
        rw [h4]; unfold sig; field_simp; linear_combination (-20 * p.1) * hee
      · simp [hz]
        rw [h4]; unfold sig; field_simp; ring
    have a4 : (p.2 ^ 2 + sig p.1 ^ 2) / (2 * sig p.1) = sig p.1 := by
      rw [h4, mul_pow, pow_two e, hee]; field_simp; ring
    have a5 : HasFDerivAt (fun q : ℝ × ℝ => (q.1, (q.2 ^ 2 + sig q.1 ^ 2) / (2 * sig q.1))) M p := hasFDerivAt_fst.prodMk a3
    have a6 : HasFDerivAt (fun q : ℝ × ℝ => U (q.1, (q.2 ^ 2 + sig q.1 ^ 2) / (2 * sig q.1))) ((fderiv ℝ U (p.1, sig p.1)).comp M) p :=
      HasFDerivAt.comp p (by simp only [a4]; exact hU') a5
    have a7 := hwe.comp_hasFDerivAt p a1
    have a8 := a6.mul a7
    have a9 : DifferentiableAt ℝ (fun q : ℝ × ℝ => 1 - (q.2 / sig q.1) ^ 2) p :=
      (differentiableAt_const 1).sub (a1.differentiableAt.pow 2)
    have a10 : DifferentiableAt ℝ (fun q : ℝ × ℝ => ρ (q.2 / sig q.1)) p :=
      ((H.hρ.differentiable (by simp)) _).comp p a1.differentiableAt
    have a11 : DifferentiableAt ℝ (fun q : ℝ × ℝ => mA q.1) p :=
      ((mA_contDiff.differentiable (by simp)) _).comp p differentiableAt_fst
    have a12 := a9.hasFDerivAt.mul ((a9.mul a10).mul a11).hasFDerivAt
    have a13 := a8.add a12
    have hz2 : 1 - e ^ 2 = 0 := by rw [pow_two, hee]; ring
    have a14 : HasFDerivAt (Gin U w ρ) (w e • (fderiv ℝ U (p.1, sig p.1)).comp M) p := by
      refine a13.congr_fderiv ?_
      ext <;> simp [hz2, hz]
    refine a14.congr_of_eventuallyEq ?_
    have c1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 0 < q.1 := continuous_fst.continuousAt.eventually (lt_mem_nhds h1)
    have c2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 < 1 / 2 := continuous_fst.continuousAt.eventually (gt_mem_nhds h2)
    have c3 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.2 / sig q.1| < 3 / 2 := by
      refine a1.continuousAt.abs.eventually (gt_mem_nhds ?_)
      show |p.2 / sig p.1| < 3 / 2
      rw [hz]; rcases he with rfl | rfl <;> norm_num
    filter_upwards [c1, c2, c3] with q d1 d2 d3
    exact (Gin_eq H d1 d2.le d3.le).symm

/-! ## 4. The entry is `C^{1,1}` -/

/-- The closed sets: the side `e`, the closed mixing region. -/
def Cs (e : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ e * p.2 ∧ (p.1 ≤ 0 ∨ sig p.1 ≤ e * p.2)}
def Cm : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ |p.2| ≤ sig p.1}

omit H in
lemma sig_continuous : Continuous sig := by unfold sig; fun_prop

omit H in
lemma isClosed_Cs (e : ℝ) : IsClosed (Cs e) := by
  have h1 : Continuous fun p : ℝ × ℝ => e * p.2 := by fun_prop
  have h2 : Continuous fun p : ℝ × ℝ => sig p.1 := sig_continuous.comp continuous_fst
  exact (isClosed_le continuous_const h1).inter ((isClosed_le continuous_fst continuous_const).union (isClosed_le h2 h1))

omit H in
lemma isClosed_Cm : IsClosed Cm :=
  (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_snd.abs (sig_continuous.comp continuous_fst))

omit H in
lemma sgn_side {e : ℝ} (he : e = 1 ∨ e = -1) {x : ℝ} (hx : 0 < e * x) : sgn x = e ∧ |x| = e * x := by
  rcases he with rfl | rfl
  · rw [one_mul] at hx; simp [sgn, sign_pos hx, abs_of_pos hx]
  · have hx' : x < 0 := by linarith
    simp [sgn, sign_neg hx', abs_of_neg hx']

lemma Gg_side {e : ℝ} (he : e = 1 ∨ e = -1) {p : ℝ × ℝ} (hp : p ∈ Cs e) : Gg U w ρ p = Gout U w e p := by
  obtain ⟨h1, h2⟩ := hp
  have habs : e * p.2 ≤ |p.2| := by
    rcases he with rfl | rfl
    · simpa using le_abs_self p.2
    · simpa using neg_le_abs p.2
  have h3 : p ∉ wd := fun h => by
    rcases h2 with h4 | h4
    · exact absurd h.1 (not_lt.2 h4)
    · exact absurd (h4.trans habs) (not_le.2 h.2)
  unfold Gg Gout
  rw [ite_eq_right h3]
  rcases h1.lt_or_eq with h4 | h4
  · obtain ⟨h5, h6⟩ := sgn_side he h4
    rw [h5, h6]
  · have h5 : p.2 = 0 := by rcases he with rfl | rfl <;> linarith
    have h6 : p.1 ≤ 0 := by
      rcases h2 with h7 | h7
      · exact h7
      · by_contra h8
        have := sig_pos (not_le.1 h8)
        linarith
    rw [h5, abs_zero, mul_zero, H.hU0 _ _ (by linarith), zero_mul, zero_mul]

lemma Gg_mid {p : ℝ × ℝ} (h0 : p.1 ≤ 1 / 2) (hp : p ∈ Cm) : Gg U w ρ p = fl 0 (cutf u w ρ) p := by
  obtain ⟨h1, h2⟩ := hp
  rcases h1.lt_or_eq with h3 | h3
  · have hs := sig_pos h3
    have h4 : |p.2 / sig p.1| ≤ 1 := by rw [abs_div, abs_of_pos hs]; exact (div_le_one hs).2 h2
    rw [← Gin_eq H h3 h0 (by linarith)]
    rcases h2.lt_or_eq with h5 | h5
    · unfold Gg; rw [ite_eq_left (show p ∈ wd from ⟨h3, h5⟩)]
    · have h6 : p ∉ wd := fun h => (ne_of_lt h.2) h5
      have h7 : p.2 / sig p.1 = sgn p.2 := by
        have h8 : p.2 ≠ 0 := by rw [← abs_pos, h5]; exact hs
        rcases lt_or_gt_of_ne h8 with h9 | h9
        · rw [abs_of_neg h9] at h5
          rw [← h5]; simp only [sgn, sign_neg h9]; field_simp; simp
        · rw [abs_of_pos h9] at h5
          rw [← h5]; simp only [sgn, sign_pos h9]; field_simp; simp
      have h8 : 1 - (p.2 / sig p.1) ^ 2 = 0 := by rw [← sq_abs, abs_div, h5, abs_of_pos hs]; field_simp; simp
      have h9 : (p.2 ^ 2 + sig p.1 ^ 2) / (2 * sig p.1) = sig p.1 := by rw [← sq_abs, h5]; field_simp; ring
      unfold Gg Gin
      rw [ite_eq_right h6, h8, h9, h7, h5]; ring
  · have h4 : p.2 = 0 := by
      rw [← h3] at h2; simpa [sig] using h2
    have h6 : p ∉ wd := fun h => (ne_of_lt h.1) h3
    rw [fl_nonpos _ _ h3.symm.le]
    unfold Gg; rw [ite_eq_right h6, h4, abs_zero, H.hU0 _ _ (by linarith), zero_mul]

lemma match_side {e : ℝ} (he : e = 1 ∨ e = -1) {p : ℝ × ℝ} (h0 : p.1 < 1 / 2) (h1 : p ∈ Cs e) (h2 : p ∈ Cm) :
    fderiv ℝ (Gout U w e) p = fderiv ℝ (fl 0 (cutf u w ρ)) p := by
  have habs : e * p.2 ≤ |p.2| := by
    rcases he with rfl | rfl
    · simpa using le_abs_self p.2
    · simpa using neg_le_abs p.2
  rcases h2.1.lt_or_eq with h3 | h3
  · have h4 : e * p.2 = sig p.1 := le_antisymm (habs.trans h2.2) (h1.2.resolve_left (not_le.2 h3))
    obtain ⟨L, h5, h6⟩ := match_edge H he h3 h0 h4
    rw [h5.fderiv, h6.fderiv]
  · have h4 : p.2 = 0 := by
      have := h2.2; rw [← h3] at this; simpa [sig] using this
    rw [(Gout_gap H (e := e) (p := p) (by rw [h4, ← h3]; simp)).fderiv,
      (fl_hasFDerivAt 0 (cutf_smooth H) (cutf_supp u w ρ) p).fderiv, dfl_nonpos _ _ h3.symm.le]

lemma match_gap {p : ℝ × ℝ} (h1 : p ∈ Cs 1) (h2 : p ∈ Cs (-1)) : fderiv ℝ (Gout U w 1) p = fderiv ℝ (Gout U w (-1)) p := by
  have h3 : p.2 = 0 := by have := h1.1; have := h2.1; linarith
  have h4 : p.1 ≤ 0 := by
    rcases h1.2 with h | h
    · exact h
    · by_contra h8
      have := sig_pos (not_le.1 h8)
      rw [h3] at h; linarith
  rw [(Gout_gap H (e := 1) (p := p) (by rw [h3]; linarith)).fderiv, (Gout_gap H (e := -1) (p := p) (by rw [h3]; linarith)).fderiv]

/-- **Every entry of the background metric is `C^{1,1}`**, at the contact point too. -/
theorem Gg_c11 : C11On (Gg U w ρ) {p : ℝ × ℝ | |p.1| < 1 / 2} := by
  have hM : IsOpen {p : ℝ × ℝ | |p.1| < 1 / 2} := isOpen_lt continuous_fst.abs continuous_const
  have ho : ∀ e, ContDiff ℝ 2 (Gout U w e) := fun e =>
    ((H.hU.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))).mul contDiff_const).of_le (by simp)
  refine C11On.paste (ι := Fin 3) hM (C := ![Cs 1, Cs (-1), Cm]) (A := ![Gout U w 1, Gout U w (-1), fl 0 (cutf u w ρ)]) ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · exact isClosed_Cs 1
    · exact isClosed_Cs (-1)
    · exact isClosed_Cm
  · intro p _
    by_cases h1 : p ∈ Cm
    · exact ⟨2, h1⟩
    · have h2 : p.1 ≤ 0 ∨ sig p.1 ≤ |p.2| := by
        by_contra h; push Not at h
        exact h1 ⟨h.1.le, h.2.le⟩
      rcases le_total 0 p.2 with h3 | h3
      · refine ⟨0, ?_⟩
        rw [abs_of_nonneg h3] at h2
        show 0 ≤ 1 * p.2 ∧ _
        rw [one_mul]; exact ⟨h3, h2⟩
      · refine ⟨1, ?_⟩
        rw [abs_of_nonpos h3] at h2
        show 0 ≤ -1 * p.2 ∧ _
        rw [neg_one_mul]; exact ⟨by linarith, h2⟩
  · intro i; fin_cases i
    · exact (ho 1).contDiffOn
    · exact (ho (-1)).contDiffOn
    · exact (fl_contDiff 2 0 _ (cutf_smooth H) (cutf_supp u w ρ)).contDiffOn
  · intro i p hp hi
    have hp' := (abs_lt.1 (show |p.1| < 1 / 2 from hp)).2
    fin_cases i
    · exact Gg_side H (Or.inl rfl) hi
    · exact Gg_side H (Or.inr rfl) hi
    · exact Gg_mid H hp'.le hi
  · intro i j p hp hi hj
    have hp' := (abs_lt.1 (show |p.1| < 1 / 2 from hp)).2
    fin_cases i <;> fin_cases j
    · rfl
    · exact match_gap H hi hj
    · exact match_side H (Or.inl rfl) hp' hi hj
    · exact (match_gap H hj hi).symm
    · rfl
    · exact match_side H (Or.inr rfl) hp' hi hj
    · exact (match_side H (Or.inl rfl) hp' hj hi).symm
    · exact (match_side H (Or.inr rfl) hp' hj hi).symm
    · rfl
end entry

end Data
end Flexibility
