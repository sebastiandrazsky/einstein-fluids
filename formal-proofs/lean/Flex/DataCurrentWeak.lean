import Flex.DataCurrentLip
import Flex.BoundaryMollify

/-!
# Package 4 (Current), part 4: `bj` is conserved in the sense of distributions

Off the curves `|x¹| = σ(x⁰)`, which have measure zero, `bj = (∂_x Ψ, -∂_t Ψ)` with the Lipschitz function `Ψ`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff NNReal
noncomputable section
namespace Flexibility
namespace Data
namespace Cur

/-! ## 1. The values of `bj` -/

lemma bj_in {x : Pt 4} (h : |x 1| < sig (x 0)) (h0 : -16 < x 0) :
    bj x = ![Gc (x 0), -dGc (x 0) * x 1, 0, 0] := by
  rcases le_or_gt (x 0) 0 with ht | ht
  · have hx : x ∉ wedge := fun hx => absurd hx.1 (not_lt.2 ht)
    have h1 : psi (x 0) |x 1| ≤ 0 := by
      simp only [sig] at h; unfold psi; nlinarith
    have h2 : ps (x 0) ≤ 0 := by rw [ps_eq]; nlinarith
    rw [bj, ite_eq_right hx, mas_zero h1, zero_smul]
    funext a
    fin_cases a <;> simp [Gc, dGc, Mas_zero h2, mas_zero h2]
  · have hx : x ∈ wedge := ⟨ht, h⟩
    rw [bj, ite_eq_left hx]
    funext a
    fin_cases a
    · rfl
    · simp only [dGc, zet, ps]
      simp
      ring
    · rfl
    · rfl

/-- Outside, on the side `e = ±1`. -/
lemma bj_out {x : Pt 4} {e : ℝ} (he : e = 1 ∨ e = -1) (h : sig (x 0) < e * x 1) :
    bj x = mas (psi (x 0) (e * x 1)) • ![5 / 3, -(4 / 3) * e, 0, 0] := by
  have h0 := sig_nonneg (x 0)
  have habs : |x 1| = e * x 1 ∧ sgn (x 1) = e := by
    rcases he with rfl | rfl
    · rw [one_mul] at h ⊢
      exact ⟨abs_of_pos (by linarith), by simp [sgn, sign_pos (show 0 < x 1 by linarith)]⟩
    · exact ⟨by rw [abs_of_neg (by linarith)]; ring, by simp [sgn, sign_neg (show x 1 < 0 by linarith)]⟩
  have hx : x ∉ wedge := fun hx => absurd hx.2 (by rw [habs.1]; exact not_lt.2 h.le)
  rw [bj, ite_eq_right hx, habs.1, habs.2, dustU]

lemma bj_two (x : Pt 4) : bj x 2 = 0 ∧ bj x 3 = 0 := by
  unfold bj; split_ifs <;> simp [dustU]

/-! ## 2. Line derivatives of functions of `(x⁰, x¹)` -/

lemma line0 {F : ℝ → ℝ → ℝ} {x : Pt 4} {c : ℝ} (h : HasDerivAt (fun s => F s (x 1)) c (x 0)) :
    HasLineDerivAt ℝ (fun y : Pt 4 => F (y 0) (y 1)) c x (std 0) := by
  have h1 : (fun s : ℝ => F ((x + s • std 0) 0) ((x + s • std 0) 1)) = fun s => F (x 0 + s) (x 1) := by
    funext s; simp [std]
  unfold HasLineDerivAt
  rw [h1]
  exact HasDerivAt.comp_const_add (f := fun s => F s (x 1)) (x 0) 0 (by simpa using h)

lemma line1 {F : ℝ → ℝ → ℝ} {x : Pt 4} {c : ℝ} (h : HasDerivAt (fun s => F (x 0) s) c (x 1)) :
    HasLineDerivAt ℝ (fun y : Pt 4 => F (y 0) (y 1)) c x (std 1) := by
  have h1 : (fun s : ℝ => F ((x + s • std 1) 0) ((x + s • std 1) 1)) = fun s => F (x 0) (x 1 + s) := by
    funext s; simp [std]
  unfold HasLineDerivAt
  rw [h1]
  exact HasDerivAt.comp_const_add (f := fun s => F (x 0) s) (x 1) 0 (by simpa using h)

lemma cont0 : Continuous fun x : Pt 4 => x 0 := continuous_apply 0
lemma cont1 : Continuous fun x : Pt 4 => x 1 := continuous_apply 1
lemma contsig : Continuous fun x : Pt 4 => sig (x 0) := by unfold sig; fun_prop

lemma isOpen_slab (b : ℝ) : IsOpen (slab b) :=
  (isOpen_lt cont0.abs continuous_const).inter (isOpen_lt (cont1.abs.add (continuous_const.mul cont0)) continuous_const)

lemma slab_bounds {b : ℝ} (hb1 : b ≤ 1 / 40) {x : Pt 4} (hx : x ∈ slab b) : |x 0| < 1 / 40 ∧ |x 1| < 6 / 40 ∧
    psi (x 0) |x 1| ≤ 1 / 4 := by
  have h1 := abs_lt.1 hx.1
  have h2 : |x 1| + 2 * x 0 < 4 * b := hx.2
  refine ⟨hx.1.trans_le hb1, by linarith, ?_⟩
  unfold psi; linarith

/-- The two line derivatives of the stream function are the components of `bj`. -/
lemma stream_deriv {b : ℝ} (hb1 : b ≤ 1 / 40) {g : Pt 4 → ℝ} (hg : ∀ x : Pt 4, (x 0, x 1) ∈ box → g x = Ps (x 0, x 1))
    {x : Pt 4} (hx : x ∈ slab b) (hne : |x 1| ≠ sig (x 0)) :
    lineDeriv ℝ g x (std 1) = bj x 0 ∧ lineDeriv ℝ g x (std 0) = -bj x 1 := by
  have hbox : ∀ᶠ y in 𝓝 x, g y = Ps (y 0, y 1) := by
    filter_upwards [(isOpen_slab b).mem_nhds hx] with y hy
    have h := slab_bounds hb1 hy
    have h1 := abs_lt.1 h.1
    have h2 := abs_lt.1 h.2.1
    exact hg y ⟨⟨by show _ ≤ y 0; linarith, by show y 0 ≤ _; linarith⟩, ⟨by show _ ≤ y 1; linarith, by show y 1 ≤ _; linarith⟩⟩
  have hsl := slab_bounds hb1 hx
  have hb0 := abs_lt.1 hsl.1
  rcases lt_or_gt_of_ne hne with h | h
  · -- inside
    have e1 : g =ᶠ[𝓝 x] fun y => (fun t s => Gc t * s) (y 0) (y 1) := by
      filter_upwards [hbox, (isOpen_lt cont1.abs contsig).mem_nhds h] with y h1 h2
      have h3 : |y 1| ≤ sig (y 0) := le_of_lt h2
      rw [h1]; simp only [Ps, ite_eq_left h3]
    rw [bj_in h (by linarith), e1.lineDeriv_eq, e1.lineDeriv_eq]
    constructor
    · refine (line1 (F := fun t s => Gc t * s) ?_).lineDeriv
      simpa using (hasDerivAt_id (x 1)).const_mul (Gc (x 0))
    · refine (line0 (F := fun t s => Gc t * s) ?_).lineDeriv.trans (by simp : dGc (x 0) * x 1 = _)
      exact (Gc_deriv (abs_lt.2 ⟨by linarith, by linarith⟩)).mul_const (x 1)
  · -- outside
    obtain ⟨e, he, h1⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ sig (x 0) < e * x 1 := by
      rcases abs_cases (x 1) with h2 | h2
      · exact ⟨1, Or.inl rfl, by linarith [h2.1]⟩
      · exact ⟨-1, Or.inr rfl, by linarith [h2.1]⟩
    have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    have e1 : g =ᶠ[𝓝 x] fun y => (fun t s => e * Mas (psi t (e * s))) (y 0) (y 1) := by
      filter_upwards [hbox, (isOpen_lt contsig (continuous_const.mul cont1)).mem_nhds h1] with y h1 h2
      have h3 : sig (y 0) < e * y 1 := h2
      rw [h1]
      rcases he with rfl | rfl
      · rw [Ps_right (by simpa using h3.le)]; simp
      · rw [Ps_left (by show y 1 ≤ -sig (y 0); linarith)]; simp
    rw [bj_out he h1, e1.lineDeriv_eq, e1.lineDeriv_eq]
    constructor
    · have d : HasDerivAt (fun s => psi (x 0) (e * s)) (5 / 3 * e) (x 1) := by
        have := (((hasDerivAt_id (x 1)).const_mul e).const_mul 5).add_const (4 * x 0) |>.div_const 3
        unfold psi
        refine this.congr_deriv ?_
        ring
      have d3 : HasDerivAt (fun s => Mas (psi (x 0) (e * s))) (mas (psi (x 0) (e * x 1)) * (5 / 3 * e)) (x 1) :=
        HasDerivAt.comp (h₂ := Mas) (x 1) (Mas_deriv (psi (x 0) (e * x 1))) d
      have d2 : HasDerivAt (fun s => e * Mas (psi (x 0) (e * s))) (e * (mas (psi (x 0) (e * x 1)) * (5 / 3 * e))) (x 1) :=
        d3.const_mul e
      refine (line1 (x := x) (F := fun t s => e * Mas (psi t (e * s))) d2).lineDeriv.trans ?_
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      linear_combination (5 / 3 * mas (psi (x 0) (e * x 1))) * hee
    · have d : HasDerivAt (fun s => psi s (e * x 1)) (4 / 3) (x 0) := by
        have := ((hasDerivAt_id (x 0)).const_mul 4).const_add (5 * (e * x 1)) |>.div_const 3
        unfold psi
        refine this.congr_deriv ?_
        ring
      have d3 : HasDerivAt (fun s => Mas (psi s (e * x 1))) (mas (psi (x 0) (e * x 1)) * (4 / 3)) (x 0) :=
        HasDerivAt.comp (h₂ := Mas) (x 0) (Mas_deriv (psi (x 0) (e * x 1))) d
      have d2 : HasDerivAt (fun s => e * Mas (psi s (e * x 1))) (e * (mas (psi (x 0) (e * x 1)) * (4 / 3))) (x 0) :=
        d3.const_mul e
      refine (line0 (x := x) (F := fun t s => e * Mas (psi t (e * s))) d2).lineDeriv.trans ?_
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring

/-! ## 3. The curves have measure zero -/

lemma ae_off : ∀ᵐ x : Pt 4, |x 1| ≠ sig (x 0) := by
  have hm : MeasurableSet {x : Pt 4 | |x 1| ≠ sig (x 0)} := (isOpen_ne_fun cont1.abs contsig).measurableSet
  refine ae_mem_of_ae_add_linearMap_mem (LinearMap.toSpanSingleton ℝ (Pt 4) (std 1)) volume volume hm fun y => ?_
  have hsub : {s : ℝ | ¬ (y + LinearMap.toSpanSingleton ℝ (Pt 4) (std 1) s ∈ {x : Pt 4 | |x 1| ≠ sig (x 0)})}
      ⊆ {sig (y 0) - y 1, -sig (y 0) - y 1} := by
    intro s hs
    have h1 : |y 1 + s| = sig (y 0) := by simpa [std, LinearMap.toSpanSingleton_apply] using hs
    rcases abs_choice (y 1 + s) with h2 | h2
    · left; linarith
    · right; show s = _; linarith
  exact measure_mono_null hsub ((Set.toFinite _).measure_zero volume)

/-! ## 4. Conservation -/

lemma test_pd {S : Set (Pt 4)} {φ : Pt 4 → ℝ} (hφ : IsTest S φ) (a : Fin 4) :
    ContDiff ℝ ∞ (pd std a φ) ∧ HasCompactSupport (pd std a φ) ∧ ∀ x, x ∉ S → pd std a φ x = 0 := by
  have h1 : tsupport (pd std a φ) ⊆ tsupport φ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
    by_contra h
    refine hx ?_
    have : φ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 h
    rw [pd_congr std this, pd_const]
  refine ⟨contDiffOn_univ.1 (contDiffOn_pd std isOpen_univ hφ.1.contDiffOn a), ?_, fun x hx => ?_⟩
  · exact hφ.2.1.of_isClosed_subset (isClosed_tsupport _) h1
  · exact image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 (h1 h))

/-- The line derivatives of a Lipschitz function are weakly conserved: `∫ (∂_1 g ∂_0 φ - ∂_0 g ∂_1 φ) = 0`. -/
lemma stream_test {S : Set (Pt 4)} {C : ℝ≥0} {g : Pt 4 → ℝ} (hg : LipschitzWith C g) {φ : Pt 4 → ℝ} (hφ : IsTest S φ) :
    Integrable (fun x => lineDeriv ℝ g x (std 1) * pd std 0 φ x - lineDeriv ℝ g x (std 0) * pd std 1 φ x) ∧
    ∫ x, (lineDeriv ℝ g x (std 1) * pd std 0 φ x - lineDeriv ℝ g x (std 0) * pd std 1 φ x) = 0 := by
  have hI : ∀ v a, Integrable (fun x => lineDeriv ℝ g x v * pd std a φ x) := fun v a =>
    (hg.locallyIntegrable_lineDeriv (μ := volume) v).integrable_smul_right_of_hasCompactSupport
      (test_pd hφ a).1.continuous (test_pd hφ a).2.1
  have hL : ∀ a, ∃ D : ℝ≥0, LipschitzWith D (pd std a φ) := fun a =>
    lip_of_compact ((test_pd hφ a).1.of_le (by norm_cast)).locallyLipschitz (test_pd hφ a).2.1
  have hP : ∀ a c, ∫ x, lineDeriv ℝ g x (std a) * pd std c φ x = -∫ x, pd std a (pd std c φ) x * g x := fun a c => by
    obtain ⟨D, hD⟩ := hL c
    rw [hg.integral_lineDeriv_mul_eq hD (test_pd hφ c).2.1, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hd : DifferentiableAt ℝ (pd std c φ) x := (test_pd hφ c).1.contDiffAt.differentiableAt (by simp)
    show lineDeriv ℝ (pd std c φ) x (-std a) * g x = -(pd std a (pd std c φ) x * g x)
    rw [lineDeriv_neg, hd.lineDeriv_eq_fderiv]; simp only [pd]; ring
  refine ⟨(hI _ _).sub (hI _ _), ?_⟩
  rw [integral_sub (hI _ _) (hI _ _), hP, hP, sub_eq_zero]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show pd std 1 (pd std 0 φ) x * g x = pd std 0 (pd std 1 φ) x * g x
  rw [pd_comm std (hφ.1.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))]

lemma cur_ae {b : ℝ} (hb1 : b ≤ 1 / 40) {g : Pt 4 → ℝ} (hg : ∀ x : Pt 4, (x 0, x 1) ∈ box → g x = Ps (x 0, x 1))
    {φ : Pt 4 → ℝ} (hφ : IsTest (slab b) φ) :
    (fun x => lineDeriv ℝ g x (std 1) * pd std 0 φ x - lineDeriv ℝ g x (std 0) * pd std 1 φ x)
      =ᵐ[volume] fun x => ∑ a, bj x a * pd std a φ x := by
  filter_upwards [ae_off] with x hx
  rw [Fin.sum_univ_four, (bj_two x).1, (bj_two x).2]
  by_cases hs : x ∈ slab b
  · rw [(stream_deriv hb1 hg hs hx).1, (stream_deriv hb1 hg hs hx).2]; ring
  · rw [(test_pd hφ 0).2.2 x hs, (test_pd hφ 1).2.2 x hs]; ring

/-- `bj` tested with `φ`: integrable, with integral zero. -/
lemma cur_test {b : ℝ} (hb1 : b ≤ 1 / 40) {φ : Pt 4 → ℝ} (hφ : IsTest (slab b) φ) :
    Integrable (fun x => ∑ a, bj x a * pd std a φ x) ∧ ∫ x, ∑ a, bj x a * pd std a φ x = 0 := by
  obtain ⟨C, g, hC, hg⟩ := exists_stream
  have h := stream_test hC hφ
  have he := cur_ae hb1 hg hφ
  exact ⟨h.1.congr he, by rw [← integral_congr_ae he]; exact h.2⟩

lemma locInt_congr {S : Set (Pt 4)} (hS : MeasurableSet S) {f h : Pt 4 → ℝ} (hf : LocallyIntegrable f)
    (he : ∀ᵐ x, x ∈ S → f x = h x) : LocallyIntegrableOn h S := by
  intro x hx
  obtain ⟨t, ht, hi⟩ := hf.locallyIntegrableOn S x hx
  refine ⟨t ∩ S, inter_mem ht self_mem_nhdsWithin, (hi.mono_set Set.inter_subset_left).congr ?_⟩
  exact ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right ((ae_restrict_iff' hS).2 he)

theorem weakDivFree_bj {b : ℝ} (hb1 : b ≤ 1 / 40) : WeakDivFree std (slab b) bj := by
  refine ⟨fun a => ?_, fun φ hφ => (cur_test hb1 hφ).2⟩
  obtain ⟨C, g, hC, hg⟩ := exists_stream
  have hS := (isOpen_slab b).measurableSet
  have h0 : LocallyIntegrableOn (fun x => bj x 0) (slab b) := by
    refine locInt_congr hS (hC.locallyIntegrable_lineDeriv (std 1)) ?_
    filter_upwards [ae_off] with x hx hs using (stream_deriv hb1 hg hs hx).1
  have h1 : LocallyIntegrableOn (fun x => bj x 1) (slab b) := by
    refine locInt_congr hS (hC.locallyIntegrable_lineDeriv (std 0)).neg ?_
    filter_upwards [ae_off] with x hx hs
    show -lineDeriv ℝ g x (std 0) = _
    rw [(stream_deriv hb1 hg hs hx).2, neg_neg]
  fin_cases a
  · exact h0
  · exact h1
  · show LocallyIntegrableOn (fun x => bj x 2) (slab b)
    simp only [(bj_two _).1]; exact (locallyIntegrable_const 0).locallyIntegrableOn _
  · show LocallyIntegrableOn (fun x => bj x 3) (slab b)
    simp only [(bj_two _).2]; exact (locallyIntegrable_const 0).locallyIntegrableOn _

end Cur
end Data
end Flexibility
