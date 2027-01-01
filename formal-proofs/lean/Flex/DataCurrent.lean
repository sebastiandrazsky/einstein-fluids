import Flex.DataCurrentWeak

/-!
# Package 4 (Current), part 5: inflow, and the package statement

`current : CurrentStatement`. No hypotheses.
-/

open MeasureTheory Filter Topology
open scoped ContDiff NNReal
noncomputable section
namespace Flexibility
namespace Data
namespace Cur

/-! ## 1. The cutoff on one side of the mixing region -/

/-- `0` for `e x¹ ≤ σ(x⁰)`, `1` for `e x¹ ≥ σ(x⁰) + 1/n`. -/
def cut (e : ℝ) (n : ℕ) (x : Pt 4) : ℝ := Real.smoothTransition (n * (e * x 1 - sig (x 0)))

lemma cut_contDiff (e : ℝ) (n : ℕ) : ContDiff ℝ ∞ (cut e n) := by
  unfold cut
  refine (Real.smoothTransition.contDiff (n := ⊤)).comp ?_
  unfold sig; fun_prop

lemma cut_nonneg (e : ℝ) (n : ℕ) (x : Pt 4) : 0 ≤ cut e n x := Real.smoothTransition.nonneg _
lemma cut_le_one (e : ℝ) (n : ℕ) (x : Pt 4) : cut e n x ≤ 1 := Real.smoothTransition.le_one _

lemma cut_zero {e : ℝ} (n : ℕ) {x : Pt 4} (h : e * x 1 ≤ sig (x 0)) : cut e n x = 0 :=
  Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith))

lemma cut_one {e : ℝ} {x : Pt 4} (h : sig (x 0) < e * x 1) : ∀ᶠ n : ℕ in atTop, cut e n x = 1 := by
  have h1 : 0 < e * x 1 - sig (x 0) := by linarith
  have h2 : Tendsto (fun n : ℕ => (n:ℝ) * (e * x 1 - sig (x 0))) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const h1
  filter_upwards [h2.eventually_ge_atTop 1] with n hn using Real.smoothTransition.one_of_one_le hn

lemma sT_deriv (y : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition y) y :=
  ((Real.smoothTransition.contDiffAt (n := 1)).differentiableAt (by simp)).hasDerivAt

/-- The particles cross the boundary of the mixing region inwards: `∑ bj^a ∂_a (cut) ≤ 0`. -/
lemma cut_flux {b : ℝ} (hb1 : b ≤ 1 / 40) {e : ℝ} (he : e = 1 ∨ e = -1) (n : ℕ) {x : Pt 4} (hx : x ∈ slab b) :
    ∑ a, bj x a * pd std a (cut e n) x ≤ 0 := by
  have hd : DifferentiableAt ℝ (cut e n) x := (cut_contDiff e n).contDiffAt.differentiableAt (by simp)
  set y := (n:ℝ) * (e * x 1 - sig (x 0)) with hy
  set D := deriv Real.smoothTransition y with hD
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have p0 : pd std 0 (cut e n) x = D * (n * -(x 0 / 10)) := by
    have d : HasDerivAt (fun s => Real.smoothTransition (n * (e * x 1 - sig s))) (D * (n * -(x 0 / 10))) (x 0) :=
      HasDerivAt.comp (h₂ := Real.smoothTransition) (x 0) (sT_deriv y) (((sig_deriv (x 0)).const_sub (e * x 1)).const_mul (n:ℝ))
    have := (line0 (x := x) (F := fun t s => Real.smoothTransition (n * (e * s - sig t))) d).lineDeriv
    rw [← this]; exact hd.lineDeriv_eq_fderiv.symm
  have p1 : pd std 1 (cut e n) x = D * (n * e) := by
    have d0 : HasDerivAt (fun s => (n:ℝ) * (e * s - sig (x 0))) (n * e) (x 1) := by
      have := ((((hasDerivAt_id (x 1)).const_mul e).sub_const (sig (x 0))).const_mul (n:ℝ))
      exact this.congr_deriv (by ring)
    have d : HasDerivAt (fun s => Real.smoothTransition (n * (e * s - sig (x 0)))) (D * (n * e)) (x 1) :=
      HasDerivAt.comp (h₂ := Real.smoothTransition) (x 1) (sT_deriv y) d0
    have := (line1 (x := x) (F := fun t s => Real.smoothTransition (n * (e * s - sig t))) d).lineDeriv
    rw [← this]; exact hd.lineDeriv_eq_fderiv.symm
  rw [Fin.sum_univ_four, (bj_two x).1, (bj_two x).2, p0, p1]
  rcases le_or_gt (e * x 1) (sig (x 0)) with h | h
  · have hy0 : y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith)
    have h0 : D = 0 := by
      refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun z => ?_)
      show Real.smoothTransition y ≤ Real.smoothTransition z
      rw [Real.smoothTransition.zero_of_nonpos hy0]
      exact Real.smoothTransition.nonneg z
    rw [h0]; simp
  · have hD0 : 0 ≤ D := Real.smoothTransition.monotone.deriv_nonneg
    have hs := slab_bounds hb1 hx
    have habs : |x 1| = e * x 1 := by
      have h0 := sig_nonneg (x 0)
      rcases he with rfl | rfl
      · rw [one_mul] at h ⊢; exact abs_of_pos (by linarith)
      · rw [abs_of_neg (by linarith)]; ring
    have hm : 0 ≤ mas (psi (x 0) (e * x 1)) := mas_nonneg (by rw [← habs]; exact hs.2.2)
    have h0 := (abs_lt.1 hs.1).1
    rw [bj_out he h]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    have key : mas (psi (x 0) (e * x 1)) * (5 / 3) * (D * (n * -(x 0 / 10)))
        + mas (psi (x 0) (e * x 1)) * (-(4 / 3) * e) * (D * (n * e))
        = -(mas (psi (x 0) (e * x 1)) * D * n * (x 0 / 6 + 4 / 3)) := by
      linear_combination (-(4 / 3) * mas (psi (x 0) (e * x 1)) * D * n) * hee
    have hpos : 0 ≤ mas (psi (x 0) (e * x 1)) * D * n * (x 0 / 6 + 4 / 3) :=
      mul_nonneg (mul_nonneg (mul_nonneg hm hD0) (Nat.cast_nonneg n)) (by linarith)
    linarith [key, hpos]

/-! ## 2. Inflow -/

variable {b : ℝ}

lemma cut_int (hb1 : b ≤ 1 / 40) {φ : Pt 4 → ℝ} (hφ : IsTest (slab b) φ) (e : ℝ) (n : ℕ) :
    Integrable fun x => cut e n x * ∑ a, bj x a * pd std a φ x := by
  refine (cur_test hb1 hφ).1.bdd_mul (c := 1) (cut_contDiff e n).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (cut_nonneg _ _ _)]; exact cut_le_one _ _ _

/-- Outside the mixing region, on each side, the integral of `bj · ∂φ` is `≥ 0`. -/
lemma cut_ge (hb1 : b ≤ 1 / 40) {φ : Pt 4 → ℝ} (hφ : IsTest (slab b) φ) (h0 : ∀ x, 0 ≤ φ x) {e : ℝ}
    (he : e = 1 ∨ e = -1) (n : ℕ) : 0 ≤ ∫ x, cut e n x * ∑ a, bj x a * pd std a φ x := by
  have ht : IsTest (slab b) fun x => φ x * cut e n x :=
    ⟨hφ.1.mul (cut_contDiff e n), hφ.2.1.mul_right, (tsupport_mul_subset_left).trans hφ.2.2⟩
  have h1 := cur_test hb1 ht
  rw [← h1.2]
  refine integral_mono h1.1 (cut_int hb1 hφ e n) fun x => ?_
  have hd : DifferentiableAt ℝ (cut e n) x := (cut_contDiff e n).contDiffAt.differentiableAt (by simp)
  have hdφ : DifferentiableAt ℝ φ x := hφ.1.contDiffAt.differentiableAt (by simp)
  have h2 : ∑ a, bj x a * pd std a (fun x => φ x * cut e n x) x
      = cut e n x * ∑ a, bj x a * pd std a φ x + φ x * ∑ a, bj x a * pd std a (cut e n) x := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [pd_mul std hdφ hd]; ring
  show ∑ a, bj x a * pd std a (fun x => φ x * cut e n x) x ≤ cut e n x * ∑ a, bj x a * pd std a φ x
  rw [h2]
  have h3 : φ x * ∑ a, bj x a * pd std a (cut e n) x ≤ 0 := by
    by_cases hx : x ∈ slab b
    · exact mul_nonpos_of_nonneg_of_nonpos (h0 x) (cut_flux hb1 he n hx)
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h), zero_mul]
  linarith

lemma isOpen_wedge : IsOpen wedge := (isOpen_lt continuous_const cont0).inter (isOpen_lt cont1.abs contsig)

theorem inflow (hb1 : b ≤ 1 / 40) {φ : Pt 4 → ℝ} (hφ : IsTest (slab b) φ) (h0 : ∀ x, 0 ≤ φ x) :
    ∫ x in wedge, ∑ a, bj x a * pd std a φ x ≤ 0 := by
  set B : Pt 4 → ℝ := fun x => ∑ a, bj x a * pd std a φ x with hB
  obtain ⟨hI, hz⟩ : Integrable B ∧ ∫ x, B x = 0 := cur_test hb1 hφ
  have hi1 : ∀ n, Integrable fun x => cut 1 n x * B x := fun n => cut_int hb1 hφ 1 n
  have hi2 : ∀ n, Integrable fun x => cut (-1) n x * B x := fun n => cut_int hb1 hφ (-1) n
  have hi3 : ∀ n, Integrable fun x => B x - cut 1 n x * B x := fun n => hI.sub (hi1 n)
  have hle : ∀ n : ℕ, ∫ x, (B x - cut 1 n x * B x - cut (-1) n x * B x) ≤ 0 := fun n => by
    rw [integral_sub (hi3 n) (hi2 n), integral_sub hI (hi1 n), hz]
    linarith [cut_ge hb1 hφ h0 (Or.inl rfl) n, cut_ge hb1 hφ h0 (Or.inr rfl) n]
  have hlim : Tendsto (fun n : ℕ => ∫ x, (B x - cut 1 n x * B x - cut (-1) n x * B x)) atTop
      (𝓝 (∫ x, wedge.indicator B x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖B x‖)
      (fun n => ((hi3 n).sub (hi2 n)).aestronglyMeasurable) hI.norm (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [show B x - cut 1 n x * B x - cut (-1) n x * B x = (1 - cut 1 n x - cut (-1) n x) * B x by ring, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [cut_nonneg 1 n x, cut_nonneg (-1) n x, cut_le_one 1 n x, cut_le_one (-1) n x]
    · filter_upwards [ae_off] with x hx
      have hs := sig_nonneg (x 0)
      rcases lt_or_gt_of_ne hx with h | h
      · -- the strip `|x¹| < σ`
        have h1 := abs_lt.1 h
        have e1 : ∀ n : ℕ, B x - cut 1 n x * B x - cut (-1) n x * B x = B x := fun n => by
          rw [cut_zero n (by linarith), cut_zero n (by linarith)]; ring
        simp only [e1]
        have e2 : wedge.indicator B x = B x := by
          by_cases hw : x ∈ wedge
          · exact Set.indicator_of_mem hw _
          · rw [Set.indicator_of_notMem hw]
            by_cases hsl : x ∈ slab b
            · have ht : x 0 ≤ 0 := not_lt.1 fun ht => hw ⟨ht, h⟩
              have h2 := (abs_lt.1 (slab_bounds hb1 hsl).1).1
              have h3 : ps (x 0) ≤ 0 := by rw [ps_eq]; nlinarith
              rw [hB]
              simp only [bj_in h (by linarith), Gc, dGc, Mas_zero h3, mas_zero h3, Fin.sum_univ_four]
              simp
            · exact (Finset.sum_eq_zero fun a _ => by rw [(test_pd hφ a).2.2 x hsl, mul_zero]).symm
        rw [e2]; exact tendsto_const_nhds
      · -- outside
        have hw : x ∉ wedge := fun hw => absurd hw.2 (not_lt.2 h.le)
        rw [Set.indicator_of_notMem hw]
        refine tendsto_const_nhds.congr' ?_
        rcases abs_cases (x 1) with h2 | h2
        · filter_upwards [cut_one (e := 1) (x := x) (by linarith [h2.1])] with n hn
          rw [hn, cut_zero n (by linarith [h2.1])]; ring
        · filter_upwards [cut_one (e := -1) (x := x) (by linarith [h2.1])] with n hn
          rw [hn, cut_zero n (by linarith [h2.1])]; ring
  rw [← integral_indicator isOpen_wedge.measurableSet]
  exact le_of_tendsto' hlim hle

/-! ## 3. Inside: smooth, divergence-free, positive -/

lemma bj_wedge {x : Pt 4} (hx : x ∈ wedge) : bj x = ![Gc (x 0), -dGc (x 0) * x 1, 0, 0] :=
  bj_in hx.2 (by linarith [hx.1])

lemma sig_contDiff : ContDiff ℝ ∞ sig := by unfold sig; fun_prop
lemma ps_contDiff : ContDiff ℝ ∞ ps := by unfold ps psi sig; fun_prop

lemma Gc_smooth : ContDiffOn ℝ ∞ Gc (Set.Ioi 0) :=
  (Mas_contDiff.comp ps_contDiff).contDiffOn.div sig_contDiff.contDiffOn fun t ht => by
    have : (0:ℝ) < t := ht
    unfold sig; positivity

lemma dGc_smooth : ContDiffOn ℝ ∞ dGc (Set.Ioi 0) := by
  have h1 : ContDiffOn ℝ ∞ (fun t => mas (ps t) * ((t / 2 + 4) / 3) / sig t) (Set.Ioi 0) :=
    ((mas_contDiff.comp ps_contDiff).mul (by fun_prop)).contDiffOn.div sig_contDiff.contDiffOn fun t ht => by
      have : (0:ℝ) < t := ht
      unfold sig; positivity
  have h2 : ContDiffOn ℝ ∞ (fun t : ℝ => 2 / t) (Set.Ioi 0) :=
    contDiffOn_const.div contDiffOn_id fun t ht => ne_of_gt ht
  exact h1.sub (h2.mul Gc_smooth)

lemma bj_smooth : ContDiffOn ℝ ∞ bj wedge := by
  have hm : Set.MapsTo (fun x : Pt 4 => x 0) wedge (Set.Ioi 0) := fun x hx => hx.1
  have hc0 : ContDiffOn ℝ ∞ (fun x : Pt 4 => x 0) wedge := ContDiff.contDiffOn (by fun_prop)
  have hc1 : ContDiffOn ℝ ∞ (fun x : Pt 4 => x 1) wedge := ContDiff.contDiffOn (by fun_prop)
  refine ContDiffOn.congr (f := fun x : Pt 4 => ![Gc (x 0), -dGc (x 0) * x 1, 0, 0]) ?_ fun x hx => bj_wedge hx
  refine contDiffOn_pi.2 fun a => ?_
  fin_cases a
  · exact Gc_smooth.comp hc0 hm
  · exact ((dGc_smooth.comp hc0 hm).neg).mul hc1
  · exact contDiffOn_const
  · exact contDiffOn_const

lemma bj_div {x : Pt 4} (hx : x ∈ wedge) (h1 : x 0 < 1 / 40) : ∑ a, pd std a (fun y => bj y a) x = 0 := by
  have hev : ∀ᶠ y in 𝓝 x, bj y = ![Gc (y 0), -dGc (y 0) * y 1, 0, 0] := by
    filter_upwards [isOpen_wedge.mem_nhds hx] with y hy using bj_wedge hy
  have hd : ∀ a, DifferentiableAt ℝ (fun y => bj y a) x := fun a =>
    ((contDiffOn_pi.1 bj_smooth a).contDiffAt (isOpen_wedge.mem_nhds hx)).differentiableAt (by simp)
  have ht : 0 < x 0 := hx.1
  have p0 : pd std 0 (fun y => bj y 0) x = dGc (x 0) := by
    have e : (fun y => bj y 0) =ᶠ[𝓝 x] fun y => (fun t _ => Gc t) (y 0) (y 1) := by
      filter_upwards [hev] with y hy; rw [hy]; rfl
    have := (line0 (x := x) (F := fun t _ => Gc t) (Gc_deriv (abs_lt.2 ⟨by linarith, by linarith⟩))).lineDeriv
    rw [← e.lineDeriv_eq, (hd 0).lineDeriv_eq_fderiv] at this
    exact this
  have p1 : pd std 1 (fun y => bj y 1) x = -dGc (x 0) := by
    have e : (fun y => bj y 1) =ᶠ[𝓝 x] fun y => (fun t s => -dGc t * s) (y 0) (y 1) := by
      filter_upwards [hev] with y hy; rw [hy]; rfl
    have d : HasDerivAt (fun s => -dGc (x 0) * s) (-dGc (x 0)) (x 1) := by
      simpa using (hasDerivAt_id (x 1)).const_mul (-dGc (x 0))
    have := (line1 (x := x) (F := fun t s => -dGc t * s) d).lineDeriv
    rw [← e.lineDeriv_eq, (hd 1).lineDeriv_eq_fderiv] at this
    exact this
  have p2 : pd std 2 (fun y => bj y 2) x = 0 := by simp only [(bj_two _).1]; exact pd_const std _ _ _
  have p3 : pd std 3 (fun y => bj y 3) x = 0 := by simp only [(bj_two _).2]; exact pd_const std _ _ _
  rw [Fin.sum_univ_four, p0, p1, p2, p3]; ring

lemma bj_pos {x : Pt 4} (hx : x ∈ wedge) (h1 : x 0 < 1 / 40) : 0 < bj x 0 := by
  have ht : 0 < x 0 := hx.1
  have h2 : ps (x 0) ≤ 1 / 4 := by rw [ps_eq]; nlinarith
  rw [bj_wedge hx]
  show 0 < Mas (ps (x 0)) / sig (x 0)
  exact div_pos (Mas_pos (ps_pos ht) h2) (by unfold sig; positivity)

end Cur

/-! ## 4. The package statement -/

/-- **Package 4 (Current), proved.** The background current has the form that the strictness needs; it is smooth, conserved and future
directed in the mixing region, conserved on the slab across the boundary of this region, and particles only enter this region. -/
theorem current : CurrentStatement := by
  refine ⟨Cur.currentForm_bj, 1 / 40, by norm_num, fun b hb => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact Cur.bj_smooth.mono Set.inter_subset_right
  · intro x hx
    have h1 := (abs_lt.1 (Cur.slab_bounds hb.2 hx.1).1).2
    exact ⟨Cur.bj_div hx.2 h1, Cur.bj_pos hx.2 h1⟩
  · intro x hx h
    exact Cur.mas_pos (by unfold psi; linarith) (Cur.slab_bounds hb.2 hx).2.2
  · exact Cur.weakDivFree_bj hb.2
  · exact fun φ hφ h0 => Cur.inflow hb.2 hφ h0

end Data
end Flexibility

#print axioms Flexibility.Data.current
