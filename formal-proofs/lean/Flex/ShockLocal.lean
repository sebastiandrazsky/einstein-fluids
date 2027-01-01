import Flex.ShockGlue
import Flex.Closure

/-!
# Local lemmas for the theorem on shocks

* `level_null`: a level set of a function with nonvanishing derivative has measure zero.
* `exists_points`: near a point of a hypersurface there are infinitely many points of the hypersurface with disjoint balls.
* `exists_escape`: the distance to the complement of one of the disjoint open sets is the distance to the complement of
  their union.
* `divDens_of_weak`: a smooth current that is conserved in the sense of distributions is conserved at every point.
* `Conclusion.mono_set`: a solution on `Ω` is a solution on the open subsets of `Ω`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Shock

section surface
variable {m : ℕ} {F : Pt m → ℝ}

/-- On a convex open set where the derivative of `F` in a fixed direction is positive, `{F = 0}` has measure zero. -/
theorem level_null (hF : ContDiff ℝ ∞ F) {N : Set (Pt m)} (hN : IsOpen N) (hNc : Convex ℝ N) {v : Pt m}
    (hv : ∀ x ∈ N, 0 < fderiv ℝ F x v) : ∀ᵐ x, x ∈ N → F x ≠ 0 := by
  have hs : MeasurableSet {x | x ∈ N → F x ≠ 0} := by
    have h1 : {x | x ∈ N → F x ≠ 0} = (N ∩ F ⁻¹' {0})ᶜ := by ext x; simp
    rw [h1]
    exact (hN.measurableSet.inter (hF.continuous.measurable (measurableSet_singleton 0))).compl
  refine ae_mem_of_ae_add_linearMap_mem (LinearMap.toSpanSingleton ℝ (Pt m) v) (volume : Measure ℝ) volume hs fun y => ?_
  have hsub : ({t : ℝ | y + t • v ∈ N ∧ F (y + t • v) = 0}).Subsingleton := by
    have key : ∀ a b : ℝ, a < b → y + a • v ∈ N → y + b • v ∈ N → F (y + a • v) < F (y + b • v) := by
      intro a b hab ha hb
      have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (y + t • v)) (fderiv ℝ F (y + t • v) v) t := fun t => by
        have h1 : HasDerivAt (fun t : ℝ => y + t • v) v t := by
          simpa using ((hasDerivAt_id t).smul_const v).const_add y
        exact ((hF.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h1
      have hin : ∀ t ∈ Set.Icc a b, y + t • v ∈ N := fun t ht => by
        have h2 : y + t • v ∈ segment ℝ (y + a • v) (y + b • v) := by
          refine ⟨(b - t) / (b - a), (t - a) / (b - a), div_nonneg (by linarith [ht.2]) (by linarith),
            div_nonneg (by linarith [ht.1]) (by linarith), ?_, ?_⟩
          · rw [← add_div, div_eq_one_iff_eq (by linarith)]; ring
          · ext i
            have : b - a ≠ 0 := by linarith
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            field_simp; ring
        exact hNc.segment_subset ha hb h2
      have hm : StrictMonoOn (fun t : ℝ => F (y + t • v)) (Set.Icc a b) :=
        strictMonoOn_of_deriv_pos (convex_Icc a b) (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => by
          rw [(hd t).deriv]; exact hv _ (hin t (interior_subset ht))
      exact hm (Set.left_mem_Icc.2 hab.le) (Set.right_mem_Icc.2 hab.le) hab
    intro a ha b hb
    rcases lt_trichotomy a b with h | h | h
    · have := key a b h ha.1 hb.1; rw [ha.2, hb.2] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := key b a h hb.1 ha.1; rw [ha.2, hb.2] at this; exact absurd this (lt_irrefl _)
  have h2 := hsub.measure_zero (volume : Measure ℝ)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with t ht h3 h4
  exact ht ⟨by simpa using h3, by simpa using h4⟩

/-- `F > 0` at the points `x + t v`, `t > 0` small, if `F x = 0` and `dF(v) > 0`. -/
lemma eventually_pos_ray (hF : ContDiff ℝ ∞ F) {x v : Pt m} (h0 : F x = 0) (hv : 0 < fderiv ℝ F x v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < F (x + t • v) := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have h2 : HasFDerivAt F (fderiv ℝ F x) (x + (0:ℝ) • v) := by
    simpa using ((hF.differentiable (by simp)) x).hasFDerivAt
  have h3 := Gas.eventually_gt_of_deriv_pos (h2.comp_hasDerivAt (0:ℝ) h1) hv
  simpa [h0] using h3

/-- Infinitely many points of the hypersurface `F = 0` near `q`. The dimension is at least 2. -/
lemma infinite_level (hm : 2 ≤ m) (hF : ContDiff ℝ ∞ F) {q v : Pt m} (h0 : F q = 0) (hv : 0 < fderiv ℝ F q v)
    {ρ : ℝ} (hρ : 0 < ρ) : {x | F x = 0 ∧ x ∈ Metric.ball q ρ}.Infinite := by
  set L := fderiv ℝ F q with hL
  -- a direction in the kernel
  obtain ⟨w, hw0, hw⟩ : ∃ w : Pt m, w ≠ 0 ∧ L w = 0 := by
    let i : Fin m := ⟨0, by omega⟩
    let j : Fin m := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    by_cases h : L (Pi.single i 1) = 0
    · exact ⟨Pi.single i 1, by simp, h⟩
    · refine ⟨L (Pi.single j 1) • Pi.single i 1 - L (Pi.single i 1) • Pi.single j 1, fun h1 => ?_, ?_⟩
      · have h2 := congrFun h1 j
        simp [hij.symm] at h2
        exact h h2
      · rw [map_sub, map_smul, map_smul]; simp [mul_comm]
  have h1 := eventually_pos_ray hF (v := w + v) h0 (by rw [← hL, map_add, hw, zero_add]; exact hv)
  have h2 := eventually_pos_ray (F := fun x => -F x) hF.neg (x := q) (v := w - v) (by simp [h0]) (by
    rw [fderiv_fun_neg, _root_.neg_apply, map_sub, ← hL, hw]; linarith)
  have h3 : ∀ᶠ t in 𝓝[>] (0:ℝ), t * (‖w‖ + ‖v‖) < ρ := by
    have : Tendsto (fun t : ℝ => t * (‖w‖ + ‖v‖)) (𝓝[>] 0) (𝓝 (0 * (‖w‖ + ‖v‖))) :=
      ((continuous_id.mul continuous_const).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds hρ)
  obtain ⟨t₀, ht₀, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((h1.and h2).and h3)
  have hex : ∀ t ∈ Set.Ioo (0:ℝ) t₀, ∃ a : ℝ, F (q + t • w + a • v) = 0 ∧ q + t • w + a • v ∈ Metric.ball q ρ := by
    intro t ht
    obtain ⟨⟨k1, k2⟩, k3⟩ := h4 ht
    have hc : Continuous fun a : ℝ => F (q + t • w + a • v) := hF.continuous.comp (by fun_prop)
    have k1' : 0 ≤ F (q + t • w + t • v) := by rw [add_assoc, ← smul_add]; exact le_of_lt k1
    have k2' : F (q + t • w + (-t) • v) ≤ 0 := by
      have : q + t • w + (-t) • v = q + t • (w - v) := by rw [smul_sub, neg_smul]; abel
      rw [this]; exact (neg_pos.1 k2).le
    obtain ⟨a, ha, hFa⟩ := intermediate_value_Icc (by linarith [ht.1] : -t ≤ t) hc.continuousOn ⟨k2', k1'⟩
    refine ⟨a, hFa, ?_⟩
    have h5 : |a| ≤ t := abs_le.2 ha
    rw [Metric.mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ k3)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht.1, mul_add]
    gcongr
  choose! a ha using hex
  refine Set.infinite_of_injOn_mapsTo (f := fun t => q + t • w + a t • v) (s := Set.Ioo 0 t₀) ?_
    (fun t ht => ha t ht) (Set.Ioo_infinite ht₀)
  intro t ht t' ht' h5
  have h6 : (t - t') • w = (a t' - a t) • v := by
    simp only at h5
    have h7 : t • w + a t • v = t' • w + a t' • v := by simpa [add_assoc] using h5
    rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, h7]; abel
  have h7 := congrArg L h6
  rw [map_smul, map_smul, hw, smul_zero, smul_eq_mul] at h7
  have h8 := (mul_eq_zero.1 h7.symm).resolve_right hv.ne'
  rw [h8, zero_smul] at h6
  have := (smul_eq_zero.1 h6).resolve_right hw0
  linarith

/-- Points `q_j` of the hypersurface near `q` and numbers `δ_j > 0` such that the balls `|x - q_j|² < δ_j` are disjoint. -/
theorem exists_points (hm : 2 ≤ m) (hF : ContDiff ℝ ∞ F) {q v : Pt m} (h0 : F q = 0) (hv : 0 < fderiv ℝ F q v)
    {ρ : ℝ} (hρ : 0 < ρ) : ∃ (qs : ℕ → Pt m) (δ : ℕ → ℝ), (∀ j, F (qs j) = 0 ∧ qs j ∈ Metric.ball q ρ) ∧
      (∀ j, 0 < δ j ∧ √(δ j) ≤ ρ) ∧ ∀ i j, i ≠ j → ∀ x, sqd (qs i) x < δ i → ¬sqd (qs j) x < δ j := by
  set X := {x | F x = 0 ∧ x ∈ Metric.ball q ρ} with hX
  have : Infinite X := (infinite_level hm hF h0 hv hρ).to_subtype
  obtain ⟨U, hUi, hUo, hUd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint X
  choose y hy using fun n => (hUi n).nonempty
  have hr : ∀ n, ∃ r > 0, ∀ z : X, dist (z : Pt m) (y n) < r → z ∈ U n := fun n => by
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 (hUo n) (y n) (hy n)
    exact ⟨r, hr, fun z hz => h hz⟩
  choose r hr0 hr using hr
  have hlt : ∀ n (x : Pt m), sqd (y n : Pt m) x < (min (r n / 2) ρ) ^ 2 → dist x (y n) < r n / 2 := fun n x hx => by
    have h1 := (norm_sq_le_sqd (y n : Pt m) x).trans_lt hx
    have h2 : 0 < min (r n / 2) ρ := lt_min (half_pos (hr0 n)) hρ
    rw [dist_eq_norm]
    exact (lt_of_pow_lt_pow_left₀ 2 h2.le h1).trans_le (min_le_left _ _)
  have hsym : ∀ i j (x : Pt m), r j ≤ r i → dist x (y i) < r i / 2 → dist x (y j) < r j / 2 → i = j := fun i j x h1 h2 h3 => by
    by_contra hij
    have h4 : dist (y j : Pt m) (y i) < r i := by
      calc dist (y j : Pt m) (y i) ≤ dist (y j : Pt m) x + dist x (y i) := dist_triangle _ _ _
        _ < r j / 2 + r i / 2 := add_lt_add (by rw [dist_comm]; exact h3) h2
        _ ≤ r i := by linarith
    exact Set.disjoint_left.1 (hUd hij) (hr i (y j) h4) (hy j)
  refine ⟨fun n => y n, fun n => (min (r n / 2) ρ) ^ 2, fun j => (y j).2, fun j => ?_, fun i j hij x h1 h2 => ?_⟩
  · have h2 : 0 < min (r j / 2) ρ := lt_min (half_pos (hr0 j)) hρ
    exact ⟨by positivity, by rw [Real.sqrt_sq h2.le]; exact min_le_right _ _⟩
  · rcases le_total (r j) (r i) with h | h
    · exact hij (hsym i j x h (hlt i x h1) (hlt j x h2))
    · exact hij (hsym j i x h (hlt j x h2) (hlt i x h1)).symm

/-- If the segment from `x ∈ O_j` to `y ∉ O_j` starts in one of the disjoint open sets `O_i`, it meets the complement
of all of them. -/
theorem exists_escape {O : ℕ → Set (Pt m)} (hO : ∀ j, IsOpen (O j)) (hd : ∀ i j, i ≠ j → Disjoint (O i) (O j)) {j : ℕ}
    {x y : Pt m} (hx : x ∈ O j) (hy : y ∉ O j) : ∃ z, z ∉ ⋃ i, O i ∧ ‖x - z‖ ≤ ‖x - y‖ := by
  by_contra hcon
  have hseg : segment ℝ x y ⊆ O j ∪ ⋃ i ∈ {i | i ≠ j}, O i := fun z hz => by
    have h1 : ‖x - z‖ ≤ ‖x - y‖ := by
      have h2 : z ∈ Metric.closedBall x ‖x - y‖ :=
        (convex_closedBall x _).segment_subset (Metric.mem_closedBall_self (norm_nonneg _))
          (by rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]) hz
      rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm] at h2
    have h3 : z ∈ ⋃ i, O i := by
      by_contra h4; exact hcon ⟨z, h4, h1⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h3
    by_cases hij : i = j
    · exact Or.inl (hij ▸ hi)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨i, hij, hi⟩)
  have hdis : Disjoint (O j) (⋃ i ∈ {i | i ≠ j}, O i) := by
    rw [Set.disjoint_iUnion₂_right]
    exact fun i hi => hd j i (Ne.symm hi)
  have h5 := (convex_segment x y).isPreconnected.subset_left_of_subset_union (hO j)
    (isOpen_biUnion fun i _ => hO i) hdis hseg ⟨x, left_mem_segment ℝ x y, hx⟩
  exact hy (h5 (right_mem_segment ℝ x y))

end surface

/-- A smooth current that is conserved in the sense of distributions is conserved at every point. -/
theorem divDens_of_weak {M Ω : Set (Pt 4)} (hΩ : IsOpen Ω) (hΩM : Ω ⊆ M) {g : Pt 4 → Mat4} {J : Pt 4 → Vec4}
    (hg : ContDiffOn ℝ ∞ g Ω) (hJ : ContDiffOn ℝ ∞ J Ω) (hd : ∀ x ∈ Ω, (g x).det ≠ 0)
    (h : WeakDivFree std M (dens g J)) : ∀ x ∈ Ω, divDens std g J x = 0 := by
  have hs : ∀ a, ContDiffOn ℝ ∞ (fun x => dens g J x a) Ω := contDiffOn_dens hg hJ hd
  have hc : ContinuousOn (divDens std g J) Ω :=
    continuousOn_finsetSum _ fun a _ => (contDiffOn_pd std hΩ (hs a) a).continuousOn
  have key : ∀ φ, IsTest Ω φ → ∫ x, divDens std g J x * φ x = 0 := fun φ hφ => by
    have h1 := h.eq φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hΩM⟩
    have hi1 : ∀ a, Integrable fun x => pd std a (fun y => dens g J y a) x * φ x := fun a =>
      Closure.int_mul hΩ (contDiffOn_pd std hΩ (hs a) a).continuousOn hφ.1.continuous hφ.2.1 hφ.2.2
    have hi2 : ∀ a, Integrable fun x => dens g J x a * pd std a φ x := fun a => by
      obtain ⟨t1, t2, t3⟩ := Closure.test_pd std hφ a
      exact Closure.int_mul hΩ (hs a).continuousOn t1 t2 t3
    rw [integral_finsetSum _ fun a _ => hi2 a] at h1
    simp only [divDens, Finset.sum_mul]
    rw [integral_finsetSum _ fun a _ => hi1 a]
    have h2 : ∀ a, ∫ x, pd std a (fun y => dens g J y a) x * φ x = -∫ x, dens g J x a * pd std a φ x := fun a =>
      Closure.integral_pd_mul std hΩ ((hs a).of_le (by simp)) hφ a
    simp only [h2, Finset.sum_neg_distrib, h1, neg_zero]
  intro x hx
  have h1 := Closure.nonneg_of_test hΩ hc (fun φ hφ _ => (key φ hφ).ge) x hx
  have h2 := Closure.nonneg_of_test hΩ hc.neg (fun φ hφ _ => by
    have h3 : ∫ x, (-divDens std g J) x * φ x = -∫ x, divDens std g J x * φ x := by
      rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun x => by simp)
    rw [h3, key φ hφ, neg_zero]) x hx
  rw [Pi.neg_apply] at h2
  linarith

/-- A solution on `Ω` is a solution on the open subsets of `Ω`. -/
theorem _root_.Flexibility.Conclusion.mono_set {L : Law} {Ω Ω' : Set (Pt 4)} (hs : Ω' ⊆ Ω) {g₀ : Pt 4 → Mat4}
    {J₀ : Pt 4 → Vec4} {η : Pt 4 → ℝ} {g : Pt 4 → Mat4} {u : Pt 4 → Vec4} {B : Pt 4 → Mat4}
    (C : Conclusion std L Ω g₀ J₀ η g u B) : Conclusion std L Ω' g₀ J₀ η g u B := by
  have ht : ∀ φ, IsTest Ω' φ → IsTest Ω φ := fun φ hφ => ⟨hφ.1, hφ.2.1, hφ.2.2.trans hs⟩
  exact ⟨C.metric_C2.mono hs, C.velocity_cont.mono hs, fun x hx => C.lorentz x (hs hx), fun x hx => C.unit x (hs hx),
    fun x hx => C.trace_mem x (hs hx), fun x hx => C.einstein_eq x (hs hx), fun φ hφ => C.conserved φ (ht φ hφ),
    fun x hx => C.close_g x (hs hx), fun x hx => C.close_dg x (hs hx), fun x hx => C.close_t x (hs hx),
    C.potential_cont.mono hs, C.potential_antisymm, fun x hx => C.potential_small x (hs hx),
    fun φ hφ => C.potential_eq φ (ht φ hφ)⟩

end Shock
end Flexibility
