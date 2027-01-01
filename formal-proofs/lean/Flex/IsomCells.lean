import Flex.LocalRigid
import Flex.ShockLocal

/-!
# Lenses with a connected outside

The cells of the theorem on shocks are the lenses `O_j = {0 < F, F + |x - q_j|² < δ_j}` with points `q_j` of the surface `F = 0`.
`exists_cells` chooses the points such that they converge to `q` and the lenses lie in disjoint balls `B_j`. Then (`Cells.good`):

* the closures of the `O_j` are disjoint and lie in `M`;
* `M ∖ closure (⋃ O_j)` is connected, if `M` is connected;
* every point of `M` outside `⋃ O_j` is a limit of points of `M ∖ closure (⋃ O_j)`.

Proof. Let `v` be a direction with `dF(v) > 0`. In `B_j` both `F` and `F + |x - q_j|²` increase along `v`. A point of `B_j` outside the closed
lens `L_j` has `F < 0` or `F + |x - q_j|² > δ_j`. So the ray in the direction `-v` or `v` leads into the shell `B_j ∖ closedBall` without
meeting `L_j`, and `B_j ∖ L_j` is connected. If `M ∖ ({q} ∪ ⋃ L_j)` had two parts, one could add each ball `B_j` to one of them, and
`M ∖ {q}` would have two parts.
-/

open Matrix Filter Topology
open scoped ContDiff
noncomputable section
namespace Flexibility
namespace Isom
open Shock Loc

/-! ## Rays -/

/-- A function with `dH(v) > 0` in a convex set increases along `v`. -/
lemma strict_ray {H : Pt 4 → ℝ} (hH : Differentiable ℝ H) {B : Set (Pt 4)} (hB : Convex ℝ B) {v : Pt 4}
    (hv : ∀ x ∈ B, 0 < fderiv ℝ H x v) {y : Pt 4} {t : ℝ} (ht : 0 < t) (hy : y ∈ B) (hy' : y + t • v ∈ B) : H y < H (y + t • v) := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => H (y + s • v)) (fderiv ℝ H (y + s • v) v) s := fun s => by
    have h2 : HasDerivAt (fun s : ℝ => y + s • v) v s := by simpa using ((hasDerivAt_id s).smul_const v).const_add y
    exact (hH _).hasFDerivAt.comp_hasDerivAt s h2
  have h3 : ∀ s ∈ Set.Icc 0 t, y + s • v ∈ B := fun s hs => by
    have h4 := hB.add_smul_mem hy hy' (t := s / t) ⟨div_nonneg hs.1 ht.le, (div_le_one ht).2 hs.2⟩
    rwa [smul_smul, div_mul_cancel₀ _ ht.ne'] at h4
  have h5 : StrictMonoOn (fun s : ℝ => H (y + s • v)) (Set.Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) (fun s _ => (h1 s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(h1 s).deriv]
    exact hv _ (h3 s ⟨hs.1.le, hs.2.le⟩)
  simpa using h5 (Set.left_mem_Icc.2 ht.le) (Set.right_mem_Icc.2 ht.le) ht

/-- A ray from a point of the small ball meets the shell. -/
lemma exists_shell {c y w : Pt 4} {r R : ℝ} (hrR : r < R) (hy : y ∈ Metric.closedBall c r) (hw : w ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ y + t • w ∈ Metric.ball c R \ Metric.closedBall c r := by
  have hy' : ‖y - c‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hr : 0 ≤ r := (norm_nonneg _).trans hy'
  set m := (r + R) / 2 with hm
  set T := (m + ‖y - c‖) / ‖w‖ with hT
  have hT0 : 0 ≤ T := div_nonneg (add_nonneg (by rw [hm]; linarith) (norm_nonneg _)) hw0.le
  have hφ : Continuous fun t : ℝ => ‖y + t • w - c‖ := by fun_prop
  have h1 : m ≤ ‖y + T • w - c‖ := by
    have h2 : ‖T • w‖ = m + ‖y - c‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hT0, hT, div_mul_cancel₀ _ hw0.ne']
    have h3 : ‖T • w‖ ≤ ‖y + T • w - c‖ + ‖y - c‖ := by
      have h4 := norm_sub_le (y + T • w - c) (y - c)
      rwa [show y + T • w - c - (y - c) = T • w by abel] at h4
    linarith
  obtain ⟨t, ht, h5⟩ := intermediate_value_Icc hT0 hφ.continuousOn
    (show m ∈ Set.Icc _ _ from ⟨by simpa using hy'.trans (by rw [hm]; linarith), h1⟩)
  have h5' : ‖y + t • w - c‖ = m := h5
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at h5'
    linarith
  refine ⟨t, lt_of_le_of_ne ht.1 ht0.symm, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, h5']; linarith
  · rw [Metric.mem_closedBall, dist_eq_norm, h5']; linarith

/-! ## The lenses -/

/-- The closed lens. -/
def clens (F : Pt 4 → ℝ) (q : Pt 4) (δ : ℝ) : Set (Pt 4) := {x | 0 ≤ F x ∧ F x + sqd q x ≤ δ}

/-- **The position of the lenses.** `v` is a direction in which `F` increases, `B_j = ball (qs j) (R j)`. -/
structure Cells (F : Pt 4 → ℝ) (v q : Pt 4) (V : Set (Pt 4)) (qs : ℕ → Pt 4) (δ R : ℕ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  level : ∀ j, F (qs j) = 0
  pos : ∀ j, 0 < δ j
  lt : ∀ j, √(δ j) < R j
  lim : Tendsto qs atTop (𝓝 q)
  limR : Tendsto R atTop (𝓝 0)
  disj : ∀ i j, i ≠ j → Disjoint (Metric.ball (qs i) (R i)) (Metric.ball (qs j) (R j))
  notMem : ∀ j, q ∉ Metric.ball (qs j) (R j)
  sub : ∀ j, Metric.ball (qs j) (R j) ⊆ V
  up : ∀ j, ∀ x ∈ Metric.ball (qs j) (R j), 0 < fderiv ℝ F x v
  up' : ∀ j, ∀ x ∈ Metric.ball (qs j) (R j), 0 < fderiv ℝ (fun x => F x + sqd (qs j) x) x v

/-- What is needed about the cells `O_j ⊆ M` in the theorem on isometries. -/
structure GoodCells (M : Set (Pt 4)) (O : ℕ → Set (Pt 4)) : Prop where
  isOpen : ∀ j, IsOpen (O j)
  closure_sub : ∀ j, closure (O j) ⊆ M
  bdd : ∀ j, Bornology.IsBounded (O j)
  disj : ∀ i j, i ≠ j → Disjoint (closure (O i)) (closure (O j))
  conn : IsPreconnected (M \ closure (⋃ j, O j))
  dense : ∀ x ∈ M, x ∉ ⋃ j, O j → x ∈ closure (M \ closure (⋃ j, O j))

namespace Cells
variable {F : Pt 4 → ℝ} {v q : Pt 4} {V : Set (Pt 4)} {qs : ℕ → Pt 4} {δ R : ℕ → ℝ} (h : Cells F v q V qs δ R)
include h

lemma v_ne : v ≠ 0 := by
  rintro rfl
  have h1 := h.up 0 (qs 0) (Metric.mem_ball_self ((Real.sqrt_nonneg _).trans_lt (h.lt 0)))
  simp at h1

omit h in
lemma clens_sub (j : ℕ) : clens F (qs j) (δ j) ⊆ Metric.closedBall (qs j) √(δ j) := fun x hx => by
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine Real.le_sqrt_of_sq_le ((norm_sq_le_sqd (qs j) x).trans ?_)
  linarith [hx.1, hx.2]

lemma clens_sub' (j : ℕ) : clens F (qs j) (δ j) ⊆ Metric.ball (qs j) (R j) :=
  (clens_sub j).trans (Metric.closedBall_subset_ball (h.lt j))

omit h in
lemma lens_sub (j : ℕ) : lens F (qs j) (δ j) ⊆ clens F (qs j) (δ j) := fun _ hx => ⟨hx.1.le, hx.2.le⟩

lemma isClosed_clens (j : ℕ) : IsClosed (clens F (qs j) (δ j)) :=
  (isClosed_le continuous_const h.smooth.continuous).inter
    (isClosed_le (h.smooth.continuous.add (sqd_contDiff _).continuous) continuous_const)

lemma diffG (j : ℕ) : Differentiable ℝ fun x => F x + sqd (qs j) x :=
  (h.smooth.add (sqd_contDiff _)).differentiable (by simp)

/-- The closed set `{q} ∪ ⋃ L_j`. -/
def _root_.Flexibility.Isom.hull (F : Pt 4 → ℝ) (q : Pt 4) (qs : ℕ → Pt 4) (δ : ℕ → ℝ) : Set (Pt 4) :=
  {q} ∪ ⋃ j, clens F (qs j) (δ j)

lemma isClosed_hull : IsClosed (hull F q qs δ) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hxq : x ≠ q := fun h1 => hx (Or.inl h1)
  have hxL : ∀ j, x ∉ clens F (qs j) (δ j) := fun j hj => hx (Or.inr (Set.mem_iUnion.2 ⟨j, hj⟩))
  have hd : 0 < dist x q := dist_pos.2 hxq
  -- the lenses with large number are near `q`
  have h1 : Tendsto (fun j => dist (qs j) q + R j) atTop (𝓝 0) := by
    have := (tendsto_iff_dist_tendsto_zero.1 h.lim).add h.limR
    rwa [add_zero] at this
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (half_pos hd)))
  have h2 : ∀ᶠ y in 𝓝 x, ∀ j ∈ Set.Iio J, y ∉ clens F (qs j) (δ j) :=
    (eventually_all_finite (Set.finite_Iio J)).2 fun j _ => (h.isClosed_clens j).isOpen_compl.mem_nhds (hxL j)
  filter_upwards [h2, Metric.ball_mem_nhds x (half_pos hd)] with y hy hyx
  have hyq : dist x q / 2 < dist y q := by
    have h3 := dist_triangle x y q
    rw [Metric.mem_ball, dist_comm] at hyx
    linarith
  rintro (h3 | h3)
  · rw [Set.mem_singleton_iff.1 h3, dist_self] at hyq; linarith
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h3
    rcases lt_or_ge j J with hjJ | hjJ
    · exact hy j hjJ hj
    · have h4 := Metric.mem_ball.1 (h.clens_sub' j hj)
      have h5 := dist_triangle y (qs j) q
      have h6 := hJ j hjJ
      linarith

/-- In the ball `B_j` only the lens `L_j` belongs to the hull. -/
lemma mem_hull_ball {j : ℕ} {x : Pt 4} (hx : x ∈ Metric.ball (qs j) (R j)) (hh : x ∈ hull F q qs δ) : x ∈ clens F (qs j) (δ j) := by
  rcases hh with h1 | h1
  · rw [Set.mem_singleton_iff.1 h1] at hx; exact absurd hx (h.notMem j)
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h1
    by_cases hij : i = j
    · rw [← hij]; exact hi
    · exact absurd hx (Set.disjoint_left.1 (h.disj i j hij) (h.clens_sub' i hi))

/-- Below the surface, going down, and above the later surface, going up, one does not meet the lens. -/
lemma ray_off {j : ℕ} {y : Pt 4} (hy : y ∈ Metric.ball (qs j) (R j)) (hyl : y ∉ lens F (qs j) (δ j)) :
    ∃ w : Pt 4, w ≠ 0 ∧ ∀ t : ℝ, 0 < t → y + t • w ∈ Metric.ball (qs j) (R j) → y + t • w ∉ clens F (qs j) (δ j) := by
  have hc := convex_ball (qs j) (R j)
  by_cases h1 : 0 < F y
  · have h2 : δ j ≤ F y + sqd (qs j) y := not_lt.1 fun h3 => hyl ⟨h1, h3⟩
    refine ⟨v, h.v_ne, fun t ht hB hL => ?_⟩
    have h3 := strict_ray (h.diffG j) hc (h.up' j) ht hy hB
    exact absurd hL.2 (not_le.2 (h2.trans_lt h3))
  · refine ⟨-v, neg_ne_zero.2 h.v_ne, fun t ht hB hL => ?_⟩
    have h3 := strict_ray (h.smooth.differentiable (by simp)) hc (h.up j) ht hB (by
      rw [smul_neg, neg_add_cancel_right]; exact hy)
    rw [smul_neg, neg_add_cancel_right] at h3
    have h4 := hL.1
    rw [smul_neg] at h4
    linarith

/-- `B_j ∖ L_j` is connected. -/
lemma isPreconnected_ball (j : ℕ) : IsPreconnected (Metric.ball (qs j) (R j) \ clens F (qs j) (δ j)) := by
  set S := Metric.ball (qs j) (R j) \ Metric.closedBall (qs j) √(δ j) with hS
  have hSp : IsPreconnected S := isPreconnected_shell (qs j) (Real.sqrt_nonneg _)
  have hSs : S ⊆ Metric.ball (qs j) (R j) \ clens F (qs j) (δ j) := Set.sdiff_subset_sdiff_right (clens_sub j)
  obtain ⟨t₀, -, hx₀⟩ := exists_shell (c := qs j) (y := qs j) (h.lt j) (Metric.mem_closedBall_self (Real.sqrt_nonneg _)) h.v_ne
  refine isPreconnected_of_forall (qs j + t₀ • v) fun y hy => ?_
  by_cases hyS : y ∈ Metric.closedBall (qs j) √(δ j)
  · obtain ⟨w, hw, hoff⟩ := h.ray_off hy.1 fun h1 => hy.2 (lens_sub j h1)
    obtain ⟨t, ht, hyt⟩ := exists_shell (h.lt j) hyS hw
    refine ⟨S ∪ segment ℝ y (y + t • w), Set.union_subset hSs fun z hz => ?_, Or.inl hx₀, Or.inr (left_mem_segment ℝ _ _),
      hSp.union _ hyt (right_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected⟩
    have hzB := (convex_ball (qs j) (R j)).segment_subset hy.1 hyt.1 hz
    rw [segment_eq_image'] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    refine ⟨hzB, ?_⟩
    simp only [add_sub_cancel_left, smul_smul] at hzB ⊢
    rcases eq_or_lt_of_le ha.1 with h1 | h1
    · rw [← h1, zero_mul, zero_smul, add_zero]; exact hy.2
    · exact hoff _ (mul_pos h1 ht) hzB
  · exact ⟨S, hSs, hx₀, ⟨hy.1, hyS⟩, hSp⟩

variable {M : Set (Pt 4)} (hM : IsOpen M) (hVM : V ⊆ M) (hq : q ∈ M)
include hM hVM hq

/-- `M ∖ hull` is connected. -/
lemma isPreconnected_hull (hc : IsPreconnected M) : IsPreconnected (M \ hull F q qs δ) := by
  set W := M \ hull F q qs δ with hW
  have hWo : IsOpen W := hM.sdiff h.isClosed_hull
  obtain ⟨r, hr, hrM⟩ := Metric.isOpen_iff.1 hM q hq
  have hMq : IsPreconnected (M \ {q}) := by
    have := isPreconnected_diff_closedBall hM hc le_rfl hr hrM
    rwa [Metric.closedBall_zero] at this
  have hBW : ∀ j, Metric.ball (qs j) (R j) \ clens F (qs j) (δ j) ⊆ W := fun j x hx =>
    ⟨hVM (h.sub j hx.1), fun h1 => hx.2 (h.mem_hull_ball hx.1 h1)⟩
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hdis => ?_
  have hd : ∀ x ∈ W, x ∈ u → x ∉ v := fun x h1 h2 h3 => Set.eq_empty_iff_forall_notMem.1 hdis x ⟨h1, h2, h3⟩
  have hB : ∀ j, Metric.ball (qs j) (R j) \ clens F (qs j) (δ j) ⊆ u ∨ Metric.ball (qs j) (R j) \ clens F (qs j) (δ j) ⊆ v := fun j =>
    isPreconnected_iff_subset_of_disjoint.1 (h.isPreconnected_ball j) u v hu hv ((hBW j).trans huv)
      (Set.eq_empty_of_forall_notMem fun x hx => hd x (hBW j hx.1) hx.2.1 hx.2.2)
  -- add each ball to one of the parts
  set P : Set ℕ := {j | Metric.ball (qs j) (R j) \ clens F (qs j) (δ j) ⊆ u} with hP
  set u' := (u ∩ W) ∪ ⋃ j ∈ P, Metric.ball (qs j) (R j) with hu'
  set v' := (v ∩ W) ∪ ⋃ j ∈ Pᶜ, Metric.ball (qs j) (R j) with hv'
  have huo : IsOpen u' := (hu.inter hWo).union (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  have hvo : IsOpen v' := (hv.inter hWo).union (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  have hcov : M \ {q} ⊆ u' ∪ v' := fun x hx => by
    by_cases hxh : x ∈ hull F q qs δ
    · rcases hxh with h1 | h1
      · exact absurd h1 hx.2
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h1
        have hj' := h.clens_sub' j hj
        by_cases hjP : j ∈ P
        · exact Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨j, hjP, hj'⟩))
        · exact Or.inr (Or.inr (Set.mem_iUnion₂.2 ⟨j, hjP, hj'⟩))
    · have hxW : x ∈ W := ⟨hx.1, hxh⟩
      rcases huv hxW with h1 | h1
      · exact Or.inl (Or.inl ⟨h1, hxW⟩)
      · exact Or.inr (Or.inl ⟨h1, hxW⟩)
  have hPc : ∀ j ∈ Pᶜ, Metric.ball (qs j) (R j) \ clens F (qs j) (δ j) ⊆ v := fun j hj => (hB j).resolve_left hj
  have hnot : ∀ {j x}, x ∈ W → x ∈ Metric.ball (qs j) (R j) → x ∈ Metric.ball (qs j) (R j) \ clens F (qs j) (δ j) :=
    fun {j x} hxW hx => ⟨hx, fun h1 => hxW.2 (Or.inr (Set.mem_iUnion.2 ⟨j, h1⟩))⟩
  have hdis' : (M \ {q}) ∩ (u' ∩ v') = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro x ⟨-, h1 | h1, h2 | h2⟩
    · exact hd x h1.2 h1.1 h2.1
    · obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 h2
      exact hd x h1.2 h1.1 (hPc j hj (hnot h1.2 hxj))
    · obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 h1
      exact hd x h2.2 (hj (hnot h2.2 hxj)) h2.1
    · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 h1
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 h2
      exact Set.disjoint_left.1 (h.disj i j fun h3 => hj (h3 ▸ hi)) hxi hxj
  have hWM : W ⊆ M \ {q} := fun x hx => ⟨hx.1, fun h1 => hx.2 (Or.inl h1)⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hMq u' v' huo hvo hcov hdis' with h1 | h1
  · refine Or.inl fun x hx => ?_
    rcases h1 (hWM hx) with h2 | h2
    · exact h2.1
    · obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 h2
      exact hj (hnot hx hxj)
  · refine Or.inr fun x hx => ?_
    rcases h1 (hWM hx) with h2 | h2
    · exact h2.1
    · obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 h2
      exact hPc j hj (hnot hx hxj)

omit hM hq in
/-- The points of `M` outside the open lenses are limits of points outside the hull. -/
lemma mem_closure {x : Pt 4} (hx : x ∈ M) (hxO : x ∉ ⋃ j, lens F (qs j) (δ j)) : x ∈ closure (M \ hull F q qs δ) := by
  have hO : ∀ j, x ∉ lens F (qs j) (δ j) := fun j hj => hxO (Set.mem_iUnion.2 ⟨j, hj⟩)
  have key : ∀ j, ∀ y ∈ clens F (qs j) (δ j), y ∉ lens F (qs j) (δ j) → y ∈ closure (M \ hull F q qs δ) := fun j y hy hyO => by
    have hyB := h.clens_sub' j hy
    obtain ⟨w, -, hoff⟩ := h.ray_off hyB hyO
    have h1 : Tendsto (fun t : ℝ => y + t • w) (𝓝[>] 0) (𝓝 y) := by
      have h2 : Continuous fun t : ℝ => y + t • w := by fun_prop
      have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h3
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [h1 (Metric.isOpen_ball.mem_nhds hyB), self_mem_nhdsWithin] with t ht ht0
    exact ⟨hVM (h.sub j ht), fun h2 => hoff t ht0 ht (h.mem_hull_ball ht h2)⟩
  by_cases hxh : x ∈ hull F q qs δ
  · rcases hxh with h1 | h1
    · -- `q` is the limit of the points `q_j`
      rw [Set.mem_singleton_iff.1 h1]
      refine isClosed_closure.mem_of_tendsto h.lim (Eventually.of_forall fun j => key j (qs j) ⟨(h.level j).ge, ?_⟩ fun h2 => ?_)
      · rw [h.level j, sqd_self, add_zero]; exact (h.pos j).le
      · have := h2.1; rw [h.level j] at this; exact lt_irrefl _ this
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h1
      exact key j x hj (hO j)
  · exact subset_closure ⟨hx, hxh⟩

/-- **The lenses are good cells.** -/
theorem good (hc : IsPreconnected M) : GoodCells M fun j => lens F (qs j) (δ j) := by
  have hcl : ∀ j, closure (lens F (qs j) (δ j)) ⊆ Metric.ball (qs j) (R j) := fun j =>
    (closure_minimal (lens_sub j) (h.isClosed_clens j)).trans (h.clens_sub' j)
  have hU : closure (⋃ j, lens F (qs j) (δ j)) ⊆ hull F q qs δ :=
    closure_minimal (Set.iUnion_subset fun j => (lens_sub j).trans fun x hx => Or.inr (Set.mem_iUnion.2 ⟨j, hx⟩)) h.isClosed_hull
  have hsub : M \ hull F q qs δ ⊆ M \ closure (⋃ j, lens F (qs j) (δ j)) := Set.sdiff_subset_sdiff_right hU
  refine ⟨fun j => lens_isOpen h.smooth.continuous _ _, fun j => (hcl j).trans ((h.sub j).trans hVM),
    fun j => Metric.isBounded_ball.subset (subset_closure.trans (hcl j)), fun i j hij => (h.disj i j hij).mono (hcl i) (hcl j), ?_, ?_⟩
  · exact (h.isPreconnected_hull hM hVM hq hc).subset_closure hsub fun x hx =>
      h.mem_closure hVM hx.1 fun h1 => hx.2 (subset_closure h1)
  · exact fun x hx hxO => closure_mono hsub (h.mem_closure hVM hx hxO)

end Cells

/-! ## The choice of the points -/

/-- **Points `q_j → q` of the surface `F = 0` with lenses in disjoint balls.** -/
theorem exists_cells {F : Pt 4 → ℝ} (hF : ContDiff ℝ ∞ F) {q v : Pt 4} (h0 : F q = 0) (hv : 0 < fderiv ℝ F q v)
    {ρ : ℝ} (hρ : 0 < ρ) : ∃ (qs : ℕ → Pt 4) (δ R : ℕ → ℝ), Cells F v q (Metric.ball q ρ) qs δ R ∧
      (∀ j, F (qs j) = 0 ∧ qs j ∈ Metric.ball q ρ) ∧ (∀ j, 0 < δ j ∧ √(δ j) ≤ ρ) ∧
      ∀ i j, i ≠ j → ∀ x, sqd (qs i) x < δ i → ¬sqd (qs j) x < δ j := by
  set a := fderiv ℝ F q v with ha
  have hc : Continuous fun x => fderiv ℝ F x v := (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hc.continuousAt.eventually (lt_mem_nhds (half_lt_self hv)))
  have hv1 : 0 < ‖v‖ + 1 := by positivity
  set e := a / (16 * (‖v‖ + 1)) with he
  have he0 : 0 < e := by positivity
  set ρ₂ := min (min ρ₁ ρ) e / 2 with hρ₂
  have hρ₂0 : 0 < ρ₂ := half_pos (lt_min (lt_min hρ₁ hρ) he0)
  have hr1 : 2 * ρ₂ ≤ ρ₁ := by rw [hρ₂, mul_div_cancel₀ _ two_ne_zero]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : 2 * ρ₂ ≤ ρ := by rw [hρ₂, mul_div_cancel₀ _ two_ne_zero]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : 2 * ρ₂ ≤ e := by rw [hρ₂, mul_div_cancel₀ _ two_ne_zero]; exact min_le_right _ _
  -- the points
  have hex : ∀ r : ℝ, 0 < r → ∃ y, y ≠ q ∧ F y = 0 ∧ dist y q < r := fun r hr => by
    obtain ⟨y, hy, hyq⟩ := (infinite_level (by norm_num) hF h0 hv hr).exists_notMem_finite (Set.finite_singleton q)
    exact ⟨y, hyq, hy.1, hy.2⟩
  choose! pick hpick using hex
  let qs : ℕ → Pt 4 := fun j => Nat.rec (pick ρ₂) (fun _ y => pick (dist y q / 2)) j
  have hsucc : ∀ j, qs (j + 1) = pick (dist (qs j) q / 2) := fun j => rfl
  have hne : ∀ j, qs j ≠ q := fun j => by
    induction j with
    | zero => exact (hpick ρ₂ hρ₂0).1
    | succ j ih => rw [hsucc]; exact (hpick _ (half_pos (dist_pos.2 ih))).1
  have hd0 : ∀ j, 0 < dist (qs j) q := fun j => dist_pos.2 (hne j)
  have hF0 : ∀ j, F (qs j) = 0 := fun j => by
    cases j with
    | zero => exact (hpick ρ₂ hρ₂0).2.1
    | succ j => rw [hsucc]; exact (hpick _ (half_pos (hd0 j))).2.1
  have hhalf : ∀ j, dist (qs (j + 1)) q < dist (qs j) q / 2 := fun j => by
    rw [hsucc]; exact (hpick _ (half_pos (hd0 j))).2.2
  have hgeo : ∀ j, dist (qs j) q ≤ ρ₂ * (1 / 2) ^ j := fun j => by
    induction j with
    | zero =>
      show dist (pick ρ₂) q ≤ ρ₂ * (1 / 2) ^ 0
      rw [pow_zero, mul_one]; exact (hpick ρ₂ hρ₂0).2.2.le
    | succ j ih => rw [pow_succ]; linarith [hhalf j]
  have hlt : ∀ j, dist (qs j) q ≤ ρ₂ := fun j => (hgeo j).trans (mul_le_of_le_one_right hρ₂0.le (pow_le_one₀ (by norm_num) (by norm_num)))
  have hanti : ∀ i j, i < j → dist (qs j) q ≤ dist (qs i) q / 2 := fun i j hij => by
    have h2 : Antitone fun j => dist (qs j) q := antitone_nat_of_succ_le fun j => by linarith [hhalf j, hd0 j]
    exact (h2 (Nat.succ_le_of_lt hij)).trans (hhalf i).le
  have hlim0 : Tendsto (fun j => dist (qs j) q) atTop (𝓝 0) := by
    have h2 : Tendsto (fun j : ℕ => ρ₂ * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul ρ₂
    exact squeeze_zero (fun j => dist_nonneg) hgeo h2
  set R : ℕ → ℝ := fun j => dist (qs j) q / 4 with hR
  set δ : ℕ → ℝ := fun j => (dist (qs j) q / 8) ^ 2 with hδ
  have hsq : ∀ j, √(δ j) = dist (qs j) q / 8 := fun j => Real.sqrt_sq (by linarith [hd0 j])
  have hballs : ∀ i j, i < j → Disjoint (Metric.ball (qs i) (R i)) (Metric.ball (qs j) (R j)) := fun i j hij =>
    Set.disjoint_left.2 fun x hi hj => by
      rw [Metric.mem_ball] at hi hj
      have k1 := dist_triangle (qs i) x q
      have k2 := dist_triangle x (qs j) q
      rw [dist_comm (qs i) x] at k1
      have k3 := hanti i j hij
      simp only [hR] at hi hj
      linarith [hd0 i, hd0 j]
  have hdisj : ∀ i j, i ≠ j → Disjoint (Metric.ball (qs i) (R i)) (Metric.ball (qs j) (R j)) := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h2 | h2
    · exact hballs i j h2
    · exact (hballs j i h2).symm
  have hnear : ∀ j, ∀ x ∈ Metric.ball (qs j) (R j), dist x q < 2 * ρ₂ := fun j x hx => by
    rw [Metric.mem_ball] at hx
    have k1 := dist_triangle x (qs j) q
    simp only [hR] at hx
    linarith [hlt j]
  have hsqR : ∀ j, √(δ j) < R j := fun j => by rw [hsq]; simp only [hR]; linarith [hd0 j]
  have hup : ∀ j, ∀ x ∈ Metric.ball (qs j) (R j), a / 2 < fderiv ℝ F x v := fun j x hx => h1 x ((hnear j x hx).trans_le hr1)
  have hsub : ∀ j, Metric.ball (qs j) (R j) ⊆ Metric.ball q ρ := fun j x hx => (hnear j x hx).trans_le hr2
  refine ⟨qs, δ, R, ⟨hF, hF0, fun j => by have := hd0 j; positivity, hsqR, tendsto_iff_dist_tendsto_zero.2 hlim0, ?_, hdisj, fun j hj => ?_,
    hsub, fun j x hx => (half_pos hv).trans (hup j x hx), fun j x hx => ?_⟩, fun j => ⟨hF0 j, ?_⟩, fun j => ⟨?_, ?_⟩, fun i j hij x hi hj => ?_⟩
  · simpa using hlim0.div_const 4
  · rw [Metric.mem_ball, dist_comm] at hj
    simp only [hR] at hj; linarith [hd0 j]
  · have k1 : fderiv ℝ (fun x => F x + sqd (qs j) x) x v = fderiv ℝ F x v + fderiv ℝ (sqd (qs j)) x v := by
      rw [fderiv_fun_add ((hF.differentiable (by simp)) x) (((sqd_contDiff (qs j)).differentiable (by simp)) x)]; rfl
    have k2 := abs_sqd_fderiv_le (qs j) x v
    have k3 : ‖x - qs j‖ ≤ e / 2 := by
      rw [← dist_eq_norm]
      have := Metric.mem_ball.1 hx
      simp only [hR] at this
      linarith [hlt j, hd0 j]
    have k4 : 2 * ((4:ℕ):ℝ) * ‖x - qs j‖ * ‖v‖ ≤ a / 4 := by
      have k5 : e * (‖v‖ + 1) = a / 16 := by rw [he]; field_simp
      have k6 : ‖x - qs j‖ * ‖v‖ ≤ e / 2 * (‖v‖ + 1) := mul_le_mul k3 (by linarith) (norm_nonneg _) (by positivity)
      push_cast; nlinarith
    rw [k1]
    linarith [neg_le_of_abs_le (k2.trans k4), hup j x hx]
  · exact Metric.mem_ball.2 (by linarith [hlt j])
  · have := hd0 j; positivity
  · rw [hsq]; linarith [hlt j, hd0 j]
  · have hin : ∀ i, sqd (qs i) x < δ i → x ∈ Metric.ball (qs i) (R i) := fun i hi => by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (Real.lt_sqrt_of_sq_lt ((norm_sq_le_sqd (qs i) x).trans_lt hi)).trans (hsqR i)
    exact Set.disjoint_left.1 (hdisj i j hij) (hin i hi) (hin j hj)

end Isom
end Flexibility
