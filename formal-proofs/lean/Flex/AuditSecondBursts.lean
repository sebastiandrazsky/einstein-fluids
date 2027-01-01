import Flex.AuditSecondRad

/-!
# The theorem on radiation shocks: all bursts together, with the direction of time

This is the strongest form of the theorem. `Bursts` in `RadShockBursts.lean` does not say that the functions `t_j` increase along the fluid,
so "future" there is the future of `t_j` only. `BurstsO` adds: in `O_j` the function `t_j` increases along `u` and along every `u_Y`, and `u` is
timelike for every `g_Y`. `radShock_burstsO` proves it for every shock point; the proof is that of `radShock_bursts`, with these facts kept.
`BurstsO.weaken` shows that it contains `Bursts`. `rad_example_burstsO`: an example without hypotheses.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace AuditSecond
open Exact Shock Loc RadShock

/-- **`Bursts` with the direction of time.** New are the lines with `fderiv`. -/
def BurstsO (Λ : ℝ) (M : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) (F : Pt 4 → ℝ) (q : Pt 4) : Prop :=
  ∀ N ∈ 𝓝 q, ∃ (Q Z : Set (Pt 4)) (s : ℕ → Pt 4) (M' O W : ℕ → Set (Pt 4)) (t : ℕ → Pt 4 → ℝ) (y : ℕ → ℝ),
    IsCompact Q ∧ Q ⊆ M ∩ N ∧ IsCompact Z ∧ Z ⊆ Q ∧ volume Z = 0 ∧ q ∉ Z ∧ s 0 = q ∧
    (∀ j, F (s j) = 0 ∧ Site M Q g p F (s j) (M' j) (O j) (W j) (t j) ∧ (∀ x ∈ O j, 0 < fderiv ℝ (t j) x (u x)) ∧
      Disjoint (M' j) Z ∧ 0 < y j ∧ y j < 1) ∧
    (∀ i j, i ≠ j → Disjoint (closure (M' i)) (closure (M' j))) ∧
    ∀ η > 0, ∃ (G : (ℕ → ℝ) → Pt 4 → Mat4) (P : (ℕ → ℝ) → Pt 4 → ℝ) (V : (ℕ → ℝ) → Pt 4 → Vec4),
      (∀ Y, (∀ j, y j < Y j ∧ Y j ≤ 1) → Burst Λ M Z M' O W t g p u η Y (G Y) (P Y) (V Y)) ∧
      (∀ Y, (∀ j, y j < Y j ∧ Y j ≤ 1) → ∀ j, ∀ x ∈ O j, ip (G Y x) (u x) (u x) < 0 ∧ 0 < fderiv ℝ (t j) x (V Y x)) ∧
      ∀ Y Y', (∀ j, y j < Y j ∧ Y j ≤ 1) → (∀ j, y j < Y' j ∧ Y' j ≤ 1) → ∀ j, Y j ≠ Y' j → ∀ x ∈ O j, ¬ G Y =ᶠ[𝓝 x] G Y'

/-- It contains the statement of `RadShockBursts.lean`. -/
theorem BurstsO.weaken {Λ : ℝ} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} {F : Pt 4 → ℝ} {q : Pt 4}
    (h : BurstsO Λ M g p u F q) : Bursts Λ M g p u F q := fun N hN => by
  obtain ⟨Q, Z, s, M', O, W, t, y, h1, h2, h3, h4, h5, h6, h7, h8, h9, H⟩ := h N hN
  refine ⟨Q, Z, s, M', O, W, t, y, h1, h2, h3, h4, h5, h6, h7,
    fun j => ⟨(h8 j).1, (h8 j).2.1, (h8 j).2.2.2.1, (h8 j).2.2.2.2.1, (h8 j).2.2.2.2.2⟩, h9, fun η hη => ?_⟩
  obtain ⟨G, P, V, k1, -, k3⟩ := H η hη
  exact ⟨G, P, V, k1, k3⟩

/-- **All bursts, with the direction of time**, at every shock point of every radiation solution. -/
theorem radShock_burstsO {Λ : ℝ} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} {F : Pt 4 → ℝ}
    {U : Set (Pt 4)} {gb : Pt 4 → Mat4} {pb : Pt 4 → ℝ} {ub : Pt 4 → Vec4} {pa : Pt 4 → ℝ} {ua : Pt 4 → Vec4} {q : Pt 4}
    (hM : IsOpen M) (hS : RadSolution Λ M g p u) (hq : q ∈ M) (hs : RadShockPoint g p u F U gb pb ub pa ua q) :
    BurstsO Λ M g p u F q := by
  intro N hN
  -- a compact neighbourhood in which all points of the surface are shock points
  obtain ⟨R, hR, hRs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (inter_mem (hM.mem_nhds hq) hN) hs.nearby)
  set Q := Metric.closedBall q R with hQ
  have hQMN : Q ⊆ M ∩ N := fun x hx => (hRs hx).1
  obtain ⟨z, hzA, hzq, hz0⟩ := hs.exists_other (Metric.ball_mem_nhds q (show 0 < R / 3 by positivity))
  rw [Metric.mem_ball] at hzA
  have hzQ : z ∈ Q := Metric.mem_closedBall.2 (by linarith)
  have hzs : RadShockPoint g p u F U gb pb ub pa ua z := (hRs hzQ).2 hz0
  obtain ⟨s, hs0, hsP, hsd, hsl⟩ := exists_sequence (P := fun x => F x = 0) (q := q) (z := z) hs.F_q hzq.symm fun ε hε => by
    obtain ⟨x, h1, h2, h3⟩ := hzs.exists_other (Metric.ball_mem_nhds z hε)
    exact ⟨x, h3, h2, h1⟩
  -- the places
  set N' : ℕ → Set (Pt 4) := fun j => Metric.ball (s j) (dist (s j) z / 4) with hN'
  have hsdist : ∀ j, dist (s j) q ≤ 2 * (R / 3) := fun j => by
    have k1 := dist_triangle (s j) z q
    have k2 := (hsP j).2.2
    rw [dist_comm q z] at k2
    linarith
  have hsQ : ∀ j, s j ∈ Metric.ball q R := fun j => Metric.mem_ball.2 (by linarith [hsdist j])
  have hsite : ∀ j, ∃ (M' O W : Set (Pt 4)) (t : Pt 4 → ℝ) (y₀ : ℝ), Site M (Q ∩ N' j) g p F (s j) M' O W t ∧
      (∀ x ∈ O, 0 < fderiv ℝ t x (u x)) ∧ 0 < y₀ ∧ y₀ < 1 ∧
      ∀ y, y₀ < y → y < 1 → ∀ η > 0, ∃ g' p' u', Member Λ M M' O W t g p u η y g' p' u' ∧
        (∀ x ∈ O, ip (g' x) (u x) (u x) < 0) ∧ ∀ x ∈ O, 0 < fderiv ℝ t x (u' x) := fun j => by
    have hj : s j ∈ Q := Metric.ball_subset_closedBall (hsQ j)
    refine radShock_indeterminismO hM hS (hQMN hj).1 ((hRs hj).2 (hsP j).1) _ (inter_mem ?_ ?_)
    · exact mem_of_superset (Metric.isOpen_ball.mem_nhds (hsQ j)) Metric.ball_subset_closedBall
    · exact Metric.ball_mem_nhds _ (by have := dist_pos.2 (hsP j).2.1; positivity)
  choose M' O W t y hSite hOr hy0 hy1 H using hsite
  have hMN : ∀ j, closure (M' j) ⊆ N' j := fun j x hx => ((hSite j).sub hx).2.2
  have hMQ : ∀ j, closure (M' j) ⊆ Q := fun j x hx => ((hSite j).sub hx).2.1
  have hOcl : ∀ j, closure (O j) ⊆ closure (M' j) := fun j => closure_mono (hSite j).sub_O
  have hN'd : ∀ i j, i ≠ j → Disjoint (N' i) (N' j) := fun i j hij => Set.disjoint_left.2 fun x h1 h2 => hsd i j hij x h1 h2
  have hzN' : ∀ j, z ∉ N' j := fun j h => by
    rw [hN', Metric.mem_ball, dist_comm] at h
    linarith [dist_pos.2 (hsP j).2.1]
  have hOd : ∀ i j, i ≠ j → Disjoint (O i) (O j) := fun i j hij => (hN'd i j hij).mono
    ((subset_closure.trans (hOcl i)).trans (hMN i)) ((subset_closure.trans (hOcl j)).trans (hMN j))
  -- away from `z` at most one of the sets is near
  have hloc : ∀ x, x ≠ z → ∃ j, ∃ V, IsOpen V ∧ x ∈ V ∧ z ∉ V ∧ ∀ i, i ≠ j → Disjoint V (closure (M' i)) := fun x hx => by
    obtain ⟨j, hj⟩ : ∃ j, ∀ i, i ≠ j → x ∉ closure (M' i) := by
      by_cases h : ∃ j, x ∈ closure (M' j)
      · obtain ⟨j, hj⟩ := h
        exact ⟨j, fun i hij hi => Set.disjoint_left.1 (hN'd i j hij) (hMN i hi) (hMN j hj)⟩
      · push Not at h
        exact ⟨0, fun i _ => h i⟩
    have hd := dist_pos.2 hx
    obtain ⟨J, hJ⟩ := hsl (dist x z / 2) (half_pos hd)
    refine ⟨j, Metric.ball x (dist x z / 2) ∩ ⋂ i ∈ {i | i < J ∧ i ≠ j}, (closure (M' i))ᶜ, ?_, ⟨Metric.mem_ball_self (half_pos hd), ?_⟩,
      fun h => ?_, fun i hij => Set.disjoint_left.2 fun w hw hw' => ?_⟩
    · exact Metric.isOpen_ball.inter (((Set.finite_lt_nat J).subset fun i hi => hi.1).isOpen_biInter fun i _ =>
        isClosed_closure.isOpen_compl)
    · exact Set.mem_iInter₂.2 fun i hi => hj i hi.2
    · have h1 := Metric.mem_ball.1 h.1
      rw [dist_comm] at h1; linarith
    · by_cases hi : i < J
      · exact Set.mem_iInter₂.1 hw.2 i ⟨hi, hij⟩ hw'
      · have h1 := hJ i (not_lt.1 hi) w (hMN i hw')
        have h2 := Metric.mem_ball.1 hw.1
        have h3 := dist_triangle x w z
        rw [dist_comm x w] at h3; linarith
  -- the set that is removed
  set Z : Set (Pt 4) := {z} ∪ ⋃ j, tip (O j) (M' j) with hZ
  have htip : ∀ j, tip (O j) (M' j) ⊆ closure (M' j) := fun j x hx => hOcl j hx.1
  have htipc : ∀ j, IsClosed (tip (O j) (M' j)) := fun j => isClosed_closure.sdiff (hSite j).isOpen_M'
  have hZloc : ∀ x, x ∉ Z → ∃ j, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ Zᶜ ∧ ∀ i, i ≠ j → Disjoint V (closure (M' i)) := fun x hx => by
    have hxz : x ≠ z := fun h => hx (Or.inl h)
    obtain ⟨j, V, h1, h2, h3, h4⟩ := hloc x hxz
    refine ⟨j, V ∩ (tip (O j) (M' j))ᶜ, h1.inter (htipc j).isOpen_compl, ⟨h2, fun h => hx (Or.inr (Set.mem_iUnion.2 ⟨j, h⟩))⟩,
      fun w hw hwZ => ?_, fun i hij => (h4 i hij).mono_left Set.inter_subset_left⟩
    rcases hwZ with h | h
    · rw [Set.mem_singleton_iff] at h; exact h3 (h ▸ hw.1)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
      by_cases hij : i = j
      · rw [hij] at hi; exact hw.2 hi
      · exact Set.disjoint_left.1 (h4 i hij) hw.1 (htip i hi)
  have hZcl : IsClosed Z := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨-, V, h1, h2, h3, -⟩ := hZloc x hx
    exact mem_of_superset (h1.mem_nhds h2) h3)
  have hZQ : Z ⊆ Q := Set.union_subset (Set.singleton_subset_iff.2 hzQ) (Set.iUnion_subset fun j => (htip j).trans (hMQ j))
  have hMZ : ∀ j, Disjoint (M' j) Z := fun j => Set.disjoint_left.2 fun x hx hxZ => by
    rcases hxZ with h | h
    · rw [Set.mem_singleton_iff] at h
      exact hzN' j (hMN j (subset_closure (h ▸ hx)))
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
      by_cases hij : i = j
      · rw [hij] at hi; exact hi.2 hx
      · exact Set.disjoint_left.1 (hN'd i j hij) (hMN i (htip i hi)) (hMN j (subset_closure hx))
  have hsite' : ∀ j, Site M Q g p F (s j) (M' j) (O j) (W j) (t j) := fun j =>
    { hSite j with sub := fun x hx => ⟨((hSite j).sub hx).1, ((hSite j).sub hx).2.1⟩ }
  refine ⟨Q, Z, s, M', O, W, t, y, isCompact_closedBall _ _, hQMN, (isCompact_closedBall _ _).of_isClosed_subset hZcl hZQ, hZQ, ?_, ?_,
    hs0, fun j => ⟨(hsP j).1, hsite' j, hOr j, hMZ j, hy0 j, hy1 j⟩, fun i j hij => (hN'd i j hij).mono (hMN i) (hMN j), fun η hη => ?_⟩
  · exact measure_union_null (measure_singleton z) (measure_iUnion_null fun j => (hSite j).null_tip)
  · exact fun h => Set.disjoint_left.1 (hMZ 0) (by rw [← hs0]; exact (hSite 0).mem) h
  -- the solutions
  choose! g' p' u' K using fun j y' (h : y j < y' ∧ y' < 1) => H j y' h.1 h.2 η hη
  set A : (ℕ → ℝ) → Set ℕ := fun Y => {j | Y j ≠ 1} with hA
  set G : (ℕ → ℝ) → Pt 4 → Mat4 := fun Y => sel O (A Y) (fun j => g' j (Y j)) g with hG
  set P : (ℕ → ℝ) → Pt 4 → ℝ := fun Y => sel O (A Y) (fun j => p' j (Y j)) p with hP
  set V : (ℕ → ℝ) → Pt 4 → Vec4 := fun Y => sel O (A Y) (fun j => u' j (Y j)) u with hV
  have hB : ∀ Y, (∀ j, y j < Y j ∧ Y j ≤ 1) → Burst Λ M Z M' O W t g p u η Y (G Y) (P Y) (V Y) := fun Y hY => by
    have hK : ∀ j ∈ A Y, Member Λ M (M' j) (O j) (W j) (t j) g p u η (Y j) (g' j (Y j)) (p' j (Y j)) (u' j (Y j)) := fun j hj =>
      (K j (Y j) ⟨(hY j).1, lt_of_le_of_ne (hY j).2 hj⟩).1
    have hoff : ∀ x, (∀ j, x ∈ O j → Y j = 1) → G Y x = g x ∧ P Y x = p x ∧ V Y x = u x := fun x hx => by
      have h1 : ∀ j ∈ A Y, x ∉ O j := fun j hj hxj => hj (hx j hxj)
      exact ⟨sel_off h1, sel_off h1, sel_off h1⟩
    -- in a set that meets only `O_j` the new functions are those of one burst, or the old ones
    have hone : ∀ j ∈ A Y, ∀ x, (∀ i, i ≠ j → x ∉ O i) →
        G Y x = g' j (Y j) x ∧ P Y x = p' j (Y j) x ∧ V Y x = u' j (Y j) x := fun j hj x hx => by
      by_cases hxj : x ∈ O j
      · exact ⟨sel_on hOd hj hxj, sel_on hOd hj hxj, sel_on hOd hj hxj⟩
      · have h1 : ∀ i ∈ A Y, x ∉ O i := fun i _ => by
          by_cases hij : i = j
          · rw [hij]; exact hxj
          · exact hx i hij
        obtain ⟨e1, e2, e3⟩ := (hK j hj).off x hxj
        exact ⟨(sel_off h1).trans e1.symm, (sel_off h1).trans e2.symm, (sel_off h1).trans e3.symm⟩
    have hnone : ∀ j, j ∉ A Y → ∀ x, (∀ i, i ≠ j → x ∉ O i) → G Y x = g x ∧ P Y x = p x ∧ V Y x = u x := fun j hj x hx =>
      hoff x fun i hi => by
        by_cases hij : i = j
        · rw [hij]; exact not_not.1 hj
        · exact absurd hi (hx i hij)
    have hdisO : ∀ {B : Set (Pt 4)} {j : ℕ}, (∀ i, i ≠ j → Disjoint B (closure (M' i))) → ∀ x ∈ B, ∀ i, i ≠ j → x ∉ O i :=
      fun hB x hx i hij h => Set.disjoint_left.1 (hB i hij) hx (hOcl i (subset_closure h))
    have hM'd : ∀ j i, i ≠ j → Disjoint (M' j) (closure (M' i)) := fun j i hij =>
      (hN'd j i hij.symm).mono (subset_closure.trans (hMN j)) (hMN i)
    refine ⟨RadSolution.of_local fun x hx => ?_, hoff, fun x hx => ?_, fun j x hx => ?_, fun j => ?_, fun j x hx => ?_,
      fun j hj => ⟨((hK j hj).smooth.1).congr fun x hx => sel_on hOd hj hx, ((hK j hj).smooth.2).congr fun x hx => sel_on hOd hj hx⟩,
      fun j hj x hx => ?_⟩
    · obtain ⟨j, B, h1, h2, h3, h4⟩ := hZloc x hx.2
      have hBo : IsOpen (B ∩ M) := h1.inter hM
      refine ⟨B ∩ M, hBo, ⟨h2, hx.1⟩, ?_⟩
      by_cases hj : j ∈ A Y
      · refine ((hK j hj).sol.mono fun w hw => ⟨hw.2, fun h => h3 hw.1 (Or.inr (Set.mem_iUnion.2 ⟨j, h⟩))⟩).congr hBo fun w hw =>
          hone j hj w (hdisO h4 w hw.1)
      · exact (hS.mono Set.inter_subset_right).congr hBo fun w hw => hnone j hj w (hdisO h4 w hw.1)
    · obtain ⟨j, B, h1, h2, h3, h4⟩ := hZloc x hx.2
      by_cases hj : j ∈ A Y
      · refine c1Le_congr ((hK j hj).close x ⟨hx.1, fun h => hx.2 (Or.inr (Set.mem_iUnion.2 ⟨j, h⟩))⟩) EventuallyEq.rfl ?_
        filter_upwards [h1.mem_nhds h2] with w hw using (hone j hj w (hdisO h4 w hw)).1
      · have k0 : C1Le std g g x η := ⟨fun a b => by rw [sub_self, Matrix.zero_apply, abs_zero]; exact hη.le,
          fun c a b => by rw [sub_self, abs_zero]; exact hη.le⟩
        refine c1Le_congr k0 EventuallyEq.rfl ?_
        filter_upwards [h1.mem_nhds h2] with w hw using (hnone j hj w (hdisO h4 w hw)).1
    · by_cases hj : j ∈ A Y
      · rw [hP]; exact (sel_on hOd hj hx).trans ((hK j hj).pressure x hx)
      · have h1 : Y j = 1 := not_not.1 hj
        rw [(hnone j hj x fun i hij h => Set.disjoint_left.1 (hOd i j hij) h hx).2.1, h1, one_pow, one_mul]
    · by_cases hj : j ∈ A Y
      · refine ⟨(hSite j).time.1, fun x hx => ?_⟩
        rw [(hone j hj x (hdisO (hM'd j) x hx)).1]; exact (hK j hj).time.2 x hx
      · refine ⟨(hSite j).time.1, fun x hx => ?_⟩
        rw [(hnone j hj x (hdisO (hM'd j) x hx)).1]; exact (hSite j).time.2 x hx
    · by_cases hj : j ∈ A Y
      · exact ((hK j hj).domain x hx).congr fun w hw => (hone j hj w (hdisO (hM'd j) w hw)).1
      · exact ((hSite j).domain x hx).congr fun w hw => (hnone j hj w (hdisO (hM'd j) w hw)).1
    · rw [show G Y x = g' j (Y j) x from sel_on hOd hj hx, show V Y x = u' j (Y j) x from sel_on hOd hj hx]
      exact (hK j hj).cone x hx
  have hF : ∀ Y, (∀ j, y j < Y j ∧ Y j ≤ 1) → ∀ j, ∀ x ∈ O j, ip (G Y x) (u x) (u x) < 0 ∧ 0 < fderiv ℝ (t j) x (V Y x) :=
    fun Y hY j x hx => by
    by_cases hj : Y j = 1
    · have h1 : ∀ i, x ∈ O i → Y i = 1 := fun i hi => by
        by_cases hij : i = j
        · rw [hij]; exact hj
        · exact absurd hx (Set.disjoint_left.1 (hOd i j hij) hi)
      obtain ⟨e1, -, e3⟩ := (hB Y hY).off x h1
      rw [e1, e3, hS.unit x ((hSite j).sub_M ((hSite j).sub_O hx))]
      exact ⟨by norm_num, hOr j x hx⟩
    · have hK := (K j (Y j) ⟨(hY j).1, lt_of_le_of_ne (hY j).2 hj⟩).2
      rw [show G Y x = g' j (Y j) x from sel_on hOd (show j ∈ A Y from hj) hx,
        show V Y x = u' j (Y j) x from sel_on hOd (show j ∈ A Y from hj) hx]
      exact ⟨hK.1 x hx, hK.2 x hx⟩
  refine ⟨G, P, V, hB, hF, fun Y Y' hY hY' j hj x hx he => hj ?_⟩
  have hsub : O j ⊆ M \ Z := fun w hw => ⟨(hSite j).sub_M ((hSite j).sub_O hw), fun h =>
    Set.disjoint_left.1 (hMZ j) ((hSite j).sub_O hw) h⟩
  obtain ⟨w, hw, e⟩ := pressure_of_metric (hB Y hY).sol (hB Y' hY').sol (hSite j).isOpen_O hsub hx he
  rw [(hB Y hY).pressure j w hw, (hB Y' hY').pressure j w hw] at e
  exact (pow_left_inj₀ ((hy0 j).trans (hY j).1).le ((hy0 j).trans (hY' j).1).le four_ne_zero).1
    (mul_right_cancel₀ ((hSite j).behind w hw).2.2.ne' e)

/-- **An example without hypotheses.** -/
theorem rad_example_burstsO : ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4),
    IsOpen M ∧ RadSolution 0 M g p u ∧ ∀ x : Pt 4, x 1 = 0 → x ∈ M ∧ BurstsO 0 M g p u (fun x => x 1) x := by
  obtain ⟨M, g, p, u, hM, hS, H⟩ := radExample
  refine ⟨M, g, p, u, hM, hS, fun x hx => ?_⟩
  obtain ⟨hxM, U, gb, pb, ub, pa, ua, h⟩ := H x hx
  exact ⟨hxM, radShock_burstsO hM hS hxM h⟩

end AuditSecond
end Flexibility

open Flexibility
#print axioms AuditSecond.radShock_burstsO
#print axioms AuditSecond.BurstsO.weaken
#print axioms AuditSecond.rad_example_burstsO
