import Flex.RadShockTheorem
import Flex.ShockLocal

/-!
# Infinitely many independent bursts behind a radiation shock

`radShock_bursts`: near every shock point `q` of a radiation solution there are infinitely many disjoint open sets `O_0, O_1, …` behind the
shock and a compact null set `Z`, such that in each `O_j` the pressure can be lowered independently by any factor `Y_j⁴`, `y_j < Y_j ≤ 1`
(`Y_j = 1`: nothing is changed in `O_j`), by a solution of Einstein's equations with radiation on `M \ Z`.
`radShock_bits`: the same for sequences of zeros and ones.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
open Exact Shock Loc

/-! ## 1. Shock points near a shock point -/

section points
variable {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} {F : Pt 4 → ℝ} {U : Set (Pt 4)} {gb : Pt 4 → Mat4} {pb : Pt 4 → ℝ}
  {ub : Pt 4 → Vec4} {pa : Pt 4 → ℝ} {ua : Pt 4 → Vec4} {q : Pt 4}

/-- The points of the surface near a shock point are shock points. -/
theorem RadShockPoint.nearby (h : RadShockPoint g p u F U gb pb ub pa ua q) :
    ∀ᶠ x in 𝓝 q, F x = 0 → RadShockPoint g p u F U gb pb ub pa ua x := by
  have hU := h.isOpen_U.mem_nhds h.mem_U
  have c1 : ContinuousAt pb q := h.smooth_p.continuousOn.continuousAt hU
  have c2 : ContinuousAt pa q := h.cont_pa.continuousAt hU
  have c3 : ContinuousAt (fderiv ℝ F) q := (h.smooth_F.continuousOn_fderiv_of_isOpen h.isOpen_U (by simp)).continuousAt hU
  have c4 : ContinuousAt (fun x => fderiv ℝ F x (ub x)) q := c3.clm_apply (h.smooth_u.continuousOn.continuousAt hU)
  have c5 : ContinuousAt (fun x => fderiv ℝ F x (ua x)) q := c3.clm_apply (h.cont_ua.continuousAt hU)
  have hr : Continuous fun s : ℝ => s ^ (3 / 4 : ℝ) := Real.continuous_rpow_const (by norm_num)
  have e1 := c1.eventually (lt_mem_nhds h.pos)
  have e2 := c4.eventually (lt_mem_nhds h.cross)
  have e3 := ((hr.continuousAt.comp c2).mul c5).eventually_lt ((hr.continuousAt.comp c1).mul c4) h.jump
  filter_upwards [e1, e2, e3, hU] with x h1 h2 h3 h4 h5
  exact { h with mem_U := h4, F_q := h5, pos := h1, cross := h2, jump := h3 }

/-- Arbitrarily near a shock point there are other points of the surface. -/
theorem RadShockPoint.exists_other (h : RadShockPoint g p u F U gb pb ub pa ua q) {A : Set (Pt 4)} (hA : A ∈ 𝓝 q) :
    ∃ x ∈ A, x ≠ q ∧ F x = 0 := by
  obtain ⟨F', h1, h2⟩ := exists_smooth_ext h.isOpen_U h.smooth_F h.mem_U
  obtain ⟨ρ, hρ, h3⟩ := Metric.mem_nhds_iff.1 (inter_mem hA h2)
  have h4 := infinite_level (m := 4) (by norm_num) h1 (q := q) (v := ub q) (h2.self_of_nhds.trans h.F_q)
    (by rw [h2.fderiv_eq]; exact h.cross) hρ
  obtain ⟨x, hx, hxq⟩ := (h4.sdiff (Set.finite_singleton q)).nonempty
  obtain ⟨k1, k2⟩ := h3 hx.2
  exact ⟨x, k1, hxq, (show F' x = F x from k2).symm.trans hx.1⟩

end points

/-- **Isolated points with an accumulation point.** `P` holds at `q` and `q∞`, and near `q∞` there are always further points with `P`.
Then there is a sequence `q₀ = q, q₁, …` in `P` whose balls with a quarter of the distance to `q∞` are disjoint. -/
theorem exists_sequence {P : Pt 4 → Prop} {q z : Pt 4} (hq : P q) (hqz : q ≠ z) (h : ∀ ε > 0, ∃ x, P x ∧ x ≠ z ∧ dist x z < ε) :
    ∃ s : ℕ → Pt 4, s 0 = q ∧ (∀ j, P (s j) ∧ s j ≠ z ∧ dist (s j) z ≤ dist q z) ∧
      (∀ i j, i ≠ j → ∀ x, dist x (s i) < dist (s i) z / 4 → ¬ dist x (s j) < dist (s j) z / 4) ∧
      ∀ ε > 0, ∃ J, ∀ j, J ≤ j → ∀ x, dist x (s j) < dist (s j) z / 4 → dist x z < ε := by
  have hstep : ∀ a : {x // P x ∧ x ≠ z}, ∃ b : {x // P x ∧ x ≠ z}, dist (b : Pt 4) z < dist (a : Pt 4) z / 4 := fun a => by
    obtain ⟨x, h1, h2, h3⟩ := h (dist (a : Pt 4) z / 4) (by have := dist_pos.2 a.2.2; positivity)
    exact ⟨⟨x, h1, h2⟩, h3⟩
  choose f hf using hstep
  obtain ⟨s, hs0, hsn⟩ : ∃ s : ℕ → {x // P x ∧ x ≠ z}, s 0 = ⟨q, hq, hqz⟩ ∧ ∀ n, s (n + 1) = f (s n) :=
    ⟨fun n => Nat.rec ⟨q, hq, hqz⟩ (fun _ a => f a) n, rfl, fun _ => rfl⟩
  have hs : ∀ n, dist (s (n + 1) : Pt 4) z < dist (s n : Pt 4) z / 4 := fun n => by rw [hsn]; exact hf (s n)
  have hpos : ∀ n, 0 < dist (s n : Pt 4) z := fun n => dist_pos.2 (s n).2.2
  have hanti : Antitone fun n => dist (s n : Pt 4) z := antitone_nat_of_succ_le fun n => by linarith [hs n, hpos n]
  have hlt : ∀ i j, i < j → dist (s j : Pt 4) z < dist (s i : Pt 4) z / 4 := fun i j hij =>
    (hanti (Nat.succ_le_of_lt hij)).trans_lt (hs i)
  have hgeo : ∀ n, dist (s n : Pt 4) z ≤ dist q z * (1 / 4) ^ n := fun n => by
    induction n with
    | zero => simp [hs0]
    | succ n ih => rw [pow_succ]; linarith [hs n]
  have hdis : ∀ i j, i < j → ∀ x : Pt 4, dist x (s i : Pt 4) < dist (s i : Pt 4) z / 4 → ¬ dist x (s j : Pt 4) < dist (s j : Pt 4) z / 4 :=
    fun i j hij x h1 h2 => by
    have k1 := dist_triangle (s i : Pt 4) x z
    have k2 := dist_triangle x (s j : Pt 4) z
    rw [dist_comm (s i : Pt 4) x] at k1
    linarith [hlt i j hij, hpos i, hpos j]
  refine ⟨fun n => s n, by simp only [hs0], fun j => ⟨(s j).2.1, (s j).2.2, by simpa [hs0] using hanti (Nat.zero_le j)⟩, fun i j hij x h1 h2 => ?_, fun ε hε => ?_⟩
  · rcases lt_or_gt_of_ne hij with h3 | h3
    · exact hdis i j h3 x h1 h2
    · exact hdis j i h3 x h2 h1
  · have h1 : Tendsto (fun n : ℕ => dist q z * (1 / 4) ^ n * 2) atTop (𝓝 (dist q z * 0 * 2)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).mul_const _
    rw [mul_zero, zero_mul] at h1
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
    refine ⟨J, fun j hj x hx => ?_⟩
    have k2 := dist_triangle x (s j : Pt 4) z
    linarith [hgeo j, hJ j hj, hpos j]

/-! ## 2. Independent changes in disjoint sets -/

/-- The function that is `f' j` in the sets `O_j`, `j ∈ A`, and `f` elsewhere. -/
def sel {α : Type*} (O : ℕ → Set (Pt 4)) (A : Set ℕ) (f' : ℕ → Pt 4 → α) (f : Pt 4 → α) (x : Pt 4) : α := by
  classical exact if h : ∃ j, j ∈ A ∧ x ∈ O j then f' h.choose x else f x

lemma sel_on {α : Type*} {O : ℕ → Set (Pt 4)} {A : Set ℕ} {f' : ℕ → Pt 4 → α} {f : Pt 4 → α} {x : Pt 4} {j : ℕ}
    (hd : ∀ i j, i ≠ j → Disjoint (O i) (O j)) (hj : j ∈ A) (hx : x ∈ O j) : sel O A f' f x = f' j x := by
  have h : ∃ j, j ∈ A ∧ x ∈ O j := ⟨j, hj, hx⟩
  have h1 : h.choose = j := by
    by_contra hne
    exact Set.disjoint_left.1 (hd _ _ hne) h.choose_spec.2 hx
  rw [sel, dite_eq_left h, h1]

lemma sel_off {α : Type*} {O : ℕ → Set (Pt 4)} {A : Set ℕ} {f' : ℕ → Pt 4 → α} {f : Pt 4 → α} {x : Pt 4}
    (hx : ∀ j ∈ A, x ∉ O j) : sel O A f' f x = f x := by
  rw [sel, dite_eq_right]
  rintro ⟨j, hj, h⟩
  exact hx j hj h

/-! ## 3. The theorem -/

/-- **A solution with independent bursts.** `(g', p', u')` is a radiation solution on `M \ Z`. In `O_j` it has the pressure `Y_j⁴ p`; it is
equal to `(g, p, u)` outside the `O_j` with `Y_j ≠ 1`; its metric is `η`-near to `g` in `C¹`. For every `j`, `t_j` is a time function
for it in `M'_j`, and the points of `O_j ∩ W_j` lie in the domain of dependence of the hypersurface `t_j = 0` of `M'_j`. In the `O_j` with
`Y_j ≠ 1` the metric is `C²`, the velocity is continuous and lies in the same time cone as `u`. -/
structure Burst (Λ : ℝ) (M Z : Set (Pt 4)) (M' O W : ℕ → Set (Pt 4)) (t : ℕ → Pt 4 → ℝ) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ)
    (u : Pt 4 → Vec4) (η : ℝ) (Y : ℕ → ℝ) (g' : Pt 4 → Mat4) (p' : Pt 4 → ℝ) (u' : Pt 4 → Vec4) : Prop where
  sol : RadSolution Λ (M \ Z) g' p' u'
  off : ∀ x, (∀ j, x ∈ O j → Y j = 1) → g' x = g x ∧ p' x = p x ∧ u' x = u x
  close : ∀ x ∈ M \ Z, C1Le std g g' x η
  pressure : ∀ j, ∀ x ∈ O j, p' x = Y j ^ 4 * p x
  time : ∀ j, TimeFun g' (M' j) (t j)
  domain : ∀ j, ∀ x ∈ O j ∩ W j, InDomain (M' j) g' (t j) x
  smooth : ∀ j, Y j ≠ 1 → ContDiffOn ℝ 2 g' (O j) ∧ ContinuousOn u' (O j)
  cone : ∀ j, Y j ≠ 1 → ∀ x ∈ O j, ip (g' x) (u' x) (u x) < 0

/-- **Independent bursts near `q`.** In every neighbourhood `N` of `q` there are a compact set `Q ⊆ M ∩ N`, a compact null set `Z ⊆ Q`
that does not contain `q`, points `q₀ = q, q₁, …` of the surface `F = 0`, and at each of them the place of a burst `O_j ⊆ M'_j ⊆ Q \ Z`,
the closures of the `M'_j` disjoint, and numbers `y_j < 1`, such that for every `η > 0` and every sequence `Y` with `y_j < Y_j ≤ 1` there
is a solution with the bursts `Y`; if `Y_j ≠ Y'_j`, the metrics of the two solutions are different near every point of `O_j`. -/
def Bursts (Λ : ℝ) (M : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) (F : Pt 4 → ℝ) (q : Pt 4) : Prop :=
  ∀ N ∈ 𝓝 q, ∃ (Q Z : Set (Pt 4)) (s : ℕ → Pt 4) (M' O W : ℕ → Set (Pt 4)) (t : ℕ → Pt 4 → ℝ) (y : ℕ → ℝ),
    IsCompact Q ∧ Q ⊆ M ∩ N ∧ IsCompact Z ∧ Z ⊆ Q ∧ volume Z = 0 ∧ q ∉ Z ∧ s 0 = q ∧
    (∀ j, F (s j) = 0 ∧ Site M Q g p F (s j) (M' j) (O j) (W j) (t j) ∧ Disjoint (M' j) Z ∧ 0 < y j ∧ y j < 1) ∧
    (∀ i j, i ≠ j → Disjoint (closure (M' i)) (closure (M' j))) ∧
    ∀ η > 0, ∃ (G : (ℕ → ℝ) → Pt 4 → Mat4) (P : (ℕ → ℝ) → Pt 4 → ℝ) (V : (ℕ → ℝ) → Pt 4 → Vec4),
      (∀ Y, (∀ j, y j < Y j ∧ Y j ≤ 1) → Burst Λ M Z M' O W t g p u η Y (G Y) (P Y) (V Y)) ∧
      ∀ Y Y', (∀ j, y j < Y j ∧ Y j ≤ 1) → (∀ j, y j < Y' j ∧ Y' j ≤ 1) → ∀ j, Y j ≠ Y' j → ∀ x ∈ O j, ¬ G Y =ᶠ[𝓝 x] G Y'

/-- **Main theorem, infinitely many independent bursts.** `(g, p, u)` is any solution of Einstein's equations with radiation and a
cosmological constant of any sign on the open set `M`, `q` any shock point of it. -/
theorem radShock_bursts {Λ : ℝ} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} {F : Pt 4 → ℝ}
    {U : Set (Pt 4)} {gb : Pt 4 → Mat4} {pb : Pt 4 → ℝ} {ub : Pt 4 → Vec4} {pa : Pt 4 → ℝ} {ua : Pt 4 → Vec4} {q : Pt 4}
    (hM : IsOpen M) (hS : RadSolution Λ M g p u) (hq : q ∈ M) (hs : RadShockPoint g p u F U gb pb ub pa ua q) :
    Bursts Λ M g p u F q := by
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
  have hsite : ∀ j, ∃ (M' O W : Set (Pt 4)) (t : Pt 4 → ℝ) (y₀ : ℝ), Site M (Q ∩ N' j) g p F (s j) M' O W t ∧ 0 < y₀ ∧ y₀ < 1 ∧
      ∀ y, y₀ < y → y < 1 → ∀ η > 0, ∃ g' p' u', Member Λ M M' O W t g p u η y g' p' u' := fun j => by
    have hj : s j ∈ Q := Metric.ball_subset_closedBall (hsQ j)
    refine radShock_indeterminism hM hS (hQMN hj).1 ((hRs hj).2 (hsP j).1) _ (inter_mem ?_ ?_)
    · exact mem_of_superset (Metric.isOpen_ball.mem_nhds (hsQ j)) Metric.ball_subset_closedBall
    · exact Metric.ball_mem_nhds _ (by have := dist_pos.2 (hsP j).2.1; positivity)
  choose M' O W t y hSite hy0 hy1 H using hsite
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
    hs0, fun j => ⟨(hsP j).1, hsite' j, hMZ j, hy0 j, hy1 j⟩, fun i j hij => (hN'd i j hij).mono (hMN i) (hMN j), fun η hη => ?_⟩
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
      K j (Y j) ⟨(hY j).1, lt_of_le_of_ne (hY j).2 hj⟩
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
  refine ⟨G, P, V, hB, fun Y Y' hY hY' j hj x hx he => hj ?_⟩
  have hsub : O j ⊆ M \ Z := fun w hw => ⟨(hSite j).sub_M ((hSite j).sub_O hw), fun h =>
    Set.disjoint_left.1 (hMZ j) ((hSite j).sub_O hw) h⟩
  obtain ⟨w, hw, e⟩ := pressure_of_metric (hB Y hY).sol (hB Y' hY').sol (hSite j).isOpen_O hsub hx he
  rw [(hB Y hY).pressure j w hw, (hB Y' hY').pressure j w hw] at e
  exact (pow_left_inj₀ ((hy0 j).trans (hY j).1).le ((hy0 j).trans (hY' j).1).le four_ne_zero).1
    (mul_right_cancel₀ ((hSite j).behind w hw).2.2.ne' e)

/-- **An example without hypotheses**: a radiation solution with `Λ = 0` with independent bursts near every point of the hypersurface
`x¹ = 0`. -/
theorem rad_example_bursts : ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4),
    IsOpen M ∧ RadSolution 0 M g p u ∧ ∀ x : Pt 4, x 1 = 0 → x ∈ M ∧ Bursts 0 M g p u (fun x => x 1) x := by
  obtain ⟨M, g, p, u, hM, hS, H⟩ := radExample
  refine ⟨M, g, p, u, hM, hS, fun x hx => ?_⟩
  obtain ⟨hxM, U, gb, pb, ub, pa, ua, h⟩ := H x hx
  exact ⟨hxM, radShock_bursts hM hS hxM h⟩

/-! ## 4. Sequences of zeros and ones -/

/-- The statement for sequences `A` of zeros and ones, for any notion `Sol` of a solution. In every neighbourhood `N` of `q` there are
disjoint nonempty open sets `O_0, O_1, …` behind the surface, contained in a compact `Q ⊆ M ∩ N`, a compact null set `Z ⊆ Q` that does not
meet them and does not contain `q`, and numbers `κ_j ∈ (0,1)`, such that for every `η > 0` there is for every `A` a solution on `M \ Z` that
is equal to the given one outside the `O_j` with `A_j = 1` and `η`-near to it in `C¹`; in the `O_j` with `A_j = 1` the metric is `C²`, the
velocity is continuous and in the same time cone as `u`, and the pressure is `P` with `P + B = κ_j (p + B)` (`B = 0` for radiation). For `A ≠ A'` there is an `O_j` in which the pressures are different at every point and
the metrics are different near every point. -/
def Bits (Sol : Set (Pt 4) → (Pt 4 → Mat4) → (Pt 4 → ℝ) → (Pt 4 → Vec4) → Prop) (B : ℝ) (M : Set (Pt 4)) (g : Pt 4 → Mat4)
    (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) (F : Pt 4 → ℝ) (q : Pt 4) : Prop :=
  ∀ N ∈ 𝓝 q, ∃ (O : ℕ → Set (Pt 4)) (Q Z : Set (Pt 4)) (κ : ℕ → ℝ), IsCompact Q ∧ Q ⊆ M ∩ N ∧ IsCompact Z ∧ Z ⊆ Q ∧
    volume Z = 0 ∧ q ∉ Z ∧ q ∈ closure (O 0) ∧
    (∀ j, IsOpen (O j) ∧ (O j).Nonempty ∧ O j ⊆ Q \ Z ∧ (∀ x ∈ O j, 0 < F x ∧ 0 < p x + B) ∧ 0 < κ j ∧ κ j < 1) ∧
    (∀ i j, i ≠ j → Disjoint (O i) (O j)) ∧
    ∀ η > 0, ∃ (G : (ℕ → Bool) → Pt 4 → Mat4) (P : (ℕ → Bool) → Pt 4 → ℝ) (V : (ℕ → Bool) → Pt 4 → Vec4),
      (∀ A, Sol (M \ Z) (G A) (P A) (V A) ∧
        (∀ x, (∀ j, A j = true → x ∉ O j) → G A x = g x ∧ P A x = p x ∧ V A x = u x) ∧ (∀ x ∈ M \ Z, C1Le std g (G A) x η) ∧
        ∀ j, A j = true → ContDiffOn ℝ 2 (G A) (O j) ∧ ContinuousOn (V A) (O j) ∧
          ∀ x ∈ O j, P A x + B = κ j * (p x + B) ∧ ip (G A x) (V A x) (u x) < 0) ∧
      ∀ A A', A ≠ A' → ∃ j, ∀ x ∈ O j, P A x ≠ P A' x ∧ ¬ G A =ᶠ[𝓝 x] G A'

/-- From sequences of numbers to sequences of zeros and ones. -/
theorem Bursts.bits {Λ : ℝ} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} {F : Pt 4 → ℝ} {q : Pt 4}
    (h : Bursts Λ M g p u F q) : Bits (RadSolution Λ) 0 M g p u F q := by
  intro N hN
  obtain ⟨Q, Z, s, M', O, W, t, y, h1, h2, h3, h4, h5, h6, h7, h8, h9, H⟩ := h N hN
  have hO : ∀ j, O j ⊆ closure (M' j) := fun j => (h8 j).2.1.sub_O.trans subset_closure
  have hy : ∀ j, y j < (1 + y j) / 2 ∧ (1 + y j) / 2 < 1 := fun j => by
    have := (h8 j).2.2.2.2; constructor <;> linarith
  have hy0 : ∀ j, 0 < (1 + y j) / 2 := fun j => (h8 j).2.2.2.1.trans (hy j).1
  refine ⟨O, Q, Z, fun j => ((1 + y j) / 2) ^ 4, h1, h2, h3, h4, h5, h6, ?_, fun j => ⟨(h8 j).2.1.isOpen_O,
    closure_nonempty_iff.1 ⟨_, (h8 j).2.1.closure_O⟩, fun x hx => ⟨((h8 j).2.1.sub (hO j hx)).2,
      fun hZ => Set.disjoint_left.1 (h8 j).2.2.1 ((h8 j).2.1.sub_O hx) hZ⟩, fun x hx => ?_, pow_pos (hy0 j) 4,
      pow_lt_one₀ (hy0 j).le (hy j).2 (by norm_num)⟩, fun i j hij => (h9 i j hij).mono (hO i) (hO j), fun η hη => ?_⟩
  · rw [← h7]; exact (h8 0).2.1.closure_O
  · rw [add_zero]; exact ⟨((h8 j).2.1.behind x hx).1, ((h8 j).2.1.behind x hx).2.2⟩
  obtain ⟨G, P, V, k1, k2⟩ := H η hη
  set Y : (ℕ → Bool) → ℕ → ℝ := fun A j => if A j = true then (1 + y j) / 2 else 1 with hY
  have hYt : ∀ A j, A j = true → Y A j = (1 + y j) / 2 := fun A j h => by simp only [hY, h, ite_true]
  have hYf : ∀ A j, ¬ A j = true → Y A j = 1 := fun A j h => by simp only [hY, h]; rfl
  have hYok : ∀ A j, y j < Y A j ∧ Y A j ≤ 1 := fun A j => by
    by_cases hA : A j = true
    · rw [hYt A j hA]; exact ⟨(hy j).1, (hy j).2.le⟩
    · rw [hYf A j hA]; exact ⟨(h8 j).2.2.2.2, le_rfl⟩
  refine ⟨fun A => G (Y A), fun A => P (Y A), fun A => V (Y A), fun A => ?_, fun A A' hAA => ?_⟩
  · have b := k1 (Y A) (hYok A)
    refine ⟨b.sol, fun x hx => b.off x fun j hj => hYf A j fun hA => hx j hA hj, b.close, fun j hA => ?_⟩
    have hj1 : Y A j ≠ 1 := by rw [hYt A j hA]; exact (hy j).2.ne
    refine ⟨(b.smooth j hj1).1, (b.smooth j hj1).2, fun x hx => ⟨?_, b.cone j hj1 x hx⟩⟩
    simp only [add_zero]
    rw [b.pressure j x hx, hYt A j hA]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hAA
    have hne : Y A j ≠ Y A' j := by
      cases e : A j with
      | true =>
        have e' : ¬ A' j = true := fun h => hj (e.trans h.symm)
        rw [hYt A j e, hYf A' j e']; exact (hy j).2.ne
      | false =>
        have e' : A' j = true := by rw [e] at hj; simpa using hj.symm
        rw [hYf A j (by rw [e]; simp), hYt A' j e']; exact (hy j).2.ne'
    refine ⟨j, fun x hx => ⟨fun hP => hne ?_, k2 _ _ (hYok A) (hYok A') j hne x hx⟩⟩
    have hP' : P (Y A) x = P (Y A') x := hP
    rw [(k1 _ (hYok A)).pressure j x hx, (k1 _ (hYok A')).pressure j x hx] at hP'
    have hpos := fun A => (h8 j).2.2.2.1.trans (hYok A j).1
    exact (pow_left_inj₀ (hpos A).le (hpos A').le four_ne_zero).1 (mul_right_cancel₀ ((h8 j).2.1.behind x hx).2.2.ne' hP')

/-- **Main theorem for sequences of zeros and ones** (compare Theorem 3.7 of paper 2; there no set `Z` has to be removed). -/
theorem radShock_bits {Λ : ℝ} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} {F : Pt 4 → ℝ}
    {U : Set (Pt 4)} {gb : Pt 4 → Mat4} {pb : Pt 4 → ℝ} {ub : Pt 4 → Vec4} {pa : Pt 4 → ℝ} {ua : Pt 4 → Vec4} {q : Pt 4}
    (hM : IsOpen M) (hS : RadSolution Λ M g p u) (hq : q ∈ M) (hs : RadShockPoint g p u F U gb pb ub pa ua q) :
    Bits (RadSolution Λ) 0 M g p u F q := (radShock_bursts hM hS hq hs).bits

end RadShock
end Flexibility
#print axioms Flexibility.RadShock.radShock_bursts
#print axioms Flexibility.RadShock.rad_example_bursts
#print axioms Flexibility.RadShock.radShock_bits
