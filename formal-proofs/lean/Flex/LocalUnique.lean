import Flex.Oriented
import Flex.LocalTree
import Flex.LocalVolume
import Flex.LocalRigid

/-!
# Theorem E, non-uniqueness

`nonuniqueness`: for every law, every strict subsolution `(g₀, J₀)` on an open `Ω ⊆ ℝ⁴` and every nonempty open `U ⊆ Ω`
there is a family of exact solutions as in Theorem A, indexed by the sequences `σ : ℕ → Bool` (a set with the
cardinality of the continuum, `card_index`), that coincide outside a compact subset `K` of `U`, and no two of them are
isometric by an isometry that is the identity outside a set `W ⊇ K` of finite volume. The invariant is the volume.

`theoremA2`: if `Ω` is connected and `Z ⊆ Ω` is relatively closed, `Z ≠ Ω`, there is such a family of solutions that
coincide on `Z`, and no `C²` isometry between two of them has at any point `p ∈ Z` the 1-jet of the identity,
`ψ(p) = p`, `Dψ(p) = 1`. So none is the identity on `Z`, if `Z` has an interior point (`theoremA2_id`).
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Loc

/-- The index set of the families has the cardinality of the continuum. -/
theorem card_index : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by simp

/-- **Theorem E, non-uniqueness.** Let `(g₀, J₀)` be a strict subsolution on the open set `Ω ⊆ ℝ⁴` for the law `L`,
`η` a positive continuous function on `Ω`, `U ⊆ Ω` nonempty and open. There are solutions `(g σ, u σ)`, `σ : ℕ → Bool`,
as in Theorem A, all for the same law and `η`-near the same `(g₀, J₀)`, for which `J₀` is timelike and the velocity lies
in the time cone of `J₀`, and a compact set `K ⊆ U`, such that

* all solutions coincide on `Ω \ K`, metric and velocity;
* for `σ ≠ σ'` and every measurable `W` with `K ⊆ W ⊆ Ω` and finite volume `∫_W √|det g₀| < ∞` the volumes of `W` in
  `g σ` and `g σ'` are finite and different, and no isometry of `(Ω, g σ)` onto `(Ω, g σ')` is the identity on
  `Ω \ W`. -/
theorem nonuniqueness (L : Law) {Ω U : Set (Pt 4)} {g₀ : Pt 4 → Mat4} {J₀ : Pt 4 → Vec4} {η : Pt 4 → ℝ}
    (hΩ : IsOpen Ω) (h : StrictSub std L Ω g₀ J₀) (hη : ContinuousOn η Ω) (hη0 : ∀ x ∈ Ω, 0 < η x) (hU : IsOpen U)
    (hUΩ : U ⊆ Ω) (hne : U.Nonempty) :
    ∃ (g : (ℕ → Bool) → Pt 4 → Mat4) (u : (ℕ → Bool) → Pt 4 → Vec4) (B : (ℕ → Bool) → Pt 4 → Mat4) (K : Set (Pt 4)),
      IsCompact K ∧ K ⊆ U ∧
      (∀ σ, Conclusion std L Ω g₀ J₀ η (g σ) (u σ) (B σ) ∧
        ∀ x ∈ Ω, ip (g σ x) (J₀ x) (J₀ x) < 0 ∧ ip (g σ x) (u σ x) (J₀ x) < 0) ∧
      (∀ σ σ', ∀ x ∈ Ω \ K, g σ x = g σ' x ∧ u σ x = u σ' x) ∧
      ∀ σ σ', σ ≠ σ' → ∀ W, MeasurableSet W → K ⊆ W → W ⊆ Ω → IntegrableOn (fun x => √|(g₀ x).det|) W →
        IntegrableOn (fun x => √|(g σ x).det|) W ∧ IntegrableOn (fun x => √|(g σ' x).det|) W ∧
        vol (g σ) W ≠ vol (g σ') W ∧ ¬∃ ψ, IsometryOn Ω (g σ) (g σ') ψ ∧ ∀ x ∈ Ω \ W, ψ x = x := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨φ, φ1, φ2, φ3, φ4, V, hV, hxV, φ5⟩ := exists_cutoff (isCompact_singleton (x := x₀)) hU
    (Set.singleton_subset_iff.2 hx₀)
  set K := tsupport φ with hK
  have hKΩ : K ⊆ Ω := φ4.trans hUΩ
  have hg₀c := h.smooth_g.continuousOn
  obtain ⟨r, hrc, hr⟩ := exists_dV_radius hg₀c (δ := fun x => dV (g₀ x)) (dV_cont.comp_continuousOn hg₀c)
    fun x hx => dV_pos (h.lorentz x hx)
  obtain ⟨η', hη'c, hη', hor⟩ := orientation_of_close std hΩ h hη hη0
  obtain ⟨g, u, B, hC, hcoin, hinj⟩ := tree_solutions std dirs_std L hΩ h (η := fun x => min (η' x) (r x))
    (hη'c.inf hrc) (fun x hx => lt_min (hη' x hx).1 (hr x hx).1) φ1 (fun x => (φ2 x).1)
    ⟨x₀, by rw [φ5 x₀ (hxV rfl)]; exact one_ne_zero⟩ φ3 hKΩ
  have hC' : ∀ σ, Conclusion std L Ω g₀ J₀ η' (g σ) (u σ) (B σ) := fun σ => (hC σ).mono fun x _ => min_le_left _ _
  refine ⟨g, u, B, K, φ3, φ4, fun σ => ⟨(hC' σ).mono fun x hx => (hη' x hx).2, fun x hx =>
    ⟨(hor _ _ _ (hC' σ) x hx).1, (hor _ _ _ (hC' σ) x hx).2.1⟩⟩, hcoin, fun σ σ' hσ W hW hKW hWΩ hfin => ?_⟩
  have hKm : MeasurableSet K := φ3.measurableSet
  have hgc : ∀ σ, ContinuousOn (fun x => dV (g σ x)) Ω := fun σ => dV_cont.comp_continuousOn (hC σ).metric_C2.continuousOn
  have hgK : ∀ σ, IntegrableOn (fun x => dV (g σ x)) K := fun σ => ((hgc σ).mono hKΩ).integrableOn_compact φ3
  have hgW : ∀ σ, IntegrableOn (fun x => dV (g σ x)) W := fun σ => by
    refine Integrable.mono' (hfin.const_mul 2) (((hgc σ).mono hWΩ).aestronglyMeasurable hW) ?_
    refine (ae_restrict_iff' hW).2 (Eventually.of_forall fun x hx => ?_)
    have h1 := (hr x (hWΩ hx)).2 (g σ x) fun a b => ((hC σ).close_g x (hWΩ hx) a b).trans (min_le_right _ _)
    have h2 := (abs_le.1 h1).2
    rw [Real.norm_eq_abs, abs_of_nonneg (dV_nonneg _)]
    calc dV (g σ x) ≤ 2 * dV (g₀ x) := by linarith
      _ = 2 * √|(g₀ x).det| := rfl
  have hsplit : ∀ σ, vol (g σ) W = vol (g σ) K + ∫ x in W \ K, dV (g σ x) := fun σ => by
    have h1 : W = K ∪ (W \ K) := (Set.union_sdiff_cancel hKW).symm
    calc vol (g σ) W = ∫ x in K ∪ (W \ K), dV (g σ x) := by rw [← h1]; rfl
      _ = _ := setIntegral_union Set.disjoint_sdiff_right (hW.diff hKm) (hgK σ) ((hgW σ).mono_set Set.sdiff_subset)
  have hrest : ∫ x in W \ K, dV (g σ x) = ∫ x in W \ K, dV (g σ' x) :=
    setIntegral_congr_fun (hW.diff hKm) fun x hx => by simp only [(hcoin σ σ' x ⟨hWΩ hx.1, hx.2⟩).1]
  have hvol : vol (g σ) W ≠ vol (g σ') W := fun heq => by
    rw [hsplit σ, hsplit σ', hrest] at heq
    exact hσ (hinj (add_right_cancel heq))
  exact ⟨hgW σ, hgW σ', hvol, not_isometric hΩ hW hWΩ hvol⟩

/-- **Theorem E for a ball: two solutions.** For every strict subsolution on `Ω ⊆ ℝ⁴` and every ball `B` of radius
`r > 0` whose closure lies in `Ω` there are two exact solutions as in Theorem A, for the same law, that coincide outside
`B` (metric and velocity); the volumes of `B` differ, and no isometry of `(Ω, g₁)` onto `(Ω, g₂)` is the identity outside
`B`. If moreover `Ω` has finite volume in `g₀`, there is no isometry of `(Ω, g₁)` onto `(Ω, g₂)` at all. (Balls for the
maximum norm of `ℝ⁴`.) -/
theorem nonuniqueness_ball (L : Law) {Ω : Set (Pt 4)} {g₀ : Pt 4 → Mat4} {J₀ : Pt 4 → Vec4} {η : Pt 4 → ℝ}
    (hΩ : IsOpen Ω) (h : StrictSub std L Ω g₀ J₀) (hη : ContinuousOn η Ω) (hη0 : ∀ x ∈ Ω, 0 < η x) {x₀ : Pt 4} {r : ℝ}
    (hr : 0 < r) (hB : Metric.closedBall x₀ r ⊆ Ω) :
    ∃ (g₁ g₂ : Pt 4 → Mat4) (u₁ u₂ : Pt 4 → Vec4) (B₁ B₂ : Pt 4 → Mat4),
      Conclusion std L Ω g₀ J₀ η g₁ u₁ B₁ ∧ Conclusion std L Ω g₀ J₀ η g₂ u₂ B₂ ∧
      (∀ x ∈ Ω \ Metric.ball x₀ r, g₁ x = g₂ x ∧ u₁ x = u₂ x) ∧
      vol g₁ (Metric.ball x₀ r) ≠ vol g₂ (Metric.ball x₀ r) ∧
      (¬∃ ψ, IsometryOn Ω g₁ g₂ ψ ∧ ∀ x ∈ Ω \ Metric.ball x₀ r, ψ x = x) ∧
      (IntegrableOn (fun x => √|(g₀ x).det|) Ω → ¬∃ ψ, IsometryOn Ω g₁ g₂ ψ) := by
  have hBΩ := Metric.ball_subset_closedBall.trans hB
  obtain ⟨g, u, B, K, -, hKU, h1, h2, h3⟩ := nonuniqueness L hΩ h hη hη0 Metric.isOpen_ball hBΩ
    ⟨x₀, Metric.mem_ball_self hr⟩
  have hint : IntegrableOn (fun x => √|(g₀ x).det|) (Metric.ball x₀ r) :=
    ((dV_cont.comp_continuousOn (h.smooth_g.continuousOn.mono hB)).integrableOn_compact
      (isCompact_closedBall x₀ r)).mono_set Metric.ball_subset_closedBall
  have hne : (fun _ : ℕ => false) ≠ fun _ => true := fun h' => Bool.false_ne_true (congrFun h' 0)
  obtain ⟨-, -, h4, h5⟩ := h3 _ _ hne _ measurableSet_ball hKU hBΩ hint
  refine ⟨_, _, _, _, _, _, (h1 _).1, (h1 _).1, fun x hx => h2 _ _ x ⟨hx.1, fun h' => hx.2 (hKU h')⟩, h4, h5,
    fun hfin => ?_⟩
  rintro ⟨ψ, hψ⟩
  exact (h3 _ _ hne Ω hΩ.measurableSet (hKU.trans hBΩ) subset_rfl hfin).2.2.2 ⟨ψ, hψ, fun x hx => absurd hx.1 hx.2⟩

/-! ## All isometries with the 1-jet of the identity at one point -/

/-- Let `g₁ = g₂` on the connected open set `Ω` outside a closed ball that has a neighbourhood in `Ω`. A `C²` isometry
of `(Ω, g₁)` onto `(Ω, g₂)` with `ψ(p) = p`, `Dψ(p) = 1` at one point `p` outside the ball is the identity outside the
ball. -/
theorem isometry_eq_id {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) {g₁ g₂ : Pt 4 → Mat4}
    (hg : ContDiffOn ℝ 2 g₁ Ω) (hL : ∀ x ∈ Ω, IsLorentzian (g₁ x)) {x₀ : Pt 4} {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r)
    (hB : Metric.ball x₀ r ⊆ Ω) (heq : ∀ x ∈ Ω \ Metric.closedBall x₀ s, g₁ x = g₂ x) {ψ : Pt 4 → Pt 4}
    (hψ : IsometryOn Ω g₁ g₂ ψ) (hψ2 : ContDiffOn ℝ 2 ψ Ω) {p : Pt 4} (hp : p ∈ Ω \ Metric.closedBall x₀ s)
    (hp0 : ψ p = p) (hp1 : fderiv ℝ ψ p = ContinuousLinearMap.id ℝ (Pt 4)) :
    ∀ x ∈ Ω \ Metric.closedBall x₀ s, ψ x = x := by
  have hO : IsOpen (Ω \ Metric.closedBall x₀ s) := hΩ.sdiff Metric.isClosed_closedBall
  have hOΩ : Ω \ Metric.closedBall x₀ s ⊆ Ω := Set.sdiff_subset
  have hsym : ∀ x ∈ Ω \ Metric.closedBall x₀ s, (g₁ x).IsSymm := fun x hx => (hL x hx.1).symm
  have hdet : ∀ x ∈ Ω \ Metric.closedBall x₀ s, (g₁ x).det ≠ 0 := fun x hx => (hL x hx.1).isUnit_det.ne_zero
  have hpull : ∀ x ∈ Ω \ Metric.closedBall x₀ s, ψ x ∈ Ω \ Metric.closedBall x₀ s →
      ∀ a b, ∑ c, ∑ d, g₁ (ψ x) c d * (dM ψ x c a * dM ψ x d b) = g₁ x a b := fun x hx hx' a b => by
    rw [heq _ hx', ← hψ.pull x hx.1 a b]
    rfl
  have h1 : dM ψ p = 1 := by
    ext c a
    show pd std a (fun y => ψ y c) p = (1 : Mat4) c a
    rw [pd_std_eq ((hψ2.contDiffAt (hΩ.mem_nhds hp.1)).differentiableAt (by norm_num)), hp1]
    exact congrFun (congrFun LinearMap.toMatrix'_id c) a
  have h2 := rigid_local hO (hg.mono hOΩ) hsym hdet (hψ2.mono hOΩ) hpull hp hp0 h1
  obtain ⟨Z, hZ1, hZ, hpZ⟩ := eventually_nhds_iff.1 h2
  exact rigid hO (isPreconnected_diff_closedBall hΩ hc hs hsr hB) (hg.mono hOΩ) hsym hdet (hψ2.mono hOΩ) hpull hZ
    ⟨p, hpZ, hp⟩ fun x hx => hZ1 x hx.1

/-- **The family for a ball.** `Ω ⊆ ℝ⁴` open and connected, `(g₀, J₀)` a strict subsolution on `Ω`, `0 < s < r`,
`|x - x₀| < r` contained in `Ω`. There are solutions `(g σ, u σ)`, `σ : ℕ → Bool`, as in Theorem A that coincide outside
a compact subset `K` of the ball `|x - x₀| < s`; the velocities lie in the time cone of `J₀`. For `σ ≠ σ'` the metrics differ at a point of `K`, the volumes of `K`
differ, no `C²` isometry of `(Ω, g σ)` onto `(Ω, g σ')` has the 1-jet of the identity at a point of `Ω` with
`|p - x₀| > s`, and if `Ω` has finite volume in `g₀` there is no isometry at all. -/
theorem family_ball (L : Law) {Ω : Set (Pt 4)} {g₀ : Pt 4 → Mat4} {J₀ : Pt 4 → Vec4} {η : Pt 4 → ℝ}
    (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (h : StrictSub std L Ω g₀ J₀) (hη : ContinuousOn η Ω)
    (hη0 : ∀ x ∈ Ω, 0 < η x) {x₀ : Pt 4} {s r : ℝ} (hs : 0 < s) (hsr : s < r) (hB : Metric.ball x₀ r ⊆ Ω) :
    ∃ (g : (ℕ → Bool) → Pt 4 → Mat4) (u : (ℕ → Bool) → Pt 4 → Vec4) (B : (ℕ → Bool) → Pt 4 → Mat4) (K : Set (Pt 4)),
      IsCompact K ∧ K ⊆ Metric.ball x₀ s ∧
      (∀ σ, Conclusion std L Ω g₀ J₀ η (g σ) (u σ) (B σ) ∧
        ∀ x ∈ Ω, ip (g σ x) (J₀ x) (J₀ x) < 0 ∧ ip (g σ x) (u σ x) (J₀ x) < 0) ∧
      (∀ σ σ', ∀ x ∈ Ω \ K, g σ x = g σ' x ∧ u σ x = u σ' x) ∧
      ∀ σ σ', σ ≠ σ' → (∃ x ∈ K, g σ x ≠ g σ' x) ∧ vol (g σ) K ≠ vol (g σ') K ∧
        (¬∃ ψ, IsometryOn Ω (g σ) (g σ') ψ ∧ ContDiffOn ℝ 2 ψ Ω ∧ ∃ p ∈ Ω \ Metric.closedBall x₀ s,
          ψ p = p ∧ fderiv ℝ ψ p = ContinuousLinearMap.id ℝ (Pt 4)) ∧
        (IntegrableOn (fun x => √|(g₀ x).det|) Ω → ¬∃ ψ, IsometryOn Ω (g σ) (g σ') ψ) := by
  have hsB : Metric.closedBall x₀ s ⊆ Ω := (Metric.closedBall_subset_ball hsr).trans hB
  obtain ⟨g, u, B, K, hK, hKs, h1, h2, h3⟩ := nonuniqueness L hΩ h hη hη0 Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans hsB) ⟨x₀, Metric.mem_ball_self hs⟩
  have hKB : K ⊆ Metric.closedBall x₀ s := hKs.trans Metric.ball_subset_closedBall
  have hKΩ : K ⊆ Ω := hKB.trans hsB
  have hint : ∀ {S : Set (Pt 4)}, IsCompact S → S ⊆ Ω → IntegrableOn (fun x => √|(g₀ x).det|) S := fun hS hSΩ =>
    (dV_cont.comp_continuousOn (h.smooth_g.continuousOn.mono hSΩ)).integrableOn_compact hS
  refine ⟨g, u, B, K, hK, hKs, h1, h2, fun σ σ' hσ => ?_⟩
  have hvK := (h3 σ σ' hσ K hK.measurableSet subset_rfl hKΩ (hint hK hKΩ)).2.2.1
  refine ⟨?_, hvK, ?_, fun hfin => ?_⟩
  · by_contra hcon
    push Not at hcon
    exact hvK (setIntegral_congr_fun hK.measurableSet fun x hx => by simp only [hcon x hx])
  · rintro ⟨ψ, hψ, hψ2, p, hp, hp0, hp1⟩
    have hid := isometry_eq_id hΩ hc (h1 σ).1.metric_C2 (h1 σ).1.lorentz hs.le hsr hB
      (fun x hx => (h2 σ σ' x ⟨hx.1, fun h' => hx.2 (hKB h')⟩).1) hψ hψ2 hp hp0 hp1
    exact (h3 σ σ' hσ _ measurableSet_closedBall hKB hsB (hint (isCompact_closedBall x₀ s) hsB)).2.2.2 ⟨ψ, hψ, hid⟩
  · rintro ⟨ψ, hψ⟩
    exact (h3 σ σ' hσ Ω hΩ.measurableSet hKΩ subset_rfl hfin).2.2.2 ⟨ψ, hψ, fun x hx => absurd hx.1 hx.2⟩

/-- **Theorem E.** Let `Ω ⊆ ℝ⁴` be open and connected, `(g₀, J₀)` a strict subsolution on `Ω`, `η` a positive continuous
function on `Ω`, and `Z` a set such that `Ω \ Z` is open and not empty. There is a family of solutions `(g σ, u σ)` as in
Theorem A, with the velocity in the time cone of `J₀`, indexed by `σ : ℕ → Bool`, that all coincide on `Z ∩ Ω`, metric and
velocity; for `σ ≠ σ'` the metrics differ at a point of `Ω \ Z`, and no `C²` isometry of `(Ω, g σ)` onto `(Ω, g σ')` has the 1-jet of the identity, `ψ(p) = p` and `Dψ(p) = 1`, at any point `p ∈ Z ∩ Ω`. -/
theorem theoremA2 (L : Law) {Ω Z : Set (Pt 4)} {g₀ : Pt 4 → Mat4} {J₀ : Pt 4 → Vec4} {η : Pt 4 → ℝ}
    (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (h : StrictSub std L Ω g₀ J₀) (hη : ContinuousOn η Ω)
    (hη0 : ∀ x ∈ Ω, 0 < η x) (hZ : IsOpen (Ω \ Z)) (hne : (Ω \ Z).Nonempty) :
    ∃ (g : (ℕ → Bool) → Pt 4 → Mat4) (u : (ℕ → Bool) → Pt 4 → Vec4) (B : (ℕ → Bool) → Pt 4 → Mat4),
      (∀ σ, Conclusion std L Ω g₀ J₀ η (g σ) (u σ) (B σ) ∧ ∀ x ∈ Ω, ip (g σ x) (J₀ x) (J₀ x) < 0 ∧ ip (g σ x) (u σ x) (J₀ x) < 0) ∧
      (∀ σ σ', ∀ x ∈ Z ∩ Ω, g σ x = g σ' x ∧ u σ x = u σ' x) ∧
      ∀ σ σ', σ ≠ σ' → (∃ x ∈ Ω \ Z, g σ x ≠ g σ' x) ∧ ¬∃ ψ, IsometryOn Ω (g σ) (g σ') ψ ∧ ContDiffOn ℝ 2 ψ Ω ∧
        ∃ p ∈ Z ∩ Ω, ψ p = p ∧ fderiv ℝ ψ p = ContinuousLinearMap.id ℝ (Pt 4) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 hZ x₀ hx₀
  have hsub : Metric.closedBall x₀ (r / 2) ⊆ Ω \ Z := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrB
  obtain ⟨g, u, B, K, -, hK, h1, h2, h3⟩ := family_ball L hΩ hc h hη hη0 (half_pos hr) (half_lt_self hr)
    (hrB.trans Set.sdiff_subset)
  have hKZ : K ⊆ Ω \ Z := (hK.trans Metric.ball_subset_closedBall).trans hsub
  refine ⟨g, u, B, h1, fun σ σ' x hx => h2 σ σ' x ⟨hx.2, fun h' => (hKZ h').2 hx.1⟩, fun σ σ' hσ => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, hne⟩ := (h3 σ σ' hσ).1
    exact ⟨x, hKZ hx, hne⟩
  · rintro ⟨ψ, a1, a2, p, hp, a3⟩
    exact (h3 σ σ' hσ).2.2.1 ⟨ψ, a1, a2, p, ⟨hp.2, fun h' => (hsub h').2 hp.1⟩, a3⟩

/-- **Theorem E, as in the paper.** If also `Z` has an interior point in `Ω`: no two solutions of the family are related
by a `C²` isometry of `Ω` that is the identity on `Z`. -/
theorem theoremA2_id (L : Law) {Ω Z : Set (Pt 4)} {g₀ : Pt 4 → Mat4} {J₀ : Pt 4 → Vec4} {η : Pt 4 → ℝ}
    (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (h : StrictSub std L Ω g₀ J₀) (hη : ContinuousOn η Ω)
    (hη0 : ∀ x ∈ Ω, 0 < η x) (hZ : IsOpen (Ω \ Z)) (hne : (Ω \ Z).Nonempty) (hZi : (interior Z ∩ Ω).Nonempty) :
    ∃ (g : (ℕ → Bool) → Pt 4 → Mat4) (u : (ℕ → Bool) → Pt 4 → Vec4) (B : (ℕ → Bool) → Pt 4 → Mat4),
      (∀ σ, Conclusion std L Ω g₀ J₀ η (g σ) (u σ) (B σ)) ∧
      (∀ σ σ', ∀ x ∈ Z ∩ Ω, g σ x = g σ' x ∧ u σ x = u σ' x) ∧
      ∀ σ σ', σ ≠ σ' → (∃ x ∈ Ω \ Z, g σ x ≠ g σ' x) ∧
        ¬∃ ψ, IsometryOn Ω (g σ) (g σ') ψ ∧ ContDiffOn ℝ 2 ψ Ω ∧ ∀ x ∈ Z ∩ Ω, ψ x = x := by
  obtain ⟨g, u, B, h1, h2, h3⟩ := theoremA2 L hΩ hc h hη hη0 hZ hne
  refine ⟨g, u, B, fun σ => (h1 σ).1, h2, fun σ σ' hσ => ⟨(h3 σ σ' hσ).1, ?_⟩⟩
  rintro ⟨ψ, a1, a2, a3⟩
  obtain ⟨p, hp, hpΩ⟩ := hZi
  refine (h3 σ σ' hσ).2 ⟨ψ, a1, a2, p, ⟨interior_subset hp, hpΩ⟩, a3 p ⟨interior_subset hp, hpΩ⟩, ?_⟩
  have h4 : ψ =ᶠ[𝓝 p] id := by
    filter_upwards [(isOpen_interior.inter hΩ).mem_nhds ⟨hp, hpΩ⟩] with x hx using a3 x ⟨interior_subset hx.1, hx.2⟩
  rw [h4.fderiv_eq, fderiv_id]

/-- **Theorem E, the same past.** `Z = {x⁰ ≤ T}`: if the connected open set `Ω` contains a point with `x⁰ > T`, there is
a family of solutions as in Theorem A, indexed by `σ : ℕ → Bool`, that coincide at all points of `Ω` with `x⁰ ≤ T`; for
`σ ≠ σ'` the metrics differ at a point with `x⁰ > T`, and no `C²` isometry of `(Ω, g σ)` onto `(Ω, g σ')` has the 1-jet of
the identity at a point with `x⁰ ≤ T`. (Here `x⁰`
is only a coordinate. For the case that it is a time coordinate see `loss_of_determinism`.) -/
theorem same_past (L : Law) {Ω : Set (Pt 4)} {g₀ : Pt 4 → Mat4} {J₀ : Pt 4 → Vec4} {η : Pt 4 → ℝ}
    (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (h : StrictSub std L Ω g₀ J₀) (hη : ContinuousOn η Ω)
    (hη0 : ∀ x ∈ Ω, 0 < η x) {T : ℝ} (hT : ∃ x ∈ Ω, T < x 0) :
    ∃ (g : (ℕ → Bool) → Pt 4 → Mat4) (u : (ℕ → Bool) → Pt 4 → Vec4) (B : (ℕ → Bool) → Pt 4 → Mat4),
      (∀ σ, Conclusion std L Ω g₀ J₀ η (g σ) (u σ) (B σ)) ∧
      (∀ σ σ', ∀ x ∈ Ω, x 0 ≤ T → g σ x = g σ' x ∧ u σ x = u σ' x) ∧
      ∀ σ σ', σ ≠ σ' → (∃ x ∈ Ω, T < x 0 ∧ g σ x ≠ g σ' x) ∧ ¬∃ ψ, IsometryOn Ω (g σ) (g σ') ψ ∧ ContDiffOn ℝ 2 ψ Ω ∧
        ∃ p ∈ Ω, p 0 ≤ T ∧ ψ p = p ∧ fderiv ℝ ψ p = ContinuousLinearMap.id ℝ (Pt 4) := by
  obtain ⟨x, hx, hxT⟩ := hT
  obtain ⟨g, u, B, h1, h2, h3⟩ := theoremA2 L (Z := {x | x 0 ≤ T}) hΩ hc h hη hη0
    (hΩ.sdiff (isClosed_le (continuous_apply 0) continuous_const)) ⟨x, hx, not_le.2 hxT⟩
  refine ⟨g, u, B, fun σ => (h1 σ).1, fun σ σ' x hx hxT => h2 σ σ' x ⟨hxT, hx⟩, fun σ σ' hσ => ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy, hne⟩ := (h3 σ σ' hσ).1
    exact ⟨y, hy.1, not_le.1 hy.2, hne⟩
  rintro ⟨ψ, a1, a2, p, hp, hpT, a3⟩
  exact (h3 σ σ' hσ).2 ⟨ψ, a1, a2, p, ⟨hpT, hp⟩, a3⟩

end Loc
end Flexibility
