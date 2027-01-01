import Flex.RadShockDomain
import Flex.RadShockExtend
import Flex.ExactSanity

/-!
# Radiation does not determine its future behind a shock (one point)

* `tip O M'`: the upper end of a burst, a small set that has to be removed from `M`.
* `Site`: the geometric data of a burst; `Member`: a new solution, on `M \ tip O M'`; `Indeterminism`: the statement for one point `q`.
* `radShock_indeterminism`: it holds at every shock point of every radiation solution.
* `Member.ne`, `Member.ne_old`: solutions with different `y` have different metrics near every point of `O`.
* `rad_example_indeterminism`: an example without hypotheses.
* `InDomain.extend`: the domain of dependence in `M'` is one in every larger set.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
open Exact Shock Loc

/-- **The upper end of the set `O`**: the points of the closure of `O` that are not in `M'`. -/
def tip (O M' : Set (Pt 4)) : Set (Pt 4) := closure O \ M'

/-- **The place of a burst.** `M'` is an open neighbourhood of `q`, relatively compact in `M ∩ N`, with the time function `t`, `t(q) = 0`.
`O ⊆ M'` is open, behind the surface (`F > 0`), later than `t = 0`, with `p > 0` and `q` in its closure. The points of `O` in the
neighbourhood `W` of `q` lie in the domain of dependence of the hypersurface `t = 0` of `M'`. The upper end of `O` is a null set. -/
structure Site (M N : Set (Pt 4)) (g : Pt 4 → Mat4) (p F : Pt 4 → ℝ) (q : Pt 4) (M' O W : Set (Pt 4)) (t : Pt 4 → ℝ) : Prop where
  isOpen_M' : IsOpen M'
  mem : q ∈ M'
  compact : IsCompact (closure M')
  sub : closure M' ⊆ M ∩ N
  time : TimeFun g M' t
  time_q : t q = 0
  isOpen_O : IsOpen O
  sub_O : O ⊆ M'
  closure_O : q ∈ closure O
  behind : ∀ x ∈ O, 0 < F x ∧ 0 < t x ∧ 0 < p x
  nhds_W : W ∈ 𝓝 q
  domain : ∀ x ∈ O ∩ W, InDomain M' g t x
  null_tip : volume (tip O M') = 0

/-- **One of the new solutions**, with the parameter `y`. `(g', p', u')` is a radiation solution on `M` without the null set
`tip O M'`; it is equal to `(g, p, u)` outside `O`, in particular in the past `t ≤ 0` of `M'`; its metric is `η`-near to `g` in `C¹`;
`t` is a time function in `M'` for it as well, and the points of `O ∩ W` lie in the domain of dependence of `t = 0` also for `g'`; in
`O` the pressure is `y⁴ p`, the metric is `C²`, the velocity is continuous and lies in the same time cone as `u`. -/
structure Member (Λ : ℝ) (M M' O W : Set (Pt 4)) (t : Pt 4 → ℝ) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) (η y : ℝ)
    (g' : Pt 4 → Mat4) (p' : Pt 4 → ℝ) (u' : Pt 4 → Vec4) : Prop where
  sol : RadSolution Λ (M \ tip O M') g' p' u'
  off : ∀ x, x ∉ O → g' x = g x ∧ p' x = p x ∧ u' x = u x
  close : ∀ x ∈ M \ tip O M', C1Le std g g' x η
  time : TimeFun g' M' t
  domain : ∀ x ∈ O ∩ W, InDomain M' g' t x
  pressure : ∀ x ∈ O, p' x = y ^ 4 * p x
  smooth : ContDiffOn ℝ 2 g' O ∧ ContinuousOn u' O
  cone : ∀ x ∈ O, ip (g' x) (u' x) (u x) < 0

/-- **Determinism fails at `q`.** In every neighbourhood `N` of `q` there is a place of a burst, and there is a number `y₀ < 1`, such
that for every `y ∈ (y₀, 1)` and every `η > 0` there is a new solution with these parameters. All of them have the same past. -/
def Indeterminism (Λ : ℝ) (M : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) (F : Pt 4 → ℝ) (q : Pt 4) : Prop :=
  ∀ N ∈ 𝓝 q, ∃ (M' O W : Set (Pt 4)) (t : Pt 4 → ℝ) (y₀ : ℝ), Site M N g p F q M' O W t ∧ 0 < y₀ ∧ y₀ < 1 ∧
    ∀ y, y₀ < y → y < 1 → ∀ η > 0, ∃ g' p' u', Member Λ M M' O W t g p u η y g' p' u'

/-- **The metric of a radiation solution determines the pressure**: if two solutions have the same metric near `x`, then arbitrarily
near `x` there are points with the same pressure. -/
theorem pressure_of_metric {Λ : ℝ} {M V : Set (Pt 4)} {g g' : Pt 4 → Mat4} {p p' : Pt 4 → ℝ} {u u' : Pt 4 → Vec4}
    (h : RadSolution Λ M g p u) (h' : RadSolution Λ M g' p' u') (hV : IsOpen V) (hVM : V ⊆ M) {x : Pt 4} (hx : x ∈ V)
    (he : g =ᶠ[𝓝 x] g') : ∃ z ∈ V, p z = p' z := by
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 (he.and (hV.mem_nhds hx))
  have h1 : 0 < volume W := hWo.measure_pos volume ⟨x, hxW⟩
  obtain ⟨z, hz, e1, e2⟩ : ∃ z ∈ W, (z ∈ M → ∀ a b, einstein std g z a b
      = 8 * Real.pi * (4 * p z * (u z a * u z b) + p z * (g z)⁻¹ a b) - Λ * (g z)⁻¹ a b) ∧ (z ∈ M → ∀ a b, einstein std g' z a b
      = 8 * Real.pi * (4 * p' z * (u' z a * u' z b) + p' z * (g' z)⁻¹ a b) - Λ * (g' z)⁻¹ a b) := by
    by_contra hcon
    push Not at hcon
    refine h1.ne' (measure_mono_null (fun z hz => ?_) (h.einstein_eq.and h'.einstein_eq))
    rintro ⟨k1, k2⟩
    obtain ⟨-, a, b, k3⟩ := hcon z hz k1
    exact k3 (k2 (hVM (hW z hz).2) a b)
  have hzV := (hW z hz).2
  have hzM := hVM hzV
  have h2 : g =ᶠ[𝓝 z] g' := by filter_upwards [hWo.mem_nhds hz] with y hy using (hW y hy).1
  have h3 : einstein std g z = einstein std g' z := by
    have h4 := Audit2.energy_congr' std h2
    simp only [energy] at h4
    exact smul_right_injective _ (inv_ne_zero (by positivity : (8 * Real.pi) ≠ 0)) h4
  have h5 := h2.self_of_nhds
  have hpi : (0:ℝ) < 8 * Real.pi := by positivity
  refine ⟨z, hzV, (fluid_unique (w := 4 * p z) (w' := 4 * p' z) (u := u z) (u' := u' z) (h.lorentz z hzM) (h.unit z hzM)
    (by rw [h5]; exact h'.unit z hzM) ?_).1⟩
  ext a b
  have h6 := e1 hzM a b
  rw [h3, e2 hzM a b, ← h5] at h6
  simp only [Matrix.add_apply, Matrix.smul_apply, dyad_apply, smul_eq_mul]
  have h7 : 8 * Real.pi * (4 * p z * (u z a * u z b) + p z * (g z)⁻¹ a b)
      = 8 * Real.pi * (4 * p' z * (u' z a * u' z b) + p' z * (g z)⁻¹ a b) := by linarith
  exact mul_left_cancel₀ hpi.ne' h7

section
variable {Λ : ℝ} {M N M' O W : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} {F t : Pt 4 → ℝ} {q : Pt 4}

lemma Site.sub_M (h : Site M N g p F q M' O W t) : M' ⊆ M := fun _ hx => (h.sub (subset_closure hx)).1

lemma Site.O_sub (h : Site M N g p F q M' O W t) : O ⊆ M \ tip O M' := fun _ hx => ⟨h.sub_M (h.sub_O hx), fun h1 => h1.2 (h.sub_O hx)⟩

/-- **The new solutions are different**: for `y ≠ z` the metrics are different near every point of `O`. -/
theorem Member.ne (h : Site M N g p F q M' O W t) {η η' y z : ℝ} (hy : 0 < y) (hz : 0 < z) (hyz : y ≠ z) {g₁ g₂ : Pt 4 → Mat4}
    {p₁ p₂ : Pt 4 → ℝ} {u₁ u₂ : Pt 4 → Vec4} (h1 : Member Λ M M' O W t g p u η y g₁ p₁ u₁)
    (h2 : Member Λ M M' O W t g p u η' z g₂ p₂ u₂) : ∀ x ∈ O, ¬ g₁ =ᶠ[𝓝 x] g₂ := fun x hx he => hyz (by
  obtain ⟨w, hw, e⟩ := pressure_of_metric h1.sol h2.sol h.isOpen_O h.O_sub hx he
  rw [h1.pressure w hw, h2.pressure w hw] at e
  exact (pow_left_inj₀ hy.le hz.le four_ne_zero).1 (mul_right_cancel₀ (h.behind w hw).2.2.ne' e))

/-- They are different from the given one. -/
theorem Member.ne_old (hS : RadSolution Λ M g p u) (h : Site M N g p F q M' O W t) {η y : ℝ} (hy : 0 < y) (hy1 : y < 1)
    {g₁ : Pt 4 → Mat4} {p₁ : Pt 4 → ℝ} {u₁ : Pt 4 → Vec4} (h1 : Member Λ M M' O W t g p u η y g₁ p₁ u₁) :
    ∀ x ∈ O, ¬ g₁ =ᶠ[𝓝 x] g := fun x hx he => by
  obtain ⟨w, hw, e⟩ := pressure_of_metric h1.sol (hS.mono Set.sdiff_subset) h.isOpen_O h.O_sub hx he
  rw [h1.pressure w hw] at e
  exact absurd e (mul_lt_of_lt_one_left (h.behind w hw).2.2 (pow_lt_one₀ hy.le hy1 (by norm_num))).ne

/-- **From `Loss` to the final form.** -/
theorem Loss.indeterminism (hM : IsOpen M) (hS : RadSolution Λ M g p u) (h : Loss Λ M g p u F q) : Indeterminism Λ M g p u F q := by
  intro N hN
  obtain ⟨M₁, O₁, t, y₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, hy0, hy1, H⟩ := h N hN
  have hM₁ : M₁ ⊆ M := fun x hx => (h3 hx).1
  have hS₁ := hS.mono hM₁
  have hgc := (hS₁.contDiffOn h1).continuousOn
  obtain ⟨ρ, hρ, C, hC, δ, hδ, hball, hcone⟩ := exists_cones h1 h2 hgc (hS₁.lorentz q h2) h7
  have hρ2 := half_pos hρ
  set M' := Metric.ball q (ρ / 2) with hM'
  have hMb : M' ⊆ Metric.ball q ρ := Metric.ball_subset_ball (half_le_self hρ.le)
  have hM1 : M' ⊆ M₁ := hMb.trans hball
  have hqM' : q ∈ M' := Metric.mem_ball_self hρ2
  have hM'o : IsOpen M' := Metric.isOpen_ball
  have ht1 : ContDiffOn ℝ 1 t M' := (h7.1.of_le (by simp)).mono hM1
  have hcl : closure M' ⊆ Metric.closedBall q (ρ / 2) := Metric.closure_ball_subset_closedBall
  set O := O₁ ∩ M' with hO
  have hOo : IsOpen O := h4.inter hM'o
  set W := M' ∩ (fun x => dist x q + C * t x) ⁻¹' Set.Iio (ρ / 2) with hW
  have hcV : ContinuousOn (fun x => dist x q + C * t x) M' :=
    (continuous_id.dist continuous_const).continuousOn.add (continuousOn_const.mul ht1.continuousOn)
  have hWo : IsOpen W := hcV.isOpen_inter_preimage hM'o isOpen_Iio
  have hqW : q ∈ W := ⟨hqM', by show dist q q + C * t q < ρ / 2; rw [dist_self, h8]; simpa using hρ⟩
  have hdom : ∀ g' : Pt 4 → Mat4, (∀ y ∈ M', ∀ v : Vec4, ip (g' y) v v ≤ 0 → ‖v‖ ≤ C * |fderiv ℝ t y v|) →
      ∀ x ∈ O ∩ W, InDomain M' g' t x := fun g' hg' x hx =>
    mem_domain hM'o ht1 subset_rfl hC.le hg' (h9 x hx.1.1).2.1 hx.2.2
  have hsite : Site M N g p F q M' O W t := {
    isOpen_M' := hM'o
    mem := hqM'
    compact := (isCompact_closedBall q (ρ / 2)).of_isClosed_subset isClosed_closure hcl
    sub := fun x hx => h3 (hball (Metric.closedBall_subset_ball (half_lt_self hρ) (hcl hx)))
    time := ⟨h7.1.mono hM1, fun x hx => h7.2 x (hM1 hx)⟩
    time_q := h8
    isOpen_O := hOo
    sub_O := Set.inter_subset_right
    closure_O := by
      rw [mem_closure_iff_nhds] at h6 ⊢
      intro A hA
      obtain ⟨z, hz, hzO⟩ := h6 _ (inter_mem hA (hM'o.mem_nhds hqM'))
      exact ⟨z, hz.1, hzO, hz.2⟩
    behind := fun x hx => ⟨(h9 x hx.1).1, (h9 x hx.1).2.1, (h9 x hx.1).2.2.1⟩
    nhds_W := hWo.mem_nhds hqW
    domain := hdom g fun y hy => (hcone y (hMb hy) (g y) fun a b => by
      rw [sub_self, Matrix.zero_apply, abs_zero]; exact hδ.le).2
    null_tip := by
      refine measure_mono_null (t := Metric.sphere q (ρ / 2)) (fun x hx => ?_) (Measure.addHaar_sphere_of_ne_zero _ _ hρ2.ne')
      have k1 := hcl (closure_mono Set.inter_subset_right hx.1)
      have k2 := hx.2
      rw [Metric.mem_closedBall] at k1
      rw [hM', Metric.mem_ball, not_lt] at k2
      exact Metric.mem_sphere.2 (le_antisymm k1 k2) }
  refine ⟨M', O, W, t, y₀, hsite, hy0, hy1, fun y hy hy' η hη => ?_⟩
  obtain ⟨g₁, p₁, u₁, K⟩ := H y hy hy' (min η δ) (lt_min hη hδ)
  set G := mix M' g₁ g with hG
  have hon : ∀ x ∈ M', G x = g₁ x ∧ mix M' p₁ p x = p₁ x ∧ mix M' u₁ u x = u₁ x := fun x hx => ⟨mix_on hx, mix_on hx, mix_on hx⟩
  have hoff : ∀ x, x ∉ O → G x = g x ∧ mix M' p₁ p x = p x ∧ mix M' u₁ u x = u x := fun x hx => by
    by_cases hxM : x ∈ M'
    · obtain ⟨e1, e2, e3⟩ := hon x hxM
      obtain ⟨k1, k2, k3⟩ := K.off x fun h => hx ⟨h, hxM⟩
      exact ⟨e1.trans k1, e2.trans k2, e3.trans k3⟩
    · exact ⟨mix_off hxM, mix_off hxM, mix_off hxM⟩
  have hsol' : RadSolution Λ M' G (mix M' p₁ p) (mix M' u₁ u) := (K.sol.mono hM1).congr hM'o hon
  have hc : ∀ x ∈ M', C1Le std g G x (min η δ) := fun x hx =>
    c1Le_congr (K.close x (hM1 hx)) EventuallyEq.rfl (mix_nhds hM'o hx)
  have hc' : ∀ x ∈ M', MLe (G x - g x) δ := fun x hx a b => ((hc x hx).1 a b).trans (min_le_right _ _)
  exact ⟨G, mix M' p₁ p, mix M' u₁ u, {
    sol := RadSolution.extend hM hM'o hS hsol' hoff
    off := hoff
    close := fun x hx => by
      by_cases hxM : x ∈ M'
      · exact ⟨fun a b => ((hc x hxM).1 a b).trans (min_le_left _ _), fun c a b => ((hc x hxM).2 c a b).trans (min_le_left _ _)⟩
      · have hxO : x ∈ (closure O)ᶜ := fun h => hx.2 ⟨h, hxM⟩
        have k0 : C1Le std g g x η := ⟨fun a b => by rw [sub_self, Matrix.zero_apply, abs_zero]; exact hη.le,
          fun c a b => by rw [sub_self, abs_zero]; exact hη.le⟩
        refine c1Le_congr k0 EventuallyEq.rfl ?_
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxO] with z hz using (hoff z fun h => hz (subset_closure h)).1
    time := ⟨h7.1.mono hM1, fun x hx => (hcone x (hMb hx) _ (hc' x hx)).1⟩
    domain := hdom _ fun x hx => (hcone x (hMb hx) _ (hc' x hx)).2
    pressure := fun x hx => (hon x hx.2).2.1.trans (K.inside x hx.1).1
    smooth := ⟨(K.smooth.1.mono Set.inter_subset_left).congr fun x hx => (hon x hx.2).1,
      (K.smooth.2.mono Set.inter_subset_left).congr fun x hx => (hon x hx.2).2.2⟩
    cone := fun x hx => by rw [(hon x hx.2).1, (hon x hx.2).2.2]; exact (K.inside x hx.1).2 }⟩

end

/-- **Main theorem, one point. Behind every shock in a radiation fluid the past does not determine the future.** `(g, p, u)` is any
solution of Einstein's equations with radiation `ε = 3p` and a cosmological constant of any sign, `q` any shock point of it. -/
theorem radShock_indeterminism {Λ : ℝ} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} {F : Pt 4 → ℝ}
    {U : Set (Pt 4)} {gb : Pt 4 → Mat4} {pb : Pt 4 → ℝ} {ub : Pt 4 → Vec4} {pa : Pt 4 → ℝ} {ua : Pt 4 → Vec4} {q : Pt 4}
    (hM : IsOpen M) (h : RadSolution Λ M g p u) (hq : q ∈ M) (hs : RadShockPoint g p u F U gb pb ub pa ua q) :
    Indeterminism Λ M g p u F q :=
  (radShockLoss Λ M g p u F U gb pb ub pa ua q hM h hq hs).indeterminism hM h

/-- **An example without hypotheses**: a radiation solution with `Λ = 0` in which determinism fails at every point of the hypersurface
`x¹ = 0`. -/
theorem rad_example_indeterminism : ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4),
    IsOpen M ∧ RadSolution 0 M g p u ∧ ∀ x : Pt 4, x 1 = 0 → x ∈ M ∧ Indeterminism 0 M g p u (fun x => x 1) x := by
  obtain ⟨M, g, p, u, hM, hS, h⟩ := rad_example
  exact ⟨M, g, p, u, hM, hS, fun x hx => ⟨(h x hx).1, (h x hx).2.indeterminism hM hS⟩⟩

/-- Only the values of the metric in `M` matter. -/
lemma InDomain.congr {M : Set (Pt 4)} {g g' : Pt 4 → Mat4} {t : Pt 4 → ℝ} {x : Pt 4} (h : InDomain M g t x)
    (he : ∀ y ∈ M, g' y = g y) : InDomain M g' t x := fun b γ hb h0 hc hγ hend => h b γ hb h0 hc (fun s hs => by
  obtain ⟨h1, v, h2, h3, h4⟩ := hγ s hs
  exact ⟨h1, v, h2, by rw [← he _ h1]; exact h3, h4⟩) hend

/-- **The domain of dependence in `M'` is one in every larger set `M₀`**: a past inextendible causal curve in `M₀` that starts at `x` (past
directed as long as it is in `M'`) meets the hypersurface `t = 0` of `M'`. -/
theorem InDomain.extend {M' M₀ : Set (Pt 4)} {g : Pt 4 → Mat4} {t : Pt 4 → ℝ} {x : Pt 4} (hM' : IsOpen M') (hs : M' ⊆ M₀) (hx : x ∈ M')
    (h : InDomain M' g t x) (b : ℝ) (γ : ℝ → Pt 4) (hb : 0 < b) (hγ0 : γ 0 = x) (hcont : ContinuousOn γ (Set.Ico 0 b))
    (hγ : ∀ s ∈ Set.Ico 0 b, γ s ∈ M₀ ∧ ∃ v : Vec4, HasDerivWithinAt γ v (Set.Ici s) s ∧ ip (g (γ s)) v v ≤ 0 ∧
      (γ s ∈ M' → fderiv ℝ t (γ s) v ≤ 0)) (hend : ¬∃ y ∈ M₀, Tendsto γ (𝓝[<] b) (𝓝 y)) :
    ∃ s ∈ Set.Ico 0 b, γ s ∈ M' ∧ t (γ s) = 0 := by
  by_cases hin : ∀ s ∈ Set.Ico 0 b, γ s ∈ M'
  · obtain ⟨s, h1, h2⟩ := h b γ hb hγ0 hcont (fun s hs' => by
      obtain ⟨-, v, k1, k2, k3⟩ := hγ s hs'
      exact ⟨hin s hs', v, k1, k2, k3 (hin s hs')⟩) fun ⟨y, hy, k⟩ => hend ⟨y, hs hy, k⟩
    exact ⟨s, h1, hin s h1, h2⟩
  push Not at hin
  obtain ⟨s₁, hs₁, hs₁'⟩ := hin
  have hIcc : Set.Icc 0 s₁ ⊆ Set.Ico 0 b := fun τ hτ => ⟨hτ.1, hτ.2.trans_lt hs₁.2⟩
  have hE : IsCompact (Set.Icc 0 s₁ ∩ γ ⁻¹' M'ᶜ) := isCompact_Icc.of_isClosed_subset
    ((hcont.mono hIcc).preimage_isClosed_of_isClosed isClosed_Icc hM'.isClosed_compl) Set.inter_subset_left
  obtain ⟨c, hc, hmin⟩ := hE.exists_isLeast ⟨s₁, ⟨hs₁.1, le_rfl⟩, hs₁'⟩
  have hin : ∀ s ∈ Set.Ico 0 c, γ s ∈ M' := fun s hs' => by
    by_contra hcon
    exact absurd (hmin ⟨⟨hs'.1, hs'.2.le.trans hc.1.2⟩, hcon⟩) (not_le.2 hs'.2)
  have hc0 : 0 < c := lt_of_le_of_ne hc.1.1 fun h0 => hc.2 (by rw [← h0, hγ0]; exact hx)
  have hsub : Set.Ico 0 c ⊆ Set.Ico 0 b := fun s hs' => ⟨hs'.1, hs'.2.trans (hIcc hc.1).2⟩
  obtain ⟨s, h1, h2⟩ := h c γ hc0 hγ0 (hcont.mono hsub) (fun s hs' => by
      obtain ⟨-, v, k1, k2, k3⟩ := hγ s (hsub hs')
      exact ⟨hin s hs', v, k1, k2, k3 (hin s hs')⟩) fun ⟨y, hy, k⟩ => by
    have k1 : Tendsto γ (𝓝[<] c) (𝓝 (γ c)) :=
      ((hcont c (hIcc hc.1)).mono_left (nhdsWithin_mono _ fun s hs' => hs')).mono_left (by
        rw [← nhdsWithin_Ioo_eq_nhdsLT hc0]
        exact nhdsWithin_mono _ fun s hs' => hsub ⟨hs'.1.le, hs'.2⟩)
    exact hc.2 (by rw [tendsto_nhds_unique k1 k]; exact hy)
  exact ⟨s, hsub h1, hin s h1, h2⟩

end RadShock
end Flexibility
#print axioms Flexibility.RadShock.radShock_indeterminism
#print axioms Flexibility.RadShock.rad_example_indeterminism
