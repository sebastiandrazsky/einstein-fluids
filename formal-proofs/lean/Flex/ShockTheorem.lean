import Flex.ShockIdeal
import Flex.ShockBoundary
import Flex.BoundaryMain
import Flex.LocalVolume
import Flex.LocalPatch
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Behind a shock point with condition (W) there is a continuum of continuations

This is the main part of Theorem 3.7 of paper 2, for gases, with other sets `O_j`. The boundary step is a theorem (`boundaryStep`, from
`theoremA_bounded`), so it is not a hypothesis any more.

* `bursts_at`: a shock point of a gas with condition (W), with the entropy value of (W) and one changed solution for all members.
  `bursts`: the weaker form `Bursts`.
* `bursts_of_lemma`: a shock point, however weak the shock is, whose state behind the shock satisfies: `∂p/∂ε|_n` lies
  strictly between `1/3` and `2/3 - c_s²`.
* `bursts_ideal`, `bursts_air`: the ideal gas with `4/3 < Γ < 5/3`, `c_s² < 5/3 - Γ`, and with `Γ = 7/5`, `p < (4/7) n`.
* `continuum_not_isometric`: in every neighbourhood of `q` there is a compact set `Q` and a family of solutions, one for each sequence of
  zeros and ones, that are equal to the given one outside `Q` and pairwise not isometric, in the sense stated there.
* `continuum_of_solutions`: **this statement is trivial**. It counts functions, and its conclusion holds for every solution at every point,
  without a shock (`AuditSmooth.trivial_continuum`). The statement with content is `continuum_not_isometric`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Shock

/-- **The boundary step holds.** -/
theorem boundaryStep : BoundaryStep := by
  obtain ⟨K, hK, H⟩ := theoremA_bounded
  intro L Ω Q V g₀ J₀ η hΩ hQ hV hΩQ hQV hg hJ hl hs hdiv hη hη0
  have hΩV := hΩQ.trans hQV
  obtain ⟨M, W, hM, h1⟩ := class_compact hV hQ hQV hg hJ hl hs
  obtain ⟨g, u, B, C, hb⟩ := H L Ω g₀ J₀ η hΩ ⟨hg.mono hΩV, hJ.mono hΩV, fun x hx => hl x (hΩV hx), hdiv,
    fun x hx => hs x (hΩV hx)⟩ hη hη0
  refine ⟨g, u, B, K M * W, C, fun x hx c d a b => ?_⟩
  obtain ⟨h2, h3⟩ := h1 x (hΩQ hx)
  have h4 : 0 ≤ K M := by have := hK.2 M; linarith
  exact ((hb x hx M hM h2).1 c d a b).trans (mul_le_mul_of_nonneg_left h3 h4)

section
variable {G : Gas} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {f : Fluid} {F : Pt 4 → ℝ} {U : Set (Pt 4)}
    {gb : Pt 4 → Mat4} {zb : Pt 4 → ℝ × ℝ} {ub : Pt 4 → Vec4} {za : Pt 4 → ℝ × ℝ} {ua : Pt 4 → Vec4} {q : Pt 4}

/-- **Theorem 3.7 of paper 2 for gases, main part.** `(g, f)` is a solution of Einstein's equations with the gas `G` on the open set `M ⊆ ℝ⁴`, shocks
allowed (`GasSolution`), `q ∈ M` is a shock point (`ShockPoint`), and condition (W) holds at `q` with an entropy value `s₁` between
the entropies ahead of and behind the shock. Then behind the shock, arbitrarily near to `q`, there is a continuum of
continuations (`BurstsAt`): the entropy per particle in the changed sets is this `s₁`, and all members are put together from one
changed solution. -/
theorem bursts_at (hM : IsOpen M) (hS : GasSolution G M g f) (hq : q ∈ M) (h : ShockPoint G g f F U gb zb ub za ua q)
    {s₁ : ℝ} {z' : ℝ × ℝ} (h1 : G.s (za q) < s₁) (h2 : s₁ < G.s (zb q)) (hW : G.CondW (zb q) s₁ z') :
    BurstsAt G M g f F q s₁ :=
  burstsAt_of_boundary boundaryStep hM hS hq h h1 h2 hW

/-- The same with the weaker conclusion `Bursts`: some entropy value between `s(za q)` and `s(zb q)` occurs. -/
theorem bursts (hM : IsOpen M) (hS : GasSolution G M g f) (hq : q ∈ M) (h : ShockPoint G g f F U gb zb ub za ua q)
    {s₁ : ℝ} {z' : ℝ × ℝ} (h1 : G.s (za q) < s₁) (h2 : s₁ < G.s (zb q)) (hW : G.CondW (zb q) s₁ z') :
    Bursts G M g f F q (G.s (za q)) (G.s (zb q)) :=
  (bursts_at hM hS hq h h1 h2 hW).bursts h1 h2

/-- **The theorem together with Lemma 3.6 of paper 2.** For every shock, however weak, for which `∂p/∂ε|_n` at the state behind the shock lies strictly
between `1/3` and `2/3 - c_s²`. -/
theorem bursts_of_lemma (hM : IsOpen M) (hS : GasSolution G M g f) (hq : q ∈ M)
    (h : ShockPoint G g f F U gb zb ub za ua q)
    (hW : (1 / 3 < G.pε (zb q) ∧ G.pε (zb q) < 2 / 3 - G.cs2 (zb q)) ∨
      (2 / 3 - G.cs2 (zb q) < G.pε (zb q) ∧ G.pε (zb q) < 1 / 3)) :
    Bursts G M g f F q (G.s (za q)) (G.s (zb q)) :=
  bursts_of_boundary' boundaryStep hM hS hq h hW

/-- **The ideal gas** with `4/3 < Γ < 5/3`: every shock with `c_s² < 5/3 - Γ` behind it. -/
theorem bursts_ideal {Γ : ℝ} (hΓ : 1 < Γ) (hM : IsOpen M) (hS : GasSolution (idealGas Γ hΓ) M g f) (hq : q ∈ M)
    (h : ShockPoint (idealGas Γ hΓ) g f F U gb zb ub za ua q) (h1 : 4 / 3 < Γ) (h2 : (idealGas Γ hΓ).cs2 (zb q) < 5 / 3 - Γ) :
    Bursts (idealGas Γ hΓ) M g f F q ((idealGas Γ hΓ).s (za q)) ((idealGas Γ hΓ).s (zb q)) :=
  bursts_of_lemma hM hS hq h (Or.inl (ideal_cond hΓ h1 h2))

/-- **The ideal gas with `Γ = 7/5`**: every shock with `p < (4/7) n` behind it (rest energy 1 per particle). -/
theorem bursts_air (hM : IsOpen M) (hS : GasSolution (idealGas (7 / 5) (by norm_num)) M g f) (hq : q ∈ M)
    (h : ShockPoint (idealGas (7 / 5) (by norm_num)) g f F U gb zb ub za ua q)
    (h2 : (idealGas (7 / 5) (by norm_num)).p (zb q) < 4 / 7 * (zb q).2) :
    Bursts (idealGas (7 / 5) (by norm_num)) M g f F q ((idealGas (7 / 5) (by norm_num)).s (za q))
      ((idealGas (7 / 5) (by norm_num)).s (zb q)) :=
  bursts_ideal _ hM hS hq h (by norm_num) ((ideal_cond_air h.behind.state).2 h2)
end

/-- The solutions with the gas `G` on `M` that are equal to `(g, f)` outside the set `Q`. -/
def SolutionsOutside (G : Gas) (M : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid) (Q : Set (Pt 4)) :
    Set ((Pt 4 → Mat4) × Fluid) :=
  {y | GasSolution G M y.1 y.2 ∧ ∀ x, x ∉ Q → y.1 x = g x ∧ y.2.ε x = f.ε x ∧ y.2.p x = f.p x ∧ y.2.n x = f.n x ∧
    y.2.s x = f.s x ∧ y.2.u x = f.u x}

/-- **This statement is trivial.** In every neighbourhood of `q` there is a compact set `Q` such that the solutions that are equal to the
given one outside `Q` have at least the cardinality of the continuum. This counts pairs of functions, and `GasSolution` does not see
the fluid on a set of measure zero. So the same conclusion holds for every solution at every point, with `Q = {q}`, by changing the
fluid at `q` only (`AuditSmooth.trivial_continuum`). The statement with content is `continuum_not_isometric` below. -/
theorem continuum_of_solutions {G : Gas} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {f : Fluid} {F : Pt 4 → ℝ} {q : Pt 4}
    {sₐ s_b : ℝ} (h : Bursts G M g f F q sₐ s_b) {N : Set (Pt 4)} (hN : N ∈ 𝓝 q) : ∃ Q ⊆ M ∩ N, IsCompact Q ∧
      Cardinal.continuum ≤ Cardinal.mk (SolutionsOutside G M g f Q) := by
  obtain ⟨s₁, -, -, h⟩ := h
  obtain ⟨O, Q, κ, hκ, hQ, hQM, hO, -, h⟩ := h N hN
  obtain ⟨gA, fA, h1, h2⟩ := h 1 one_pos
  refine ⟨Q, hQM, hQ, ?_⟩
  let Φ : (ℕ → Bool) → SolutionsOutside G M g f Q := fun A => ⟨(gA A, fA A), (h1 A).sol, fun x hx =>
    (h1 A).off x fun j _ hj => hx ((hO j).2.2.1 hj)⟩
  have hinj : Function.Injective Φ := fun A A' hAA => by
    by_contra hne
    obtain ⟨j, hj⟩ := h2 A A' hne
    obtain ⟨x, hx⟩ := (hO j).2.1
    have h3 : fA A = fA A' := congrArg (fun y : SolutionsOutside G M g f Q => y.1.2) hAA
    have h4 := (hj x hx).1
    rw [h3, sub_self, abs_zero] at h4
    linarith
  have h5 := Cardinal.mk_le_of_injective hinj
  have h6 : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by simp
  rwa [h6] at h5

/-! ## Not isometric

The invariant is `∫_Q ε √|g|`, the integral of the energy density over the space-time region `Q` outside which nothing was changed. An
isometry of `M` that is the identity outside `Q` and carries the energy densities into each other does not change it. A change in
`O_j` lowers it by a number `d_j > 0`, and for a subsequence with `d_{j_{k+1}} ≤ d_{j_k}/3` all sums over subsets are different. -/

/-- If every term is at most a third of the one before, different subsets have different sums. -/
theorem tsum_ne_of_gaps {a : ℕ → ℝ} (h0 : ∀ k, 0 < a k) (h1 : ∀ k, a (k + 1) ≤ a k / 3) {σ σ' : ℕ → Bool} (hne : σ ≠ σ') :
    ∑' k, (if σ k then a k else 0) ≠ ∑' k, (if σ' k then a k else 0) := by
  classical
  have hdec : ∀ k l, a (k + l) ≤ a k * (1 / 3) ^ l := fun k l => by
    induction l with
    | zero => simp
    | succ l ih =>
      calc a (k + (l + 1)) ≤ a (k + l) / 3 := h1 (k + l)
        _ ≤ a k * (1 / 3) ^ l / 3 := by linarith
        _ = a k * (1 / 3) ^ (l + 1) := by rw [pow_succ]; ring
  have hgeo : Summable fun l : ℕ => ((1:ℝ) / 3) ^ l := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have ha : Summable a := Summable.of_nonneg_of_le (fun k => (h0 k).le) (fun l => by simpa using hdec 0 l) (hgeo.mul_left (a 0))
  have hs : ∀ τ : ℕ → Bool, Summable fun k => if τ k then a k else 0 := fun τ =>
    Summable.of_nonneg_of_le (fun k => by split <;> [exact (h0 k).le; exact le_rfl])
      (fun k => by split <;> [exact le_rfl; exact (h0 k).le]) ha
  intro heq
  have hex : ∃ k, σ k ≠ σ' k := Function.ne_iff.1 hne
  set k₀ := Nat.find hex with hk₀
  have hk : σ k₀ ≠ σ' k₀ := Nat.find_spec hex
  have hlt : ∀ k < k₀, σ k = σ' k := fun k hk' => not_not.1 (Nat.find_min hex hk')
  set c : ℕ → ℝ := fun k => (if σ k then a k else 0) - (if σ' k then a k else 0) with hc
  have hcs : Summable c := (hs σ).sub (hs σ')
  have hc0 : ∑' k, c k = 0 := by rw [hc, (hs σ).tsum_sub (hs σ'), heq, sub_self]
  have hcle : ∀ k, |c k| ≤ a k := fun k => by
    have := h0 k
    simp only [hc]
    split <;> split <;> simp [abs_of_pos this, this.le]
  have hck : |c k₀| = a k₀ := by
    have := h0 k₀
    simp only [hc]
    rcases h2 : σ k₀ with _ | _ <;> rcases h3 : σ' k₀ with _ | _
    · exact absurd (h2.trans h3.symm) hk
    · simp [abs_of_pos this]
    · simp [abs_of_pos this]
    · exact absurd (h2.trans h3.symm) hk
  have h4 := hcs.sum_add_tsum_nat_add (k₀ + 1)
  rw [hc0, Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk' => by
    simp only [hc, hlt k (Finset.mem_range.1 hk'), sub_self]), zero_add] at h4
  have h5 : ∀ l, ‖c (l + (k₀ + 1))‖ ≤ a k₀ / 3 * (1 / 3) ^ l := fun l => by
    rw [Real.norm_eq_abs]
    calc |c (l + (k₀ + 1))| ≤ a (l + (k₀ + 1)) := hcle _
      _ = a (k₀ + (l + 1)) := by congr 1; ring
      _ ≤ a k₀ * (1 / 3) ^ (l + 1) := hdec _ _
      _ = a k₀ / 3 * (1 / 3) ^ l := by rw [pow_succ]; ring
  have h6 := tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 3) (by norm_num)).mul_left (a k₀ / 3)) h5
  have h7 : c k₀ = -∑' l, c (l + (k₀ + 1)) := by linarith
  rw [Real.norm_eq_abs, ← abs_neg, ← h7, hck] at h6
  have := h0 k₀
  norm_num at h6
  linarith

/-- A sequence of positive numbers that tends to `0` has a subsequence (as a map of the indices) with gaps. -/
lemma exists_gaps {d : ℕ → ℝ} (h0 : ∀ j, 0 < d j) (h1 : Tendsto d atTop (𝓝 0)) :
    ∃ m : ℕ → ℕ, (∀ k, d (m (k + 1)) ≤ d (m k) / 3) ∧ Function.Injective m := by
  have h2 : ∀ i, ∃ j, d j ≤ d i / 3 := fun i => by
    obtain ⟨j, hj⟩ := (h1.eventually (gt_mem_nhds (by have := h0 i; positivity : (0:ℝ) < d i / 3))).exists
    exact ⟨j, hj.le⟩
  choose S hS using h2
  let m : ℕ → ℕ := fun k => Nat.rec 0 (fun _ i => S i) k
  have hm : ∀ k, d (m (k + 1)) ≤ d (m k) / 3 := fun k => hS (m k)
  have hanti : StrictAnti fun k => d (m k) := strictAnti_nat_of_succ_lt fun k => by
    have := h0 (m k); have := hm k; linarith
  exact ⟨m, hm, fun k l hkl => hanti.injective (congrArg d hkl)⟩

/-- The integral of the energy density over the space-time region `Q`. -/
def energyContent (Q : Set (Pt 4)) (g : Pt 4 → Mat4) (ε : Pt 4 → ℝ) : ℝ := ∫ x in Q, ε x * √|(g x).det|

/-- **Invariance.** An isometry of `(M, g₁)` onto `(M, g₂)` that is the identity outside `Q ⊆ M` and carries `ε₁` to `ε₂` almost
everywhere, does not change the integral. -/
theorem energyContent_invariant {M Q : Set (Pt 4)} (hM : IsOpen M) (hQ : MeasurableSet Q) (hQM : Q ⊆ M) {g₁ g₂ : Pt 4 → Mat4}
    {ε₁ ε₂ : Pt 4 → ℝ} {ψ : Pt 4 → Pt 4} (h : IsometryOn M g₁ g₂ ψ) (hid : ∀ x ∈ M \ Q, ψ x = x)
    (hε : ∀ᵐ x, x ∈ Q → ε₁ x = ε₂ (ψ x)) : energyContent Q g₁ ε₁ = energyContent Q g₂ ε₂ := by
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume hQ (f := ψ) (f' := fderiv ℝ ψ) (fun x hx =>
    ((h.diff.differentiableAt (hM.mem_nhds (hQM hx))).hasFDerivAt).hasFDerivWithinAt) (h.bij.injOn.mono hQM)
    (fun x => ε₂ x * √|(g₂ x).det|)
  rw [image_eq_of_id h.bij hQM hid] at h1
  rw [energyContent, energyContent, h1]
  refine setIntegral_congr_ae hQ ?_
  filter_upwards [hε] with x hx hxQ
  rw [hx hxQ, ← h.density hM (hQM hxQ), smul_eq_mul]
  ring

lemma energy_bdd_on_compact {G : Gas} {M Q : Set (Pt 4)} {g : Pt 4 → Mat4} {f : Fluid} (h : GasSolution G M g f) (hQ : IsCompact Q)
    (hQM : Q ⊆ M) : ∃ E : ℝ, 0 ≤ E ∧ ∀ x ∈ Q, |f.ε x| ≤ E := by
  have key : ∃ E : ℝ, ∀ x ∈ Q, x ∈ M → |f.ε x| ≤ E := by
    refine hQ.induction_on (p := fun s => ∃ E : ℝ, ∀ x ∈ s, x ∈ M → |f.ε x| ≤ E) ⟨0, fun x hx => absurd hx (Set.notMem_empty x)⟩
      (fun s t hst ⟨E, h⟩ => ⟨E, fun x hx => h x (hst hx)⟩) (fun s t ⟨E, h⟩ ⟨E', h'⟩ => ⟨max E E', fun x hx hxM => ?_⟩) fun x hx => ?_
    · rcases hx with hx | hx
      · exact (h x hx hxM).trans (le_max_left _ _)
      · exact (h' x hx hxM).trans (le_max_right _ _)
    · obtain ⟨K, r, hr, hK⟩ := h.bdd x (hQM hx)
      exact ⟨Metric.ball x r, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr), K, fun y hy hyM => (hK y hy hyM).1⟩
  obtain ⟨E, hE⟩ := key
  exact ⟨max E 0, le_max_right _ _, fun x hx => (hE x hx (hQM hx)).trans (le_max_left _ _)⟩

lemma energyContent_integrable {G : Gas} {M Q : Set (Pt 4)} (hM : IsOpen M) {g : Pt 4 → Mat4} {f : Fluid} (h : GasSolution G M g f)
    (hQ : IsCompact Q) (hQM : Q ⊆ M) : IntegrableOn (fun x => f.ε x * √|(g x).det|) Q := by
  have h1 : ContinuousOn (fun x => √|(g x).det|) M :=
    ((continuous_id.matrix_det.abs).sqrt).comp_continuousOn (h.continuousOn hM).continuousOn
  have h2 : LocallyIntegrableOn f.ε M := locInt_of_bdd hM h.meas_ε fun x hx => by
    obtain ⟨K, r, hr, hK⟩ := h.bdd x hx
    exact ⟨K, r, hr, fun y hy hyM => (hK y hy hyM).1⟩
  exact (h2.integrableOn_compact_subset hQM hQ).mul_continuousOn (h1.mono hQM) hQ

/-- The energy content in a changed set is smaller than before, if the change of the metric is small. -/
lemma energyContent_drop {a b ε ε' κ E R θ : ℝ} (ha : 0 < a) (hb : 0 < b) (haR : a ≤ R) (hθ : |b⁻¹ - a⁻¹| ≤ θ) (hE : |ε| ≤ E)
    (h : ε' ≤ ε - κ) (hκ : 0 < κ) (hs : E * θ < κ / R) : 0 < ε * a - ε' * b := by
  have hR : 0 < R := ha.trans_le haR
  have h1 : κ / R ≤ κ / a := div_le_div_of_nonneg_left hκ.le ha haR
  have h2 : |ε * (b⁻¹ - a⁻¹)| ≤ E * θ := by
    rw [abs_mul]; exact mul_le_mul hE hθ (abs_nonneg _) ((abs_nonneg _).trans hE)
  have h3 := neg_le_of_abs_le h2
  have h4 : 0 < ε * b⁻¹ - (ε - κ) * a⁻¹ := by
    have : ε * b⁻¹ - (ε - κ) * a⁻¹ = ε * (b⁻¹ - a⁻¹) + κ / a := by rw [div_eq_mul_inv]; ring
    rw [this]; linarith
  have h5 : 0 < ε * b⁻¹ - ε' * a⁻¹ := by
    have := mul_le_mul_of_nonneg_right h (inv_pos.2 ha).le
    linarith
  have h6 : ε * a - ε' * b = (ε * b⁻¹ - ε' * a⁻¹) * (a * b) := by field_simp
  rw [h6]; positivity

section
variable {G : Gas} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {f : Fluid} {F : Pt 4 → ℝ} {U : Set (Pt 4)}
    {gb : Pt 4 → Mat4} {zb : Pt 4 → ℝ × ℝ} {ub : Pt 4 → Vec4} {za : Pt 4 → ℝ × ℝ} {ua : Pt 4 → Vec4} {q : Pt 4}

/-- The next theorem with its hypotheses on the shock replaced by their consequence `BurstsAt`. -/
theorem BurstsAt.not_isometric (hM : IsOpen M) (hS : GasSolution G M g f) {s₁ : ℝ} (h : BurstsAt G M g f F q s₁)
    {N : Set (Pt 4)} (hN : N ∈ 𝓝 q) :
    ∃ Q ⊆ M ∩ N, IsCompact Q ∧ ∀ η₀ > 0, ∃ (gs : (ℕ → Bool) → Pt 4 → Mat4) (fs : (ℕ → Bool) → Fluid),
      (∀ σ, (gs σ, fs σ) ∈ SolutionsOutside G M g f Q ∧ ∀ x ∈ M, C1Le std g (gs σ) x η₀) ∧
      ∀ σ σ', σ ≠ σ' → ¬∃ ψ, IsometryOn M (gs σ) (gs σ') ψ ∧ (∀ x ∈ M \ Q, ψ x = x) ∧
        ∀ᵐ x, x ∈ Q → (fs σ).ε x = (fs σ').ε (ψ x) := by
  classical
  obtain ⟨O, Q, κ, hκ, hQ, hQM, hO, hd, H⟩ := h N hN
  have hQM' : Q ⊆ M := fun x hx => (hQM hx).1
  refine ⟨Q, hQM, hQ, fun η₀ hη₀ => ?_⟩
  -- how small the change has to be
  obtain ⟨E, hE0, hE⟩ := energy_bdd_on_compact hS hQ hQM'
  have hgc : ContinuousOn g Q := (hS.continuousOn hM).continuousOn.mono hQM'
  have hdet : ∀ x ∈ Q, (g x).det ≠ 0 := fun x hx => (hS.lorentz x (hQM' hx)).isUnit_det.ne_zero
  obtain ⟨R, hR⟩ := hQ.exists_bound_of_continuousOn (((continuous_id.matrix_det.abs).sqrt).comp_continuousOn hgc)
  set R' := max R 1 with hR'
  have hR'0 : 0 < R' := one_pos.trans_le (le_max_right _ _)
  set θ := κ / R' / (E + 1) / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have hEθ : E * θ < κ / R' := by
    have h3 : 0 < κ / R' := by positivity
    have h4 : E * θ = κ / R' * (E / (E + 1) / 2) := by rw [hθ]; field_simp
    have h5 : E / (E + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    rw [h4]; nlinarith
  obtain ⟨δ, hδ, hδ'⟩ := E2b_near hQ hgc hdet hθ0
  obtain ⟨g', f', Hm, -⟩ := H (min η₀ δ) (lt_min hη₀ hδ)
  -- the member with all changes, and the loss of energy content
  have Hall := Hm fun _ => true
  set gt := mix (on O fun _ => true) g' g with hgt
  set ft := f'.mix (on O fun _ => true) f with hft
  set D : Pt 4 → ℝ := fun x => f.ε x * √|(g x).det| - ft.ε x * √|(gt x).det| with hD
  have hDint : IntegrableOn D Q := (energyContent_integrable hM hS hQ hQM').sub (energyContent_integrable hM Hall.sol hQ hQM')
  have hDpos : ∀ j, ∀ x ∈ O j, 0 < D x := fun j x hx => by
    have hxQ := (hO j).2.2.1 hx
    have hxM := hQM' hxQ
    have p1 : 0 < √|(g x).det| := Real.sqrt_pos.2 (abs_pos.2 (hdet x hxQ))
    have p2 : 0 < √|(gt x).det| := Real.sqrt_pos.2 (abs_pos.2 (Hall.sol.lorentz x hxM).isUnit_det.ne_zero)
    have p3 : √|(g x).det| ≤ R' := ((le_abs_self _).trans (hR x hxQ)).trans (le_max_left _ _)
    have p4 := hδ' x hxQ (gt x) fun a b => ((Hall.close x hxM).1 a b).trans (min_le_right _ _)
    exact energyContent_drop p1 p2 p3 p4 (hE x hxQ) (Hall.inside j rfl x hx).2.2.1 hκ hEθ
  set d : ℕ → ℝ := fun j => ∫ x in O j, D x with hd'
  have hd0 : ∀ j, 0 < d j := fun j => by
    have hint := hDint.mono_set (hO j).2.2.1
    refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' (hO j).1.measurableSet).2
      (Eventually.of_forall fun x hx => (hDpos j x hx).le)) hint).2 ?_
    refine ((hO j).1.measure_pos volume (hO j).2.1).trans_le (measure_mono fun x hx => ⟨(hDpos j x hx).ne', hx⟩)
  have hdsum : HasSum d (∫ x in ⋃ j, O j, D x) := hasSum_integral_iUnion (fun j => (hO j).1.measurableSet)
    (fun i j hij => hd i j hij) (hDint.mono_set (Set.iUnion_subset fun j => (hO j).2.2.1))
  obtain ⟨m, hm, hmi⟩ := exists_gaps hd0 hdsum.summable.tendsto_atTop_zero
  -- the subfamily
  let A : (ℕ → Bool) → ℕ → Bool := fun σ j => decide (∃ k, m k = j ∧ σ k = true)
  have hA : ∀ σ x, x ∈ on O (A σ) ↔ ∃ k, σ k = true ∧ x ∈ O (m k) := fun σ x => by
    rw [mem_on]
    constructor
    · rintro ⟨j, hj, hx⟩
      obtain ⟨k, rfl, hk⟩ := of_decide_eq_true hj
      exact ⟨k, hk, hx⟩
    · rintro ⟨k, hk, hx⟩
      exact ⟨m k, decide_eq_true ⟨k, rfl, hk⟩, hx⟩
  have hoQ : ∀ σ, on O (A σ) ⊆ Q := fun σ x hx => by
    obtain ⟨k, -, hx⟩ := (hA σ x).1 hx; exact (hO _).2.2.1 hx
  have hall : ∀ σ x, x ∈ on O (A σ) → x ∈ on O fun _ => true := fun σ x hx => by
    obtain ⟨k, -, hx⟩ := (hA σ x).1 hx; exact mem_on.2 ⟨m k, rfl, hx⟩
  refine ⟨fun σ => mix (on O (A σ)) g' g, fun σ => f'.mix (on O (A σ)) f, fun σ => ⟨⟨(Hm (A σ)).sol, fun x hx =>
    (Hm (A σ)).off x fun j _ hj => hx ((hO j).2.2.1 hj)⟩, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨k1, k2⟩ := (Hm (A σ)).close x hx
    exact ⟨fun a b => (k1 a b).trans (min_le_left _ _), fun c a b => (k2 c a b).trans (min_le_left _ _)⟩
  -- the content of a member
  have hcont : ∀ σ, energyContent Q (mix (on O (A σ)) g' g) (f'.mix (on O (A σ)) f).ε
      = energyContent Q g f.ε - ∑' k, (if σ k then d (m k) else 0) := fun σ => by
    have hop : IsOpen (on O (A σ)) := isOpen_biUnion fun j _ => (hO j).1
    have e1 : ∀ x, f.ε x * √|(g x).det| - (f'.mix (on O (A σ)) f).ε x * √|(mix (on O (A σ)) g' g x).det|
        = (on O (A σ)).indicator D x := fun x => by
      by_cases hx : x ∈ on O (A σ)
      · rw [Set.indicator_of_mem hx, hD]
        simp only [hft, hgt, (Fluid.mix_on hx).1, (Fluid.mix_on (hall σ x hx)).1, mix_on hx, mix_on (hall σ x hx)]
      · rw [Set.indicator_of_notMem hx]
        simp only [Fluid.mix, mix_off hx, sub_self]
    have e2 : ∫ x in Q, (on O (A σ)).indicator D x = ∑' k, (if σ k then d (m k) else 0) := by
      rw [setIntegral_indicator hop.measurableSet, Set.inter_eq_right.2 (hoQ σ)]
      have e3 : on O (A σ) = ⋃ k, (if σ k then O (m k) else ∅) := by
        ext x
        rw [hA, Set.mem_iUnion]
        refine exists_congr fun k => ?_
        cases σ k <;> simp
      rw [e3]
      have e4 := hasSum_integral_iUnion (μ := volume) (f := D) (s := fun k => if σ k then O (m k) else ∅) (fun k => ?_)
        (fun i j hij => ?_) (hDint.mono_set (by rw [← e3]; exact hoQ σ))
      · rw [← e4.tsum_eq]
        refine tsum_congr fun k => ?_
        cases σ k <;> simp [hd']
      · cases σ k <;> simp [(hO (m k)).1.measurableSet]
      · show Disjoint (if σ i then O (m i) else ∅) (if σ j then O (m j) else ∅)
        cases σ i <;> cases σ j <;> simp [hd _ _ (hmi.ne hij)]
    rw [← e2, energyContent, energyContent, ← integral_congr_ae (Eventually.of_forall e1),
      integral_sub (energyContent_integrable hM hS hQ hQM') (energyContent_integrable hM (Hm (A σ)).sol hQ hQM')]
    ring
  rintro σ σ' hne ⟨ψ, p1, p2, p3⟩
  have h5 := energyContent_invariant hM hQ.measurableSet hQM' p1 p2 p3
  rw [hcont, hcont] at h5
  exact tsum_ne_of_gaps (fun k => hd0 (m k)) hm hne (by linarith)

/-- **Behind every shock point of a gas with (W) there is a continuum of solutions that are pairwise not isometric.** In every
neighbourhood `N` of `q` there is a compact set `Q ⊆ M ∩ N` such that for every `η₀ > 0` there are solutions `(gs σ, fs σ)`, one for each
sequence `σ` of zeros and ones, with the same gas on `M`, equal to `(g, f)` outside `Q`, `η₀`-near to `g` in `C¹`; and for `σ ≠ σ'` there
is no isometry `ψ` of `(M, gs σ)` onto `(M, gs σ')` that is the identity on `M \ Q` and carries the energy densities into each other
(almost everywhere). This is a partial form of Theorem 3.7(iv) of paper 2: there `ψ` is only assumed to be the identity on some open set
outside the closure of the union of the `O_j`, and nothing is assumed on `ε`. That form is `Isom.not_isometric` in `IsomMain.lean`. -/
theorem continuum_not_isometric (hM : IsOpen M) (hS : GasSolution G M g f) (hq : q ∈ M)
    (h : ShockPoint G g f F U gb zb ub za ua q) {s₁ : ℝ} {z' : ℝ × ℝ} (h1 : G.s (za q) < s₁) (h2 : s₁ < G.s (zb q))
    (hW : G.CondW (zb q) s₁ z') {N : Set (Pt 4)} (hN : N ∈ 𝓝 q) :
    ∃ Q ⊆ M ∩ N, IsCompact Q ∧ ∀ η₀ > 0, ∃ (gs : (ℕ → Bool) → Pt 4 → Mat4) (fs : (ℕ → Bool) → Fluid),
      (∀ σ, (gs σ, fs σ) ∈ SolutionsOutside G M g f Q ∧ ∀ x ∈ M, C1Le std g (gs σ) x η₀) ∧
      ∀ σ σ', σ ≠ σ' → ¬∃ ψ, IsometryOn M (gs σ) (gs σ') ψ ∧ (∀ x ∈ M \ Q, ψ x = x) ∧
        ∀ᵐ x, x ∈ Q → (fs σ).ε x = (fs σ').ε (ψ x) := by
  exact (bursts_at hM hS hq h h1 h2 hW).not_isometric hM hS hN
end

end Shock
end Flexibility
