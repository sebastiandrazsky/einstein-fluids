import Flex.IsomFamily
import Flex.IsomRigid
import Flex.ShockTheorem

/-!
# The solutions are not isometric (Theorem 3.7(iv) of paper 2, for gases)

`(M, g)` is a connected open set of `ℝ⁴` with a solution that has a shock at `q`; `g_A` are the solutions of the theorem on shocks, one for
each sequence `A` of zeros and ones, changed in the cells `O_j` with `A_j = 1`.

`not_isometric`: for `A ≠ A'` there is no `C²` isometry `ψ` of `(M, g_A)` onto `(M, g_{A'})` that is the identity on a non-empty open set
outside the closure of `⋃ O_j`. It is enough that `ψ(x₀) = x₀` and `Dψ(x₀) = 1` at one point `x₀ ∈ M` outside this closure. **Nothing is
assumed about the energy density, the pressure or the velocity.**

Proof.
1. `M₀ = M ∖ closure (⋃ O_j)` is connected and both metrics are `g` there, so `ψ` is the identity on `M₀` (`rigid_c11`), and by continuity
   on `M ∖ ⋃ O_j` (`id_off`).
2. `ψ` maps each `O_j` into itself (`maps_cell`).
3. In the cells both metrics are `C²`, so the Einstein tensors correspond to each other. Energy density and pressure of a perfect fluid are
   determined by metric and Einstein tensor (`C2Iso.fluid`). So `ε_{A'}(ψ x) = ε_A(x)` in `O_j`.
4. Let `A_j ≠ A'_j`. Then `ε(ψ x) ≤ ε(x) - κ` for all `x ∈ O_j`, or `ε(x) ≤ ε(ψ x) - κ` for all `x ∈ O_j`, where `ε` is the energy density
   of the given solution. For the iterates `ψ^n(x) ∈ O_j` this contradicts the boundedness of `ε` (`no_shift`).
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Isom
open Shock Loc

/-! ## The four steps -/

/-- The isometry equation in the form of matrices. -/
lemma pull_matrix {M : Set (Pt 4)} {g₁ g₂ : Pt 4 → Mat4} {ψ : Pt 4 → Pt 4} (h : IsometryOn M g₁ g₂ ψ) {x : Pt 4} (hx : x ∈ M) :
    g₁ x = (dM ψ x)ᵀ * g₂ (ψ x) * dM ψ x := by
  ext a b
  rw [← h.pull x hx a b]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
  show _ = pd std a (fun y => ψ y c) x * g₂ (ψ x) c d * pd std b (fun y => ψ y d) x
  ring

/-- Step 1. -/
theorem id_off {M : Set (Pt 4)} (hM : IsOpen M) {O : ℕ → Set (Pt 4)} (hO : GoodCells M O) {g gA gA' : Pt 4 → Mat4}
    (hg : ∀ a b, C11On (fun x => g x a b) M) (hl : ∀ x ∈ M, IsLorentzian (g x)) (hA : ∀ x, x ∉ ⋃ j, O j → gA x = g x)
    (hA' : ∀ x, x ∉ ⋃ j, O j → gA' x = g x) {ψ : Pt 4 → Pt 4} (hψ : ContDiffOn ℝ 2 ψ M) (hi : IsometryOn M gA gA' ψ)
    {x₀ : Pt 4} (hx₀ : x₀ ∈ M \ closure (⋃ j, O j)) (h0 : ψ x₀ = x₀) (h1 : dM ψ x₀ = 1) :
    ∀ x ∈ M, x ∉ ⋃ j, O j → ψ x = x := by
  set M₀ := M \ closure (⋃ j, O j) with hM₀
  have hs : M₀ ⊆ M := Set.sdiff_subset
  have hn : ∀ x ∈ M₀, x ∉ ⋃ j, O j := fun x hx h2 => hx.2 (subset_closure h2)
  have h2 : ∀ x ∈ M₀, ψ x = x := by
    refine rigid_c11 (hM.sdiff isClosed_closure) hO.conn (g := g) (fun a b => ⟨(hg a b).diff.mono hs, (hg a b).lip.mono hs⟩)
      (fun x hx => (hl x (hs hx)).symm) (fun x hx => (hl x (hs hx)).isUnit_det.ne_zero) (hψ.mono hs) (fun x hx hψx => ?_) hx₀ h0 h1
    rw [← hA' _ (hn _ hψx), ← pull_matrix hi (hs hx), hA x (hn x hx)]
  intro x hx hxO
  have hne : (𝓝[M₀] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hO.dense x hx hxO)
  have t1 := ((hψ.continuousOn.continuousAt (hM.mem_nhds hx)).tendsto).mono_left (nhdsWithin_le_nhds (s := M₀))
  refine tendsto_nhds_unique (t1.congr' ?_) (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with y hy using h2 y hy

/-- Step 2: a continuous bijection of `M` that is the identity outside the cells maps every cell into itself. -/
theorem maps_cell {M : Set (Pt 4)} (hM : IsOpen M) {O : ℕ → Set (Pt 4)} (hO : GoodCells M O) {ψ : Pt 4 → Pt 4}
    (hψ : ContinuousOn ψ M) (hb : Set.BijOn ψ M M) (hid : ∀ x ∈ M, x ∉ ⋃ j, O j → ψ x = x) (j : ℕ) : ∀ x ∈ O j, ψ x ∈ O j := by
  have hOM : ∀ j, O j ⊆ M := fun j => subset_closure.trans (hO.closure_sub j)
  have h1 : ∀ i, ∀ x ∈ O i, ψ x ∈ ⋃ j, O j := fun i x hx => by
    by_contra h2
    have hxM := hOM i hx
    have h3 := hid _ (hb.mapsTo hxM) h2
    have h4 := hb.injOn (hb.mapsTo hxM) hxM h3
    exact h2 (h4.symm ▸ Set.mem_iUnion.2 ⟨i, hx⟩)
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (h1 j x hx)
  by_cases hij : i = j
  · rwa [hij] at hi
  exfalso
  -- the part `W` of `O_j` that is mapped into `O_i` is open, bounded and not empty, so it is not closed
  set W := O j ∩ ψ ⁻¹' O i with hW
  have hWo : IsOpen W := (hψ.mono (hOM j)).isOpen_inter_preimage (hO.isOpen j) (hO.isOpen i)
  have hWc : ¬IsClosed W := fun h2 => by
    have h3 : W = Set.univ := IsClopen.eq_univ ⟨h2, hWo⟩ ⟨x, hx, hi⟩
    exact NormedSpace.unbounded_univ ℝ (Pt 4) (h3 ▸ (hO.bdd j).subset Set.inter_subset_left)
  obtain ⟨y, hy, hyW⟩ : ∃ y ∈ closure W, y ∉ W := by
    by_contra h2
    push Not at h2
    exact hWc (closure_subset_iff_isClosed.1 h2)
  have hyj : y ∈ closure (O j) := closure_mono Set.inter_subset_left hy
  have hyM := hO.closure_sub j hyj
  have hyi : ψ y ∈ closure (O i) := by
    have hne : (𝓝[W] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
    refine mem_closure_of_tendsto (((hψ.continuousAt (hM.mem_nhds hyM)).tendsto).mono_left (nhdsWithin_le_nhds (s := W))) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using hz.2
  by_cases hyO : y ∈ O j
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (h1 j y hyO)
    by_cases hki : k = i
    · exact hyW ⟨hyO, by rw [← hki]; exact hk⟩
    · exact Set.disjoint_left.1 (hO.disj k i hki) (subset_closure hk) hyi
  · have hyU : y ∉ ⋃ j, O j := fun h2 => by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h2
      have hkj : k ≠ j := by rintro rfl; exact hyO hk
      exact Set.disjoint_left.1 (hO.disj k j hkj) (subset_closure hk) hyj
    rw [hid y hyM hyU] at hyi
    exact Set.disjoint_left.1 (hO.disj i j hij) hyi hyj

/-- Step 4: a function that is bounded below cannot fall by `κ` under a map of the set into itself. -/
lemma no_shift {X : Type*} {S : Set X} (hne : S.Nonempty) {ψ : X → X} (hm : ∀ x ∈ S, ψ x ∈ S) {e : X → ℝ} {E κ : ℝ} (hκ : 0 < κ)
    (hE : ∀ x ∈ S, |e x| ≤ E) (h : ∀ x ∈ S, e (ψ x) ≤ e x - κ) : False := by
  obtain ⟨x, hx⟩ := hne
  have h1 : ∀ n : ℕ, ψ^[n] x ∈ S ∧ e (ψ^[n] x) ≤ e x - n * κ := fun n => by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hm _ ih.1, (h _ ih.1).trans ?_⟩
      push_cast; linarith [ih.2]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * E / κ)
  rw [div_lt_iff₀ hκ] at hn
  have h2 := h1 n
  have h3 := neg_le_of_abs_le (hE _ h2.1)
  have h4 := le_of_abs_le (hE x hx)
  linarith [h2.2]

/-- The members of the family in a cell, changed or not: `g_A` is `C²`, and Einstein's equations hold at every point. -/
lemma member_cell {G : Gas} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {f : Fluid} {O : ℕ → Set (Pt 4)} {s₁ κ η₀ : ℝ} (hO : ∀ j, IsOpen (O j))
    (hd : ∀ i j, i ≠ j → Disjoint (O i) (O j)) (hE : ∀ j, ∀ x ∈ O j, energy std g x = fluidT (g x) (f.ε x) (f.p x) (f.u x))
    (hC : ∀ j, ContDiffOn ℝ 2 g (O j)) {A : ℕ → Bool} {gA : Pt 4 → Mat4} {fA : Fluid} (h : Member G M g f O s₁ κ η₀ A gA fA) (j : ℕ) :
    ContDiffOn ℝ 2 gA (O j) ∧ (∀ x ∈ O j, energy std gA x = fluidT (gA x) (fA.ε x) (fA.p x) (fA.u x)) ∧
      (A j = true → ∀ x ∈ O j, fA.ε x ≤ f.ε x - κ) ∧ (A j = false → ∀ x ∈ O j, fA.ε x = f.ε x) := by
  cases hj : A j with
  | true => exact ⟨(h.smooth j hj).1, fun x hx => (h.inside j hj x hx).1, fun _ x hx => (h.inside j hj x hx).2.2.1, by simp⟩
  | false =>
    have h1 : ∀ x ∈ O j, ∀ i, A i = true → x ∉ O i := fun x hx i hi hxi => by
      have hij : i ≠ j := by rintro rfl; rw [hi] at hj; exact absurd hj (by simp)
      exact Set.disjoint_left.1 (hd i j hij) hxi hx
    have h2 := fun x hx => h.off x (h1 x hx)
    refine ⟨(hC j).congr fun x hx => (h2 x hx).1, fun x hx => ?_, by simp, fun _ x hx => (h2 x hx).2.1⟩
    obtain ⟨e1, e2, e3, -, -, e6⟩ := h2 x hx
    have h3 : gA =ᶠ[𝓝 x] g := by filter_upwards [(hO j).mem_nhds hx] with y hy using (h2 y hy).1
    rw [(energy_congr std h3).1, e1, e2, e3, e6]
    exact hE j x hx

/-! ## The definition and the theorem -/

/-- There is a `C²` isometry `ψ` of `(M, g₁)` onto `(M, g₂)`, `ψ^* g₂ = g₁`, that is the identity on `Z`. `ψ` is a bijection of `M` that is
twice continuously differentiable. A `C²` diffeomorphism of `M` is such a map; the inverse map is not mentioned. -/
def IsometricRel (M : Set (Pt 4)) (g₁ g₂ : Pt 4 → Mat4) (Z : Set (Pt 4)) : Prop :=
  ∃ ψ : Pt 4 → Pt 4, ContDiffOn ℝ 2 ψ M ∧ IsometryOn M g₁ g₂ ψ ∧ ∀ x ∈ Z, ψ x = x

/-- There is a `C²` isometry `ψ` of `(M, g₁)` onto `(M, g₂)` with `ψ(x₀) = x₀` and `Dψ(x₀) = 1`. -/
def IsometricAt (M : Set (Pt 4)) (g₁ g₂ : Pt 4 → Mat4) (x₀ : Pt 4) : Prop :=
  ∃ ψ : Pt 4 → Pt 4, ContDiffOn ℝ 2 ψ M ∧ IsometryOn M g₁ g₂ ψ ∧ ψ x₀ = x₀ ∧ fderiv ℝ ψ x₀ = ContinuousLinearMap.id ℝ (Pt 4)

/-- An isometry that is the identity on a non-empty open set `Z` has a point `x₀ ∈ Z` with `ψ(x₀) = x₀`, `Dψ(x₀) = 1`. -/
lemma IsometricRel.at {M Z : Set (Pt 4)} {g₁ g₂ : Pt 4 → Mat4} (h : IsometricRel M g₁ g₂ Z) (hZ : IsOpen Z) {x₀ : Pt 4} (hx₀ : x₀ ∈ Z) :
    IsometricAt M g₁ g₂ x₀ := by
  obtain ⟨ψ, h1, h2, h3⟩ := h
  refine ⟨ψ, h1, h2, h3 _ hx₀, ?_⟩
  have h4 : ψ =ᶠ[𝓝 x₀] id := by filter_upwards [hZ.mem_nhds hx₀] with y hy using h3 y hy
  rw [h4.fderiv_eq, fderiv_id]

lemma dM_of_fderiv {ψ : Pt 4 → Pt 4} {x : Pt 4} (hd : DifferentiableAt ℝ ψ x) (h : fderiv ℝ ψ x = ContinuousLinearMap.id ℝ (Pt 4)) :
    dM ψ x = 1 := by
  ext c a
  show pd std a (fun y => ψ y c) x = _
  rw [pd_std_eq hd, h]
  simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]

/-- The relation is not empty: every metric is isometric to itself relative to every set. -/
lemma isometricRel_refl (M Z : Set (Pt 4)) (g : Pt 4 → Mat4) : IsometricRel M g g Z := by
  refine ⟨id, contDiffOn_id, ⟨differentiableOn_id, Set.bijOn_id M, fun x _ a b => ?_⟩, fun x _ => rfl⟩
  have h : ∀ a c : Fin 4, pd std a (fun y : Pt 4 => id y c) x = if c = a then 1 else 0 := fun a c => by
    rw [pd_std_eq differentiableAt_id, fderiv_id]; simp [LinearMap.toMatrix'_apply, Pi.single_apply]
  simp only [h]
  simp

/-- A compact subset of a non-empty open set of `ℝ⁴` is not the whole set, so there are non-empty open sets `Z ⊆ M ∖ Q`. -/
lemma outside_nonempty {M Q : Set (Pt 4)} (hM : IsOpen M) (hne : M.Nonempty) (hQ : IsCompact Q) (hQM : Q ⊆ M) :
    IsOpen (M \ Q) ∧ (M \ Q).Nonempty := by
  refine ⟨hM.sdiff hQ.isClosed, Set.nonempty_iff_ne_empty.2 fun h => ?_⟩
  have h1 : M = Q := (Set.sdiff_eq_empty.1 h).antisymm hQM
  have h2 : M = Set.univ := IsClopen.eq_univ ⟨h1 ▸ hQ.isClosed, hM⟩ hne
  exact NormedSpace.unbounded_univ ℝ (Pt 4) (by rw [← h2, h1]; exact hQ.isBounded)

/-- **The abstract theorem.** `O_j` are good cells in `(M, g)`, `g` a `C^{1,1}` Lorentz metric; the metrics `g₁, g₂` are equal to `g` outside
`⋃ O_j`. In one cell `O_j` both are `C²` Lorentz metrics whose energy tensors are those of perfect fluids, with the energy densities `ε₁, ε₂`;
one of them is `ε` and the other one at most `ε - κ`, for a bounded function `ε` and `κ > 0`. Then there is no `C²` isometry of `(M, g₁)` onto
`(M, g₂)` with `ψ(x₀) = x₀`, `Dψ(x₀) = 1` at a point `x₀ ∈ M` outside the closure of `⋃ O_j`. The equation of state plays no role. -/
theorem cells_not_isometric {M : Set (Pt 4)} (hM : IsOpen M) {O : ℕ → Set (Pt 4)} (hO : GoodCells M O) {g g₁ g₂ : Pt 4 → Mat4}
    (hg : ∀ a b, C11On (fun x => g x a b) M) (hl : ∀ x ∈ M, IsLorentzian (g x)) (hg₁ : ∀ x, x ∉ ⋃ j, O j → g₁ x = g x)
    (hg₂ : ∀ x, x ∉ ⋃ j, O j → g₂ x = g x) {j : ℕ} (hne : (O j).Nonempty) (c₁ : ContDiffOn ℝ 2 g₁ (O j)) (c₂ : ContDiffOn ℝ 2 g₂ (O j))
    (l₁ : ∀ x ∈ O j, IsLorentzian (g₁ x)) (l₂ : ∀ x ∈ O j, IsLorentzian (g₂ x)) {ε₁ p₁ ε₂ p₂ : Pt 4 → ℝ} {u₁ u₂ : Pt 4 → Vec4}
    (e₁ : ∀ x ∈ O j, energy std g₁ x = fluidT (g₁ x) (ε₁ x) (p₁ x) (u₁ x) ∧ ip (g₁ x) (u₁ x) (u₁ x) = -1)
    (e₂ : ∀ x ∈ O j, energy std g₂ x = fluidT (g₂ x) (ε₂ x) (p₂ x) (u₂ x) ∧ ip (g₂ x) (u₂ x) (u₂ x) = -1)
    {ε : Pt 4 → ℝ} {E κ : ℝ} (hκ : 0 < κ) (hE : ∀ x ∈ O j, |ε x| ≤ E)
    (hε : (∀ x ∈ O j, ε₁ x ≤ ε x - κ ∧ ε₂ x = ε x) ∨ ∀ x ∈ O j, ε₁ x = ε x ∧ ε₂ x ≤ ε x - κ)
    {x₀ : Pt 4} (hx₀ : x₀ ∈ M \ closure (⋃ j, O j)) : ¬IsometricAt M g₁ g₂ x₀ := by
  rintro ⟨ψ, hψ, hi, h0, h1⟩
  have hOM : O j ⊆ M := subset_closure.trans (hO.closure_sub j)
  have hid := id_off hM hO hg hl hg₁ hg₂ hψ hi hx₀ h0
    (dM_of_fderiv ((hψ.contDiffAt (hM.mem_nhds hx₀.1)).differentiableAt (by simp)) h1)
  have hmap := maps_cell hM hO hψ.continuousOn hi.bij hid j
  have hiso : C2Iso (O j) (O j) ψ g₁ g₂ := by
    refine ⟨hO.isOpen j, hO.isOpen j, hψ.mono hOM, hmap, fun x hx => pull_matrix hi (hOM hx),
      fun x hx => ⟨(l₁ x hx).symm, (l₁ x hx).isUnit_det.ne_zero⟩, fun x hx => ⟨(l₂ x hx).symm, (l₂ x hx).isUnit_det.ne_zero⟩, fun a b => ?_⟩
    exact (contDiffOn_pi.1 (contDiffOn_pi.1 c₂ a) b).differentiableOn (by simp)
  -- step 3
  have key : ∀ x ∈ O j, ε₁ x = ε₂ (ψ x) := fun x hx => by
    have hy := hmap x hx
    exact (hiso.fluid hx (D2At.of_contDiffAt (c₁.contDiffAt ((hO.isOpen j).mem_nhds hx)))
      (D2At.of_contDiffAt (c₂.contDiffAt ((hO.isOpen j).mem_nhds hy))) (l₁ x hx) (e₁ x hx).1 (e₂ _ hy).1 (e₁ x hx).2 (e₂ _ hy).2).1
  -- step 4
  rcases hε with hε | hε
  · refine no_shift hne hmap hκ hE fun x hx => ?_
    rw [← (hε _ (hmap x hx)).2, ← key x hx]
    exact (hε x hx).1
  · refine no_shift (e := fun x => -ε x) hne hmap hκ (fun x hx => by rw [abs_neg]; exact hE x hx) fun x hx => ?_
    have h2 := (hε _ (hmap x hx)).2
    rw [← key x hx, (hε x hx).1] at h2
    linarith

/-- **Two different members of the family are not isometric** relative to a point outside the cells. -/
theorem member_not_isometric {G : Gas} {M Q : Set (Pt 4)} (hM : IsOpen M) {g : Pt 4 → Mat4} {f : Fluid} (hS : GasSolution G M g f)
    {O : ℕ → Set (Pt 4)} (hO : GoodCells M O) (hne : ∀ j, (O j).Nonempty) (hQ : IsCompact Q) (hQM : Q ⊆ M) (hOQ : ∀ j, O j ⊆ Q)
    (hE : ∀ j, ∀ x ∈ O j, energy std g x = fluidT (g x) (f.ε x) (f.p x) (f.u x)) (hC : ∀ j, ContDiffOn ℝ 2 g (O j)) {s₁ κ η₀ : ℝ}
    (hκ : 0 < κ) {A A' : ℕ → Bool} {gA gA' : Pt 4 → Mat4} {fA fA' : Fluid} (h : Member G M g f O s₁ κ η₀ A gA fA)
    (h' : Member G M g f O s₁ κ η₀ A' gA' fA') (hAA : A ≠ A') {x₀ : Pt 4} (hx₀ : x₀ ∈ M \ closure (⋃ j, O j)) :
    ¬IsometricAt M gA gA' x₀ := by
  have hdi : ∀ i j, i ≠ j → Disjoint (O i) (O j) := fun i j hij => (hO.disj i j hij).mono subset_closure subset_closure
  have hOM : ∀ j, O j ⊆ M := fun j => (hOQ j).trans hQM
  have hoff : ∀ {A : ℕ → Bool} {gA : Pt 4 → Mat4} {fA : Fluid}, Member G M g f O s₁ κ η₀ A gA fA → ∀ x, x ∉ ⋃ j, O j → gA x = g x :=
    fun h x hx => (h.off x fun j _ hj => hx (Set.mem_iUnion.2 ⟨j, hj⟩)).1
  obtain ⟨j, hj⟩ : ∃ j, A j ≠ A' j := Function.ne_iff.1 hAA
  obtain ⟨c1, c2, c3, c4⟩ := member_cell hO.isOpen hdi hE hC h j
  obtain ⟨c1', c2', c3', c4'⟩ := member_cell hO.isOpen hdi hE hC h' j
  obtain ⟨E, -, hEb⟩ := energy_bdd_on_compact hS hQ hQM
  refine cells_not_isometric hM hO hS.c11 hS.lorentz (hoff h) (hoff h') (hne j) c1 c1' (fun x hx => h.sol.lorentz x (hOM j hx))
    (fun x hx => h'.sol.lorentz x (hOM j hx)) (fun x hx => ⟨c2 x hx, h.sol.unit x (hOM j hx)⟩)
    (fun x hx => ⟨c2' x hx, h'.sol.unit x (hOM j hx)⟩) hκ (fun x hx => hEb x (hOQ j hx)) ?_ hx₀
  cases hA : A j with
  | true =>
    have hA' : A' j = false := by rw [hA] at hj; simpa using hj.symm
    exact Or.inl fun x hx => ⟨c3 hA x hx, c4' hA' x hx⟩
  | false =>
    have hA' : A' j = true := by rw [hA] at hj; simpa using hj.symm
    exact Or.inr fun x hx => ⟨c4 hA x hx, c3' hA' x hx⟩

section
variable {G : Gas} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {f : Fluid} {F : Pt 4 → ℝ} {U : Set (Pt 4)}
    {gb : Pt 4 → Mat4} {zb : Pt 4 → ℝ × ℝ} {ub : Pt 4 → Vec4} {za : Pt 4 → ℝ × ℝ} {ua : Pt 4 → Vec4} {q : Pt 4}

/-- **The conclusion of the theorem on gases together with item (iv)**, at the point `q` of the surface `F = 0`, with the entropy value `s₁`. In every
neighbourhood `N` of `q` there are disjoint nonempty open sets `O_0, O_1, …` in `F > 0`, contained in a compact subset `Q` of `M ∩ N`,
and `κ > 0`, such that for every `η₀ > 0` there is one pair `(g', f')` with: for every sequence `A` of zeros and ones the pair `(g_A, f_A)`
that is `(g', f')` in the `O_j` with `A_j = 1` and `(g, f)` elsewhere is a solution with the properties in `Member`. For `A ≠ A'`
there is no `C²` isometry of `(M, g_A)` onto `(M, g_{A'})` with `ψ(x₀) = x₀`, `Dψ(x₀) = 1` at a point `x₀ ∈ M` outside the closure of
`⋃ O_j`, and so none that is the identity on a non-empty open set outside this closure. -/
def BurstsIsom (G : Gas) (M : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid) (F : Pt 4 → ℝ) (q : Pt 4) (s₁ : ℝ) : Prop :=
  ∀ N ∈ 𝓝 q, ∃ (O : ℕ → Set (Pt 4)) (Q : Set (Pt 4)) (κ : ℝ), 0 < κ ∧ IsCompact Q ∧ Q ⊆ M ∩ N ∧
    (∀ j, IsOpen (O j) ∧ (O j).Nonempty ∧ O j ⊆ Q ∧ ∀ x ∈ O j, 0 < F x) ∧
    (∀ i j, i ≠ j → Disjoint (closure (O i)) (closure (O j))) ∧
    ∀ η₀ > 0, ∃ (g' : Pt 4 → Mat4) (f' : Fluid),
      (∀ A, Member G M g f O s₁ κ η₀ A (mix (on O A) g' g) (f'.mix (on O A) f)) ∧
      ∀ A A', A ≠ A' →
        (∀ x₀ ∈ M \ closure (⋃ j, O j), ¬IsometricAt M (mix (on O A) g' g) (mix (on O A') g' g) x₀) ∧
        ∀ Z : Set (Pt 4), IsOpen Z → Z.Nonempty → Z ⊆ M \ closure (⋃ j, O j) →
          ¬IsometricRel M (mix (on O A) g' g) (mix (on O A') g' g) Z

/-- **Theorem 3.7 of paper 2 for gases, main part, with item (iv).** `(g, f)` is a solution of Einstein's equations with the gas `G` on the connected open set `M ⊆ ℝ⁴`, shocks
allowed, `q ∈ M` is a shock point, and condition (W) holds at `q` with an entropy value `s₁` between the entropies ahead of and behind
the shock. Then the conclusion `BurstsIsom` holds: a continuum of solutions, no two of which are related by a `C²` isometry that is the
identity on some non-empty open set outside the closure of the changed cells. -/
theorem not_isometric (hM : IsOpen M) (hMc : IsPreconnected M) (hS : GasSolution G M g f) (hq : q ∈ M)
    (h : ShockPoint G g f F U gb zb ub za ua q) {s₁ : ℝ} {z' : ℝ × ℝ} (h1 : G.s (za q) < s₁) (h2 : s₁ < G.s (zb q))
    (hW : G.CondW (zb q) s₁ z') : BurstsIsom G M g f F q s₁ := by
  intro N hN
  obtain ⟨r, hr, hrU, ha⟩ := h.ahead hM hS hq h1
  obtain ⟨O, Q, κ, hκ, hQ, hQM, hO, -, hgood, hE, hC, H⟩ := family_cells boundaryStep hM hS hq
    (h.behind.mono Metric.isOpen_ball (Metric.mem_ball_self hr) hrU) h2 hW ha hN
  have hg := hgood hMc
  refine ⟨O, Q, κ, hκ, hQ, hQM, hO, hg.disj, fun η₀ hη₀ => ?_⟩
  obtain ⟨g', f', hm⟩ := H η₀ hη₀
  have key : ∀ A A', A ≠ A' → ∀ x₀ ∈ M \ closure (⋃ j, O j), ¬IsometricAt M (mix (on O A) g' g) (mix (on O A') g' g) x₀ :=
    fun A A' hAA x₀ hx₀ => member_not_isometric hM hS hg (fun j => (hO j).2.1) hQ (fun x hx => (hQM hx).1) (fun j => (hO j).2.2.1) hE hC
      hκ (hm A) (hm A') hAA hx₀
  refine ⟨g', f', hm, fun A A' hAA => ⟨key A A' hAA, ?_⟩⟩
  rintro Z hZ ⟨x₀, hx₀⟩ hZs hiso
  exact key A A' hAA x₀ (hZs hx₀) (hiso.at hZ hx₀)

/-- **Short form.** In every neighbourhood `N` of the shock point there is a compact set `Q ⊆ M ∩ N` such that for every `η₀ > 0` there are
solutions `(gs σ, fs σ)`, one for each sequence `σ` of zeros and ones, equal to the given one outside `Q`, `η₀`-near to it in `C¹`, and for
`σ ≠ σ'` there is no `C²` isometry of `(M, gs σ)` onto `(M, gs σ')` that is the identity on some non-empty open subset of `M ∖ Q`. This is
`Shock.continuum_not_isometric` without the hypothesis on the energy densities, and with an arbitrary small open set in place of
`M ∖ Q`. -/
theorem BurstsIsom.short {s₁ : ℝ} (h : BurstsIsom G M g f F q s₁) {N : Set (Pt 4)} (hN : N ∈ 𝓝 q) :
    ∃ Q ⊆ M ∩ N, IsCompact Q ∧ ∀ η₀ > 0, ∃ (gs : (ℕ → Bool) → Pt 4 → Mat4) (fs : (ℕ → Bool) → Fluid),
      (∀ σ, (gs σ, fs σ) ∈ SolutionsOutside G M g f Q ∧ ∀ x ∈ M, C1Le std g (gs σ) x η₀) ∧
      ∀ σ σ', σ ≠ σ' → ∀ Z : Set (Pt 4), IsOpen Z → Z.Nonempty → Z ⊆ M \ Q → ¬IsometricRel M (gs σ) (gs σ') Z := by
  obtain ⟨O, Q, κ, -, hQ, hQM, hO, -, H⟩ := h N hN
  refine ⟨Q, hQM, hQ, fun η₀ hη₀ => ?_⟩
  obtain ⟨g', f', hm, hn⟩ := H η₀ hη₀
  refine ⟨fun A => mix (on O A) g' g, fun A => f'.mix (on O A) f, fun A => ⟨⟨(hm A).sol, fun x hx =>
    (hm A).off x fun j _ hj => hx ((hO j).2.2.1 hj)⟩, (hm A).close⟩, fun A A' hAA Z hZ hZn hZQ => (hn A A' hAA).2 Z hZ hZn fun x hx => ?_⟩
  exact ⟨(hZQ hx).1, fun h1 => (hZQ hx).2 (closure_minimal (Set.iUnion_subset fun j => (hO j).2.2.1) hQ.isClosed h1)⟩

/-- **Item (iv) together with Lemma 3.6 of paper 2.** For every shock, however weak, for which `∂p/∂ε|_n` at the state behind the shock lies strictly between
`1/3` and `2/3 - c_s²`. -/
theorem not_isometric_of_lemma (hM : IsOpen M) (hMc : IsPreconnected M) (hS : GasSolution G M g f) (hq : q ∈ M)
    (h : ShockPoint G g f F U gb zb ub za ua q)
    (hW : (1 / 3 < G.pε (zb q) ∧ G.pε (zb q) < 2 / 3 - G.cs2 (zb q)) ∨
      (2 / 3 - G.cs2 (zb q) < G.pε (zb q) ∧ G.pε (zb q) < 1 / 3)) :
    ∃ s₁, G.s (za q) < s₁ ∧ s₁ < G.s (zb q) ∧ BurstsIsom G M g f F q s₁ := by
  obtain ⟨s₁, z', k1, k2, k3⟩ := G.exists_condW h.behind.state hW h.jump
  exact ⟨s₁, k1, k2, not_isometric hM hMc hS hq h k1 k2 k3⟩
end

end Isom
end Flexibility
