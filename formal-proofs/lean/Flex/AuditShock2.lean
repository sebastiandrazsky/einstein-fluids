import Flex.IsomSanity
import Flex.AuditSmooth1
import Flex.ExactConstant
import Flex.ExactFamily

/-!
# More tests of the theorem on shocks, and the example in air in one statement

The file was written separately from `Shock*.lean`, `Isom*.lean`, `Exact*.lean`, in order to test the statements there.

* `air_all`: the example in air in ONE statement: the states, the shock, `BurstsAt`, `BurstsIsom` and the conclusion of
  `continuum_not_isometric`, for the same solution. The statements of `ShockAir.lean` and `IsomAir.lean` do not say that the solution has
  a shock; that is only in their proofs.
* `no_burst_without_shock`: a test that `BurstsAt` and `BurstsIsom` are not true for a trivial reason. If the entropy per particle has the
  same value `s₀` everywhere (so nothing makes entropy), and the velocity is continuous at `q`, both are FALSE at `q` for every
  `s₁ ≠ s₀`, and `Bursts` is false if `s₀` is not between the two entropies.
* `air_without_shock`: such a solution exists: the side of the example ahead of the shock.
* `no_bursts_at_vacuum`: both are false in vacuum. `condW_false`: (W) is false for `Γ = 4/3`.
* `NotIsometricFamily.ne`: the conclusion of `continuum_not_isometric` is false for a family with the same metric and almost everywhere the
  same density. So the trivial proof of the statement `continuum_of_solutions` does not work here.
* The axioms of the main theorems.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace AuditShock2
open Flexibility Flexibility.Shock Flexibility.Isom

variable {G : Gas} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {f : Fluid} {F : Pt 4 → ℝ} {q : Pt 4} {s₀ s₁ : ℝ}

/-- The conclusion of `continuum_not_isometric`, as a definition. -/
def NotIsometricFamily (G : Gas) (M : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid) (q : Pt 4) : Prop :=
  ∀ N ∈ 𝓝 q, ∃ Q ⊆ M ∩ N, IsCompact Q ∧ ∀ η₀ > 0, ∃ (gs : (ℕ → Bool) → Pt 4 → Mat4) (fs : (ℕ → Bool) → Fluid),
    (∀ σ, (gs σ, fs σ) ∈ SolutionsOutside G M g f Q ∧ ∀ x ∈ M, C1Le std g (gs σ) x η₀) ∧
    ∀ σ σ', σ ≠ σ' → ¬∃ ψ, IsometryOn M (gs σ) (gs σ') ψ ∧ (∀ x ∈ M \ Q, ψ x = x) ∧
      ∀ᵐ x, x ∈ Q → (fs σ).ε x = (fs σ').ε (ψ x)

/-! ## 1. The example in one statement -/

/-- **The example in air, complete.** There is one solution of Einstein's equations on a connected open set, with the two states of
`ShockAir.lean` on the two sides of the surface `x¹ = 0`, every point of this surface is a shock point, and at every such point all three conclusions
hold, the first two with one number `s₁` between the entropies of the two states. No hypothesis is left. -/
theorem air_all : ∃ s₁, air.s airA < s₁ ∧ s₁ < air.s airB ∧ ∃ (M U : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid)
    (gb : Pt 4 → Mat4) (zb : Pt 4 → ℝ × ℝ) (ub : Pt 4 → Vec4) (za : Pt 4 → ℝ × ℝ) (ua : Pt 4 → Vec4),
    IsOpen M ∧ IsConnected M ∧ GasSolution air M g f ∧ ∀ x : Pt 4, x 1 = 0 → x ∈ M ∧
      (za x = airA ∧ ua x 1 = 3 / 4 ∧ zb x = airB ∧ ub x 1 = 12 / 35) ∧
      ShockPoint air g f (fun x => x 1) U gb zb ub za ua x ∧ BurstsAt air M g f (fun x => x 1) x s₁ ∧
      BurstsIsom air M g f (fun x => x 1) x s₁ ∧ NotIsometricFamily air M g f x := by
  obtain ⟨s₁, z', k1, k2, k3⟩ := air.exists_condW airB_mem (Or.inl (ideal_cond (by norm_num) (by norm_num)
    ((ideal_cond_air airB_mem).2 (lt_of_eq_of_lt airB_p (by norm_num [airB]))))) air_entropy
  obtain ⟨M, g, f, gb, zb, ub, za, ua, hM, hS, h⟩ := air_shock
  have h0 : (0 : Pt 4) ∈ M := (h 0 rfl).1
  have hs : connectedComponentIn M 0 ⊆ M := connectedComponentIn_subset M 0
  have hp : {x : Pt 4 | x 1 = 0} ⊆ connectedComponentIn M 0 :=
    isPreconnected_plane.subset_connectedComponentIn (show (0 : Pt 4) 1 = 0 from rfl) fun x hx => (h x hx).1
  have hS' := solution_mono hS hs
  have hM' := hM.connectedComponentIn (x := 0)
  refine ⟨s₁, k1, k2, connectedComponentIn M 0, M, g, f, gb, zb, ub, za, ua, hM', ⟨⟨0, mem_connectedComponentIn h0⟩,
    isPreconnected_connectedComponentIn⟩, hS', fun x hx => ?_⟩
  obtain ⟨-, h2, h4⟩ := h x hx
  have hB : BurstsAt air (connectedComponentIn M 0) g f (fun x => x 1) x s₁ :=
    Shock.bursts_at hM' hS' (hp hx) h4 (by rw [h2.1]; exact k1) (by rw [h2.2.2.1]; exact k2) (by rw [h2.2.2.1]; exact k3)
  exact ⟨hp hx, h2, h4, hB, Isom.not_isometric hM' isPreconnected_connectedComponentIn hS' (hp hx) h4
    (by rw [h2.1]; exact k1) (by rw [h2.2.2.1]; exact k2) (by rw [h2.2.2.1]; exact k3), fun N hN => hB.not_isometric hM' hS' hN⟩

/-! ## 2. Without a shock the conclusions are false -/

/-- A test function `≥ 0` on `M` whose derivative on the compact set `Q` is a given linear form. -/
lemma exists_test {Q : Set (Pt 4)} (hM : IsOpen M) (hQ : IsCompact Q) (hQM : Q ⊆ M) (l : Pt 4 →L[ℝ] ℝ) :
    ∃ φ : Pt 4 → ℝ, IsTest M φ ∧ (∀ x, 0 ≤ φ x) ∧ ∀ x ∈ Q, fderiv ℝ φ x = l := by
  obtain ⟨χ, c1, c2, c3, c4, V, hV, hQV, c5⟩ := exists_cutoff hQ hM hQM
  obtain ⟨C, hC⟩ := c3.exists_bound_of_continuousOn l.continuous.continuousOn
  have hl : ContDiff ℝ ∞ fun x => C + l x := contDiff_const.add l.contDiff
  refine ⟨fun x => χ x * (C + l x), ⟨c1.mul hl, HasCompactSupport.mul_right c3, (tsupport_mul_subset_left).trans c4⟩, fun x => ?_, fun x hx => ?_⟩
  · by_cases h : x ∈ tsupport χ
    · have h1 := hC x h
      rw [Real.norm_eq_abs] at h1
      exact mul_nonneg (c2 x).1 (by linarith [neg_abs_le (l x)])
    · simp only [image_eq_zero_of_notMem_tsupport h, zero_mul, le_refl]
  · have h1 : (fun x => χ x * (C + l x)) =ᶠ[𝓝 x] fun x => C + l x := by
      filter_upwards [hV.mem_nhds (hQV hx)] with y hy
      rw [c5 y hy, one_mul]
    rw [h1.fderiv_eq, fderiv_const_add, l.fderiv]

/-- The core. The entropy has the value `s₀` on `M`, and `l` is a time function near the compact set `Q`: `l(u) > 0`. Then no solution of
the family can have the entropy `s₁ ≠ s₀` in `O_0 ⊆ Q` and be equal to the given one elsewhere. -/
theorem no_member (hM : IsOpen M) (hS : GasSolution G M g f) (hs : ∀ x ∈ M, f.s x = s₀) (h01 : s₁ ≠ s₀) {O : ℕ → Set (Pt 4)}
    {Q : Set (Pt 4)} {κ η₀ : ℝ} (hκ : 0 < κ) (hQ : IsCompact Q) (hQM : Q ⊆ M) (hO : IsOpen (O 0)) (hne : (O 0).Nonempty) (hOQ : O 0 ⊆ Q)
    {l : Pt 4 →L[ℝ] ℝ} (hl : ∀ x ∈ Q, 0 < l (f.u x)) {A : ℕ → Bool} (hA0 : A 0 = true) (hA : ∀ j, A j = true → j = 0)
    {gA : Pt 4 → Mat4} {fA : Fluid} (m : Member G M g f O s₁ κ η₀ A gA fA) : False := by
  have hoff : ∀ x, x ∉ O 0 → gA x = g x ∧ fA.ε x = f.ε x ∧ fA.p x = f.p x ∧ fA.n x = f.n x ∧ fA.s x = f.s x ∧ fA.u x = f.u x :=
    fun x hx => m.off x fun j hj => by rw [hA j hj]; exact hx
  have hin := m.inside 0 hA0
  have hOM := hOQ.trans hQM
  -- the current of the member through `O 0`, measured with `l`
  set D : Pt 4 → ℝ := fun x => l (dens gA fA.J x) with hD
  set E : Pt 4 → ℝ := fun x => l (dens g f.J x) with hE
  -- 1. the entropy of the member
  have e1 : ∀ k : Pt 4 →L[ℝ] ℝ, ∫ x in O 0, (s₁ - s₀) * k (dens gA fA.J x) ≤ 0 := fun k => by
    obtain ⟨φ, h1, h2, h3⟩ := exists_test hM hQ hQM k
    refine le_of_eq_of_le ?_ ((m.sol.excess_div hM s₀).le φ h1 h2)
    rw [← integral_indicator hO.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (O 0).indicator (fun x => (s₁ - s₀) * k (dens gA fA.J x)) x = fderiv ℝ φ x (excess gA fA s₀ x)
    by_cases hx : x ∈ O 0
    · rw [Set.indicator_of_mem hx, h3 x (hOQ hx), excess, (hin x hx).2.1, map_smul, smul_eq_mul]
    · rw [Set.indicator_of_notMem hx, excess, (hoff x hx).2.2.2.2.1]
      by_cases hxM : x ∈ M
      · rw [hs x hxM, sub_self, zero_smul, map_zero]
      · have h4 : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxM (h1.2.2 (tsupport_fderiv_subset ℝ h))
        rw [h4]; rfl
  have e2 : ∫ x in O 0, D x = 0 := by
    have h1 := e1 l
    have h2 := e1 (-l)
    simp only [_root_.neg_apply, mul_neg, integral_neg, integral_const_mul] at h1 h2
    have h3 : (s₁ - s₀) * ∫ x in O 0, D x = 0 := le_antisymm h1 (by linarith)
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h01)
  -- 2. the particles of the two solutions
  obtain ⟨φ, h1, h2, h3⟩ := exists_test hM hQ hQM l
  have hint : ∀ {g : Pt 4 → Mat4} {f : Fluid}, GasSolution G M g f → Integrable (fun x => fderiv ℝ φ x (dens g f.J x)) := fun h => by
    simp only [fderiv_eq_sum_pd]
    refine integrable_finsetSum _ fun a _ => ?_
    have h4 := isTest_pd std h1 a
    exact locInt_mul (h.particles.locInt a) h4.1.continuous h4.2.1 h4.2.2
  have hz : ∀ {g : Pt 4 → Mat4} {f : Fluid}, GasSolution G M g f → ∫ x, fderiv ℝ φ x (dens g f.J x) = 0 := fun h => by
    simp only [fderiv_eq_sum_pd]
    exact h.particles.eq φ h1
  have e3 : ∫ x in O 0, (D x - E x) = 0 := by
    have h4 : ∫ x, (fderiv ℝ φ x (dens gA fA.J x) - fderiv ℝ φ x (dens g f.J x)) = 0 := by
      rw [integral_sub (hint m.sol) (hint hS), hz m.sol, hz hS, sub_zero]
    rw [← h4, ← integral_indicator hO.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (O 0).indicator (fun x => D x - E x) x = _
    by_cases hx : x ∈ O 0
    · rw [Set.indicator_of_mem hx]; simp only [h3 x (hOQ hx), hD, hE]
    · obtain ⟨k1, -, -, k4, -, k6⟩ := hoff x hx
      have k7 : dens gA fA.J x = dens g f.J x := by ext a; simp only [dens, Fluid.J, k1, k4, k6]
      rw [Set.indicator_of_notMem hx]; simp only [k7, sub_self]
  have hintO : ∀ {g : Pt 4 → Mat4} {f : Fluid}, GasSolution G M g f → IntegrableOn (fun x => l (dens g f.J x)) (O 0) := fun h =>
    ((hint h).integrableOn (s := O 0)).congr_fun (fun x hx => by simp only [h3 x (hOQ hx)]) hO.measurableSet
  have e4 : ∫ x in O 0, E x = 0 := by
    rw [integral_sub (hintO m.sol) (hintO hS), e2, zero_sub, neg_eq_zero] at e3
    exact e3
  -- 3. but the current of the given solution is positive
  have hpos : ∀ x ∈ O 0, 0 < E x := fun x hx => by
    have k1 : κ ≤ f.n x := by
      have k2 := (hin x hx).2.2.2.2.1
      have k3 : 0 ≤ fA.n x := by
        rcases m.sol.law x (hOM hx) with ⟨k3, -, -⟩ | ⟨-, -, k3⟩
        · exact (G.n_pos _ k3).le
        · exact k3.ge
      linarith
    have k4 : dens g f.J x = (√|(g x).det| * f.n x) • f.u x := by
      ext a; simp only [dens, Fluid.J, Pi.smul_apply, smul_eq_mul]; ring
    show 0 < l (dens g f.J x)
    rw [k4, map_smul, smul_eq_mul]
    have k5 : 0 < √|(g x).det| := Real.sqrt_pos.2 (abs_pos.2 (hS.lorentz x (hOM hx)).isUnit_det.ne_zero)
    exact mul_pos (mul_pos k5 (hκ.trans_le k1)) (hl x (hOQ hx))
  have h5 := (setIntegral_pos_iff_support_of_nonneg_ae (μ := volume) (s := O 0) (f := E)
    ((ae_restrict_iff' hO.measurableSet).2 (Eventually.of_forall fun x hx => (hpos x hx).le)) (hintO hS)).2
    ((hO.measure_pos volume hne).trans_le (measure_mono fun x hx => ⟨(hpos x hx).ne', hx⟩))
  exact h5.ne' e4

/-- Near a point at which the velocity is continuous there is a linear time function. -/
lemma exists_time (hS : GasSolution G M g f) (hq : q ∈ M) (hu : ContinuousAt f.u q) :
    ∃ (l : Pt 4 →L[ℝ] ℝ) (N : Set (Pt 4)), N ∈ 𝓝 q ∧ ∀ x ∈ N, 0 < l (f.u x) := by
  let L : Pt 4 →ₗ[ℝ] ℝ :=
    { toFun := fun v => -ip (g q) (f.u q) v
      map_add' := fun v w => by simp only [ip, Matrix.mulVec_add, dotProduct_add]; ring
      map_smul' := fun c v => by simp only [ip, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
  let l : Pt 4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap L
  have h1 : 0 < l (f.u q) := by
    show 0 < -ip (g q) (f.u q) (f.u q)
    rw [hS.unit q hq]; norm_num
  exact ⟨l, _, (l.continuous.continuousAt.comp hu).eventually (lt_mem_nhds h1), fun x hx => hx⟩

/-- **No burst without a shock.** If the entropy per particle has the same value `s₀` on `M` and the velocity is continuous at `q`, then
`BurstsAt` is false at `q` for every `s₁ ≠ s₀`. The surface `F` is arbitrary. -/
theorem no_burst_without_shock (hM : IsOpen M) (hS : GasSolution G M g f) (hs : ∀ x ∈ M, f.s x = s₀) (hq : q ∈ M)
    (hu : ContinuousAt f.u q) (h01 : s₁ ≠ s₀) : ¬BurstsAt G M g f F q s₁ := by
  intro h
  obtain ⟨l, N, hN, hl⟩ := exists_time hS hq hu
  obtain ⟨O, Q, κ, hκ, hQ, hQM, hO, -, H⟩ := h N hN
  obtain ⟨g', f', h1, -⟩ := H 1 one_pos
  exact no_member hM hS hs h01 hκ hQ (fun x hx => (hQM hx).1) (hO 0).1 (hO 0).2.1 (hO 0).2.2.1 (fun x hx => hl x (hQM hx).2)
    (A := fun j => decide (j = 0)) (by simp) (fun j hj => by simpa using hj) (h1 _)

/-- The same for the conclusion `BurstsIsom`. -/
theorem no_burstIsom_without_shock (hM : IsOpen M) (hS : GasSolution G M g f) (hs : ∀ x ∈ M, f.s x = s₀) (hq : q ∈ M)
    (hu : ContinuousAt f.u q) (h01 : s₁ ≠ s₀) : ¬BurstsIsom G M g f F q s₁ := by
  intro h
  obtain ⟨l, N, hN, hl⟩ := exists_time hS hq hu
  obtain ⟨O, Q, κ, hκ, hQ, hQM, hO, -, H⟩ := h N hN
  obtain ⟨g', f', h1, -⟩ := H 1 one_pos
  exact no_member hM hS hs h01 hκ hQ (fun x hx => (hQM hx).1) (hO 0).1 (hO 0).2.1 (hO 0).2.2.1 (fun x hx => hl x (hQM hx).2)
    (A := fun j => decide (j = 0)) (by simp) (fun j hj => by simpa using hj) (h1 _)

/-- The same for the weak form `Bursts`, if `s₀` is not strictly between the two given entropies. -/
theorem no_bursts_without_shock {sₐ s_b : ℝ} (hM : IsOpen M) (hS : GasSolution G M g f) (hs : ∀ x ∈ M, f.s x = s₀) (hq : q ∈ M)
    (hu : ContinuousAt f.u q) (h0 : s₀ ≤ sₐ ∨ s_b ≤ s₀) : ¬Bursts G M g f F q sₐ s_b := by
  rintro ⟨s₁, k1, k2, h⟩
  have h01 : s₁ ≠ s₀ := by rcases h0 with h0 | h0 <;> intro h' <;> linarith
  obtain ⟨l, N, hN, hl⟩ := exists_time hS hq hu
  obtain ⟨O, Q, κ, hκ, hQ, hQM, hO, -, H⟩ := h N hN
  obtain ⟨gA, fA, h1, -⟩ := H 1 one_pos
  exact no_member hM hS hs h01 hκ hQ (fun x hx => (hQM hx).1) (hO 0).1 (hO 0).2.1 (hO 0).2.2.1 (fun x hx => hl x (hQM hx).2)
    (A := fun j => decide (j = 0)) (by simp) (fun j hj => by simpa using hj) (h1 _)

/-- **The hypotheses of the test can be satisfied**: a solution with air and `n > 0` on a non-empty open set, namely the side ahead of the
shock of `air_shock` alone. At every point of it, for every surface and every `s₁` other than its entropy, both conclusions are false. -/
theorem air_without_shock : ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid), IsOpen M ∧ M.Nonempty ∧ GasSolution air M g f ∧
    (∀ x ∈ M, 0 < f.n x) ∧ ∀ q ∈ M, ∀ (F : Pt 4 → ℝ) (s₁ : ℝ), s₁ ≠ air.s airA →
      ¬BurstsAt air M g f F q s₁ ∧ ¬BurstsIsom air M g f F q s₁ := by
  have hca : air.cs2 airA * (1 + (3 / 4 : ℝ) ^ 2) ≠ (3 / 4) ^ 2 := by
    rw [ideal_cs2 _ airA_mem]
    show 7 / 5 * air.p airA / (416 / 17 + air.p airA) * _ ≠ _
    rw [airA_p]; norm_num
  have hcb : air.cs2 airB * (1 + (12 / 35 : ℝ) ^ 2) ≠ (12 / 35) ^ 2 := by
    rw [ideal_cs2 _ airB_mem]
    show 7 / 5 * air.p airB / (1045 / 17 + air.p airB) * _ ≠ _
    rw [airB_p]; norm_num
  have momentum : (airA.1 + air.p airA) * (3 / 4) ^ 2 + air.p airA = (airB.1 + air.p airB) * (12 / 35) ^ 2 + air.p airB := by
    rw [airA_p, airB_p]; norm_num [airA, airB]
  have energy : (airA.1 + air.p airA) * (3 / 4) * √(1 + (3 / 4) ^ 2) = (airB.1 + air.p airB) * (12 / 35) * √(1 + (12 / 35) ^ 2) := by
    rw [airA_p, airB_p, sqrtA, sqrtB]; norm_num [airA, airB]
  have particles : airA.2 * (3 / 4) = airB.2 * (12 / 35) := by norm_num [airA, airB]
  obtain ⟨α₀, a₀, b₀, h1, h2⟩ := exists_initial (8 * Real.pi * ((airA.1 + air.p airA) * (3 / 4) ^ 2 + air.p airA))
    (8 * Real.pi * ((airA.1 + air.p airA) * (3 / 4) * √(1 + (3 / 4) ^ 2)))
  obtain ⟨r, hr, α, β, a, b, z, q, h, e1, e2, e3, e4, e5, e6⟩ := exists_side air airA_mem (by norm_num) hca (β₀ := 0) h1 h2
  rw [momentum] at h1
  rw [energy] at h2
  obtain ⟨r', hr', α', β', a', b', z', q', h', e1', e2', e3', e4', e5', e6'⟩ :=
    exists_side air airB_mem (by norm_num) hcb (β₀ := 0) h1 h2
  have P : Pair air (min r r') (air.s airA) α β a b z q (air.s airB) α' β' a' b' z' q' :=
    ⟨lt_min hr hr', h.mono (min_le_left _ _), h'.mono (min_le_right _ _), by rw [e1, e1'], by rw [e2, e2'], by rw [e3, e3'],
      by rw [e4, e4'], by rw [e5, e6, e5', e6', particles], air_entropy⟩
  have hS := P.solution
  set R := min r r' with hR
  have hR0 : 0 < R := P.r_pos
  set M := strip R ∩ {x : Pt 4 | x 1 < 0} with hM
  have hlt : IsOpen {x : Pt 4 | x 1 < 0} := isOpen_lt (continuous_apply 1) continuous_const
  have hMo : IsOpen M := (isOpen_strip R).inter hlt
  have hS' := solution_mono hS (M' := M) Set.inter_subset_left
  have hs : ∀ x ∈ M, (halfFluid (sideFluid air (air.s airA) α z q) (sideFluid air (air.s airB) α' z' q')).s x = air.s airA :=
    fun x hx => half_neg hx.2
  have hu : ∀ x ∈ M, ContinuousAt (halfFluid (sideFluid air (air.s airA) α z q) (sideFluid air (air.s airB) α' z' q')).u x := fun x hx => by
    have k1 := comp_strip P.left.smooth_vel
    refine (k1.continuousOn.continuousAt ((isOpen_strip R).mem_nhds hx.1)).congr ?_
    filter_upwards [hlt.mem_nhds hx.2] with y hy
    show _ = half (sideFluid air (air.s airA) α z q).u (sideFluid air (air.s airB) α' z' q').u y
    rw [half_neg hy]; rfl
  refine ⟨M, _, _, hMo, ⟨fun _ => -(R / 2), ⟨by linarith, by linarith⟩, by show -(R / 2) < 0; linarith⟩, hS', fun x hx => ?_,
    fun x hx F s₁ hne => ⟨no_burst_without_shock hMo hS' hs hx (hu x hx) hne, no_burstIsom_without_shock hMo hS' hs hx (hu x hx) hne⟩⟩
  have k1 : (halfFluid (sideFluid air (air.s airA) α z q) (sideFluid air (air.s airB) α' z' q')).n x = (z (x 1)).2 := half_neg hx.2
  rw [k1]
  exact air.n_pos _ (P.left.state _ hx.1)

/-- **Both conclusions are false in vacuum**, for every `s₁`. -/
theorem no_bursts_at_vacuum (hn : ∀ x, f.n x = 0) : ¬BurstsAt G M g f F q s₁ ∧ ¬BurstsIsom G M g f F q s₁ := by
  refine ⟨fun h => AuditSmooth.no_bursts_vacuum hn (h.bursts (sₐ := s₁ - 1) (s_b := s₁ + 1) (by linarith) (by linarith)), fun h => ?_⟩
  obtain ⟨O, Q, κ, hκ, -, hQM, hO, -, H⟩ := h Set.univ univ_mem
  obtain ⟨g', f', h1, -⟩ := H 1 one_pos
  obtain ⟨x, hx⟩ := (hO 0).2.1
  have h2 := ((h1 fun _ => true).inside 0 rfl x hx).2.2.2.2.1
  have h3 := (h1 fun _ => true).sol.law x (hQM ((hO 0).2.2.1 hx)).1
  rw [hn x] at h2
  rcases h3 with ⟨h3, -, -⟩ | ⟨-, -, h3⟩
  · have := G.n_pos _ h3
    simp only at this
    linarith
  · linarith

/-- Condition (W) is not always true: for the ideal gas with `Γ = 4/3` it is false for every state and every entropy value, because there
`ε - 3p = n`. -/
theorem condW_false (h : (1:ℝ) < 4 / 3) (z z' : ℝ × ℝ) (s₁ : ℝ) : ¬(idealGas (4 / 3) h).CondW z s₁ z' := fun H => by
  have h1 : z'.1 - 3 * ((4 / 3 - 1) * (z'.1 - z'.2)) = z.1 - 3 * ((4 / 3 - 1) * (z.1 - z.2)) := H.trace
  have h2 := H.n_lt
  linarith

/-! ## 3. The trivial family is excluded -/

/-- In a family as in `continuum_not_isometric` no two members have the same metric on `M` and almost everywhere the same density. -/
theorem NotIsometricFamily.ne (h : NotIsometricFamily G M g f q) {N : Set (Pt 4)} (hN : N ∈ 𝓝 q) {η₀ : ℝ} (hη : 0 < η₀) :
    ∃ Q ⊆ M ∩ N, IsCompact Q ∧ ∃ (gs : (ℕ → Bool) → Pt 4 → Mat4) (fs : (ℕ → Bool) → Fluid),
      (∀ σ, (gs σ, fs σ) ∈ SolutionsOutside G M g f Q ∧ ∀ x ∈ M, C1Le std g (gs σ) x η₀) ∧
      ∀ σ σ', σ ≠ σ' → ¬((∀ x ∈ M, gs σ x = gs σ' x) ∧ ∀ᵐ x, x ∈ Q → (fs σ).ε x = (fs σ').ε x) := by
  obtain ⟨Q, hQ1, hQ2, H⟩ := h N hN
  obtain ⟨gs, fs, h1, h2⟩ := H η₀ hη
  refine ⟨Q, hQ1, hQ2, gs, fs, h1, fun σ σ' hne ⟨k1, k2⟩ => h2 σ σ' hne ⟨id, ?_, fun x _ => rfl, k2⟩⟩
  obtain ⟨ψ, -, k3, k4⟩ := isometricRel_refl M Set.univ (gs σ)
  have k5 : ψ = id := funext fun x => k4 x trivial
  subst k5
  exact ⟨k3.diff, k3.bij, fun x hx a b => by have := k3.pull x hx a b; rwa [show gs σ (id x) = gs σ' (id x) from k1 x hx] at this⟩

end AuditShock2

/-! ## 4. The axioms -/

section
open Flexibility
#print axioms AuditShock2.air_all
#print axioms AuditShock2.no_burst_without_shock
#print axioms AuditShock2.no_burstIsom_without_shock
#print axioms AuditShock2.no_bursts_without_shock
#print axioms AuditShock2.air_without_shock
#print axioms AuditShock2.no_bursts_at_vacuum
#print axioms AuditShock2.condW_false
#print axioms AuditShock2.NotIsometricFamily.ne
#print axioms Shock.bursts_at
#print axioms Shock.bursts
#print axioms Shock.bursts_of_lemma
#print axioms Shock.bursts_ideal
#print axioms Shock.bursts_air
#print axioms Shock.continuum_not_isometric
#print axioms Shock.BurstsAt.not_isometric
#print axioms Shock.energyContent_invariant
#print axioms Shock.shock_family_local
#print axioms Shock.shock_family
#print axioms Shock.exists_shock
#print axioms Shock.Gas.exists_condW
#print axioms Shock.air_shock
#print axioms Shock.air_bursts_at
#print axioms Shock.air_continuum_not_isometric
#print axioms Isom.not_isometric
#print axioms Isom.not_isometric_of_lemma
#print axioms Isom.not_isometric_ideal
#print axioms Isom.cells_not_isometric
#print axioms Isom.member_not_isometric
#print axioms Isom.rigid_c11
#print axioms Isom.C2Iso.einstein
#print axioms Isom.C2Iso.fluid
#print axioms Isom.air_not_isometric
#print axioms Isom.air_not_isometric_short
#print axioms Isom.air_item4
#print axioms Isom.isometricRel_iff
#print axioms Isom.isometricRel_of_diffeo
#print axioms Exact.constant_sub
#print axioms Exact.constant_radiation
#print axioms Exact.exactSolutions
#print axioms Exact.exactSolutions_oriented
#print axioms Exact.radiation_background
#print axioms Exact.radiation_same_values
#print axioms Exact.exact_infinite
end
