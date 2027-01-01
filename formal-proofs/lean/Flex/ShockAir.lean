import Flex.ShockExample

/-!
# An example without hypotheses

The ideal gas with `Γ = 7/5`, rest energy 1 per particle, units `G = c = 1`. Ahead of the shock `n = 16`, `p = 288/85`,
`u^ξ = 3/4`; behind it `n = 35`, `p = 180/17`, `u^ξ = 12/35`.

* `air_shock`: there is a solution of Einstein's equations with this shock, on an open set of `ℝ⁴`.
* `air_bursts_at`: at every point of the shock there is a continuum of continuations. No hypothesis is left. `air_bursts`: the
  weaker form `Bursts`.
* `air_continuum_not_isometric`: a continuum of solutions that are equal to the given one outside a small compact set and pairwise not
  isometric, in the sense of `continuum_not_isometric`. No hypothesis is left.
* `air_continuum`: **this statement is trivial**, see `continuum_of_solutions`.

The statements `air_bursts_at`, `air_bursts` and `air_continuum_not_isometric` speak of a solution and of the plane `x¹ = 0`; that the
plane is a shock of this solution is a part of `air_shock` and of the proofs. `AuditShock2.air_all` has everything in one statement.
-/

open Matrix MeasureTheory Filter Topology Set
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Shock

/-- The ideal gas with `Γ = 7/5`. -/
abbrev air : Gas := idealGas (7 / 5) (by norm_num)

/-- The state `(ε, n)` ahead of the shock. -/
def airA : ℝ × ℝ := (416 / 17, 16)
/-- The state behind the shock. -/
def airB : ℝ × ℝ := (1045 / 17, 35)

lemma airA_mem : airA ∈ air.D := by show (0:ℝ) < 16 ∧ (16:ℝ) < 416 / 17; norm_num
lemma airB_mem : airB ∈ air.D := by show (0:ℝ) < 35 ∧ (35:ℝ) < 1045 / 17; norm_num
lemma airA_p : air.p airA = 288 / 85 := by show (7 / 5 - 1 : ℝ) * (416 / 17 - 16) = _; norm_num
lemma airB_p : air.p airB = 180 / 17 := by show (7 / 5 - 1 : ℝ) * (1045 / 17 - 35) = _; norm_num

lemma air_entropy : air.s airA < air.s airB := by
  show (Real.log (416 / 17 - 16) - 7 / 5 * Real.log 16) / (7 / 5 - 1) < (Real.log (1045 / 17 - 35) - 7 / 5 * Real.log 35) / (7 / 5 - 1)
  refine div_lt_div_of_pos_right ?_ (by norm_num)
  have h1 : Real.log (1045 / 17 - 35) - Real.log (416 / 17 - 16) = Real.log (25 / 8) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have h2 : Real.log 35 - Real.log 16 = Real.log (35 / 16) := (Real.log_div (by norm_num) (by norm_num)).symm
  have h3 : 7 * Real.log (35 / 16) < 5 * Real.log (25 / 8) := by
    have h4 : Real.log ((35 / 16) ^ 7) < Real.log ((25 / 8) ^ 5) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h4
    exact_mod_cast h4
  linarith

lemma sqrtA : √(1 + (3 / 4 : ℝ) ^ 2) = 5 / 4 := by
  rw [show (1 + (3 / 4 : ℝ) ^ 2) = (5 / 4) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
lemma sqrtB : √(1 + (12 / 35 : ℝ) ^ 2) = 37 / 35 := by
  rw [show (1 + (12 / 35 : ℝ) ^ 2) = (37 / 35) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)

/-- **A shock in air that solves Einstein's equations.** -/
theorem air_shock : ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid) (gb : Pt 4 → Mat4) (zb : Pt 4 → ℝ × ℝ) (ub : Pt 4 → Vec4)
    (za : Pt 4 → ℝ × ℝ) (ua : Pt 4 → Vec4), IsOpen M ∧ GasSolution air M g f ∧ ∀ x : Pt 4, x 1 = 0 →
      x ∈ M ∧ (za x = airA ∧ ua x 1 = 3 / 4 ∧ zb x = airB ∧ ub x 1 = 12 / 35) ∧ ShockPoint air g f (fun x => x 1) M gb zb ub za ua x := by
  refine exists_shock air airA_mem airB_mem (qₐ := 3 / 4) (q_b := 12 / 35) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ air_entropy
  · rw [ideal_cs2 _ airA_mem]
    show 7 / 5 * air.p airA / (416 / 17 + air.p airA) * _ ≠ _
    rw [airA_p]; norm_num
  · rw [ideal_cs2 _ airB_mem]
    show 7 / 5 * air.p airB / (1045 / 17 + air.p airB) * _ ≠ _
    rw [airB_p]; norm_num
  · rw [airA_p, airB_p]; norm_num [airA, airB]
  · rw [airA_p, airB_p, sqrtA, sqrtB]; norm_num [airA, airB]
  · norm_num [airA, airB]

/-- **The example.** There is a solution of Einstein's equations with air such that behind every point of `M` with `x¹ = 0` there is a
continuum of continuations, with one entropy value `s₁` for all points (`BurstsAt`). The proof takes the solution of `air_shock`; the
statement itself does not say that `x¹ = 0` is a shock (see `AuditShock2.air_all`). -/
theorem air_bursts_at : ∃ s₁, air.s airA < s₁ ∧ s₁ < air.s airB ∧ ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid), IsOpen M ∧
    GasSolution air M g f ∧ ∀ x : Pt 4, x 1 = 0 → x ∈ M ∧ BurstsAt air M g f (fun x => x 1) x s₁ := by
  obtain ⟨s₁, z', k1, k2, k3⟩ := air.exists_condW airB_mem (Or.inl (ideal_cond (by norm_num) (by norm_num)
    ((ideal_cond_air airB_mem).2 (lt_of_eq_of_lt airB_p (by norm_num [airB]))))) air_entropy
  obtain ⟨M, g, f, gb, zb, ub, za, ua, hM, hS, h⟩ := air_shock
  refine ⟨s₁, k1, k2, M, g, f, hM, hS, fun x hx => ?_⟩
  obtain ⟨h1, ⟨h2, -, h3, -⟩, h4⟩ := h x hx
  exact ⟨h1, bursts_at hM hS h1 h4 (by rw [h2]; exact k1) (by rw [h3]; exact k2) (by rw [h3]; exact k3)⟩

/-- **The example, not isometric.** There is a solution of Einstein's equations with air (in the proof: that of `air_shock`) such that in
every neighbourhood of every point of `M` with `x¹ = 0` there is a compact set `Q` such that for every `η₀ > 0` there is a solution for each sequence of zeros and ones, equal to the
given one outside `Q`, `η₀`-near to it in `C¹`, and no two of them are related by an isometry of `M` that is the identity outside `Q` and
carries the energy densities into each other. -/
theorem air_continuum_not_isometric : ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid), IsOpen M ∧ GasSolution air M g f ∧
    ∀ x : Pt 4, x 1 = 0 → x ∈ M ∧ ∀ N ∈ 𝓝 x, ∃ Q ⊆ M ∩ N, IsCompact Q ∧
      ∀ η₀ > 0, ∃ (gs : (ℕ → Bool) → Pt 4 → Mat4) (fs : (ℕ → Bool) → Fluid),
        (∀ σ, (gs σ, fs σ) ∈ SolutionsOutside air M g f Q ∧ ∀ x ∈ M, C1Le std g (gs σ) x η₀) ∧
        ∀ σ σ', σ ≠ σ' → ¬∃ ψ, IsometryOn M (gs σ) (gs σ') ψ ∧ (∀ x ∈ M \ Q, ψ x = x) ∧
          ∀ᵐ x, x ∈ Q → (fs σ).ε x = (fs σ').ε (ψ x) := by
  obtain ⟨s₁, -, -, M, g, f, hM, hS, h⟩ := air_bursts_at
  exact ⟨M, g, f, hM, hS, fun x hx => ⟨(h x hx).1, fun N hN => (h x hx).2.not_isometric hM hS hN⟩⟩

/-- The example with the weaker conclusion `Bursts`. -/
theorem air_bursts : ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid), IsOpen M ∧ GasSolution air M g f ∧
    ∀ x : Pt 4, x 1 = 0 → x ∈ M ∧ Bursts air M g f (fun x => x 1) x (air.s airA) (air.s airB) := by
  obtain ⟨M, g, f, gb, zb, ub, za, ua, hM, hS, h⟩ := air_shock
  refine ⟨M, g, f, hM, hS, fun x hx => ?_⟩
  obtain ⟨h1, ⟨h2, -, h3, -⟩, h4⟩ := h x hx
  have h5 := bursts_air hM hS h1 h4 (by rw [h3, airB_p]; norm_num [airB])
  rw [h2, h3] at h5
  exact ⟨h1, h5⟩

/-- **This statement is trivial** (see `continuum_of_solutions`). The statement with content is `air_continuum_not_isometric`. -/
theorem air_continuum : ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid), IsOpen M ∧ GasSolution air M g f ∧
    ∀ x : Pt 4, x 1 = 0 → x ∈ M ∧ ∀ N ∈ 𝓝 x, ∃ Q ⊆ M ∩ N, IsCompact Q ∧
      Cardinal.continuum ≤ Cardinal.mk (SolutionsOutside air M g f Q) := by
  obtain ⟨M, g, f, hM, hS, h⟩ := air_bursts
  exact ⟨M, g, f, hM, hS, fun x hx => ⟨(h x hx).1, fun N hN => continuum_of_solutions (h x hx).2 hN⟩⟩

end Shock
end Flexibility
