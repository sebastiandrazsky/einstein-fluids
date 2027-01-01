import Flex.ExactOriented

/-!
# Theorem B in null coordinates: tests

* `example_radiation`: the hypotheses can be satisfied. Numbers: `y = 1/2`, `c = 1/4`. The metric is the radiation
  universe (pressure `p₀`), the prescribed fluid is radiation with the pressure `p₀/16`: the missing pressure is carried
  by the motion that the limit does not show.
* `radiation_law`: the prescribed values obey one fixed law of radiation, `ε = 3P`, `n = P^{3/4}`, for every `y`.
* `strict_not_fluid`: a strict subsolution is nowhere an exact solution for its own `p, w`, whatever the velocity. So the
  theorem never returns the metric it starts from.
* `fluid_unique`, `metric_determines`: the metric determines `p, w`. So the solutions of `radiation_family` for
  different `y` are different near every point.
* `exact_infinite`: for fixed `(Ω, p, w, n)` and `(g₀, J₀, η)` there are infinitely many exact solutions.
* `law_exact`: the theorem for a law `(ε, p, n)(s)` with any sound speed; the parameter `s` does not change.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Exact

/-! ## 1. The hypotheses can be satisfied -/

/-- **An explicit strict subsolution for radiation.** Metric: the radiation universe with pressure `p₀ = radP`. Prescribed:
pressure `p₀/16`, energy density `3p₀/16`, particle density `p₀^{3/4}/8`; current `p₀^{3/4} u₀/4`. -/
theorem example_radiation : IsOpen {x : Pt 4 | 0 < x 0} ∧ {x : Pt 4 | 0 < x 0}.Nonempty ∧
    ExactSub {x | 0 < x 0} (fun x => (1 / 2) ^ 4 * radP x) (fun x => 4 * ((1 / 2) ^ 4 * radP x))
      (fun x => (1 / 2) ^ 3 * radP x ^ (3 / 4 : ℝ)) radG (fun x => (1 / 4 * radP x ^ (3 / 4 : ℝ)) • radU x) :=
  ⟨P1.rΩ_open, ⟨fun _ => 1, by simp⟩, radiationStart (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- The prescribed values obey the same law for all `y`: `n = P^{3/4}` for `P = y⁴ p₀` (and `ε = 3P`, `w = 4P`). -/
theorem radiation_law {y : ℝ} (hy : 0 < y) {x : Pt 4} (hx : 0 < x 0) :
    y ^ 3 * radP x ^ (3 / 4 : ℝ) = (y ^ 4 * radP x) ^ (3 / 4 : ℝ) := by
  rw [Real.mul_rpow (by positivity) (P1.radP_pos hx).le, ← Real.rpow_natCast y 4, ← Real.rpow_mul hy.le,
    ← Real.rpow_natCast y 3]
  norm_num

/-! ## 2. The metric determines pressure and energy density -/

/-- Two vectors in `ℝ⁴` have a common nonzero covector that kills both. -/
lemma exists_common_covector (u v : Vec4) : ∃ k : Vec4, k ≠ 0 ∧ k ⬝ᵥ u = 0 ∧ k ⬝ᵥ v = 0 := by
  obtain ⟨ℓ, h1, h2, h3⟩ := Dirs.exists_phase std dirs_std u v
  exact ⟨kvec std ℓ, fun h => by rw [h, norm_zero] at h1; norm_num at h1, h2, h3⟩

/-- `w uu + p g⁻¹` determines `p` and `w` (for unit timelike `u`). -/
theorem fluid_unique {g : Mat4} (hg : IsLorentzian g) {u u' : Vec4} {p w p' w' : ℝ} (hu : ip g u u = -1)
    (hu' : ip g u' u' = -1) (h : w • dyad u + p • g⁻¹ = w' • dyad u' + p' • g⁻¹) : p = p' ∧ w = w' := by
  obtain ⟨k, hk, h1, h2⟩ := exists_common_covector u u'
  have h3 := covector_sq_pos hg (by rw [hu]; norm_num) h1 hk
  have h4 : ∀ (c d : ℝ) (v : Vec4), k ⬝ᵥ v = 0 → ip (c • dyad v + d • g⁻¹) k k = d * ip g⁻¹ k k := fun c d v hv => by
    have h5 : dyad v *ᵥ k = 0 := by rw [dyad_mulVec, dotProduct_comm, hv, zero_smul]
    simp only [ip, Matrix.add_mulVec, Matrix.smul_mulVec, h5, smul_zero, zero_add, dotProduct_smul, smul_eq_mul]
  have h6 := congrArg (fun A => ip A k k) h
  simp only [h4 _ _ _ h1, h4 _ _ _ h2] at h6
  have hp : p = p' := mul_right_cancel₀ h3.ne' h6
  refine ⟨hp, ?_⟩
  have h7 := congrArg (gtr g) h
  simp only [gtr_add, gtr_smul, gtr_dyad, hu, hu', hp] at h7
  linarith

/-- **A strict subsolution is not a solution for its own `p, w`** at any point, for any vector `u`. -/
theorem strict_not_fluid {p w n : ℝ} {g T : Mat4} {J : Vec4} (h : PStrict p w n g T J) (u : Vec4) :
    T ≠ w • dyad u + p • g⁻¹ := by
  intro hT
  obtain ⟨k, hk, h1, h2⟩ := exists_common_covector u J
  have h3 := (Matrix.posDef_iff_dotProduct_mulVec.1 h.posDef).2 (x := k) hk
  have h4 : presid p w n 0 g T J *ᵥ k = 0 := by
    rw [presid, hT]
    simp only [add_zero, add_sub_cancel_right, Matrix.sub_mulVec, Matrix.smul_mulVec, dyad_mulVec, dotProduct_comm _ k,
      h1, h2, zero_smul, smul_zero, sub_zero]
  rw [h4] at h3
  simp at h3

variable {Ω : Set (Pt 4)} {p w n p' w' n' : Pt 4 → ℝ} {g₀ g₀' : Pt 4 → Mat4} {J₀ J₀' : Pt 4 → Vec4} {η η' : Pt 4 → ℝ}
  {g g' : Pt 4 → Mat4} {u u' : Pt 4 → Vec4} {B B' : Pt 4 → Mat4}

/-- Two exact solutions whose metrics agree near a point have the same `p` and `w` there. -/
theorem metric_determines (H : ExactConclusion Ω p w n g₀ J₀ η g u B) (H' : ExactConclusion Ω p' w' n' g₀' J₀' η' g' u' B')
    {x : Pt 4} (hx : x ∈ Ω) (h : g =ᶠ[𝓝 x] g') : p x = p' x ∧ w x = w' x := by
  have h1 := H.energy_eq hx
  have h2 := H'.energy_eq hx
  rw [Audit2.energy_congr' std h, h2, fluid, fluid, ← h.self_of_nhds] at h1
  obtain ⟨h3, h4⟩ := fluid_unique (H.lorentz x hx) (by rw [h.self_of_nhds]; exact H'.unit x hx) (H.unit x hx) h1
  exact ⟨h3.symm, h4.symm⟩

/-- A solution is different from the metric of the subsolution near every point. -/
theorem solution_ne_start (h : ExactSub Ω p w n g₀ J₀) (H : ExactConclusion Ω p w n g₀ J₀ η g u B) {x : Pt 4} (hx : x ∈ Ω) :
    ¬ g =ᶠ[𝓝 x] g₀ := by
  intro he
  have h1 := H.energy_eq hx
  rw [Audit2.energy_congr' std he, fluid, he.self_of_nhds] at h1
  exact strict_not_fluid (h.strict x hx) _ h1

/-! ## 3. A family of radiation solutions near one metric -/

/-- **A continuum of exact radiation solutions near one metric.** For every positive continuous `η` and every `T'` there is
for each `y ∈ (0,1)` an exact radiation solution on `0 < x⁰ < T'` within `η` in `C¹` of the radiation universe, future
directed, with pressure exactly `y⁴ p₀`; for different `y` the metrics are different near every point. -/
theorem radiation_family (T' : ℝ) (η : Pt 4 → ℝ) (hη : ContinuousOn η {x | 0 < x 0}) (hη0 : ∀ x : Pt 4, 0 < x 0 → 0 < η x) :
    ∃ (c : ℝ → ℝ) (g : ℝ → Pt 4 → Mat4) (u : ℝ → Pt 4 → Vec4) (B : ℝ → Pt 4 → Mat4),
      (∀ y, 0 < y → y < 1 → ExactConclusion {x | 0 < x 0 ∧ x 0 < T'} (fun x => y ^ 4 * radP x)
        (fun x => 4 * (y ^ 4 * radP x)) (fun x => y ^ 3 * radP x ^ (3 / 4 : ℝ)) radG
        (fun x => (c y * radP x ^ (3 / 4 : ℝ)) • radU x) η (g y) (u y) (B y)) ∧
      ∀ y y', 0 < y → y < 1 → 0 < y' → y' < 1 → y ≠ y' → ∀ x : Pt 4, 0 < x 0 → x 0 < T' → ¬ g y =ᶠ[𝓝 x] g y' := by
  have h : ∀ y : ℝ, ∃ (c : ℝ) (g : Pt 4 → Mat4) (u : Pt 4 → Vec4) (B : Pt 4 → Mat4), 0 < y → y < 1 →
      ExactConclusion {x | 0 < x 0 ∧ x 0 < T'} (fun x => y ^ 4 * radP x) (fun x => 4 * (y ^ 4 * radP x))
        (fun x => y ^ 3 * radP x ^ (3 / 4 : ℝ)) radG (fun x => (c * radP x ^ (3 / 4 : ℝ)) • radU x) η g u B := fun y => by
    by_cases hy : 0 < y ∧ y < 1
    · obtain ⟨c, g, u, B, H⟩ := radiationSolutions y T' η hy.1 hy.2 hη hη0
      exact ⟨c, g, u, B, fun _ _ => H⟩
    · exact ⟨0, 0, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hy⟩
  choose c g u B H using h
  refine ⟨c, g, u, B, H, fun y y' hy hy1 hy' hy1' hne x hx hx' he => hne ?_⟩
  have h1 := (metric_determines (H y hy hy1) (H y' hy' hy1') (x := x) ⟨hx, hx'⟩ he).1
  have h2 : y ^ 4 = y' ^ 4 := mul_right_cancel₀ (P1.radP_pos hx).ne' h1
  exact (pow_left_inj₀ hy.le hy'.le (by norm_num)).1 h2

/-! ## 4. Infinitely many solutions for the same data -/

/-- **Infinitely many solutions.** In the situation of the theorem, with `Ω ∩ {x⁰ < T'}` not empty, there is a sequence
of exact solutions with the same `p, w, n`, all within `η` of `(g₀, J₀)`, whose metrics are pairwise different on
`Ω ∩ {x⁰ < T'}`. -/
theorem exact_infinite (hΩ : IsOpen Ω) {T T' : ℝ}
    (hfl : ∀ x ∈ Ω, ∀ s : ℝ, 0 ≤ s → x 0 + s < T → x + s • std 0 ∈ Ω) (hT : T' < T) (h : ExactSub Ω p w n g₀ J₀)
    (hη : ContinuousOn η Ω) (hη0 : ∀ x ∈ Ω, 0 < η x) (hne : (Ω ∩ {x | x 0 < T'}).Nonempty) :
    ∃ (g : ℕ → Pt 4 → Mat4) (u : ℕ → Pt 4 → Vec4) (B : ℕ → Pt 4 → Mat4),
      (∀ k, ExactConclusion (Ω ∩ {x | x 0 < T'}) p w n g₀ J₀ η (g k) (u k) (B k) ∧
        SameCone (Ω ∩ {x | x 0 < T'}) g₀ J₀ (g k) (u k)) ∧
      ∀ i j, i ≠ j → ∃ x ∈ Ω ∩ {x : Pt 4 | x 0 < T'}, g i x ≠ g j x := by
  set Ω' := Ω ∩ {x : Pt 4 | x 0 < T'} with hΩ'def
  have hΩ' : IsOpen Ω' := hΩ.inter (isOpen_level _)
  have h' : ExactSub Ω' p w n g₀ J₀ := h.mono Set.inter_subset_left
  -- one solution with a point and a component where it differs from `g₀` by more than `δ`
  have key : ∀ ζ : {ζ : Pt 4 → ℝ // ContinuousOn ζ Ω ∧ ∀ x ∈ Ω, 0 < ζ x}, ∃ (s : (Pt 4 → Mat4) × (Pt 4 → Vec4) × (Pt 4 → Mat4))
      (x : Pt 4) (δ : ℝ), ExactConclusion Ω' p w n g₀ J₀ ζ.1 s.1 s.2.1 s.2.2 ∧ SameCone Ω' g₀ J₀ s.1 s.2.1 ∧ x ∈ Ω' ∧ 0 < δ ∧
        ∃ a b, δ < |s.1 x a b - g₀ x a b| := fun ζ => by
    obtain ⟨g, u, B, H, Hc⟩ := exactSolutions_oriented hΩ hfl hT h ζ.2.1 ζ.2.2
    obtain ⟨x₀, hx₀⟩ := hne
    have h1 : ∃ x ∈ Ω', g x ≠ g₀ x := by
      by_contra hcon
      push Not at hcon
      exact solution_ne_start h' H hx₀ (eventually_of_mem (hΩ'.mem_nhds hx₀) hcon)
    obtain ⟨x, hx, hgx⟩ := h1
    have h2 : ∃ a b, g x a b ≠ g₀ x a b := by
      by_contra hcon
      push Not at hcon
      exact hgx (Matrix.ext hcon)
    obtain ⟨a, b, hab⟩ := h2
    have h3 : 0 < |g x a b - g₀ x a b| := abs_pos.2 (sub_ne_zero.2 hab)
    exact ⟨(g, u, B), x, |g x a b - g₀ x a b| / 2, H, Hc, hx, half_pos h3, a, b, half_lt_self h3⟩
  choose s x δ k1 k2 k3 k4 k5 using key
  -- the bounds: each one smaller than the previous one and than the last difference
  let next : {ζ : Pt 4 → ℝ // ContinuousOn ζ Ω ∧ ∀ x ∈ Ω, 0 < ζ x} → {ζ : Pt 4 → ℝ // ContinuousOn ζ Ω ∧ ∀ x ∈ Ω, 0 < ζ x} :=
    fun ζ => ⟨fun y => min (ζ.1 y) (δ ζ), ζ.2.1.inf continuousOn_const, fun y hy => lt_min (ζ.2.2 y hy) (k4 ζ)⟩
  let Z : ℕ → {ζ : Pt 4 → ℝ // ContinuousOn ζ Ω ∧ ∀ x ∈ Ω, 0 < ζ x} := fun k => next^[k] ⟨η, hη, hη0⟩
  have hZ : ∀ k, Z (k + 1) = next (Z k) := fun k => Function.iterate_succ_apply' next k _
  have hanti : ∀ k j, k ≤ j → ∀ y, (Z j).1 y ≤ (Z k).1 y := fun k j hkj y => by
    induction j, hkj using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => rw [hZ]; exact (min_le_left _ _).trans ih
  have hlt : ∀ i j, i < j → ∃ x ∈ Ω', (s (Z i)).1 x ≠ (s (Z j)).1 x := fun i j hij => by
    refine ⟨x (Z i), k3 _, fun he => ?_⟩
    obtain ⟨a, b, hab⟩ := k5 (Z i)
    rw [he] at hab
    have h1 := (k1 (Z j)).close_g _ (k3 (Z i)) a b
    have h2 := hanti (i + 1) j hij (x (Z i))
    rw [hZ] at h2
    exact absurd (hab.trans_le (h1.trans (h2.trans (min_le_right _ _)))) (lt_irrefl _)
  refine ⟨fun k => (s (Z k)).1, fun k => (s (Z k)).2.1, fun k => (s (Z k)).2.2, fun k =>
    ⟨(k1 (Z k)).mono fun y _ => hanti 0 k (Nat.zero_le k) y, k2 (Z k)⟩, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact hlt i j h1
  · obtain ⟨y, hy, hy'⟩ := hlt j i h1
    exact ⟨y, hy, hy'.symm⟩

/-! ## 5. Every barotropic law -/

/-- **The theorem for a law** `s ↦ (ε, p, n)(s)` on a set `I ⊆ ℝ`, with `ε + p > 0`, `n > 0` and no condition on the
sound speed. `s₀ : Ω → I` is smooth, `(g₀, J₀)` a strict subsolution for the values at `s₀`. The solution obeys the law
with the same parameter `s₀`: energy density `ε(s₀)`, pressure `p(s₀)`, particle density `n(s₀)`. -/
theorem law_exact {I : Set ℝ} {εL pL nL : ℝ → ℝ} (h1 : ContDiffOn ℝ ∞ εL I) (h2 : ContDiffOn ℝ ∞ pL I)
    (h3 : ContDiffOn ℝ ∞ nL I) (h4 : ∀ s ∈ I, 0 < εL s + pL s ∧ 0 < nL s) (hΩ : IsOpen Ω) {T T' : ℝ}
    (hfl : ∀ x ∈ Ω, ∀ s : ℝ, 0 ≤ s → x 0 + s < T → x + s • std 0 ∈ Ω) (hT : T' < T) {s₀ : Pt 4 → ℝ}
    (hs : ContDiffOn ℝ ∞ s₀ Ω) (hsI : ∀ x ∈ Ω, s₀ x ∈ I) (hg : ContDiffOn ℝ ∞ g₀ Ω) (hJ : ContDiffOn ℝ ∞ J₀ Ω)
    (hl : ∀ x ∈ Ω, IsLorentzian (g₀ x) ∧ NullG (g₀ x)) (hc : ∀ x ∈ Ω, divDens std g₀ J₀ x = 0)
    (ht : ∀ x ∈ Ω, trT std g₀ x = 3 * pL (s₀ x) - εL (s₀ x))
    (hA : ∀ x ∈ Ω, (energy std g₀ x - pL (s₀ x) • (g₀ x)⁻¹
      - ((εL (s₀ x) + pL (s₀ x)) / nL (s₀ x) ^ 2) • dyad (J₀ x)).PosDef)
    (hJt : ∀ x ∈ Ω, ip (g₀ x) (J₀ x) (J₀ x) < 0 ∧ nL (s₀ x) < tlen (g₀ x) (J₀ x))
    (hη : ContinuousOn η Ω) (hη0 : ∀ x ∈ Ω, 0 < η x) :
    ∃ g u B, ExactConclusion (Ω ∩ {x | x 0 < T'}) (fun x => pL (s₀ x)) (fun x => εL (s₀ x) + pL (s₀ x))
      (fun x => nL (s₀ x)) g₀ J₀ η g u B ∧ SameCone (Ω ∩ {x | x 0 < T'}) g₀ J₀ g u := by
  have hTs : ∀ x ∈ Ω, (energy std g₀ x).IsSymm := fun x hx => energy_isSymm std
    ((hg.contDiffAt (hΩ.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top))
    ((hΩ.eventually_mem hx).mono fun y hy => (hl y hy).1.symm) (hl x hx).1.isUnit_det.ne_zero
  refine exactSolutions_oriented hΩ hfl hT ⟨h2.comp hs hsI, (h1.comp hs hsI).add (h2.comp hs hsI), h3.comp hs hsI, hg, hJ,
    hc, fun x hx => ⟨(hl x hx).1, (hl x hx).2, hTs x hx, (h4 _ (hsI x hx)).1, (h4 _ (hsI x hx)).2, ?_, (hJt x hx).1, ?_,
      (hJt x hx).2⟩⟩ hη hη0
  · have := ht x hx
    rw [trT] at this
    rw [this]; ring
  · have := hA x hx
    simpa only [presid, add_zero] using this

end Exact
end Flexibility
