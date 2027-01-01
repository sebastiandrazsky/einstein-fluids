import Flex.ExactMain
import Flex.ShockTheorem
import Flex.LocalRigid

/-!
# Loss of determinism behind a radiation shock (statements)

This is the case of radiation in Theorem 3.7 of paper 2, with the restrictions that `THEOREMS.md` names. Main statement: `RadShockLoss`.
For radiation (`ε = 3p`) the trace of the energy tensor is always zero, so
Theorem A of paper 1 does not see the density, and the density behind the shock is prescribed: `y⁴ p` with a constant `y < 1`.

1. `RadSolution`, `RadShockPoint`, `Continuation`, `Loss`, `RadShockLoss` (the main statement), `RadShockNull` (the same, if the coordinates
   behind the shock are null coordinates; an intermediate step).
2. The proof has five parts, called packages (P1 to P5 in the comments of the files `Rad*.lean`). Their statements are propositions
   (`def ... : Prop`), which the other files prove.
3. Proved here: the packages give the intermediate step and the main statement (theorems `milestone` and `target`), and `Loss` gives at least
   a continuum of solutions with the same past (`Loss.many`).

**Status.** All packages are proved; `RadShockMain.lean` puts them together (`radShockLoss`). The final forms of the theorem are in
`RadShockTheorem.lean`, `RadShockBursts.lean` and, with the direction of time, `AuditSecondRad.lean` and `AuditSecondBursts.lean`.

This file has no `sorry`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
open Exact Shock Loc

/-! ## 1. The main statement -/

/-- The entropy current of radiation, `p^{3/4} u` (without the constant factor). -/
def entropyVec (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) (x : Pt 4) : Vec4 := (p x) ^ (3 / 4 : ℝ) • u x

/-- **Solutions of Einstein's equations with radiation, `ε = 3p`, and a cosmological constant `Λ` of any sign, shocks allowed**, on
the open set `M ⊆ ℝ⁴`: the metric is `C¹` with locally Lipschitz derivatives, pressure and velocity are measurable and locally
bounded, `p ≥ 0`, Einstein's equations `G^{ab} + Λ g^{ab} = 8π (4p u^a u^b + p g^{ab})` hold almost everywhere, and the entropy
current has nonnegative divergence in the sense of distributions. -/
structure RadSolution (Λ : ℝ) (M : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) : Prop where
  c11 : ∀ a b, C11On (fun x => g x a b) M
  lorentz : ∀ x ∈ M, IsLorentzian (g x)
  unit : ∀ x ∈ M, ip (g x) (u x) (u x) = -1
  nonneg : ∀ x ∈ M, 0 ≤ p x
  meas_p : AEStronglyMeasurable p (volume.restrict M)
  meas_u : AEStronglyMeasurable u (volume.restrict M)
  bdd : ∀ x ∈ M, ∃ K : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ M → p y ≤ K ∧ ‖u y‖ ≤ K
  einstein_eq : ∀ᵐ x, x ∈ M → ∀ a b, einstein std g x a b
    = 8 * Real.pi * (4 * p x * (u x a * u x b) + p x * (g x)⁻¹ a b) - Λ * (g x)⁻¹ a b
  entropy : ∀ φ, IsTest M φ → (∀ x, 0 ≤ φ x) → ∫ x, ∑ a, dens g (entropyVec p u) x a * pd std a φ x ≤ 0

/-- **A shock point** `q` of a radiation solution. The surface is `F = 0`. Behind it (`F > 0`) metric, pressure and velocity are
smooth up to the surface; ahead of it (`F < 0`) pressure and velocity are continuous up to the surface. The fluid behind moves
away from the surface, and more entropy leaves the surface than enters it. The surface may be timelike or not. -/
structure RadShockPoint (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) (F : Pt 4 → ℝ) (U : Set (Pt 4))
    (gb : Pt 4 → Mat4) (pb : Pt 4 → ℝ) (ub : Pt 4 → Vec4) (pa : Pt 4 → ℝ) (ua : Pt 4 → Vec4) (q : Pt 4) : Prop where
  isOpen_U : IsOpen U
  mem_U : q ∈ U
  smooth_F : ContDiffOn ℝ ∞ F U
  F_q : F q = 0
  smooth_g : ContDiffOn ℝ ∞ gb U
  symm_g : ∀ x ∈ U, (gb x).IsSymm
  smooth_p : ContDiffOn ℝ ∞ pb U
  smooth_u : ContDiffOn ℝ ∞ ub U
  cont_pa : ContinuousOn pa U
  cont_ua : ContinuousOn ua U
  eq_b : ∀ x ∈ U, 0 < F x → g x = gb x ∧ p x = pb x ∧ u x = ub x
  eq_a : ∀ x ∈ U, F x < 0 → p x = pa x ∧ u x = ua x
  pos : 0 < pb q
  cross : 0 < fderiv ℝ F q (ub q)
  jump : pa q ^ (3 / 4 : ℝ) * fderiv ℝ F q (ua q) < pb q ^ (3 / 4 : ℝ) * fderiv ℝ F q (ub q)

/-- **A continuation with the parameter `y`**: a radiation solution on `M'` that is equal to `(g, p, u)` outside `O`; in `O`
the pressure is exactly `y⁴ p`, the metric is `C²`, the velocity continuous and in the same time cone; the metric is `η`-near to
`g` in `C¹`. -/
structure Continuation (Λ : ℝ) (M' O : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) (y η : ℝ)
    (g' : Pt 4 → Mat4) (p' : Pt 4 → ℝ) (u' : Pt 4 → Vec4) : Prop where
  sol : RadSolution Λ M' g' p' u'
  off : ∀ x, x ∉ O → g' x = g x ∧ p' x = p x ∧ u' x = u x
  close : ∀ x ∈ M', C1Le std g g' x η
  smooth : ContDiffOn ℝ 2 g' O ∧ ContinuousOn u' O
  inside : ∀ x ∈ O, p' x = y ^ 4 * p x ∧ ip (g' x) (u' x) (u x) < 0

/-- The gradient of `t` is timelike in `M'`: `t` is a time function. -/
def TimeFun (g : Pt 4 → Mat4) (M' : Set (Pt 4)) (t : Pt 4 → ℝ) : Prop :=
  ContDiffOn ℝ ∞ t M' ∧ ∀ x ∈ M', ip (g x)⁻¹ (fun a => pd std a t x) (fun a => pd std a t x) < 0

/-- **Loss of determinism at `q`.** In every neighbourhood of `q` there are an open set `M' ∋ q`, a time function `t` on `M'` with
`t(q) = 0`, and an open set `O` behind the surface and in the future `t > 0` of `q`'s level, with `q` in its closure; and for every
`y < 1` near `1` and every `η > 0` there is a solution on `M'` that is equal to the given one outside `O`, so at all times `t ≤ 0`,
and has the pressure `y⁴ p` in `O`. -/
def Loss (Λ : ℝ) (M : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) (F : Pt 4 → ℝ) (q : Pt 4) : Prop :=
  ∀ N ∈ 𝓝 q, ∃ (M' O : Set (Pt 4)) (t : Pt 4 → ℝ) (y₀ : ℝ), IsOpen M' ∧ q ∈ M' ∧ M' ⊆ M ∩ N ∧ IsOpen O ∧ O ⊆ M' ∧
    q ∈ closure O ∧ TimeFun g M' t ∧ t q = 0 ∧
    (∀ x ∈ O, 0 < F x ∧ 0 < t x ∧ 0 < p x ∧ 0 < fderiv ℝ t x (u x)) ∧ 0 < y₀ ∧ y₀ < 1 ∧
    ∀ y, y₀ < y → y < 1 → ∀ η > 0, ∃ g' p' u', Continuation Λ M' O g p u y η g' p' u'

/-- **The main statement.** Determinism is lost at every shock point of every radiation solution. -/
def RadShockLoss : Prop := ∀ (Λ : ℝ) (M : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) (F : Pt 4 → ℝ)
    (U : Set (Pt 4)) (gb : Pt 4 → Mat4) (pb : Pt 4 → ℝ) (ub : Pt 4 → Vec4) (pa : Pt 4 → ℝ) (ua : Pt 4 → Vec4) (q : Pt 4),
  IsOpen M → RadSolution Λ M g p u → q ∈ M → RadShockPoint g p u F U gb pb ub pa ua q → Loss Λ M g p u F q

/-- **The intermediate step.** The same in coordinates in which the metric behind the shock has the form `g_{0a} = -δ_{a1}`, where the null
lines of `∂_0` leave the surface, but not too fast: `0 < ∂_0 F < 2 u¹ u(F)` at `q` (`u¹ = -g(∂_0, u)`). -/
def RadShockNull : Prop := ∀ (Λ : ℝ) (M : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) (F : Pt 4 → ℝ)
    (U : Set (Pt 4)) (gb : Pt 4 → Mat4) (pb : Pt 4 → ℝ) (ub : Pt 4 → Vec4) (pa : Pt 4 → ℝ) (ua : Pt 4 → Vec4) (q : Pt 4),
  IsOpen M → RadSolution Λ M g p u → q ∈ M → RadShockPoint g p u F U gb pb ub pa ua q → (∀ x ∈ U, NullG (gb x)) →
  0 < pd std 0 F q → pd std 0 F q < 2 * ub q 1 * fderiv ℝ F q (ub q) → Loss Λ M g p u F q

/-! ## 2. The packages -/

/-! ### Package 1: one stage near a fluid (`Flex/RadStage*.lean`) -/

/-- The deviation from the near-fluid tensor with the parameter `lam(x)`. -/
def dev (p w n lam : Pt 4 → ℝ) (g : Pt 4 → Mat4) (J : Pt 4 → Vec4) (x : Pt 4) : Mat4 :=
  presid (p x) (w x) (n x) (lam x) (g x) (energy std g x) (J x)

/-- **P1. Stage.** The state is near a fluid everywhere in `Ω`, with a variable parameter `lam`: the deviation is at most
`c(M) lam³`. In `L` the parameter goes down by the factor 16, outside `S` it stays. Only the twelve near terms are used, so the
change of the second derivatives is at most `K(M) √lam` at every point. Where the deviation is not made small (between `L` and `S`),
it does not grow by more than `e`, and the parameter goes down at most by the factor 4. -/
def NearStage : Prop := ∃ c K : ℝ → ℝ, IsConst K ∧ (∀ M, 1 ≤ M → 0 < c M) ∧
  ∀ (M b : ℝ) (Ω : Set (Pt 4)) (p w n lam : Pt 4 → ℝ) (g : Pt 4 → Mat4) (J : Pt 4 → Vec4) (L S : Set (Pt 4)),
    1 ≤ M → IsOpen Ω → Fwd Ω b → ExactSub Ω p w n g J → ContDiffOn ℝ ∞ lam Ω →
    (∀ x ∈ Ω, 0 < lam x ∧ K M * √(lam x) ≤ 1 ∧ PVal M (p x) (w x) (n x) (g x) (J x) ∧
      MLe (dev p w n lam g J x) (c M * lam x ^ 3)) →
    IsCompact L → IsCompact S → L ⊆ interior S → S ⊆ Ω ∩ {x | x 0 < b} →
    ∃ lam' : Pt 4 → ℝ, ContDiffOn ℝ ∞ lam' Ω ∧ (∀ x ∈ Ω, 0 < lam' x ∧ lam' x ≤ lam x) ∧ (∀ x ∈ L, lam' x = lam x / 16) ∧
      (∀ x, x ∉ S → lam' x = lam x) ∧ ∀ e : ℝ, 0 < e → ∃ (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4),
        ExactSub (Ω ∩ {x | x 0 < b}) p w n g' J' ∧ XMove Ω S b e g J g' J' ∧
        (∀ x ∈ S, StepSize std g J g' J' x (K M * √(lam x) + e)) ∧
        (∀ x ∈ L, MLe (dev p w n lam' g' J' x) e) ∧
        ∀ x ∈ Ω, x 0 < b → MLe (dev p w n lam' g' J' x) e ∨
          (lam x / 4 ≤ lam' x ∧ ∀ B, MLe (dev p w n lam g J x) B → MLe (dev p w n lam' g' J' x) (B + e))

/-! ### Package 2: iteration with bounds (`Flex/RadLimit*.lean`), and the start (`Flex/RadStart.lean`) -/

/-- **P2a. Exact solutions with bounded second derivatives.** As `TheoremExact`, for a start that is exactly a near-fluid tensor
with a small variable parameter `lam`. The bound `K(M)` depends neither on `η` nor on `Ω`. -/
def BoundedExact : Prop := ∃ K : ℝ → ℝ, IsConst K ∧ ∀ (M T T' : ℝ) (Ω : Set (Pt 4)) (p w n lam : Pt 4 → ℝ)
    (g₀ : Pt 4 → Mat4) (J₀ : Pt 4 → Vec4) (η : Pt 4 → ℝ), 1 ≤ M → IsOpen Ω →
    (∀ x ∈ Ω, ∀ s : ℝ, 0 ≤ s → x 0 + s < T → x + s • std 0 ∈ Ω) → T' < T → ExactSub Ω p w n g₀ J₀ →
    ContDiffOn ℝ ∞ lam Ω →
    (∀ x ∈ Ω, 0 < lam x ∧ K M * √(lam x) ≤ 1 ∧ PVal M (p x) (w x) (n x) (g₀ x) (J₀ x) ∧ dev p w n lam g₀ J₀ x = 0) →
    ContinuousOn η Ω → (∀ x ∈ Ω, 0 < η x) →
    ∃ g u B, ExactConclusion (Ω ∩ {x | x 0 < T'}) p w n g₀ J₀ η g u B ∧
      ∀ x ∈ Ω, x 0 < T' → D2Le std g₀ g x (K M) ∧ VLe (u x) (K M)

/-! ### Package 3: entropy flux and gluing (`Flex/RadFlux.lean`, `Flex/RadGlue*.lean`); its second part is `EinsteinCov`, `RadCov` below -/

/-- **P3a. The flux through the two walls of a wedge** `{0 < F < h}`. `S` has nonnegative divergence; behind `F = 0` it is equal to
a divergence-free `C¹` field `Sb`; ahead of it `S - (1-θ) Sb` points away from the wedge; and `Sb` leaves the wedge through `F = h`.
Then `(1-θ) Sb` in the wedge and `S` elsewhere has nonnegative divergence. Nothing is assumed about the edge `F = h = 0`. -/
def WedgeFlux : Prop := ∀ (A : Set (Pt 4)) (F h : Pt 4 → ℝ) (S Sb : Pt 4 → Pt 4) (θ c C : ℝ), IsOpen A →
    ContDiff ℝ ∞ F → ContDiff ℝ ∞ h → 0 ≤ θ → θ ≤ 1 → 0 < c → WeakDivNonneg A S → ContDiffOn ℝ 1 Sb A →
    (∀ x ∈ A, 0 < F x → S x = Sb x ∧ ∑ a, pd std a (fun y => Sb y a) x = 0) →
    (∀ᵐ x, x ∈ A → F x ≠ 0) → (∀ x ∈ A, ‖fderiv ℝ h x‖ ≤ C) →
    (∀ x ∈ A, F x < 0 → fderiv ℝ F x (S x - (1 - θ) • Sb x) ≤ -(c * ‖S x - (1 - θ) • Sb x‖)) →
    (∀ x ∈ A, 0 < F x → fderiv ℝ h x (Sb x) ≤ fderiv ℝ F x (Sb x)) →
    WeakDivNonneg A (mix {x | 0 < F x ∧ F x < h x} (fun x => (1 - θ) • Sb x) S)

/-- `η(x) ≤ |x - y|²` for `x ∈ O` and `y ∈ M ∖ O`. Nothing is asked at the boundary of `M` (compare `BdrySmall`). -/
def BdryRel (M O : Set (Pt 4)) (η : Pt 4 → ℝ) : Prop := ∀ x ∈ O, ∀ y ∈ M, y ∉ O → η x ≤ ‖x - y‖ ^ 2

/-- **P3b. Gluing.** In the open set `O`, where `g` is `C²`, a radiation solution is replaced by an exact solution with the pressure
`P`, near to it with `η(x) ≤ |x - y|²` for `y ∈ M ∖ O`, with bounded second derivatives and bounded velocity. If the current `J₀` in `O`
and the old entropy current elsewhere have together nonnegative divergence, the result is a radiation solution, and at the points of
`M ∖ O` the metric and its first derivatives are the old ones. -/
def RadGlue : Prop := ∀ (Λ : ℝ) (M O : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) (P η : Pt 4 → ℝ)
    (J₀ : Pt 4 → Vec4) (g' : Pt 4 → Mat4) (u' : Pt 4 → Vec4) (B : Pt 4 → Mat4) (K : ℝ), IsOpen M →
    RadSolution Λ M g p u → IsOpen O → O ⊆ M → ContDiffOn ℝ 2 g O → ContDiffOn ℝ ∞ P O → (∀ x ∈ O, 0 < P x ∧ P x ≤ K) →
    ExactConclusion O (fun x => P x - Λ / (8 * Real.pi)) (fun x => 4 * P x) (fun x => P x ^ (3 / 4 : ℝ)) g J₀ η g' u' B →
    BdryRel M O η →
    (∀ x ∈ O, D2Le std g g' x K ∧ VLe (u' x) K) →
    WeakDivNonneg M (mix O (dens g J₀) (dens g (entropyVec p u))) →
    RadSolution Λ M (mix O g' g) (mix O P p) (mix O u' u) ∧ ∀ x ∈ M, x ∉ O → C1Le std g (mix O g' g) x 0

/-- **P2b.** For a smooth radiation solution the entropy current is conserved. -/
def EntropyConserved : Prop := ∀ (Λ : ℝ) (U : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4), IsOpen U →
    ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ p U → ContDiffOn ℝ ∞ u U →
    (∀ x ∈ U, IsLorentzian (g x) ∧ ip (g x) (u x) (u x) = -1 ∧ 0 < p x ∧
      ∀ a b, einstein std g x a b = 8 * Real.pi * (4 * p x * (u x a * u x b) + p x * (g x)⁻¹ a b) - Λ * (g x)⁻¹ a b) →
    ∀ x ∈ U, divDens std g (entropyVec p u) x = 0

/-- `1 - θ`, the factor of the entropy current: `(1-θ)² = 4y⁶/(1+3y⁴)`. -/
def fac (y : ℝ) : ℝ := 2 * y ^ 3 / √(1 + 3 * y ^ 4)

/-- **P2c. The start.** A smooth radiation solution with the current `(1-θ) p^{3/4} u` is a strict subsolution for the pressure
`y⁴ p`, and it is exactly near-fluid with the parameter `lam = (1 - y⁴) p`. -/
def RadStart : Prop := ∀ (Λ : ℝ) (U : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) (y : ℝ), IsOpen U →
    ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ p U → ContDiffOn ℝ ∞ u U → 0 < y → y < 1 →
    (∀ x ∈ U, IsLorentzian (g x) ∧ NullG (g x) ∧ ip (g x) (u x) (u x) = -1 ∧ 0 < p x ∧
      ∀ a b, einstein std g x a b = 8 * Real.pi * (4 * p x * (u x a * u x b) + p x * (g x)⁻¹ a b) - Λ * (g x)⁻¹ a b) →
    ExactSub U (fun x => y ^ 4 * p x - Λ / (8 * Real.pi)) (fun x => 4 * (y ^ 4 * p x)) (fun x => (y ^ 4 * p x) ^ (3 / 4 : ℝ)) g
        (fun x => fac y • entropyVec p u x) ∧
      ∀ x ∈ U, dev (fun x => y ^ 4 * p x - Λ / (8 * Real.pi)) (fun x => 4 * (y ^ 4 * p x)) (fun x => (y ^ 4 * p x) ^ (3 / 4 : ℝ))
        (fun x => (1 - y ^ 4) * p x) g (fun x => fac y • entropyVec p u x) x = 0

/-! ### Package 4: the wedge (`Flex/RadWedge*.lean`); its second part is `RadExample`, and `PullClose`, `Transfer` below -/

/-- **P4a. The wedge.** Exact solutions with bounds, flux and gluing give `RadShockNull`. -/
def Wedge : Prop := BoundedExact → EntropyConserved → RadStart → WedgeFlux → RadGlue → RadShockNull

/-- **P4b. The example.** There is a solution with radiation shocks: every point of the plane `x¹ = 0` is a shock point. (From
`Shock.exists_shock` for the gas `p = ε/3`, `s = ε^{3/4}/n`; velocities `5/6` and `2/5` with respect to the shock.) -/
def RadExample : Prop := ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4), IsOpen M ∧
  RadSolution 0 M g p u ∧ ∀ x : Pt 4, x 1 = 0 → x ∈ M ∧ ∃ U gb pb ub pa ua,
    RadShockPoint g p u (fun x => x 1) U gb pb ub pa ua x

/-! ### Package 5: `SmoothFlow`, `NullCoord` (`Flex/RadFlow.lean`, `Flex/RadNull.lean`), and the change of coordinates -/

/-- **P5a. The flow of a smooth vector field is smooth** in time and initial value. -/
def SmoothFlow : Prop := ∀ (k : ℕ) (W : Set (Pt k)) (f : Pt k → Pt k) (z₀ : Pt k), IsOpen W → z₀ ∈ W → ContDiffOn ℝ ∞ f W →
  ∃ (ε : ℝ) (V : Set (Pt k)) (φ : ℝ × Pt k → Pt k), 0 < ε ∧ IsOpen V ∧ z₀ ∈ V ∧
    ContDiffOn ℝ ∞ φ (Set.Ioo (-ε) ε ×ˢ V) ∧ ∀ z ∈ V, φ (0, z) = z ∧
      ∀ t ∈ Set.Ioo (-ε) ε, φ (t, z) ∈ W ∧ HasDerivAt (fun s => φ (s, z)) (f (φ (t, z))) t

/-- `Ψ` is a smooth change of coordinates from `A` to `B`, with the inverse `Φ`. -/
structure Chart (A B : Set (Pt 4)) (Ψ Φ : Pt 4 → Pt 4) : Prop where
  isOpen_A : IsOpen A
  isOpen_B : IsOpen B
  smooth : ContDiffOn ℝ ∞ Ψ A
  smooth_inv : ContDiffOn ℝ ∞ Φ B
  maps : ∀ x ∈ A, Ψ x ∈ B
  maps_inv : ∀ y ∈ B, Φ y ∈ A
  left_inv : ∀ x ∈ A, Φ (Ψ x) = x
  right_inv : ∀ y ∈ B, Ψ (Φ y) = y

/-- The metric in the new coordinates: `(Ψ^*g)_{ab} = ∂_aΨ^c ∂_bΨ^d g_{cd}`. -/
def pullG (Ψ : Pt 4 → Pt 4) (g : Pt 4 → Mat4) (x : Pt 4) : Mat4 := (dM Ψ x)ᵀ * g (Ψ x) * dM Ψ x
/-- A vector field in the new coordinates. -/
def pullV (Ψ : Pt 4 → Pt 4) (u : Pt 4 → Vec4) (x : Pt 4) : Vec4 := (dM Ψ x)⁻¹ *ᵥ u (Ψ x)

/-- **P5b. Null coordinates near a point**, with a null direction that is adapted to a unit timelike vector `v` and a linear form `ℓ`
with `ℓ(v) > 0`. (On paper: the null vector `v + e` with `e` orthogonal to `v`, of length 1, `ℓ(e) = 0`.) -/
def NullCoord : Prop := ∀ (U : Set (Pt 4)) (g : Pt 4 → Mat4) (q : Pt 4) (v : Vec4) (ℓ : Pt 4 →L[ℝ] ℝ), IsOpen U → q ∈ U →
    ContDiffOn ℝ ∞ g U → (∀ x ∈ U, (g x).IsSymm) → IsLorentzian (g q) → ip (g q) v v = -1 → 0 < ℓ v →
    ∃ (A B : Set (Pt 4)) (Ψ Φ : Pt 4 → Pt 4), Chart A B Ψ Φ ∧ B ⊆ U ∧ q ∈ B ∧ (∀ x ∈ A, NullG (pullG Ψ g x)) ∧
      0 < ℓ (dM Ψ (Φ q) *ᵥ Pi.single 0 1) ∧
      ℓ (dM Ψ (Φ q) *ᵥ Pi.single 0 1) < 2 * -ip (g q) (dM Ψ (Φ q) *ᵥ Pi.single 0 1) v * ℓ v

/-- **P5c. The Einstein tensor is a tensor.** At every point where the metric is twice differentiable. -/
def EinsteinCov : Prop := ∀ (A B : Set (Pt 4)) (Ψ Φ : Pt 4 → Pt 4), Chart A B Ψ Φ → ∀ (g : Pt 4 → Mat4) (x : Pt 4), x ∈ A →
    (∀ y ∈ B, (g y).IsSymm ∧ (g y).det ≠ 0) → (∀ a b, DifferentiableOn ℝ (fun y => g y a b) B) →
    (∀ a b, DifferentiableAt ℝ (fderiv ℝ fun y => g y a b) (Ψ x)) →
    einstein std (pullG Ψ g) x = (dM Ψ x)⁻¹ * einstein std g (Ψ x) * ((dM Ψ x)⁻¹)ᵀ

/-- **P5d. A radiation solution is one in every coordinate system.** -/
def RadCov : Prop := ∀ (Λ : ℝ) (A B : Set (Pt 4)) (Ψ Φ : Pt 4 → Pt 4), Chart A B Ψ Φ → ∀ (g : Pt 4 → Mat4) (p : Pt 4 → ℝ)
    (u : Pt 4 → Vec4), RadSolution Λ B g p u → RadSolution Λ A (pullG Ψ g) (fun x => p (Ψ x)) (pullV Ψ u)

/-- **P5e.** `C¹`-closeness in other coordinates, on a compact set. -/
def PullClose : Prop := ∀ (A B : Set (Pt 4)) (Ψ Φ : Pt 4 → Pt 4), Chart A B Ψ Φ → ∀ S, IsCompact S → S ⊆ A →
    ∃ C : ℝ, 0 < C ∧ ∀ (g g' : Pt 4 → Mat4) (x : Pt 4) (e : ℝ), x ∈ S → 0 ≤ e → DifferentiableAt ℝ g (Ψ x) →
      DifferentiableAt ℝ g' (Ψ x) → C1Le std g g' (Ψ x) e → C1Le std (pullG Ψ g) (pullG Ψ g') x (C * e)

/-- **P5f.** `RadShockNull` gives `RadShockLoss`: pull the shock point back to null coordinates, push the new solution forward. -/
def Transfer : Prop := NullCoord → RadCov → PullClose → RadShockNull → RadShockLoss

/-! ## 3. The packages give the theorems -/

/-- **The theorem in null coordinates** from Packages 1-4. -/
theorem milestone (p1 : NearStage) (p2 : NearStage → BoundedExact) (p2b : EntropyConserved) (p2c : EntropyConserved → RadStart)
    (p3a : WedgeFlux) (p3b : RadGlue) (p4 : Wedge) : RadShockNull :=
  p4 (p2 p1) p2b (p2c p2b) p3a p3b

/-- **The main statement** from `RadShockNull` and Package 5. -/
theorem target (h : RadShockNull) (p5a : SmoothFlow) (p5b : SmoothFlow → NullCoord) (p5c : EinsteinCov) (p5d : EinsteinCov → RadCov)
    (p5e : PullClose) (p5f : Transfer) : RadShockLoss :=
  p5f (p5b p5a) (p5d p5c) p5e h

/-- With the example: there is a solution with radiation shocks that loses determinism at every point of a hypersurface. -/
theorem example_loses (h : RadShockLoss) (e : RadExample) : ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4),
    IsOpen M ∧ RadSolution 0 M g p u ∧ ∀ x : Pt 4, x 1 = 0 → x ∈ M ∧ Loss 0 M g p u (fun x => x 1) x := by
  obtain ⟨M, g, p, u, hM, hS, h1⟩ := e
  refine ⟨M, g, p, u, hM, hS, fun x hx => ?_⟩
  obtain ⟨hxM, U, gb, pb, ub, pa, ua, h2⟩ := h1 x hx
  exact ⟨hxM, h 0 M g p u _ U gb pb ub pa ua x hM hS hxM h2⟩

/-- The solutions on `M'` that are equal to `(g, p, u)` for `t ≤ 0` and outside `M'` (so that only the values in `M'` count). -/
def SamePast (Λ : ℝ) (M' : Set (Pt 4)) (g : Pt 4 → Mat4) (p : Pt 4 → ℝ) (u : Pt 4 → Vec4) (t : Pt 4 → ℝ) : Type :=
  {z : (Pt 4 → Mat4) × (Pt 4 → ℝ) × (Pt 4 → Vec4) // RadSolution Λ M' z.1 z.2.1 z.2.2 ∧
    ∀ x, (x ∉ M' ∨ t x ≤ 0) → z.1 x = g x ∧ z.2.1 x = p x ∧ z.2.2 x = u x}

/-- **A continuum of solutions with the same past**, in every neighbourhood of a point where determinism is lost. -/
theorem Loss.many {Λ : ℝ} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {p : Pt 4 → ℝ} {u : Pt 4 → Vec4} {F : Pt 4 → ℝ} {q : Pt 4}
    (h : Loss Λ M g p u F q) {N : Set (Pt 4)} (hN : N ∈ 𝓝 q) : ∃ (M' : Set (Pt 4)) (t : Pt 4 → ℝ), IsOpen M' ∧ q ∈ M' ∧
      M' ⊆ M ∩ N ∧ TimeFun g M' t ∧ t q = 0 ∧ Cardinal.continuum ≤ Cardinal.mk (SamePast Λ M' g p u t) := by
  obtain ⟨M', O, t, y₀, h1, h2, h3, -, h5, h6, h7, h8, h9, hy0, hy1, h10⟩ := h N hN
  refine ⟨M', t, h1, h2, h3, h7, h8, ?_⟩
  obtain ⟨x₀, hx₀⟩ : O.Nonempty := closure_nonempty_iff.1 ⟨q, h6⟩
  choose g' p' u' hc using fun y : Set.Ioo y₀ 1 => h10 y.1 y.2.1 y.2.2 1 one_pos
  let Φ : Set.Ioo y₀ 1 → SamePast Λ M' g p u t := fun y => ⟨(g' y, p' y, u' y), (hc y).sol, fun x hx => (hc y).off x fun hxO =>
    hx.elim (fun hx => hx (h5 hxO)) fun hx => (h9 x hxO).2.1.not_ge hx⟩
  have hinj : Function.Injective Φ := fun y z hyz => by
    have a1 : p' y = p' z := congrArg (fun w : SamePast Λ M' g p u t => w.1.2.1) hyz
    have a2 := ((hc y).inside x₀ hx₀).1
    have a3 := ((hc z).inside x₀ hx₀).1
    rw [a1, a3] at a2
    have a4 : (z.1 : ℝ) ^ 4 = y.1 ^ 4 := mul_right_cancel₀ (h9 x₀ hx₀).2.2.1.ne' a2
    exact Subtype.ext ((pow_left_inj₀ (hy0.trans y.2.1).le (hy0.trans z.2.1).le four_ne_zero).1 a4.symm)
  have h11 := Cardinal.mk_le_of_injective hinj
  rwa [Cardinal.mk_Ioo_real hy1] at h11

end RadShock
end Flexibility
