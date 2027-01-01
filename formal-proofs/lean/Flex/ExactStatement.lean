import Flex.Main

/-!
# Theorem B in null coordinates: exact solutions with prescribed `ε, p, n` (statements)

The main statement is `TheoremExact`. The functions `p, w = ε + p, n` on `Ω` are given, and the solution has exactly these values.
So every equation of state is allowed, radiation (`w = 4p`, trace zero) included. The proof is
not that of Section 6 of the paper: the trace is corrected along the null lines, by a linear ordinary differential equation.

Coordinates: `g_{00} = 0, g_{01} = -1, g_{02} = g_{03} = 0` (`NullG`): `x¹` is a null coordinate, `x⁰` an affine
parameter along the null geodesics `x¹, x², x³ = const`. Every metric has such coordinates near every point.

The proof has six parts, called packages (P1 to P6 in the comments). Their statements are propositions (`def ... : Prop`). A package
proves its proposition, with the propositions of earlier packages as hypotheses. This file has no `sorry`:
it proves the lemmas on tubes and exact moves that several packages use, and the assembly at the end.

**Status.** `TheoremExact` and `RadiationUniverse` are proved without hypotheses in `ExactMain.lean` (`exactSolutions`,
`radiationSolutions`). Of the propositions of the packages all are proved except `TermExact`: it is not proved, and it is not
used (`TermExactT` in `ExactTerm.lean` replaces it). `TermsExact` is proved, but the proof of `MasterExact` uses the stronger
`TermsExactB` of `ExactMaster.lean`; so `assembly` below is replaced by `assemblyB` in `ExactMain.lean`. A reader who wants to
know what the theorem says needs only Section 1, `radG`, `radP`, `radU` and `RadiationUniverse`.
-/

open Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Exact

/-! ## 1. Definitions -/

/-- Null coordinates: `g_{0a} = -δ_{a1}`. -/
def NullG (g : Mat4) : Prop := ∀ a, g 0 a = if a = 1 then -1 else 0

/-- `Ω` is invariant under the flow of `∂_0` as long as `x⁰ ≤ b`. -/
def Fwd (Ω : Set (Pt 4)) (b : ℝ) : Prop := ∀ x ∈ Ω, ∀ s : ℝ, 0 ≤ s → x 0 + s ≤ b → x + s • std 0 ∈ Ω

/-- The points that the flow of `∂_0` reaches from `S` up to `x⁰ = b`. -/
def tube (S : Set (Pt 4)) (b : ℝ) : Set (Pt 4) := {y | ∃ x ∈ S, ∃ s : ℝ, 0 ≤ s ∧ y = x + s • std 0 ∧ y 0 ≤ b}

/-- `T - (p + τ) g⁻¹ - ((w + τ)/n²) J J`: the deviation of `T` from a fluid (`τ = 0`) or from the near-fluid tensor. -/
def presid (p w n τ : ℝ) (g T : Mat4) (J : Vec4) : Mat4 := T - (p + τ) • g⁻¹ - ((w + τ) / n ^ 2) • dyad J

/-- The weight `(w + τ)/n²`. -/
def pb (w n τ : ℝ) : ℝ := (w + τ) / n ^ 2

/-- A strict subsolution at one point, for given values `p, w, n`. -/
structure PStrict (p w n : ℝ) (g T : Mat4) (J : Vec4) : Prop where
  lor : IsLorentzian g
  null : NullG g
  symm : T.IsSymm
  w_pos : 0 < w
  n_pos : 0 < n
  trace : gtr g T = 4 * p - w
  timelike : ip g J J < 0
  posDef : (presid p w n 0 g T J).PosDef
  flow : n < tlen g J

/-- Bounds for the values at one point. -/
structure PVal (M p w n : ℝ) (g : Mat4) (J : Vec4) : Prop where
  g_le : MLe g M
  inv_le : MLe g⁻¹ M
  J_le : VLe J M
  p_le : |p| ≤ M
  w_ge : M⁻¹ ≤ w
  w_le : w ≤ M
  n_ge : M⁻¹ ≤ n
  n_le : n ≤ M

/-- **Strict subsolution on `Ω` for the prescribed functions `p, w = ε + p, n`**, in null coordinates. The trace
equation `t = 3p - ε` holds exactly. -/
structure ExactSub (Ω : Set (Pt 4)) (p w n : Pt 4 → ℝ) (g : Pt 4 → Mat4) (J : Pt 4 → Vec4) : Prop where
  smooth_p : ContDiffOn ℝ ∞ p Ω
  smooth_w : ContDiffOn ℝ ∞ w Ω
  smooth_n : ContDiffOn ℝ ∞ n Ω
  smooth_g : ContDiffOn ℝ ∞ g Ω
  smooth_J : ContDiffOn ℝ ∞ J Ω
  conserved : ∀ x ∈ Ω, divDens std g J x = 0
  strict : ∀ x ∈ Ω, PStrict (p x) (w x) (n x) (g x) (energy std g x) (J x)

/-- **Exact solution.** `g` is `C²` and Lorentzian, `u` continuous with `g(u,u) = -1`,
`G^{ab}[g] = 8π [w u^a u^b + p g^{ab}]` at every point of `Ω` with the prescribed functions `p, w`, the current `n u`
is conserved in the sense of distributions, `g` is `C¹`-close to `g₀`, and `√|g| n u = √|g₀| J₀ + ∂B` with small `B`. -/
structure ExactConclusion (Ω : Set (Pt 4)) (p w n : Pt 4 → ℝ) (g₀ : Pt 4 → Mat4) (J₀ : Pt 4 → Vec4) (η : Pt 4 → ℝ)
    (g : Pt 4 → Mat4) (u : Pt 4 → Vec4) (B : Pt 4 → Mat4) : Prop where
  metric_C2 : ContDiffOn ℝ 2 g Ω
  velocity_cont : ContinuousOn u Ω
  lorentz : ∀ x ∈ Ω, IsLorentzian (g x)
  null : ∀ x ∈ Ω, NullG (g x)
  unit : ∀ x ∈ Ω, ip (g x) (u x) (u x) = -1
  einstein_eq : ∀ x ∈ Ω, ∀ a b, einstein std g x a b
    = 8 * Real.pi * (w x * (u x a * u x b) + p x * (g x)⁻¹ a b)
  conserved : ∀ φ, IsTest Ω φ → ∫ x, ∑ a, dens g (fun y => n y • u y) x a * pd std a φ x = 0
  close_g : ∀ x ∈ Ω, ∀ a b, |g x a b - g₀ x a b| ≤ η x
  close_dg : ∀ x ∈ Ω, ∀ c a b, |pd std c (fun y => g y a b) x - pd std c (fun y => g₀ y a b) x| ≤ η x
  potential_cont : ContinuousOn B Ω
  potential_antisymm : ∀ x a b, B x a b = -B x b a
  potential_small : ∀ x ∈ Ω, ∀ a b, |B x a b| ≤ η x
  potential_eq : ∀ φ, IsTest Ω φ → ∀ a, ∫ x, (dens g (fun y => n y • u y) x a - dens g₀ J₀ x a) * φ x
    = -∫ x, ∑ b, B x a b * pd std b φ x

/-- **Theorem B in null coordinates.** `Ω` is open and invariant under the flow of `∂_0` for `x⁰ < T`,
`(g₀, J₀)` a strict subsolution on `Ω` for the prescribed functions `p, w, n`, `η > 0` continuous. For every `T' < T`
there is an exact solution on `Ω ∩ {x⁰ < T'}` with exactly these `p, w, n`, within `η` of `(g₀, J₀)`. -/
def TheoremExact : Prop :=
  ∀ (Ω : Set (Pt 4)) (T T' : ℝ) (p w n : Pt 4 → ℝ) (g₀ : Pt 4 → Mat4) (J₀ : Pt 4 → Vec4) (η : Pt 4 → ℝ), IsOpen Ω →
    (∀ x ∈ Ω, ∀ s : ℝ, 0 ≤ s → x 0 + s < T → x + s • std 0 ∈ Ω) → T' < T → ExactSub Ω p w n g₀ J₀ →
    ContinuousOn η Ω → (∀ x ∈ Ω, 0 < η x) →
    ∃ g u B, ExactConclusion (Ω ∩ {x | x 0 < T'}) p w n g₀ J₀ η g u B

/-- **An exact move.** `(g', J')` is obtained from `(g, J)` by changes of the current inside `S` and of the metric
inside `tube S b`. The trace does not change at all for `x⁰ < b`. Outside `S` the metric changes by at most `e` in `C²`,
and so does the energy tensor. Nothing is said about the metric for `x⁰ ≥ b`, except that it is a smooth Lorentzian
metric in null coordinates. -/
structure XMove (Ω S : Set (Pt 4)) (b e : ℝ) (g : Pt 4 → Mat4) (J : Pt 4 → Vec4) (g' : Pt 4 → Mat4)
    (J' : Pt 4 → Vec4) : Prop where
  smooth_g : ContDiffOn ℝ ∞ g' Ω
  smooth_J : ContDiffOn ℝ ∞ J' Ω
  lorentz : ∀ x ∈ Ω, IsLorentzian (g' x) ∧ NullG (g' x)
  off_J : ∀ x, x ∉ S → J' x = J x
  off_g : ∀ x ∈ Ω, x 0 < b → x ∉ tube S b → g' x = g x
  trace : ∀ x ∈ Ω, x 0 < b → trT std g' x = trT std g x
  close : ∀ x ∈ Ω, x 0 < b → C1Le std g g' x e
  quiet : ∀ x ∈ Ω, x 0 < b → x ∉ S → D2Le std g g' x e ∧ MLe (energy std g' x - energy std g x) e
  current : ∃ β : Pt 4 → Mat4, ContDiff ℝ ∞ β ∧ (∀ x a b, β x a b = -β x b a) ∧ (∀ x, x ∉ S → β x = 0) ∧
    (∀ x, MLe (β x) e) ∧ ∀ x ∈ Ω, ∀ a, dens g' J' x a = dens g J x a + ∑ b, pd std b (fun y => β y a b) x

/-- Transversality with bound `M`: a covector of norm one that kills `J` and `f`, but not `∂_0`. -/
def Trans (M : ℝ) (J f : Vec4) : Prop := ∃ k : Vec4, ‖k‖ = 1 ∧ k ⬝ᵥ J = 0 ∧ k ⬝ᵥ f = 0 ∧ M⁻¹ ≤ |k 0|

/-! ## 2. Package 1: null geometry (`Flex/ExactNull.lean`) -/

/-- `g + f dx¹ dx¹`. In null coordinates `dx¹ = -g(∂_0, ·)`: a Kerr-Schild change. -/
def addE (f : ℝ) (g : Mat4) : Mat4 := g + f • dyad (Pi.single 1 1)

/-- P1a. The Kerr-Schild change is exact: same determinant, `g'⁻¹ = g⁻¹ - f ∂_0 ∂_0`, Lorentzian for every `f`. -/
def NullAlgebra : Prop := ∀ (g : Mat4) (f : ℝ), g.IsSymm → NullG g →
  NullG (addE f g) ∧ (addE f g).IsSymm ∧ (addE f g).det = g.det ∧
  (IsLorentzian g → IsLorentzian (addE f g) ∧ (addE f g)⁻¹ = g⁻¹ - f • dyad (Pi.single 0 1))

/-- P1b. **The trace is affine in the change**, with an ordinary differential operator along `x⁰`: for
`g' = g + (F/√|g|) dx¹ dx¹`, `t[g'] = t[g] - (8π √|g|)⁻¹ (∂_0² F - R_00[g] F)`. -/
def KerrSchild : Prop := ∀ (Ω : Set (Pt 4)) (g : Pt 4 → Mat4) (F : Pt 4 → ℝ), IsOpen Ω → ContDiffOn ℝ ∞ g Ω →
  ContDiffOn ℝ ∞ F Ω → (∀ x ∈ Ω, IsLorentzian (g x) ∧ NullG (g x)) → ∀ x ∈ Ω,
    trT std (fun y => addE ((√|(g y).det|)⁻¹ * F y) (g y)) x
      = trT std g x - (8 * Real.pi * √|(g x).det|)⁻¹ * (pd std 0 (pd std 0 F) x - ricci std g x 0 0 * F x)

/-- `h + k ξ + ξ k` with `ξ_a = -h_{0a}/k_0 + h_{00} k_a/(2k_0²)`: a change of gauge of the plane wave `h`. -/
def gaugeFix (k : Vec4) (h : Mat4) : Mat4 := Matrix.of fun a b =>
  h a b - (k a * h 0 b + h 0 a * k b) / k 0 + h 0 0 * (k a * k b) / k 0 ^ 2

/-- P1c. The gauge-fixed wave has no components `h_{0a}` and the same symbol of the Ricci tensor. -/
def GaugeFix : Prop := ∀ (k : Vec4) (h : Mat4), k 0 ≠ 0 → h.IsSymm →
  (gaugeFix k h).IsSymm ∧ (∀ a, gaugeFix k h 0 a = 0) ∧
  (∀ g : Mat4, g.IsSymm → ricSymbol g k (gaugeFix k h) = ricSymbol g k h) ∧
  ∀ B, MLe h B → ‖k‖ ≤ 1 → MLe (gaugeFix k h) (4 * B / k 0 ^ 2)

/-- Package 1. -/
structure NullGeometry : Prop where
  algebra : NullAlgebra
  kerrSchild : KerrSchild
  gauge : GaugeFix

/-! ## 3. Package 2: the ordinary differential equation with an oscillating source (`Flex/ExactOde.lean`) -/

/-- `(W h)(x) = ∫_0^∞ t e^{-μt} h(x - t ∂_0) dt`, the solution of `(∂_0 + μ)² u = h` that vanishes in the past. -/
def ode_W (μ : ℝ) (h : Pt 4 → ℝ) (x : Pt 4) : ℝ := ∫ t in Set.Ioi (0:ℝ), t * Real.exp (-(μ * t)) * h (x - t • std 0)

/-- P2a. The equation `(∂_0 + μ)² u = ρ u + S` for `2|ρ| ≤ μ²`: a smooth solution that vanishes where the past has no
source; it is bounded by twice the bound of `W S`. (Contraction in the bounded continuous functions; smoothness from
difference quotients, because `W` commutes with translations.) -/
def LinOde : Prop := ∀ (ρ S : Pt 4 → ℝ) (μ : ℝ), ContDiff ℝ ∞ ρ → HasCompactSupport ρ → ContDiff ℝ ∞ S →
  HasCompactSupport S → 0 < μ → (∀ x, 2 * |ρ x| ≤ μ ^ 2) →
  ∃ u : Pt 4 → ℝ, ContDiff ℝ ∞ u ∧ (∀ x, u x = ode_W μ (fun y => ρ y * u y + S y) x) ∧
    (∀ x, pd std 0 (pd std 0 u) x + 2 * μ * pd std 0 u x + μ ^ 2 * u x = ρ x * u x + S x) ∧
    (∀ x, (∀ t : ℝ, 0 ≤ t → S (x - t • std 0) = 0) → u x = 0) ∧
    ∀ e, (∀ x, |ode_W μ S x| ≤ e) → ∀ x, |u x| ≤ 2 * e

/-- P2b. **Exact correction, analytic part.** `ρ(x,θ,s), σ(x,θ,s)` are smooth for `x ∈ Ω`, `|s| < s₀`, periodic in
`θ`; `σ = 0` for `x ∉ S`; the mean of `σ(x,·,0)` vanishes; `k_0 ≠ 0` for the phase `ℓ`. For small `s > 0` the equation
`∂_0² F = ρ(x,ℓ/s,s) F + σ(x,ℓ/s,s)` has a smooth solution for `x⁰ < b` that vanishes outside `tube S b`, is small in
`C¹`, and whose second derivatives are `k_a k_c σ/k_0²` up to a small error. -/
def OscOde : Prop := ∀ (Ω S : Set (Pt 4)) (b s₀ : ℝ) (ℓ : Pt 4 →L[ℝ] ℝ) (ρ σ : (Pt 4 × ℝ) × ℝ → ℝ), IsOpen Ω →
  Fwd Ω b → IsCompact S → S ⊆ Ω → kvec std ℓ 0 ≠ 0 → 0 < s₀ →
  ContDiffOn ℝ ∞ ρ ((Ω ×ˢ Set.univ) ×ˢ Set.Ioo (-s₀) s₀) → ContDiffOn ℝ ∞ σ ((Ω ×ˢ Set.univ) ×ˢ Set.Ioo (-s₀) s₀) →
  (∀ x ∈ Ω, ∀ θ s, ρ ((x, θ + 1), s) = ρ ((x, θ), s) ∧ σ ((x, θ + 1), s) = σ ((x, θ), s)) →
  (∀ x, x ∉ S → ∀ θ s, σ ((x, θ), s) = 0) → (∀ x ∈ S, ∫ θ in (0:ℝ)..1, σ ((x, θ), 0) = 0) →
  ∀ e : ℝ, 0 < e → ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ ≤ s₀ ∧ ∀ s, 0 < s → s < s₁ → ∃ F : Pt 4 → ℝ, ContDiff ℝ ∞ F ∧
    (∀ x ∈ Ω, x 0 < b → x ∉ tube S b → F x = 0) ∧ ∀ x ∈ Ω, x 0 < b →
      pd std 0 (pd std 0 F) x = ρ ((x, s⁻¹ * ℓ x), s) * F x + σ ((x, s⁻¹ * ℓ x), s) ∧
      |F x| ≤ e ∧ (∀ a, |pd std a F x| ≤ e) ∧
      ∀ a c, |pd std a (pd std c F) x| ≤ e + |kvec std ℓ a * kvec std ℓ c * σ ((x, s⁻¹ * ℓ x), s)| / kvec std ℓ 0 ^ 2

/-! ## 4. Package 3: the exact patch (`Flex/ExactPatch.lean`) -/

/-- P3a. Ricci tensor and trace are smooth functions of the 2-jet of the metric. -/
def JetSmooth : Prop := ∀ a b : Fin 4,
  ContDiffOn ℝ ∞ (fun z : Mat4 × Jet1 × Jet2 => jetRic z.1 z.2.1 z.2.2 a b) {z | z.1.det ≠ 0} ∧
  ContDiffOn ℝ ∞ (fun z : Mat4 × Jet1 × Jet2 => gtr z.1 (jetT z.1 z.2.1 z.2.2)) {z | z.1.det ≠ 0}

/-- P3b. **Exact patch step.** As `patch_step`, but the trace does not change; `k_0 ≠ 0` for the phase is needed. -/
def PatchExact : Prop := ∃ K : ℝ → ℝ, IsConst K ∧ ∀ (M b : ℝ) (Ω : Set (Pt 4)) (g : Pt 4 → Mat4) (J f : Pt 4 → Vec4)
    (β C : Pt 4 → ℝ) (ℓ : Pt 4 →L[ℝ] ℝ), 1 ≤ M → IsOpen Ω → Fwd Ω b → ContDiffOn ℝ ∞ g Ω → ContDiffOn ℝ ∞ J Ω →
    ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ β Ω → ContDiffOn ℝ ∞ C Ω → (∀ x ∈ Ω, IsLorentzian (g x) ∧ NullG (g x)) →
    IsCompact (tsupport C) → tsupport C ⊆ Ω → (∀ x ∈ tsupport C, x 0 < b) →
    (∀ x ∈ tsupport C, Adm M (g x) (J x) (f x) (β x) (C x)) → ‖kvec std ℓ‖ = 1 → kvec std ℓ 0 ≠ 0 →
    (∀ x ∈ tsupport C, K M * (|kvec std ℓ ⬝ᵥ J x| + |kvec std ℓ ⬝ᵥ f x|) ≤ 1) →
    ∀ e : ℝ, 0 < e → ∃ (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4), XMove Ω (tsupport C) b e g J g' J' ∧
      ∀ x ∈ tsupport C,
        StepErr std g J g' J' (β x) (C x • dyad (f x)) x
          (K M * (|kvec std ℓ ⬝ᵥ J x| + |kvec std ℓ ⬝ᵥ f x|) / kvec std ℓ 0 ^ 2 + e) ∧
        StepSize std g J g' J' x (K M * (|ip (g x) (J x) (f x)| + √(C x)) / kvec std ℓ 0 ^ 2 + e) ∧
        ∀ v, VLe v 1 → |v ⬝ᵥ J' x| ≤
          K M * (|v ⬝ᵥ J x| + |v ⬝ᵥ f x| + |kvec std ℓ ⬝ᵥ J x| + |kvec std ℓ ⬝ᵥ f x|) + e

/-! ## 5. Package 4: one term, many terms (`Flex/ExactTerm.lean`, `Flex/ExactTerms.lean`) -/

/-- P4a. **Not proved and not used**; replaced by `TermExactT`. One term with transversality. `M` bounds the values,
`M₁` the transversality: only the change of the second derivatives depends on `M₁`. The last clause (with a constant that does not depend on `M₁`) is used for P4b: if `v`
kills `f` and nearly kills `J`, then it nearly kills `J'`. -/
def TermExact : Prop := ∃ K : ℝ → ℝ, IsConst K ∧ ∀ (M M₁ b : ℝ) (Ω : Set (Pt 4)) (g : Pt 4 → Mat4)
    (J f : Pt 4 → Vec4) (β C : Pt 4 → ℝ), 1 ≤ M → 1 ≤ M₁ → IsOpen Ω → Fwd Ω b → ContDiffOn ℝ ∞ g Ω →
    ContDiffOn ℝ ∞ J Ω → ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ β Ω → ContDiffOn ℝ ∞ C Ω →
    (∀ x ∈ Ω, IsLorentzian (g x) ∧ NullG (g x)) → IsCompact (tsupport C) → tsupport C ⊆ Ω →
    (∀ x ∈ tsupport C, x 0 < b) → (∀ x ∈ tsupport C, Adm M (g x) (J x) (f x) (β x) (C x) ∧ Trans M₁ (J x) (f x)) →
    ∀ e : ℝ, 0 < e → ∃ (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4), XMove Ω (tsupport C) b e g J g' J' ∧
      ∀ x ∈ tsupport C, StepErr std g J g' J' (β x) (C x • dyad (f x)) x e ∧
        StepSize std g J g' J' x (K M * M₁ ^ 2 * (|ip (g x) (J x) (f x)| + √(C x)) + e) ∧
        ∀ v, VLe v 1 → |v ⬝ᵥ J' x| ≤ K M * (|v ⬝ᵥ J x| + |v ⬝ᵥ f x|) + e

/-- P4b. One term with a **constant** vector `h`, without transversality: the coefficient is divided into the part where
`J, h, ∂_0` are independent and the part where they are nearly dependent; there `h` is replaced by `h + δ h'`. The
second derivatives of the metric are not estimated. -/
def TermFar : Prop := ∀ (M b : ℝ) (Ω : Set (Pt 4)) (g : Pt 4 → Mat4) (J : Pt 4 → Vec4) (h : Vec4)
    (β C : Pt 4 → ℝ), 1 ≤ M → IsOpen Ω → Fwd Ω b → ContDiffOn ℝ ∞ g Ω → ContDiffOn ℝ ∞ J Ω →
    ContDiffOn ℝ ∞ β Ω → ContDiffOn ℝ ∞ C Ω → (∀ x ∈ Ω, IsLorentzian (g x) ∧ NullG (g x)) →
    IsCompact (tsupport C) → tsupport C ⊆ Ω → (∀ x ∈ tsupport C, x 0 < b) →
    (∀ x ∈ tsupport C, Adm M (g x) (J x) h (β x) (C x)) →
    ∀ e : ℝ, 0 < e → ∃ (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4), XMove Ω (tsupport C) b e g J g' J' ∧
      ∀ x ∈ tsupport C, StepErr std g J g' J' (β x) (C x • dyad h) x e

/-- P4. **All terms.** Twelve near terms `C_l f_l f_l` of size `ψ`, small compared with `1/K(M)`, with transversality;
then any number of far terms `D_i h_i h_i` with constant `h_i`. The estimate of the second derivatives holds where no far
term is active. -/
def TermsExact : Prop := ∃ K : ℝ → ℝ, IsConst K ∧ ∀ (M M' ψ b : ℝ) (N : ℕ) (Ω S : Set (Pt 4)) (g : Pt 4 → Mat4)
    (J : Pt 4 → Vec4) (β : Pt 4 → ℝ) (f : Idx12 → Pt 4 → Vec4) (C : Idx12 → Pt 4 → ℝ) (h : Fin N → Vec4)
    (D : Fin N → Pt 4 → ℝ), 1 ≤ M → 1 ≤ M' → 0 ≤ ψ → K M * ψ ≤ 1 → IsOpen Ω → Fwd Ω b → IsCompact S → S ⊆ Ω →
    (∀ x ∈ S, x 0 < b) → ContDiffOn ℝ ∞ g Ω → ContDiffOn ℝ ∞ J Ω → ContDiffOn ℝ ∞ β Ω →
    (∀ l, ContDiffOn ℝ ∞ (f l) Ω ∧ ContDiffOn ℝ ∞ (C l) Ω ∧ tsupport (C l) ⊆ S) →
    (∀ i, ContDiffOn ℝ ∞ (D i) Ω ∧ tsupport (D i) ⊆ S) → (∀ x ∈ Ω, IsLorentzian (g x) ∧ NullG (g x)) →
    (∀ x ∈ S, AdmN M' (g x) (J x) (β x) (Sum.elim (fun l => x ∈ tsupport (C l)) fun i => x ∈ tsupport (D i))
      (Sum.elim (fun l => f l x) h) (Sum.elim (fun l => C l x) fun i => D i x)) →
    (∀ l, ∀ x ∈ tsupport (C l), AdmN M (g x) (J x) (β x) (fun l => x ∈ tsupport (C l)) (fun l => f l x)
      (fun l => C l x) ∧ Trans M (J x) (f l x) ∧ |ip (g x) (J x) (f l x)| + √(C l x) ≤ ψ) →
    ∀ e : ℝ, 0 < e → ∃ (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4), XMove Ω S b e g J g' J' ∧
      ∀ x ∈ S, StepErr std g J g' J' (β x) (∑ l, C l x • dyad (f l x) + ∑ i, D i x • dyad (h i)) x e ∧
        ((∀ i, x ∉ tsupport (D i)) → StepSize std g J g' J' x (K M * ψ + e))

/-! ## 6. Package 5: the decomposition (`Flex/ExactDecomp.lean`, `Flex/ExactFar.lean`) -/

/-- P5a. An orthonormal frame of `J^⊥`, smooth in `(g, J)`, in which `∂_0` has the fixed components `(2,3,6)/7`, up to
the factor `α`. -/
def NullFrame : Prop := ∃ e : Fin 3 → Mat4 × Vec4 → Vec4, ∀ (g : Mat4) (J : Vec4), IsLorentzian g → NullG g →
  ip g J J < 0 → (∀ i, ContDiffAt ℝ ∞ (e i) (g, J)) ∧ (∀ i, ip g J (e i (g, J)) = 0) ∧
    (∀ i j, ip g (e i (g, J)) (e j (g, J)) = if i = j then 1 else 0) ∧
    ∃ α : ℝ, α ^ 2 = (J 1) ^ 2 / (-ip g J J) ∧ ∀ i, ip g (Pi.single 0 1) (e i (g, J)) = α * (![2, 3, 6] i / 7)

/-- P5. **Decomposition.** Near a fluid (on `S₀`) twelve terms of size `√τ` with transversality; elsewhere finitely many
terms with constant vectors. `T` is an arbitrary smooth field, not necessarily an energy tensor. -/
def DecompExact : Prop := ∃ (om : ℝ → ℝ → ℝ) (K : ℝ → ℝ), IsConst K ∧ (∀ M τ, 1 ≤ M → 0 < τ → 0 < om M τ) ∧
  ∀ (Ω U : Set (Pt 4)) (p w n : Pt 4 → ℝ) (g T : Pt 4 → Mat4) (J : Pt 4 → Vec4) (L₀ S₀ S₁ : Set (Pt 4)) (M τ : ℝ),
    IsOpen Ω → ContDiffOn ℝ ∞ p Ω → ContDiffOn ℝ ∞ w Ω → ContDiffOn ℝ ∞ n Ω → ContDiffOn ℝ ∞ g Ω → ContDiffOn ℝ ∞ T Ω →
    ContDiffOn ℝ ∞ J Ω → (∀ x ∈ Ω, PStrict (p x) (w x) (n x) (g x) (T x) (J x)) → IsOpen U → U ⊆ Ω → IsCompact L₀ →
    IsCompact S₀ → IsCompact S₁ → L₀ ⊆ interior S₀ → S₀ ⊆ S₁ → S₁ ⊆ U → 1 ≤ M → 0 < τ → K M * √τ ≤ 1 →
    (∀ x ∈ S₀, PVal M (p x) (w x) (n x) (g x) (J x) ∧
      MLe (presid (p x) (w x) (n x) τ (g x) (T x) (J x)) (om M τ)) →
    ∃ (N : ℕ) (S₂ : Set (Pt 4)) (M' τ₀ : ℝ) (h : Fin N → Vec4), IsCompact S₂ ∧ S₁ ⊆ S₂ ∧ S₂ ⊆ U ∧ 1 ≤ M' ∧ 0 < τ₀ ∧
      ∀ τ', 0 < τ' → τ' < τ₀ → ∃ (θ : Pt 4 → ℝ) (f : Idx12 → Pt 4 → Vec4) (C : Idx12 → Pt 4 → ℝ)
        (D : Fin N → Pt 4 → ℝ),
        (∀ l, ContDiffOn ℝ ∞ (f l) Ω ∧ ContDiffOn ℝ ∞ (C l) Ω ∧ tsupport (C l) ⊆ S₂) ∧
        (∀ i, ContDiffOn ℝ ∞ (D i) Ω ∧ tsupport (D i) ⊆ S₂) ∧
        (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧ (∀ x ∈ S₁, θ x = 1) ∧
        (∀ x ∈ S₂, pb (w x) (n x) τ' • (∑ l, C l x • dyad (f l x) + ∑ i, D i x • dyad (h i))
            = θ x • presid (p x) (w x) (n x) τ' (g x) (T x) (J x) ∧
          AdmN M' (g x) (J x) (pb (w x) (n x) τ')
            (Sum.elim (fun l => x ∈ tsupport (C l)) fun i => x ∈ tsupport (D i))
            (Sum.elim (fun l => f l x) h) (Sum.elim (fun l => C l x) fun i => D i x)) ∧
        (∀ l, ∀ x ∈ tsupport (C l), AdmN (K M) (g x) (J x) (pb (w x) (n x) τ') (fun l => x ∈ tsupport (C l))
            (fun l => f l x) (fun l => C l x) ∧ Trans (K M) (J x) (f l x) ∧
          |ip (g x) (J x) (f l x)| + √(C l x) ≤ K M * √τ) ∧
        ∀ x ∈ L₀, ∀ i, x ∉ tsupport (D i)

/-- P5b. Bounds on a compact set; the deviation from the near-fluid tensor is positive for small `τ'`. (As
`compact_values`; used by package 6.) -/
def CompactExact : Prop := ∀ (Ω S : Set (Pt 4)) (p w n : Pt 4 → ℝ) (g T : Pt 4 → Mat4) (J : Pt 4 → Vec4),
  IsOpen Ω → ContDiffOn ℝ ∞ p Ω → ContDiffOn ℝ ∞ w Ω → ContDiffOn ℝ ∞ n Ω → ContDiffOn ℝ ∞ g Ω → ContDiffOn ℝ ∞ T Ω →
  ContDiffOn ℝ ∞ J Ω → (∀ x ∈ Ω, PStrict (p x) (w x) (n x) (g x) (T x) (J x)) → IsCompact S → S ⊆ Ω →
  ∃ M τ₀ : ℝ, 1 ≤ M ∧ 0 < τ₀ ∧ ∀ x ∈ S, PVal M (p x) (w x) (n x) (g x) (J x) ∧ ∀ τ', 0 < τ' → τ' < τ₀ →
    (presid (p x) (w x) (n x) τ' (g x) (T x) (J x)).PosSemidef ∧
    0 ≤ gtr (g x) (presid (p x) (w x) (n x) τ' (g x) (T x) (J x))

/-! ## 7. Package 6: the stages and the limit (`Flex/ExactMaster.lean`, `Flex/ExactMain.lean`) -/

/-- P6a. **Stage.** The domain shrinks from `Ω` to `Ω ∩ {x⁰ < b}`. -/
def MasterExact : Prop := ∃ (om : ℝ → ℝ → ℝ) (K : ℝ → ℝ), IsConst K ∧ (∀ M τ, 1 ≤ M → 0 < τ → 0 < om M τ) ∧
  ∀ (Ω : Set (Pt 4)) (b : ℝ) (p w n : Pt 4 → ℝ) (g : Pt 4 → Mat4) (J : Pt 4 → Vec4) (L₀ S₀ S₁ : Set (Pt 4)) (M τ : ℝ),
    IsOpen Ω → Fwd Ω b → ExactSub Ω p w n g J → IsCompact L₀ → IsCompact S₀ → IsCompact S₁ → L₀ ⊆ interior S₀ →
    S₀ ⊆ S₁ → S₁ ⊆ Ω ∩ {x | x 0 < b} → 1 ≤ M → 0 < τ → K M * √τ ≤ 1 →
    (∀ x ∈ S₀, PVal M (p x) (w x) (n x) (g x) (J x) ∧
      MLe (presid (p x) (w x) (n x) τ (g x) (energy std g x) (J x)) (om M τ)) →
    ∃ (S₂ : Set (Pt 4)) (M' τ₀ : ℝ), IsCompact S₂ ∧ S₂ ⊆ Ω ∩ {x | x 0 < b} ∧ 1 ≤ M' ∧ 0 < τ₀ ∧
      ∀ τ' e : ℝ, 0 < τ' → τ' < τ₀ → 0 < e → ∃ (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4),
        ExactSub (Ω ∩ {x | x 0 < b}) p w n g' J' ∧ XMove Ω S₂ b e g J g' J' ∧
        (∀ x ∈ S₁, PVal M' (p x) (w x) (n x) (g' x) (J' x) ∧
          MLe (presid (p x) (w x) (n x) τ' (g' x) (energy std g' x) (J' x)) e) ∧
        ∀ x ∈ L₀, VLe (J' x - J x) (K M * √τ + e) ∧ D2Le std g g' x (K M * √τ + e)

/-! ## 8. Tubes and exact moves: lemmas used by several packages -/

@[simp] lemma std_zero_zero : std 0 0 = 1 := by simp [std]

lemma flow_zero (x : Pt 4) (s : ℝ) : (x + s • std 0) 0 = x 0 + s := by simp

lemma isOpen_level (b : ℝ) : IsOpen {x : Pt 4 | x 0 < b} := isOpen_lt (continuous_apply 0) continuous_const

lemma subset_tube {S : Set (Pt 4)} {b : ℝ} {x : Pt 4} (hx : x ∈ S) (hb : x 0 ≤ b) : x ∈ tube S b :=
  ⟨x, hx, 0, le_rfl, by simp, hb⟩

lemma tube_mono {S S' : Set (Pt 4)} (h : S ⊆ S') (b : ℝ) : tube S b ⊆ tube S' b :=
  fun _ ⟨x, hx, s, hs, hy, hb⟩ => ⟨x, h hx, s, hs, hy, hb⟩

lemma tube_subset {Ω S : Set (Pt 4)} {b : ℝ} (hF : Fwd Ω b) (hS : S ⊆ Ω) : tube S b ⊆ Ω := by
  rintro y ⟨x, hx, s, hs, rfl, hb⟩
  exact hF x (hS hx) s hs (by simpa using hb)

/-- The tube over a compact set is compact. -/
theorem tube_compact {S : Set (Pt 4)} (hS : IsCompact S) (b : ℝ) : IsCompact (tube S b) := by
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (f := fun x : Pt 4 => x 0) (continuous_apply 0).continuousOn
  have h1 : IsCompact ((S ×ˢ Set.Icc (0:ℝ) (b + B)) ∩ {z : Pt 4 × ℝ | z.1 0 + z.2 ≤ b}) :=
    (hS.prod isCompact_Icc).inter_right (isClosed_le (by fun_prop) continuous_const)
  have h2 := h1.image (f := fun z : Pt 4 × ℝ => z.1 + z.2 • std 0) (by fun_prop)
  convert h2 using 1
  ext y
  constructor
  · rintro ⟨x, hx, s, hs, rfl, hb⟩
    have h3 : |x 0| ≤ B := by simpa using hB x hx
    have h4 : x 0 + s ≤ b := by simpa using hb
    exact ⟨(x, s), ⟨⟨hx, hs, by linarith [neg_abs_le (x 0)]⟩, h4⟩, rfl⟩
  · rintro ⟨⟨x, s⟩, ⟨⟨hx, hs, -⟩, hb⟩, rfl⟩
    exact ⟨x, hx, s, hs, rfl, by simpa using hb⟩

/-- The next domain of the iteration is again invariant, for every smaller level. -/
lemma fwd_inter {Ω : Set (Pt 4)} {T b b' : ℝ} (hF : ∀ x ∈ Ω, ∀ s : ℝ, 0 ≤ s → x 0 + s < T → x + s • std 0 ∈ Ω)
    (hb : b' < b) (hT : b ≤ T) : Fwd (Ω ∩ {x | x 0 < b}) b' := fun x hx s hs h =>
  ⟨hF x hx.1 s hs (by linarith), by simpa using lt_of_le_of_lt h hb⟩

theorem XMove.mono {Ω S S' : Set (Pt 4)} {b e e' : ℝ} {g g' : Pt 4 → Mat4} {J J' : Pt 4 → Vec4}
    (h : XMove Ω S b e g J g' J') (hS : S ⊆ S') (he : e ≤ e') : XMove Ω S' b e' g J g' J' where
  smooth_g := h.smooth_g
  smooth_J := h.smooth_J
  lorentz := h.lorentz
  off_J x hx := h.off_J x fun h' => hx (hS h')
  off_g x hx hb ht := h.off_g x hx hb fun h' => ht (tube_mono hS b h')
  trace := h.trace
  close x hx hb := ⟨fun a c => ((h.close x hx hb).1 a c).trans he, fun d a c => ((h.close x hx hb).2 d a c).trans he⟩
  quiet x hx hb hxS :=
    let q := h.quiet x hx hb fun h' => hxS (hS h')
    ⟨fun c d a a' => (q.1 c d a a').trans he, fun a a' => (q.2 a a').trans he⟩
  current := by
    obtain ⟨β, h1, h2, h3, h4, h5⟩ := h.current
    exact ⟨β, h1, h2, fun x hx => h3 x fun h' => hx (hS h'), fun x a c => (h4 x a c).trans he, h5⟩

theorem XMove.refl {Ω S : Set (Pt 4)} {b e : ℝ} (he : 0 ≤ e) {g : Pt 4 → Mat4} {J : Pt 4 → Vec4}
    (hg : ContDiffOn ℝ ∞ g Ω) (hJ : ContDiffOn ℝ ∞ J Ω) (hl : ∀ x ∈ Ω, IsLorentzian (g x) ∧ NullG (g x)) :
    XMove Ω S b e g J g J where
  smooth_g := hg
  smooth_J := hJ
  lorentz := hl
  off_J _ _ := rfl
  off_g _ _ _ _ := rfl
  trace _ _ _ := rfl
  close x _ _ := ⟨fun a c => by simpa using he, fun d a c => by simpa using he⟩
  quiet x _ _ _ := ⟨fun c d a a' => by simpa using he, fun a a' => by simpa using he⟩
  current := ⟨fun _ => 0, contDiff_const, by simp, by simp, fun x a c => by simpa using he, fun x _ a => by
    have : ∀ c, pd std c (fun _ : Pt 4 => (0 : Mat4) a c) x = 0 := fun c => pd_const std c _ x
    simp only [this, Finset.sum_const_zero, add_zero]⟩

/-- Two exact moves one after the other. -/
theorem XMove.trans {Ω S S' : Set (Pt 4)} {b e e' : ℝ} {g g' g'' : Pt 4 → Mat4} {J J' J'' : Pt 4 → Vec4}
    (h : XMove Ω S b e g J g' J') (h' : XMove Ω S' b e' g' J' g'' J'') :
    XMove Ω (S ∪ S') b (e + e') g J g'' J'' where
  smooth_g := h'.smooth_g
  smooth_J := h'.smooth_J
  lorentz := h'.lorentz
  off_J x hx := (h'.off_J x fun k => hx (Or.inr k)).trans (h.off_J x fun k => hx (Or.inl k))
  off_g x hx hb ht := (h'.off_g x hx hb fun k => ht (tube_mono Set.subset_union_right b k)).trans
    (h.off_g x hx hb fun k => ht (tube_mono Set.subset_union_left b k))
  trace x hx hb := (h'.trace x hx hb).trans (h.trace x hx hb)
  close x hx hb := by
    have h1 := h.close x hx hb
    have h2 := h'.close x hx hb
    refine ⟨fun a c => ?_, fun d a c => ?_⟩
    · have h3 := abs_add_le ((g' x - g x) a c) ((g'' x - g' x) a c)
      have h4 : (g'' x - g x) a c = (g' x - g x) a c + (g'' x - g' x) a c := by simp
      rw [h4]; exact h3.trans (add_le_add (h1.1 a c) (h2.1 a c))
    · refine (abs_sub_le _ (pd std d (fun y => g' y a c) x) _).trans ?_
      linarith [h1.2 d a c, h2.2 d a c]
  quiet x hx hb hxS := by
    have h1 := h.quiet x hx hb fun k => hxS (Or.inl k)
    have h2 := h'.quiet x hx hb fun k => hxS (Or.inr k)
    refine ⟨fun c d a a' => ?_, fun a a' => ?_⟩
    · refine (abs_sub_le _ (pd std c (pd std d fun y => g' y a a') x) _).trans ?_
      linarith [h1.1 c d a a', h2.1 c d a a']
    · have h4 : (energy std g'' x - energy std g x) a a'
          = (energy std g' x - energy std g x) a a' + (energy std g'' x - energy std g' x) a a' := by simp
      rw [h4]; exact (abs_add_le _ _).trans (add_le_add (h1.2 a a') (h2.2 a a'))
  current := by
    obtain ⟨β, h1, h2, h3, h4, h5⟩ := h.current
    obtain ⟨β', k1, k2, k3, k4, k5⟩ := h'.current
    refine ⟨fun x => β x + β' x, h1.add k1, fun x a c => ?_, fun x hx => ?_, fun x a c => ?_, fun x hx a => ?_⟩
    · simp only [Matrix.add_apply, h2 x a c, k2 x a c]; ring
    · show β x + β' x = 0
      rw [h3 x fun k => hx (Or.inl k), k3 x fun k => hx (Or.inr k), add_zero]
    · exact (abs_add_le _ _).trans (add_le_add (h4 x a c) (k4 x a c))
    · rw [k5 x hx a, h5 x hx a, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      have d1 : DifferentiableAt ℝ (fun y => β y a c) x :=
        (contDiffOn_univ.1 (contDiffOn_entry h1.contDiffOn a c)).contDiffAt.differentiableAt (by simp)
      have d2 : DifferentiableAt ℝ (fun y => β' y a c) x :=
        (contDiffOn_univ.1 (contDiffOn_entry k1.contDiffOn a c)).contDiffAt.differentiableAt (by simp)
      exact (pd_add std d1 d2).symm

/-- A strict subsolution on `Ω` is one on every smaller set. -/
theorem ExactSub.mono {Ω Ω' : Set (Pt 4)} {p w n : Pt 4 → ℝ} {g : Pt 4 → Mat4} {J : Pt 4 → Vec4}
    (h : ExactSub Ω p w n g J) (hs : Ω' ⊆ Ω) : ExactSub Ω' p w n g J :=
  ⟨h.smooth_p.mono hs, h.smooth_w.mono hs, h.smooth_n.mono hs, h.smooth_g.mono hs, h.smooth_J.mono hs,
    fun x hx => h.conserved x (hs hx), fun x hx => h.strict x (hs hx)⟩

/-! ## 9. The radiation universe (optional part of package 1) -/

/-- The spatially flat radiation universe in null coordinates:
`-2 dx⁰ dx¹ + (x⁰)^{2/3} ((dx¹)² + (dx²)² + (dx³)²)`. -/
def radG (x : Pt 4) : Mat4 := Matrix.of
  ![![0, -1, 0, 0], ![-1, (x 0) ^ (2 / 3 : ℝ), 0, 0], ![0, 0, (x 0) ^ (2 / 3 : ℝ), 0], ![0, 0, 0, (x 0) ^ (2 / 3 : ℝ)]]

/-- Its pressure `p = (72 π)⁻¹ (x⁰)^{-4/3}`. -/
def radP (x : Pt 4) : ℝ := (72 * Real.pi)⁻¹ * (x 0) ^ (-(4 / 3) : ℝ)

/-- Its velocity. -/
def radU (x : Pt 4) : Vec4 := ![(x 0) ^ (1 / 3 : ℝ), (x 0) ^ (-(1 / 3) : ℝ), 0, 0]

/-- P1d. For `0 < y < 1` and `y³ < c`, `4c² < y²(3 + y⁴)`, the radiation universe with the current `c p^{3/4} u` is a
strict subsolution for the pressure `y⁴ p`, the enthalpy `4 y⁴ p` and the density `y³ p^{3/4}` (`n = P^{3/4}` as a
function of the new pressure `P = y⁴ p`). -/
def RadiationStart : Prop := ∀ y c : ℝ, 0 < y → y < 1 → y ^ 3 < c → 4 * c ^ 2 < y ^ 2 * (3 + y ^ 4) →
  ExactSub {x | 0 < x 0} (fun x => y ^ 4 * radP x) (fun x => 4 * (y ^ 4 * radP x))
    (fun x => y ^ 3 * radP x ^ (3 / 4 : ℝ)) radG (fun x => (c * radP x ^ (3 / 4 : ℝ)) • radU x)

/-- **Corollary without hypotheses.** For every `0 < y < 1` there are exact solutions for radiation (`ε = 3p`), as near
as desired to the radiation universe in `C¹`, whose pressure is exactly `y⁴` times the pressure of that universe. -/
def RadiationUniverse : Prop := ∀ (y T' : ℝ) (η : Pt 4 → ℝ), 0 < y → y < 1 → ContinuousOn η {x | 0 < x 0} →
  (∀ x : Pt 4, 0 < x 0 → 0 < η x) → ∃ (c : ℝ) (g : Pt 4 → Mat4) (u : Pt 4 → Vec4) (B : Pt 4 → Mat4),
    ExactConclusion {x | 0 < x 0 ∧ x 0 < T'} (fun x => y ^ 4 * radP x) (fun x => 4 * (y ^ 4 * radP x))
      (fun x => y ^ 3 * radP x ^ (3 / 4 : ℝ)) radG (fun x => (c * radP x ^ (3 / 4 : ℝ)) • radU x) η g u B

/-! ## 10. The assembly -/

/-- The packages give the theorem. (Correct, but not used: see `assemblyB` in `ExactMain.lean`.) -/
theorem assembly (p1 : NullGeometry) (p2 : OscOde) (p3 : NullGeometry → OscOde → PatchExact)
    (p4 : PatchExact → TermsExact) (p5 : DecompExact) (p5b : CompactExact)
    (p6a : TermsExact → DecompExact → CompactExact → MasterExact) (p6b : MasterExact → TheoremExact) : TheoremExact :=
  p6b (p6a (p4 (p3 p1 p2)) p5 p5b)

/-- The radiation universe: there is room for the constant `c`, and `{0 < x⁰}` is invariant under the flow. -/
theorem radiationUniverse (h : TheoremExact) (hs : RadiationStart) : RadiationUniverse := by
  intro y T' η hy hy1 hη hη0
  have hy4 : y ^ 4 < 1 := pow_lt_one₀ hy.le hy1 (by norm_num)
  have hy6 : 4 * (y ^ 3) ^ 2 < y ^ 2 * (3 + y ^ 4) := by nlinarith [pow_pos hy 2]
  obtain ⟨c, hc1, hc2⟩ : ∃ c, y ^ 3 < c ∧ 4 * c ^ 2 < y ^ 2 * (3 + y ^ 4) := by
    have h1 : ContinuousAt (fun c : ℝ => 4 * c ^ 2) (y ^ 3) := by fun_prop
    have h2 : ∀ᶠ c in nhds (y ^ 3), 4 * c ^ 2 < y ^ 2 * (3 + y ^ 4) := h1.eventually_lt continuousAt_const hy6
    have h3 : ∀ᶠ c in nhdsWithin (y ^ 3) (Set.Ioi (y ^ 3)), y ^ 3 < c ∧ 4 * c ^ 2 < y ^ 2 * (3 + y ^ 4) :=
      (eventually_nhdsWithin_of_forall fun c hc => hc).and (h2.filter_mono nhdsWithin_le_nhds)
    exact h3.exists
  obtain ⟨g, u, B, hC⟩ := h {x | 0 < x 0} (T' + 1) T' _ _ _ _ _ η (isOpen_lt continuous_const (continuous_apply 0))
    (fun x hx s hs' _ => by
      show 0 < (x + s • std 0) 0
      rw [flow_zero]; exact add_pos_of_pos_of_nonneg hx hs') (by linarith) (hs y c hy hy1 hc1 hc2) hη hη0
  exact ⟨c, g, u, B, hC⟩

end Exact
end Flexibility
