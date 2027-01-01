import Flex.Defs

/-!
# The statement of Theorem A

`Conclusion P L Ω g₀ J₀ η g u B` says that `(g, u)` is an exact perfect-fluid solution on `Ω` near `(g₀, J₀)`:

1. `g ∈ C²(Ω)` is Lorentzian, `u` is continuous on `Ω` and `g(u,u) = -1`; with `t = g_ab T^{ab}[g]`, `t ∈ I` and
   Einstein's equations `G^{ab}[g] = 8π [(ε(t)+p(t)) u^a u^b + p(t) g^{ab}]` hold at every point of `Ω`;
2. `∇_a (n(t) u^a) = 0` in the sense of distributions: `∫ √|g| n(t) u^a ∂_a φ dx = 0` for all test functions `φ`;
3. `|g - g₀|, |∂g - ∂g₀|, |t - t₀| ≤ η` at every point of `Ω`, and `√|g| n u^a = √|g₀| J₀^a + ∂_b B^{ab}` in the sense
   of distributions with a continuous antisymmetric `B`, `|B| ≤ η`.

(`|·|` is the maximum of the components. In the paper `|·|` is the Euclidean norm of all components, and the sum of the three
terms in 3 is bounded by `η₀`. Take `η = η₀/13`: with 16 components of `g - g₀` and 64 of `∂g - ∂g₀` the sum is at most
`(4 + 8 + 1) η`, and `|B| ≤ 4 η`.) For `P = std` the operators are the partial derivatives in `ℝ⁴`.
-/

open Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

variable {m : ℕ} (P : Fin 4 → Pt m)

/-- The particle current `n(t) u`. -/
def current (L : Law) (g : Pt m → Mat4) (u : Pt m → Vec4) (x : Pt m) : Vec4 := L.n (trT P g x) • u x

structure Conclusion (L : Law) (Ω : Set (Pt m)) (g₀ : Pt m → Mat4) (J₀ : Pt m → Vec4) (η : Pt m → ℝ)
    (g : Pt m → Mat4) (u : Pt m → Vec4) (B : Pt m → Mat4) : Prop where
  metric_C2 : ContDiffOn ℝ 2 g Ω
  velocity_cont : ContinuousOn u Ω
  lorentz : ∀ x ∈ Ω, IsLorentzian (g x)
  unit : ∀ x ∈ Ω, ip (g x) (u x) (u x) = -1
  trace_mem : ∀ x ∈ Ω, trT P g x ∈ L.I
  einstein_eq : ∀ x ∈ Ω, ∀ a b, einstein P g x a b
    = 8 * Real.pi * ((L.ε (trT P g x) + L.p (trT P g x)) * (u x a * u x b) + L.p (trT P g x) * (g x)⁻¹ a b)
  conserved : ∀ φ, IsTest Ω φ → ∫ x, ∑ a, dens g (current P L g u) x a * pd P a φ x = 0
  close_g : ∀ x ∈ Ω, ∀ a b, |g x a b - g₀ x a b| ≤ η x
  close_dg : ∀ x ∈ Ω, ∀ c a b, |pd P c (fun y => g y a b) x - pd P c (fun y => g₀ y a b) x| ≤ η x
  close_t : ∀ x ∈ Ω, |trT P g x - trT P g₀ x| ≤ η x
  potential_cont : ContinuousOn B Ω
  potential_antisymm : ∀ x a b, B x a b = -B x b a
  potential_small : ∀ x ∈ Ω, ∀ a b, |B x a b| ≤ η x
  potential_eq : ∀ φ, IsTest Ω φ → ∀ a, ∫ x, (dens g (current P L g u) x a - dens g₀ J₀ x a) * φ x
    = -∫ x, ∑ b, B x a b * pd P b φ x

/-- **Theorem A, parts 1 to 3.** `Ω ⊆ ℝ⁴` open, `(g₀, J₀)` a strict subsolution on `Ω` for the law `L`, `η` a positive
continuous function on `Ω`. -/
def TheoremA : Prop :=
  ∀ (L : Law) (Ω : Set (Pt 4)) (g₀ : Pt 4 → Mat4) (J₀ : Pt 4 → Vec4) (η : Pt 4 → ℝ), IsOpen Ω →
    StrictSub std L Ω g₀ J₀ → ContinuousOn η Ω → (∀ x ∈ Ω, 0 < η x) → ∃ g u B, Conclusion std L Ω g₀ J₀ η g u B

end Flexibility
