import Flex.Law

/-!
# Definitions

Coordinates: a point is `x : Pt m = (Fin m → ℝ)`. Tensors have four indices values `0,1,2,3`. The operator
`∂_a` is the derivative in the direction of a fixed vector `P a`:

* `P = std` (`m = 4`, `P a = e_a`): `∂_a` is the usual partial derivative on `ℝ⁴`;
* `m = 3`, `P 0 = 0`, `P (i+1) = e_i`: functions that do not depend on `x⁰` (the stationary case).

All norms are maximum norms. `Mat4` carries the norm `max |A_ab|` (`Matrix.Norms.Elementwise`).
-/

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

/-- Points of the coordinate space. -/
abbrev Pt (m : ℕ) := Fin m → ℝ

/-- The standard directions in `ℝ⁴`: `∂_a` is then the partial derivative. -/
def std : Fin 4 → Pt 4 := fun a => Pi.single a 1

variable {m : ℕ} (P : Fin 4 → Pt m)

/-- `∂_a F (x)`. -/
def pd (a : Fin 4) (F : Pt m → ℝ) (x : Pt m) : ℝ := fderiv ℝ F x (P a)

/-! ## Curvature: the standard coordinate formulas -/

/-- `Γ^a_{bc} = ½ g^{ad} (∂_b g_{dc} + ∂_c g_{db} - ∂_d g_{bc})`. -/
def christoffel (g : Pt m → Mat4) (x : Pt m) (a b c : Fin 4) : ℝ :=
  1 / 2 * ∑ d, (g x)⁻¹ a d * (pd P b (fun y => g y d c) x + pd P c (fun y => g y d b) x
    - pd P d (fun y => g y b c) x)

/-- `R_{bc} = ∂_a Γ^a_{bc} - ∂_c Γ^a_{ba} + Γ^a_{ad} Γ^d_{bc} - Γ^a_{cd} Γ^d_{ba}`. -/
def ricci (g : Pt m → Mat4) (x : Pt m) (b c : Fin 4) : ℝ :=
  ∑ a, pd P a (fun y => christoffel P g y a b c) x - ∑ a, pd P c (fun y => christoffel P g y a b a) x
    + ∑ a, ∑ d, (christoffel P g x a a d * christoffel P g x d b c
      - christoffel P g x a c d * christoffel P g x d b a)

/-- `R = g^{ab} R_{ab}`. -/
def scalarCurv (g : Pt m → Mat4) (x : Pt m) : ℝ := ∑ a, ∑ b, (g x)⁻¹ a b * ricci P g x a b

/-- `G_{ab} = R_{ab} - ½ R g_{ab}`. -/
def einsteinLow (g : Pt m → Mat4) (x : Pt m) (a b : Fin 4) : ℝ :=
  ricci P g x a b - 1 / 2 * scalarCurv P g x * g x a b

/-- The Einstein tensor with upper indices, `G^{ab} = g^{ac} g^{bd} G_{cd}`. -/
def einstein (g : Pt m → Mat4) (x : Pt m) : Mat4 :=
  Matrix.of fun a b => ∑ c, ∑ d, (g x)⁻¹ a c * (g x)⁻¹ b d * einsteinLow P g x c d

/-- The energy tensor that the metric defines, `T^{ab} = G^{ab} / 8π`. -/
def energy (g : Pt m → Mat4) (x : Pt m) : Mat4 := (8 * Real.pi)⁻¹ • einstein P g x

/-- `t = g_{ab} T^{ab}`. -/
def trT (g : Pt m → Mat4) (x : Pt m) : ℝ := gtr (g x) (energy P g x)

/-! ## The current -/

/-- The density `√|det g| J^a` of the vector field `J`. -/
def dens (g : Pt m → Mat4) (J : Pt m → Vec4) (x : Pt m) (a : Fin 4) : ℝ := √|(g x).det| * J x a

/-- `∂_a (√|g| J^a) = √|g| ∇_a J^a`. -/
def divDens (g : Pt m → Mat4) (J : Pt m → Vec4) (x : Pt m) : ℝ :=
  ∑ a, pd P a (fun y => dens g J y a) x

/-- `(g, J)` is a **strict subsolution** on `Ω` for the law `L`: `g` is a smooth Lorentzian metric, `J` a smooth
timelike vector field with `∇_a J^a = 0`, `t ∈ I`, and (2.3) holds (see `Law.StrictAt`). -/
structure StrictSub (L : Law) (Ω : Set (Pt m)) (g : Pt m → Mat4) (J : Pt m → Vec4) : Prop where
  smooth_g : ContDiffOn ℝ ∞ g Ω
  smooth_J : ContDiffOn ℝ ∞ J Ω
  lorentz : ∀ x ∈ Ω, IsLorentzian (g x)
  conserved : ∀ x ∈ Ω, divDens P g J x = 0
  strict : ∀ x ∈ Ω, L.StrictAt (g x) (energy P g x) (J x)

/-- Test functions on `Ω`. -/
def IsTest (Ω : Set (Pt m)) (φ : Pt m → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- What the proof needs of the directions `P`: they span the coordinate space, whose dimension is at least 3.
Then every two vectors `J, f` have a common phase: `Dirs.exists_phase`. -/
structure Dirs : Prop where
  three_le : 3 ≤ m
  span : Submodule.span ℝ (Set.range P) = ⊤

/-! ## Quantities used in the proof -/

/-- `|v_a| ≤ M` for all `a`. -/
def VLe (v : Vec4) (M : ℝ) : Prop := ∀ a, |v a| ≤ M
/-- `|A_ab| ≤ M` for all `a, b`. -/
def MLe (A : Mat4) (M : ℝ) : Prop := ∀ a b, |A a b| ≤ M

/-- `|∂_c ∂_d (g' - g)_{ab}| ≤ e` at `x`. -/
def D2Le (g g' : Pt m → Mat4) (x : Pt m) (e : ℝ) : Prop :=
  ∀ c d a b, |pd P c (pd P d fun y => g' y a b) x - pd P c (pd P d fun y => g y a b) x| ≤ e

/-- `|g' - g| ≤ e`, `|∂(g' - g)| ≤ e` at `x`. -/
def C1Le (g g' : Pt m → Mat4) (x : Pt m) (e : ℝ) : Prop :=
  MLe (g' x - g x) e ∧ ∀ c a b, |pd P c (fun y => g' y a b) x - pd P c (fun y => g y a b) x| ≤ e

/-- **Move.** `(g', J')` is obtained from `(g, J)` by a smooth change inside the compact set `S`, which is at most
`e` in `C¹` for the metric, and changes the density of the current by `∂_b β^{ab}` with a smooth antisymmetric
`β`, `|β| ≤ e`, supported in `S`. -/
structure Move (Ω S : Set (Pt m)) (e : ℝ) (g : Pt m → Mat4) (J : Pt m → Vec4)
    (g' : Pt m → Mat4) (J' : Pt m → Vec4) : Prop where
  smooth_g : ContDiffOn ℝ ∞ g' Ω
  smooth_J : ContDiffOn ℝ ∞ J' Ω
  lorentz : ∀ x ∈ Ω, IsLorentzian (g' x)
  off : ∀ x, x ∉ S → g' x = g x ∧ J' x = J x
  close : ∀ x ∈ Ω, C1Le P g g' x e
  current : ∃ β : Pt m → Mat4, ContDiff ℝ ∞ β ∧ (∀ x a b, β x a b = -β x b a) ∧ (∀ x, x ∉ S → β x = 0) ∧
    (∀ x, MLe (β x) e) ∧ ∀ x ∈ Ω, ∀ a, dens g' J' x a = dens g J x a + ∑ b, pd P b (fun y => β y a b) x

/-- **Admissible values with bound `M`** at one point: metric `g`, current `J`, direction `f`, weight `b`,
amplitude `c`. All quantities that occur in the construction are bounded in terms of `M`. -/
structure Adm (M : ℝ) (g : Mat4) (J f : Vec4) (b c : ℝ) : Prop where
  lor : IsLorentzian g
  g_le : MLe g M
  inv_le : MLe g⁻¹ M
  J_le : VLe J M
  f_le : VLe f M
  f_sp : M⁻¹ ≤ ip g f f
  b_ge : M⁻¹ ≤ b
  b_le : b ≤ M
  c_nonneg : 0 ≤ c
  room : M⁻¹ ≤ -ip g J J - c * ip g f f

/-- The same for a family of terms `C_l f_l f_l`. Only the terms with `act l` ("active at the point") have to be
bounded; the others have `C_l = 0`. -/
structure AdmN {ι : Type} [Fintype ι] (M : ℝ) (g : Mat4) (J : Vec4) (b : ℝ) (act : ι → Prop) (f : ι → Vec4)
    (c : ι → ℝ) : Prop where
  lor : IsLorentzian g
  g_le : MLe g M
  inv_le : MLe g⁻¹ M
  J_le : VLe J M
  f_le : ∀ l, act l → VLe (f l) M
  f_sp : ∀ l, act l → M⁻¹ ≤ ip g (f l) (f l)
  b_ge : M⁻¹ ≤ b
  b_le : b ≤ M
  c_nonneg : ∀ l, 0 ≤ c l
  c_zero : ∀ l, ¬act l → c l = 0
  room : M⁻¹ ≤ -ip g J J - ∑ l, c l * ip g (f l) (f l)

namespace Law
variable (L : Law)

/-- The deviation of `T` from the near-fluid tensor `(p + τ) g⁻¹ + (w + τ) n⁻² J J`, at trace `t`:
`resid τ = T - p g⁻¹ - κ J J - τ (g⁻¹ + n⁻² J J)`. For `τ = 0` it is the tensor `A` of (2.3). -/
def resid (τ : ℝ) (g T : Mat4) (J : Vec4) : Mat4 :=
  L.A g T J - τ • (g⁻¹ + ((L.n (gtr g T)) ^ 2)⁻¹ • dyad J)

/-- The weight `κ_τ = (w + τ)/n²`. -/
def bfun (τ t : ℝ) : ℝ := (L.w t + τ) / L.n t ^ 2

/-- Bounds for the state at one point, `t` its trace. -/
structure Val (M : ℝ) (g : Mat4) (J : Vec4) (t : ℝ) : Prop where
  g_le : MLe g M
  inv_le : MLe g⁻¹ M
  J_le : VLe J M
  mem : t ∈ L.I
  n_ge : M⁻¹ ≤ L.n t
  n_le : L.n t ≤ M
  w_ge : M⁻¹ ≤ L.w t
  w_le : L.w t ≤ M

end Law

/-- `k_a = ℓ(P a)`: the covector of the phase `ℓ`. -/
def kvec (ℓ : Pt m →L[ℝ] ℝ) : Vec4 := fun a => ℓ (P a)

end Flexibility
