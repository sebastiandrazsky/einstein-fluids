import Flex.ShockTheorem
import Flex.BoundaryApply
import Flex.LocalDeterminism
import Flex.Jet

/-!
# Two streams meet: smooth data, a standard gas, and a continuum of futures (statements)

This theorem is not a part of the papers that this package belongs to. This file contains definitions and statements (`def … : Prop`). The statements are not proved
here. Proved are only the fields of the gas `coldGas`, of its isentropes `isen K`, and small facts that show that the definitions mean what
they should. The proof has five parts, called packages (Packages 1 to 5); the other files `Data*.lean` prove them, and `DataMain.lean` puts
them together.

Main statement: `SmoothDataTheorem`. The gas is the ideal gas with `Γ = 4/3`, rest energy 1 per particle, cold gas included. Two
clouds of cold gas, separated by vacuum, approach each other with the velocities `∓4/5` and touch at `x⁰ = x¹ = 0`. Metric and
fluid are `C^∞` everywhere outside the thin region `|x¹| ≤ (x⁰)²/20`, `x⁰ ≥ 0`. In this region the gas has the entropy `K`; every
`K ∈ (0, 1]` occurs. All these solutions are equal outside the region, in particular for `x⁰ ≤ 0`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Data
open Shock Loc

/-! ## 1. The gas -/

lemma hasFDerivAt_coldS {z : ℝ × ℝ} (hz : 0 < z.2) :
    HasFDerivAt (fun z : ℝ × ℝ => (z.1 - z.2) * z.2 ^ (-(4 / 3) : ℝ))
      ((z.1 - z.2) • ((-(4 / 3) * z.2 ^ (-(4 / 3) - 1 : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        + z.2 ^ (-(4 / 3) : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1 - z.2) (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_fst.sub hasFDerivAt_snd
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2 ^ (-(4 / 3) : ℝ))
      ((-(4 / 3) * z.2 ^ (-(4 / 3) - 1 : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).comp_hasFDerivAt z hasFDerivAt_snd
  exact h1.mul h2

/-- **The ideal gas with `Γ = 4/3`**, `p = (ε - n)/3`. The entropy variable is `s = (ε - n) n^{-4/3}`, an increasing function of the
usual entropy per particle `3 log((ε - n) n^{-4/3})`; cold gas (`ε = n`, `p = 0`) has `s = 0`, where the logarithm is `-∞`.
States with `ε < n` belong to `D` so that `D` is open around the cold states; they do not occur in the solutions. -/
def coldGas : Gas where
  D := {z | 0 < z.2 ∧ z.2 < 4 * z.1}
  isOpen_D := (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd (continuous_const.mul continuous_fst))
  p z := (z.1 - z.2) / 3
  s z := (z.1 - z.2) * z.2 ^ (-(4 / 3) : ℝ)
  smooth_p := ContDiff.contDiffOn (by fun_prop)
  smooth_s := by
    refine (contDiff_fst.sub contDiff_snd).contDiffOn.mul ?_
    exact contDiff_snd.contDiffOn.rpow_const_of_ne fun z hz => hz.1.ne'
  n_pos z hz := hz.1
  w_pos z hz := by have := hz.1; have := hz.2; linarith
  temp_pos z hz := by
    rw [(hasFDerivAt_coldS hz.1).fderiv]
    simpa using Real.rpow_pos_of_pos hz.1 _
  first_law z hz := by
    have h0 := hz.1
    rw [(hasFDerivAt_coldS h0).fderiv]
    have h1 : z.2 ^ (-(4 / 3) - 1 : ℝ) = z.2 ^ (-(4 / 3) : ℝ) / z.2 := by rw [Real.rpow_sub h0, Real.rpow_one]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, h1]
    field_simp
    ring

/-- **The isentrope `s = K`** of this gas in the variable `t = 3p - ε = -n`: `n = -t`, `p = K n^{4/3}/3`, `ε = n + K n^{4/3}`. -/
def isen (K : ℝ) (hK : 0 ≤ K) : Law where
  I := Set.Iio 0
  isOpen_I := isOpen_Iio
  interval_I := Set.ordConnected_Iio
  ε t := -t + K * (-t) ^ (4 / 3 : ℝ)
  p t := K * (-t) ^ (4 / 3 : ℝ) / 3
  n t := -t
  smooth_ε := contDiff_neg.contDiffOn.add (contDiffOn_const.mul
    (contDiff_neg.contDiffOn.rpow_const_of_ne fun t ht => (neg_pos.2 ht).ne'))
  smooth_p := (contDiffOn_const.mul (contDiff_neg.contDiffOn.rpow_const_of_ne fun t ht => (neg_pos.2 ht).ne')).div_const _
  smooth_n := contDiff_neg.contDiffOn
  trace_eq t _ := by ring
  w_pos' t ht := by
    have h1 : 0 < -t := neg_pos.2 ht
    have h2 : 0 ≤ K * (-t) ^ (4 / 3 : ℝ) := mul_nonneg hK (Real.rpow_nonneg h1.le _)
    linarith
  n_pos t ht := neg_pos.2 ht

/-- `isen K` is an isentrope of the gas, with the value `s = K`. -/
theorem isen_isIsentrope {K : ℝ} (hK : 0 ≤ K) : coldGas.IsIsentrope K (isen K hK) := by
  intro t ht
  have h1 : 0 < -t := neg_pos.2 ht
  have h2 : 0 ≤ K * (-t) ^ (4 / 3 : ℝ) := mul_nonneg hK (Real.rpow_nonneg h1.le _)
  have h3 : (-t) ^ (4 / 3 : ℝ) * (-t) ^ (-(4 / 3) : ℝ) = 1 := by
    rw [← Real.rpow_add h1]; norm_num
  refine ⟨⟨h1, ?_⟩, ?_, ?_⟩
  · show -t < 4 * (-t + K * (-t) ^ (4 / 3 : ℝ)); linarith
  · show (-t + K * (-t) ^ (4 / 3 : ℝ) - -t) / 3 = K * (-t) ^ (4 / 3 : ℝ) / 3; ring
  · show (-t + K * (-t) ^ (4 / 3 : ℝ) - -t) * (-t) ^ (-(4 / 3) : ℝ) = K
    calc _ = K * ((-t) ^ (4 / 3 : ℝ) * (-t) ^ (-(4 / 3) : ℝ)) := by ring
      _ = K := by rw [h3, mul_one]

/-! ## 2. The regions -/

/-- Half of the width of the region where the streams mix, `σ(t) = t²/20`. -/
def sig (t : ℝ) : ℝ := t ^ 2 / 20

/-- The region where the streams mix (open), and the closed region. -/
def wedge : Set (Pt 4) := {x | 0 < x 0 ∧ |x 1| < sig (x 0)}
def wedgeC : Set (Pt 4) := {x | 0 ≤ x 0 ∧ |x 1| ≤ sig (x 0)}

/-- The space-time: `|x⁰| < b`, `|x¹| + 2x⁰ < 4b`, all `x², x³`. -/
def slab (b : ℝ) : Set (Pt 4) := {x | |x 0| < b ∧ |x 1| + 2 * x 0 < 4 * b}

/-- The sign of a real number: `1`, `0` or `-1`. -/
def sgn (x : ℝ) : ℝ := (SignType.sign x : ℝ)

/-- Minkowski space. -/
def mink : Mat4 := Matrix.diagonal ![-1, 1, 1, 1]

/-! ## 3. The main statement -/

/-- **Two streams meet.** `(g K, f K)`, `K ∈ (0, 1]`, are solutions of Einstein's equations with the gas `coldGas` on `slab b`. -/
structure StreamsMeet (b : ℝ) (g : ℝ → Pt 4 → Mat4) (f : ℝ → Fluid) : Prop where
  /-- solutions in the sense of `GasSolution`: Einstein's equations, conserved particles, entropy production `≥ 0` -/
  sol : ∀ K ∈ Set.Ioc (0:ℝ) 1, GasSolution coldGas (slab b) (g K) (f K)
  /-- they are equal outside the mixing region, in particular for `x⁰ ≤ 0` -/
  same : ∀ K ∈ Set.Ioc (0:ℝ) 1, ∀ K' ∈ Set.Ioc (0:ℝ) 1, ∀ x, x ∉ wedge → g K x = g K' x ∧ (f K).ε x = (f K').ε x ∧
    (f K).p x = (f K').p x ∧ (f K).n x = (f K').n x ∧ (f K).s x = (f K').s x ∧ (f K).u x = (f K').u x
  /-- metric and all fluid variables are `C^∞` outside the closed mixing region, in particular for `x⁰ < 0` -/
  smooth : ∀ K ∈ Set.Ioc (0:ℝ) 1, ContDiffOn ℝ ∞ (g K) (slab b \ wedgeC) ∧ ContDiffOn ℝ ∞ (f K).ε (slab b \ wedgeC) ∧
    ContDiffOn ℝ ∞ (f K).p (slab b \ wedgeC) ∧ ContDiffOn ℝ ∞ (f K).n (slab b \ wedgeC) ∧
    ContDiffOn ℝ ∞ (f K).s (slab b \ wedgeC) ∧ ContDiffOn ℝ ∞ (f K).u (slab b \ wedgeC)
  /-- in the mixing region the metric is `C²` and the velocity continuous -/
  inside : ∀ K ∈ Set.Ioc (0:ℝ) 1, ContDiffOn ℝ 2 (g K) (slab b ∩ wedge) ∧ ContinuousOn (f K).u (slab b ∩ wedge)
  /-- Einstein's equations hold at every point that is not on the boundary of the mixing region -/
  einstein_eq : ∀ K ∈ Set.Ioc (0:ℝ) 1, ∀ x ∈ slab b, x ∈ wedge ∨ x ∉ wedgeC → ∀ a c, einstein std (g K) x a c
    = 8 * Real.pi * (((f K).ε x + (f K).p x) * ((f K).u x a * (f K).u x c) + (f K).p x * (g K x)⁻¹ a c)
  /-- between the clouds there is vacuum, exactly Minkowski space -/
  gap : ∀ K ∈ Set.Ioc (0:ℝ) 1, ∀ x ∈ slab b, 5 * |x 1| + 4 * x 0 ≤ 0 → g K x = mink ∧ (f K).ε x = 0 ∧ (f K).p x = 0 ∧
    (f K).n x = 0
  /-- the clouds: cold gas, which moves towards the plane `x¹ = 0` -/
  clouds : ∀ K ∈ Set.Ioc (0:ℝ) 1, ∀ x ∈ slab b, x ∉ wedgeC → 0 < 5 * |x 1| + 4 * x 0 → 0 < (f K).n x ∧
    (f K).ε x = (f K).n x ∧ (f K).p x = 0 ∧ (f K).s x = 0 ∧ (f K).u x = ![5 / 3, -(4 / 3) * sgn (x 1), 0, 0]
  /-- in the mixing region the gas is hot; its entropy is `K` -/
  hot : ∀ K ∈ Set.Ioc (0:ℝ) 1, ∀ x ∈ slab b ∩ wedge, 0 < (f K).n x ∧ 0 < (f K).p x ∧ (f K).s x = K
  /-- `x⁰` is a time coordinate, and the gas moves into the future -/
  time : ∀ K ∈ Set.Ioc (0:ℝ) 1, IsTimeCoord (slab b) (g K) ∧ ∀ x ∈ slab b, 0 < (f K).u x 0
  /-- everything later than `x⁰ = -b/2` is in the domain of dependence of this hypersurface, where the data are given -/
  domain : ∀ K ∈ Set.Ioc (0:ℝ) 1, ∀ x ∈ slab b, -(b / 2) < x 0 →
    InDomainOfDependence (slab b) (g K) {y | y ∈ slab b ∧ y 0 = -(b / 2)} x
  /-- two of the metrics are different near every point of the mixing region -/
  distinct : ∀ K ∈ Set.Ioc (0:ℝ) 1, ∀ K' ∈ Set.Ioc (0:ℝ) 1, K ≠ K' → ∀ x ∈ slab b ∩ wedge, ¬g K =ᶠ[𝓝 x] g K'

/-- **The main statement.** -/
def SmoothDataTheorem : Prop := ∃ b > 0, ∃ (g : ℝ → Pt 4 → Mat4) (f : ℝ → Fluid), StreamsMeet b g f

/-! ## 4. The background: exact dust outside the mixing region, an explicit strict subsolution inside -/

/-- `α = e^{-1/ψ}` for `ψ > 0`, `0` for `ψ ≤ 0`, and its first two derivatives. -/
def al (p : ℝ) : ℝ := expNegInvGlue p
def dal (p : ℝ) : ℝ := p⁻¹ ^ 2 * al p
def ddal (p : ℝ) : ℝ := (p⁻¹ ^ 4 - 2 * p⁻¹ ^ 3) * al p

/-- `s = η + sinh η cosh η`, `y = cosh² η`, `y' = tanh η`: the solution of `y'' = 1/(2y²)`, `y(0) = 1`, `y'(0) = 0`; `dW = y'(s)/s`. -/
def dN (e : ℝ) : ℝ := e + Real.sinh e * Real.cosh e
def dEta : ℝ → ℝ := Function.invFun dN
def dY (s : ℝ) : ℝ := Real.cosh (dEta s) ^ 2
def dV (s : ℝ) : ℝ := Real.tanh (dEta s)
def dW (s : ℝ) : ℝ := if s = 0 then 1 / 2 else dV s / s

/-- `ψ = γ(S + vt)` with `v = 4/5`, `γ = 5/3`; the argument of `y`; the radius `r` and the factor `X = r_ψ / a'`; `κ = X² - 1`. -/
def psi (t S : ℝ) : ℝ := (5 * S + 4 * t) / 3
def arg (t S : ℝ) : ℝ := -dal (psi t S) * (3 * S / 4) / (1 - al (psi t S))
def rad (t S : ℝ) : ℝ := (1 - al (psi t S)) * dY (arg t S)
def str (t S : ℝ) : ℝ := dY (arg t S) + dW (arg t S) * (3 * S / 4) *
  (3 * S / 4 * (-ddal (psi t S) / (1 - al (psi t S)) - (dal (psi t S) / (1 - al (psi t S))) ^ 2)
    - 5 / 4 * (dal (psi t S) / (1 - al (psi t S))))
def kap (t S : ℝ) : ℝ := str t S ^ 2 - 1

/-- Particles per unit of `ψ`, and its integral from `0`. -/
def mas (p : ℝ) : ℝ := (2 * (1 - al p) * ddal p - dal p ^ 2) / (8 * Real.pi)
def Mas (p : ℝ) : ℝ := (2 * (1 - al p) * dal p + ∫ q in (0:ℝ)..p, dal q ^ 2) / (8 * Real.pi)

/-- The metrics that occur: `-dt² + dx² + r²(dy² + dz²)` plus `a dt² + 2b dt dx + c dx²`. -/
def blk (a b c r : ℝ) : Mat4 := !![-1 + a, b, 0, 0; b, 1 + c, 0, 0; 0, 0, r ^ 2, 0; 0, 0, 0, r ^ 2]

/-- The exact dust metrics on the right (`e = 1`) and on the left (`e = -1`). -/
def dustG (e : ℝ) (x : Pt 4) : Mat4 := blk (16 / 9 * kap (x 0) (e * x 1)) (e * (20 / 9 * kap (x 0) (e * x 1)))
  (25 / 9 * kap (x 0) (e * x 1)) (rad (x 0) (e * x 1))
def dustU (e : ℝ) : Vec4 := ![5 / 3, -(4 / 3) * e, 0, 0]
def dustRho (t S : ℝ) : ℝ := mas (psi t S) / (rad t S ^ 2 * str t S)

/-- `z = x¹/σ`; inside, the dust metric is evaluated at `S = (x² + σ²)/(2σ)`, which has at `x = σ` the value `σ` and the slope 1. -/
def zet (x : Pt 4) : ℝ := x 1 / sig (x 0)
def bS (x : Pt 4) : ℝ := open Classical in if x ∈ wedge then (x 1 ^ 2 + sig (x 0) ^ 2) / (2 * sig (x 0)) else |x 1|
def bO (x : Pt 4) : ℝ := open Classical in if x ∈ wedge then (3 * zet x - zet x ^ 3) / 2 else sgn (x 1)
def bC (x : Pt 4) : ℝ := open Classical in if x ∈ wedge then (1 - zet x ^ 2) ^ 2 * al (4 / 3 * x 0) else 0

/-- **The background metric.** Outside `wedge` it is exact dust or vacuum. -/
def bG (x : Pt 4) : Mat4 :=
  blk (16 / 9 * kap (x 0) (bS x) - 3 / 500 * bC x * (3 - zet x ^ 2)) (20 / 9 * kap (x 0) (bS x) * bO x)
    (25 / 9 * kap (x 0) (bS x) - 125 * bC x) (rad (x 0) (bS x))

/-- **The background current density** `√|g| J`: inside, `(∂_x Ψ, -∂_t Ψ)` with `Ψ = Mas(ψ(t, σ(t))) x/σ(t)`. -/
def bj (x : Pt 4) : Vec4 := open Classical in
  if x ∈ wedge then ![Mas (psi (x 0) (sig (x 0))) / sig (x 0),
    (2 / x 0 * Mas (psi (x 0) (sig (x 0))) - (x 0 / 2 + 4) / 3 * mas (psi (x 0) (sig (x 0)))) * zet x, 0, 0]
  else mas (psi (x 0) |x 1|) • dustU (sgn (x 1))

/-- The vector field `J` that belongs to a current density. -/
def undens (g : Pt 4 → Mat4) (j : Pt 4 → Vec4) (x : Pt 4) : Vec4 := (√|(g x).det|)⁻¹ • j x
def bJ : Pt 4 → Vec4 := undens bG bj

/-! ## 5. The five packages -/

/-- **Package 1 (Dust).** The dust metrics are smooth on `ℝ⁴`, solve Einstein's equations where `r, X > 0`, and are flat for `ψ ≤ 0`. -/
def DustStatement : Prop :=
  ContDiff ℝ ∞ dY ∧ ContDiff ℝ ∞ dW ∧ dY 0 = 1 ∧
  ContDiff ℝ ∞ (fun q : ℝ × ℝ => str q.1 q.2) ∧ ContDiff ℝ ∞ (fun q : ℝ × ℝ => rad q.1 q.2) ∧ ContDiff ℝ ∞ mas ∧
  (∀ t S, psi t S ≤ 0 → str t S = 1 ∧ rad t S = 1) ∧
  ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ x : Pt 4, 0 < str (x 0) (e * x 1) → 0 < rad (x 0) (e * x 1) →
    IsLorentzian (dustG e x) ∧ ip (dustG e x) (dustU e) (dustU e) = -1 ∧
      einstein std (dustG e) x = (8 * Real.pi * dustRho (x 0) (e * x 1)) • dyad (dustU e)

/-- The limits for `t → 0` of `(g₀ - η)/α(4t/3)` and of `t⁴ j₀/α(4t/3)` at fixed `z = x¹/σ(t)`. -/
def limE (z : ℝ) : ℝ := Real.exp (3 / 128 * (1 + z ^ 2))
def limk (z : ℝ) : ℝ := -limE z * (729 / 6553600 * (1 + z ^ 2) ^ 2 + 27 / 2048 * (1 + z ^ 2))
def limf (z : ℝ) : Mat4 :=
  !![16 / 9 * limk z - 3 / 500 * (1 - z ^ 2) ^ 2 * (3 - z ^ 2), 20 / 9 * limk z * ((3 * z - z ^ 3) / 2), 0, 0;
     20 / 9 * limk z * ((3 * z - z ^ 3) / 2), 25 / 9 * limk z - 125 * (1 - z ^ 2) ^ 2, 0, 0;
     0, 0, -2 * limE z, 0; 0, 0, 0, -2 * limE z]
def limj (z : ℝ) : Vec4 := ![45 / (16 * Real.pi) * Real.exp (3 / 64), -(27 / (256 * Real.pi)) * z * Real.exp (3 / 64), 0, 0]

/-- `g = η + α(4t/3) f(t, x¹/σ(t))` in the mixing region, with `f` smooth up to `t = 0` and beyond, and with the limit `limf`. -/
def MetricForm (g : Pt 4 → Mat4) : Prop :=
  ∃ τ > 0, ∃ f : ℝ × ℝ → Mat4, ContDiffOn ℝ ∞ f (Set.Ioo (-τ) τ ×ˢ Set.Ioo (-2) 2) ∧
    (∀ x ∈ wedge, x 0 < τ → g x = mink + al (4 / 3 * x 0) • f (x 0, zet x)) ∧ ∀ z ∈ Set.Ioo (-2:ℝ) 2, f (0, z) = limf z

/-- `j = α(4t/3) t⁻⁴ h(t, x¹/σ(t))` in the mixing region, with `h` continuous up to `t = 0`, and with the limit `limj`. -/
def CurrentForm (j : Pt 4 → Vec4) : Prop :=
  ∃ τ > 0, ∃ h : ℝ × ℝ → Vec4, ContinuousOn h (Set.Ico 0 τ ×ˢ Set.Icc (-1) 1) ∧
    (∀ x ∈ wedge, x 0 < τ → j x = (al (4 / 3 * x 0) / x 0 ^ 4) • h (x 0, zet x)) ∧ ∀ z ∈ Set.Icc (-1:ℝ) 1, h (0, z) = limj z

/-- The second derivatives of the limit: `∂_t → λ = 3/4`, `∂_x → 20 d/dz`, first derivatives zero. -/
def limQ (z : ℝ) : Jet2 := fun c d a b =>
  if c = 0 ∧ d = 0 then 9 / 16 * limf z a b
  else if (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0) then 15 * deriv (fun y => limf y a b) z
  else if c = 1 ∧ d = 1 then 400 * deriv (deriv fun y => limf y a b) z else 0

/-- The energy tensor of the limit, in units of `5/π`. -/
def limP (z : ℝ) : ℝ := limE z * (729 / 335544320 * z ^ 8 + 3051 / 5242880 * z ^ 6 + 919035 / 33554432 * z ^ 4
  - 84357 / 5242880 * z ^ 2 - 76227879 / 335544320) - 27 / 1280 * z ^ 4 + 27 / 640 * z ^ 2 + 2937 / 6400
def limT (z : ℝ) : Mat4 := (5 / Real.pi) •
  !![limE z * (15 / 16 + 45 / 1024 * z ^ 2), -(9 / 256) * limE z * z, 0, 0; -(9 / 256) * limE z * z, 9 / 320 * limE z, 0, 0;
     0, 0, limP z, 0; 0, 0, 0, limP z]

/-- **Package 2a (Limit).** The limit is strict for dust, on the whole closed interval. -/
def LimitStatement : Prop := ∀ z ∈ Set.Icc (-1:ℝ) 1, jetT mink 0 (limQ z) = limT z ∧ Law.dust.StrictAt mink (limT z) (limj z)

/-- **Package 2 (Strict).** Every field of this form is a strict subsolution for all the isentropes `0 < K ≤ 1`, for small times, with
the bounds that `boundary_step` needs at the boundary. -/
def StrictStatement : Prop := LimitStatement ∧
  ∀ (g : Pt 4 → Mat4) (j : Pt 4 → Vec4), MetricForm g → CurrentForm j → (∀ x ∈ wedge, (g x).IsSymm) → ∃ τ > 0, ∃ K₀ ≥ 1,
    ∀ (K : ℝ) (hK : K ∈ Set.Ioc (0:ℝ) 1), ∀ x ∈ wedge, x 0 < τ → IsLorentzian (g x) ∧
      (isen K hK.1.le).StrictAt (g x) (energy std g x) (undens g j x) ∧ SCl std (isen K hK.1.le) K₀ g (undens g j) x ∧
      (isen K hK.1.le).w (trT std g x) ≤ K₀ ∧ (isen K hK.1.le).n (trT std g x) ≤ K₀

/-- **Package 3 (Metric).** The background metric has this form, and for small `b` its pieces fit together: it is `C^{1,1}` on the slab,
near `η`, and smooth in the mixing region. -/
def MetricStatement : Prop := DustStatement → MetricForm bG ∧ ∃ b₀ > 0, ∀ b ∈ Set.Ioc (0:ℝ) b₀,
  (∀ a c, C11On (fun x => bG x a c) (slab b)) ∧ ContDiffOn ℝ ∞ bG (slab b ∩ wedge) ∧
  (∀ x ∈ slab b, IsLorentzian (bG x) ∧ MLe (bG x - mink) (1 / 100) ∧ 1 / 2 < str (x 0) (bS x) ∧ 1 / 2 < rad (x 0) (bS x)) ∧
  volume (wedgeC \ wedge) = 0

/-- **Package 4 (Current).** The background current has this form; for small `b` it is conserved on the whole slab, across the
boundary of the mixing region too; and the particles enter the mixing region. -/
def CurrentStatement : Prop := CurrentForm bj ∧ ∃ b₀ > 0, ∀ b ∈ Set.Ioc (0:ℝ) b₀,
  ContDiffOn ℝ ∞ bj (slab b ∩ wedge) ∧ (∀ x ∈ slab b ∩ wedge, ∑ a, pd std a (fun y => bj y a) x = 0 ∧ 0 < bj x 0) ∧
  (∀ x ∈ slab b, 0 < 5 * |x 1| + 4 * x 0 → 0 < mas (psi (x 0) |x 1|)) ∧
  WeakDivFree std (slab b) bj ∧
  ∀ φ, IsTest (slab b) φ → (∀ x, 0 ≤ φ x) → ∫ x in wedge, ∑ a, bj x a * pd std a φ x ≤ 0

/-- **Package 5 (Assembly).** The other packages give the theorem. -/
def AssemblyStatement : Prop :=
  DustStatement → StrictStatement → MetricStatement → CurrentStatement → SmoothDataTheorem

/-- The five packages together prove the main statement. -/
theorem target_of_packages (h1 : DustStatement) (h2 : StrictStatement) (h3 : MetricStatement) (h4 : CurrentStatement)
    (h5 : AssemblyStatement) : SmoothDataTheorem := h5 h1 h2 h3 h4

/-! ## 6. Checks of the definitions -/

lemma wedge_subset : wedge ⊆ wedgeC := fun _ hx => ⟨hx.1.le, hx.2.le⟩

/-- The mixing region is not empty in any slab, and lies in the future `x⁰ > 0`. -/
lemma wedge_nonempty {b : ℝ} (hb : 0 < b) : (slab b ∩ wedge).Nonempty := by
  refine ⟨Pi.single 0 (b / 2), ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [Pi.single_eq_same]; rw [abs_of_pos (by linarith)]; linarith
  · simp; linarith
  · simp; exact hb
  · simp [sig]; positivity

lemma undens_dens {g : Pt 4 → Mat4} {j : Pt 4 → Vec4} {x : Pt 4} (h : (g x).det ≠ 0) (a : Fin 4) : dens g (undens g j) x a = j x a := by
  have h1 : √|(g x).det| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 h)).ne'
  simp only [dens, undens, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ h1, one_mul]

/-- Outside the mixing region the background is the dust metric of the right cloud for `x¹ > 0`. -/
lemma bG_right {x : Pt 4} (hx : x ∉ wedge) (h1 : 0 < x 1) : bG x = dustG 1 x := by
  simp only [bG, dustG, bS, bO, bC, sgn, ite_eq_right hx, abs_of_pos h1, sign_pos h1, one_mul]
  simp

/-- The same for the left cloud. -/
lemma bG_left {x : Pt 4} (hx : x ∉ wedge) (h1 : x 1 < 0) : bG x = dustG (-1) x := by
  simp only [bG, dustG, bS, bO, bC, sgn, ite_eq_right hx, abs_of_neg h1, sign_neg h1, neg_one_mul]
  simp

end Data
end Flexibility
