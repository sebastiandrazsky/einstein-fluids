import Flex.ExactSanity
import Flex.ShockGas

/-!
# Every smooth fluid as starting metric

The strict subsolutions of the applications are exact fluids `(g₀, p₀, w₀, u₀)` whose pressure is prescribed lower than it is.

* `background_sub`: a smooth perfect fluid in null coordinates with a conserved current `n₁ u₀` is a strict subsolution for
  the functions `p, w, n` if `4p - w = 4p₀ - w₀`, `p < p₀`, `n < n₁` and `w n₁² < (w₀ + p - p₀) n²`. With `n₁` the particle
  density of the fluid this is condition (W) of paper 2 (Definition 3.5), without its condition on the sound speed.
  `fluid_background`: so there are exact solutions with the values `p, w, n` within `η` of `g₀` in `C¹`.
* `entropy_conserved`: for a smooth radiation fluid `p₀^{3/4} u₀` is conserved. This follows from Einstein's equations.
* `radiation_background`: for **every** smooth solution `(g₀, p₀, u₀)` of Einstein's equations with radiation, in null
  coordinates on a domain that is invariant in the direction `∂_0`, and for every `y ∈ (0,1)` there are exact radiation
  solutions with pressure `y⁴ p₀`, within `η` of `g₀` in `C¹`. The particle current is near `c p₀^{3/4} u₀`, for any `c`
  with `y³ < c < (y/2)√(3 + y⁴)`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Exact

variable {Ω : Set (Pt 4)} {g₀ : Pt 4 → Mat4} {u₀ : Pt 4 → Vec4}

/-! ## 1. A fluid with lowered pressure is a strict subsolution -/

/-- `(g₀, p₀, w₀, u₀)` is a smooth perfect-fluid solution on `Ω` in null coordinates. -/
structure SmoothFluid (Ω : Set (Pt 4)) (p₀ w₀ : Pt 4 → ℝ) (g₀ : Pt 4 → Mat4) (u₀ : Pt 4 → Vec4) : Prop where
  smooth_p : ContDiffOn ℝ ∞ p₀ Ω
  smooth_w : ContDiffOn ℝ ∞ w₀ Ω
  smooth_g : ContDiffOn ℝ ∞ g₀ Ω
  smooth_u : ContDiffOn ℝ ∞ u₀ Ω
  lorentz : ∀ x ∈ Ω, IsLorentzian (g₀ x) ∧ NullG (g₀ x)
  unit : ∀ x ∈ Ω, ip (g₀ x) (u₀ x) (u₀ x) = -1
  einstein_eq : ∀ x ∈ Ω, ∀ a b, einstein std g₀ x a b
    = 8 * Real.pi * (w₀ x * (u₀ x a * u₀ x b) + p₀ x * (g₀ x)⁻¹ a b)

theorem SmoothFluid.energy_eq {p₀ w₀ : Pt 4 → ℝ} (F : SmoothFluid Ω p₀ w₀ g₀ u₀) {x : Pt 4} (hx : x ∈ Ω) :
    energy std g₀ x = fluid p₀ w₀ g₀ u₀ x := by
  have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
  ext a b
  rw [energy, Matrix.smul_apply, F.einstein_eq x hx a b, smul_eq_mul, inv_mul_cancel_left₀ h8]; rfl

/-- **Condition (W), without the condition on the sound speed, gives a strict subsolution.** -/
theorem background_sub {p₀ w₀ : Pt 4 → ℝ} (F : SmoothFluid Ω p₀ w₀ g₀ u₀) {n₁ p w n : Pt 4 → ℝ}
    (h1 : ContDiffOn ℝ ∞ n₁ Ω) (h2 : ContDiffOn ℝ ∞ p Ω) (h3 : ContDiffOn ℝ ∞ w Ω) (h4 : ContDiffOn ℝ ∞ n Ω)
    (hc : ∀ x ∈ Ω, divDens std g₀ (fun y => n₁ y • u₀ y) x = 0) (hw : ∀ x ∈ Ω, 0 < w x) (hn : ∀ x ∈ Ω, 0 < n x)
    (ht : ∀ x ∈ Ω, 4 * p x - w x = 4 * p₀ x - w₀ x) (hp : ∀ x ∈ Ω, p x < p₀ x) (hn₁ : ∀ x ∈ Ω, n x < n₁ x)
    (hW : ∀ x ∈ Ω, w x * n₁ x ^ 2 < (w₀ x + p x - p₀ x) * n x ^ 2) :
    ExactSub Ω p w n g₀ (fun y => n₁ y • u₀ y) := by
  refine ⟨h2, h3, h4, F.smooth_g, h1.smul F.smooth_u, hc, fun x hx => ?_⟩
  obtain ⟨hL, hN⟩ := F.lorentz x hx
  have hu := F.unit x hx
  have hn0 := hn x hx
  have hn10 : 0 < n₁ x := hn0.trans (hn₁ x hx)
  have hJ : ip (g₀ x) (n₁ x • u₀ x) (n₁ x • u₀ x) = -n₁ x ^ 2 := by rw [ip_smul_left, ip_smul_right, hu]; ring
  refine ⟨hL, hN, ?_, hw x hx, hn0, ?_, ?_, ?_, ?_⟩
  · rw [F.energy_eq hx, fluid]
    exact ((dyad_isSymm _).smul _).add ((inv_isSymm hL.symm).smul _)
  · rw [F.energy_eq hx, fluid, gtr_add, gtr_smul, gtr_smul, gtr_dyad, hu, gtr_inv hL, ht x hx]
    simp only [Fintype.card_fin]; push_cast; ring
  · rw [hJ, neg_lt_zero]; positivity
  · have e1 : presid (p x) (w x) (n x) 0 (g₀ x) (energy std g₀ x) (n₁ x • u₀ x)
        = (p₀ x - p x) • ((g₀ x)⁻¹ + dyad (u₀ x))
          + (w₀ x + p x - p₀ x - w x / n x ^ 2 * n₁ x ^ 2) • dyad (u₀ x) := by
      rw [presid, F.energy_eq hx, fluid, dyad_smul]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [e1]
    refine Shock.fluid_posDef hL hu (sub_pos.2 (hp x hx)) (sub_pos.2 ?_)
    rw [div_mul_eq_mul_div, div_lt_iff₀ (pow_pos hn0 2)]
    exact hW x hx
  · rw [tlen, hJ, neg_neg, Real.sqrt_sq hn10.le]
    exact hn₁ x hx

/-- **Near every smooth fluid there are exact fluids with other prescribed values**, if condition (W) holds. No equation of
state and no condition on the sound speed occurs. `n₁ u₀` is any conserved current of the fluid, for example its particle
current. -/
theorem fluid_background {p₀ w₀ : Pt 4 → ℝ} (hΩ : IsOpen Ω) {T T' : ℝ}
    (hfl : ∀ x ∈ Ω, ∀ s : ℝ, 0 ≤ s → x 0 + s < T → x + s • std 0 ∈ Ω) (hT : T' < T) (F : SmoothFluid Ω p₀ w₀ g₀ u₀)
    {n₁ p w n : Pt 4 → ℝ} (h1 : ContDiffOn ℝ ∞ n₁ Ω) (h2 : ContDiffOn ℝ ∞ p Ω) (h3 : ContDiffOn ℝ ∞ w Ω)
    (h4 : ContDiffOn ℝ ∞ n Ω) (hc : ∀ x ∈ Ω, divDens std g₀ (fun y => n₁ y • u₀ y) x = 0) (hw : ∀ x ∈ Ω, 0 < w x)
    (hn : ∀ x ∈ Ω, 0 < n x) (ht : ∀ x ∈ Ω, 4 * p x - w x = 4 * p₀ x - w₀ x) (hp : ∀ x ∈ Ω, p x < p₀ x)
    (hn₁ : ∀ x ∈ Ω, n x < n₁ x) (hW : ∀ x ∈ Ω, w x * n₁ x ^ 2 < (w₀ x + p x - p₀ x) * n x ^ 2) {η : Pt 4 → ℝ}
    (hη : ContinuousOn η Ω) (hη0 : ∀ x ∈ Ω, 0 < η x) :
    ∃ (g : Pt 4 → Mat4) (u : Pt 4 → Vec4) (B : Pt 4 → Mat4),
      ExactConclusion (Ω ∩ {x | x 0 < T'}) p w n g₀ (fun y => n₁ y • u₀ y) η g u B ∧
      SameCone (Ω ∩ {x | x 0 < T'}) g₀ (fun y => n₁ y • u₀ y) g u :=
  exactSolutions_oriented hΩ hfl hT (background_sub F h1 h2 h3 h4 hc hw hn ht hp hn₁ hW) hη hη0

/-! ## 2. The entropy of a smooth radiation fluid is conserved -/

/-- **Entropy.** For a smooth radiation fluid (`w₀ = 4p₀`, `p₀ > 0`) Einstein's equations give
`∇_a(p₀^{3/4} u₀^a) = 0`, and the same for constant multiples. (`u_e ∇_a T^{ae} = 0`.) -/
theorem entropy_conserved {p₀ : Pt 4 → ℝ} (hΩ : IsOpen Ω) (F : SmoothFluid Ω p₀ (fun x => 4 * p₀ x) g₀ u₀)
    (hp : ∀ x ∈ Ω, 0 < p₀ x) (c : ℝ) {x : Pt 4} (hx : x ∈ Ω) :
    divDens std g₀ (fun y => (c * p₀ y ^ (3 / 4 : ℝ)) • u₀ y) x = 0 := by
  have hev := hΩ.mem_nhds hx
  have hd : ∀ y ∈ Ω, (g₀ y).det ≠ 0 := fun y hy => (F.lorentz y hy).1.isUnit_det.ne_zero
  have hsy : ∀ y ∈ Ω, (g₀ y).IsSymm := fun y hy => (F.lorentz y hy).1.symm
  have hgd : DifferentiableAt ℝ g₀ x := (F.smooth_g.contDiffAt hev).differentiableAt (by simp)
  have dg : ∀ a b, DifferentiableAt ℝ (fun y => g₀ y a b) x := fun a b =>
    ((contDiffOn_entry F.smooth_g a b).contDiffAt hev).differentiableAt (by simp)
  have du : ∀ a, DifferentiableAt ℝ (fun y => u₀ y a) x := fun a =>
    ((contDiffOn_coord F.smooth_u a).contDiffAt hev).differentiableAt (by simp)
  have dp : DifferentiableAt ℝ p₀ x := (F.smooth_p.contDiffAt hev).differentiableAt (by simp)
  have hsq := fun e => Audit2.pd_sqrtDet std hgd (hsy x hx) (hd x hx) e
  set s : Pt 4 → ℝ := fun y => √|(g₀ y).det| with hs
  have ds : DifferentiableAt ℝ s x := (hsq 0).1
  -- `W^c = √|g| p u^c`, `U_e = g_{eb} u^b`
  set W : Fin 4 → Pt 4 → ℝ := fun c y => s y * p₀ y * u₀ y c with hW
  set U : Fin 4 → Pt 4 → ℝ := fun e y => ∑ b, g₀ y e b * u₀ y b with hU
  have dW : ∀ c, DifferentiableAt ℝ (W c) x := fun c => (ds.fun_mul dp).mul (du c)
  have dU : ∀ e, DifferentiableAt ℝ (U e) x := fun e => DifferentiableAt.fun_sum fun b _ => (dg e b).fun_mul (du b)
  have pU : ∀ c e, pd std c (U e) x = ∑ b, (pd std c (fun y => g₀ y e b) x * u₀ x b + g₀ x e b * pd std c (fun y => u₀ y b) x) :=
    fun c e => by
      show pd std c (fun y => ∑ b, g₀ y e b * u₀ y b) x = _
      rw [pd_sum std Finset.univ fun b _ => (dg e b).fun_mul (du b)]
      exact Finset.sum_congr rfl fun b _ => pd_mul std (dg e b) (du b)
  have hUu : ∀ y ∈ Ω, ∑ e, u₀ y e * U e y = -1 := fun y hy => F.unit y hy
  -- `u^e ∂_c U_e = ½ u^a u^b ∂_c g_ab`
  have hQ : ∀ c, ∑ e, u₀ x e * pd std c (U e) x = 1 / 2 * ∑ a, ∑ b, u₀ x a * u₀ x b * pd std c (fun y => g₀ y a b) x := fun c => by
    have e1 : pd std c (fun y => ∑ e, u₀ y e * U e y) x = 0 := by
      rw [pd_congr std (eventually_of_mem hev hUu), pd_const]
    rw [pd_sum std Finset.univ fun e _ => (du e).fun_mul (dU e), Finset.sum_congr rfl fun e _ => pd_mul std (du e) (dU e),
      Finset.sum_add_distrib] at e1
    have e2 : ∑ e, pd std c (fun y => u₀ y e) x * U e x = ∑ e, u₀ x e * ∑ b, g₀ x e b * pd std c (fun y => u₀ y b) x := by
      simp only [hU, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [(hsy x hx).apply a b]; ring
    have e3 : ∑ e, u₀ x e * pd std c (U e) x = ∑ a, ∑ b, u₀ x a * u₀ x b * pd std c (fun y => g₀ y a b) x
        + ∑ e, u₀ x e * ∑ b, g₀ x e b * pd std c (fun y => u₀ y b) x := by
      simp only [pU, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e2] at e1
    linarith
  -- the contracted Bianchi identity for the fluid tensor
  have hB : ∀ e, ∑ c, pd std c (fun y => 4 * (W c y * U e y) + (if c = e then s y * p₀ y else 0)) x
      = 2 * ∑ a, ∑ b, W a x * u₀ x b * pd std e (fun y => g₀ y a b) x + p₀ x * pd std e s x := fun e => by
    have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
    have hE : ∀ y ∈ Ω, ∀ a b, einstein std g₀ y a b = 8 * Real.pi * (4 * p₀ y * (u₀ y a * u₀ y b) + p₀ y * (g₀ y)⁻¹ a b) :=
      F.einstein_eq
    have b1 := Bianchi.einstein_divergence std hΩ F.smooth_g hsy hd hx e
    have b2 : ∀ c, pd std c (fun y => √|(g₀ y).det| * ∑ b, einstein std g₀ y c b * g₀ y b e) x
        = 8 * Real.pi * pd std c (fun y => 4 * (W c y * U e y) + (if c = e then s y * p₀ y else 0)) x := fun c => by
      have d1 : DifferentiableAt ℝ (fun y => 4 * (W c y * U e y) + (if c = e then s y * p₀ y else 0)) x := by
        refine (((dW c).fun_mul (dU e)).const_mul 4).add ?_
        by_cases h : c = e
        · simpa [h] using ds.fun_mul dp
        · simp [h]
      rw [← pd_const_mul std _ d1]
      refine pd_congr std (eventually_of_mem hev fun y hy => ?_)
      have i1 : ∑ b, (g₀ y)⁻¹ c b * g₀ y b e = if c = e then 1 else 0 := by
        rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hd y hy)), Matrix.one_apply]
      have i2 : ∑ b, einstein std g₀ y c b * g₀ y b e
          = 8 * Real.pi * (4 * p₀ y * u₀ y c * U e y + p₀ y * if c = e then 1 else 0) := by
        rw [← i1, hU]
        simp only [hE y hy, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [(hsy y hy).apply e b]; ring
      show √|(g₀ y).det| * _ = _
      rw [i2]
      simp only [hW, hs]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun c _ => b2 c, ← Finset.mul_sum] at b1
    refine mul_left_cancel₀ h8 (b1.trans ?_)
    rw [(hsq e).2]
    simp only [hE x hx, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [hW, hs]; ring
  -- contraction with `u^e`
  have hK : 4 * ∑ c, pd std c (W c) x = s x * ∑ e, u₀ x e * pd std e p₀ x := by
    have k1 : ∀ e, ∑ c, pd std c (fun y => 4 * (W c y * U e y) + (if c = e then s y * p₀ y else 0)) x
        = ∑ c, 4 * (pd std c (W c) x * U e x + W c x * pd std c (U e) x) + (pd std e s x * p₀ x + s x * pd std e p₀ x) :=
      fun e => by
        have k2 : ∀ c, pd std c (fun y => 4 * (W c y * U e y) + (if c = e then s y * p₀ y else 0)) x
            = 4 * (pd std c (W c) x * U e x + W c x * pd std c (U e) x)
              + if c = e then pd std c s x * p₀ x + s x * pd std c p₀ x else 0 := fun c => by
          have d1 := (dW c).fun_mul (dU e)
          by_cases h : c = e
          · subst h
            simp only [ite_true]
            rw [pd_add std (d1.const_mul 4) (ds.fun_mul dp), pd_const_mul std _ d1, pd_mul std (dW c) (dU c), pd_mul std ds dp]
          · simp only [h, ite_false, add_zero]
            rw [pd_const_mul std _ d1, pd_mul std (dW c) (dU e)]
        rw [Finset.sum_congr rfl fun c _ => k2 c, Finset.sum_add_distrib]
        congr 1
        simp
    have k3 := Finset.sum_congr rfl fun (e : Fin 4) (_ : e ∈ Finset.univ) => congrArg (fun t => u₀ x e * t) ((k1 e).symm.trans (hB e))
    have k4 : ∑ e, u₀ x e * ∑ c, 4 * (pd std c (W c) x * U e x + W c x * pd std c (U e) x)
        = 4 * ((∑ c, pd std c (W c) x) * ∑ e, u₀ x e * U e x) + 4 * ∑ c, W c x * ∑ e, u₀ x e * pd std c (U e) x := by
      simp only [Fin.sum_univ_four]; ring
    have k5 : ∑ e, u₀ x e * (2 * ∑ a, ∑ b, W a x * u₀ x b * pd std e (fun y => g₀ y a b) x)
        = 2 * ∑ c, W c x * ∑ a, ∑ b, u₀ x a * u₀ x b * pd std c (fun y => g₀ y a b) x := by
      simp only [hW, Fin.sum_univ_four]; ring
    have hL : ∀ a f h : Fin 4 → ℝ, ∑ e, a e * (f e + h e) = ∑ e, a e * f e + ∑ e, a e * h e := fun a f h => by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hL, hL, hL] at k3
    rw [k4, hUu x hx, k5] at k3
    have k7 : 4 * ∑ c, W c x * ∑ e, u₀ x e * pd std c (U e) x
        = 2 * ∑ c, W c x * ∑ a, ∑ b, u₀ x a * u₀ x b * pd std c (fun y => g₀ y a b) x := by
      simp only [hQ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have k8 : ∑ e, u₀ x e * (pd std e s x * p₀ x) = ∑ e, u₀ x e * (p₀ x * pd std e s x) :=
      Finset.sum_congr rfl fun e _ => by ring
    have k9 : ∑ e, u₀ x e * (s x * pd std e p₀ x) = s x * ∑ e, u₀ x e * pd std e p₀ x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
    rw [k7, k8, k9] at k3
    linarith
  -- the density `√|g| c p^{3/4} u^a = c p^{-1/4} W^a`
  have hpx := hp x hx
  have dq : DifferentiableAt ℝ (fun y => c * p₀ y ^ (-(1 / 4) : ℝ)) x :=
    (dp.rpow_const (Or.inl hpx.ne')).const_mul c
  have pq : ∀ a, pd std a (fun y => c * p₀ y ^ (-(1 / 4) : ℝ)) x
      = c * (-(1 / 4) * p₀ x ^ (-(1 / 4) - 1 : ℝ) * pd std a p₀ x) := fun a => by
    have h1 : HasFDerivAt (fun y => p₀ y ^ (-(1 / 4) : ℝ)) ((-(1 / 4) * p₀ x ^ (-(1 / 4) - 1 : ℝ)) • fderiv ℝ p₀ x) x :=
      dp.hasFDerivAt.rpow_const (Or.inl hpx.ne')
    rw [pd_const_mul std c (dp.rpow_const (Or.inl hpx.ne')), pd, h1.fderiv]; rfl
  have hD : ∀ a, pd std a (fun y => dens g₀ (fun y => (c * p₀ y ^ (3 / 4 : ℝ)) • u₀ y) y a) x
      = c * (-(1 / 4) * p₀ x ^ (-(1 / 4) - 1 : ℝ) * pd std a p₀ x) * W a x + c * p₀ x ^ (-(1 / 4) : ℝ) * pd std a (W a) x :=
    fun a => by
      rw [← pq a, ← pd_mul std dq (dW a)]
      refine pd_congr std (eventually_of_mem hev fun y hy => ?_)
      have h1 : p₀ y ^ (3 / 4 : ℝ) = p₀ y ^ (-(1 / 4) : ℝ) * p₀ y := by
        rw [← Real.rpow_add_one (hp y hy).ne']; norm_num
      simp only [dens, hW, hs, Pi.smul_apply, smul_eq_mul, h1]; ring
  have h2 : p₀ x ^ (-(1 / 4) - 1 : ℝ) * p₀ x = p₀ x ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_add_one hpx.ne']; norm_num
  have h3 : ∑ a, c * (-(1 / 4) * p₀ x ^ (-(1 / 4) - 1 : ℝ) * pd std a p₀ x) * W a x
      = -(1 / 4) * c * p₀ x ^ (-(1 / 4) : ℝ) * (s x * ∑ e, u₀ x e * pd std e p₀ x) := by
    rw [← h2]
    simp only [hW, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [divDens, Finset.sum_congr rfl fun a _ => hD a, Finset.sum_add_distrib, h3, ← Finset.mul_sum, ← hK]
  ring

/-! ## 3. Radiation -/

/-- A smooth radiation fluid with the pressure lowered by the factor `y⁴` is a strict subsolution for radiation. -/
theorem radiation_background_sub {p₀ : Pt 4 → ℝ} (hΩ : IsOpen Ω) (F : SmoothFluid Ω p₀ (fun x => 4 * p₀ x) g₀ u₀)
    (hp : ∀ x ∈ Ω, 0 < p₀ x) {y c : ℝ} (hy : 0 < y) (hy1 : y < 1) (hc1 : y ^ 3 < c) (hc2 : 4 * c ^ 2 < y ^ 2 * (3 + y ^ 4)) :
    ExactSub Ω (fun x => y ^ 4 * p₀ x) (fun x => 4 * (y ^ 4 * p₀ x)) (fun x => (y ^ 4 * p₀ x) ^ (3 / 4 : ℝ)) g₀
      (fun x => (c * p₀ x ^ (3 / 4 : ℝ)) • u₀ x) := by
  have hy4 : y ^ 4 < 1 := pow_lt_one₀ hy.le hy1 (by norm_num)
  have hr : ContDiffOn ℝ ∞ (fun x => p₀ x ^ (3 / 4 : ℝ)) Ω := fun x hx =>
    (F.smooth_p x hx).rpow_const_of_ne (hp x hx).ne'
  have hn : ∀ x ∈ Ω, (y ^ 4 * p₀ x) ^ (3 / 4 : ℝ) = y ^ 3 * p₀ x ^ (3 / 4 : ℝ) := fun x hx => by
    rw [Real.mul_rpow (by positivity) (hp x hx).le, ← Real.rpow_natCast y 4, ← Real.rpow_mul hy.le,
      ← Real.rpow_natCast y 3]
    norm_num
  have hρ : ∀ x ∈ Ω, 0 < p₀ x ^ (3 / 4 : ℝ) := fun x hx => Real.rpow_pos_of_pos (hp x hx) _
  refine background_sub F (contDiffOn_const.mul hr) (contDiffOn_const.mul F.smooth_p)
    (contDiffOn_const.mul (contDiffOn_const.mul F.smooth_p)) ((contDiffOn_const.mul hr).congr hn)
    (fun x hx => entropy_conserved hΩ F hp c hx) (fun x hx => by have := hp x hx; positivity)
    (fun x hx => by have := hp x hx; positivity) (fun x _ => by ring) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · have := mul_lt_mul_of_pos_right hy4 (hp x hx)
    linarith
  · rw [hn x hx]; exact mul_lt_mul_of_pos_right hc1 (hρ x hx)
  · rw [hn x hx]
    have h1 := hp x hx
    have h2 : 0 < y ^ 4 * p₀ x * (p₀ x ^ (3 / 4 : ℝ)) ^ 2 := by have := hρ x hx; positivity
    have h3 := mul_lt_mul_of_pos_left hc2 h2
    calc 4 * (y ^ 4 * p₀ x) * (c * p₀ x ^ (3 / 4 : ℝ)) ^ 2
        = y ^ 4 * p₀ x * (p₀ x ^ (3 / 4 : ℝ)) ^ 2 * (4 * c ^ 2) := by ring
      _ < _ := h3
      _ = _ := by ring

/-- **Near every smooth radiation solution there are exact radiation solutions with lower pressure.** `(g₀, p₀, u₀)` is any
smooth solution of Einstein's equations with radiation, in null coordinates, on an open `Ω` that is invariant in the
direction `∂_0` for `x⁰ < T`. For `0 < y < 1` and `y³ < c`, `4c² < y²(3 + y⁴)` there is on `Ω ∩ {x⁰ < T'}` an exact
solution for the same law `ε = 3P`, `n = P^{3/4}` with `P = y⁴ p₀`, within `η` of `g₀` in `C¹`; its current is within `η`
of `c p₀^{3/4} u₀` (up to `∂B`), and its velocity is in the time cone of `u₀`. -/
theorem radiation_background {p₀ : Pt 4 → ℝ} (hΩ : IsOpen Ω) {T T' : ℝ}
    (hfl : ∀ x ∈ Ω, ∀ s : ℝ, 0 ≤ s → x 0 + s < T → x + s • std 0 ∈ Ω) (hT : T' < T)
    (F : SmoothFluid Ω p₀ (fun x => 4 * p₀ x) g₀ u₀) (hp : ∀ x ∈ Ω, 0 < p₀ x) {y c : ℝ} (hy : 0 < y) (hy1 : y < 1)
    (hc1 : y ^ 3 < c) (hc2 : 4 * c ^ 2 < y ^ 2 * (3 + y ^ 4)) {η : Pt 4 → ℝ} (hη : ContinuousOn η Ω)
    (hη0 : ∀ x ∈ Ω, 0 < η x) :
    ∃ (g : Pt 4 → Mat4) (u : Pt 4 → Vec4) (B : Pt 4 → Mat4),
      ExactConclusion (Ω ∩ {x | x 0 < T'}) (fun x => y ^ 4 * p₀ x) (fun x => 4 * (y ^ 4 * p₀ x))
        (fun x => (y ^ 4 * p₀ x) ^ (3 / 4 : ℝ)) g₀ (fun x => (c * p₀ x ^ (3 / 4 : ℝ)) • u₀ x) η g u B ∧
      ∀ x ∈ Ω ∩ {x | x 0 < T'}, ip (g x) (u₀ x) (u₀ x) < 0 ∧ ip (g x) (u x) (u₀ x) < 0 := by
  obtain ⟨g, u, B, H, Hc⟩ := exactSolutions_oriented hΩ hfl hT (radiation_background_sub hΩ F hp hy hy1 hc1 hc2) hη hη0
  refine ⟨g, u, B, H, fun x hx => ?_⟩
  obtain ⟨h1, h2, -⟩ := Hc x hx
  have h3 : 0 < c * p₀ x ^ (3 / 4 : ℝ) := mul_pos ((pow_pos hy 3).trans hc1) (Real.rpow_pos_of_pos (hp x hx.1) _)
  rw [ip_smul_right] at h2
  rw [ip_smul_right, ip_smul_left] at h1
  exact ⟨(pos_iff_neg_of_mul_neg ((pos_iff_neg_of_mul_neg h1).1 h3)).1 h3, (pos_iff_neg_of_mul_neg h2).1 h3⟩

/-- Test: the radiation universe is such a smooth radiation solution. -/
theorem radiation_universe_fluid : SmoothFluid {x : Pt 4 | 0 < x 0} radP (fun x => 4 * radP x) radG radU where
  smooth_p := P1.smooth_radP
  smooth_w := contDiffOn_const.mul P1.smooth_radP
  smooth_g := P1.smooth_radG
  smooth_u := P1.smooth_radU
  lorentz x hx := ⟨P1.radG_lorentzian hx, P1.radG_null x⟩
  unit x hx := P1.rad_unit hx
  einstein_eq x hx a b := by
    have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
    have e1 : einstein std radG x = (8 * Real.pi) • energy std radG x := by
      rw [energy, smul_smul, mul_inv_cancel₀ h8, one_smul]
    rw [e1, P1.rad_energy hx]; rfl

end Exact
end Flexibility
