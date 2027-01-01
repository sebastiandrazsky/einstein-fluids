import Flex.RadShockStatement
import Flex.ExactBackground

/-!
# Package 2, second part: the entropy current and the start

* `entropyConserved : EntropyConserved`: for a smooth radiation solution with a cosmological constant `Λ` of any sign
  `∇_a(p^{3/4} u^a) = 0`. The proof is that of `Exact.entropy_conserved` (contracted Bianchi identity, contraction with `u`), with a
  pressure `r = p - Λ/8π` in front of `g⁻¹`; only `∂r = ∂p` is used (`entropy_core`).
* `radStart : EntropyConserved → RadStart`: with `P = y⁴ p`, `J₀ = fac y · p^{3/4} u`, `(fac y)² = 4y⁶/(1+3y⁴)`, the deviation from the
  near-fluid tensor with the parameter `lam = (1 - y⁴) p` vanishes, and `(g, J₀)` is a strict subsolution (`Exact.background_sub`).
  `radStart'` is the same without hypothesis.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
open Exact Shock Loc

/-! ## 1. The entropy current is conserved -/

/-- **Entropy**, for the tensor `4p₀ u u + r g⁻¹` with `∂r = ∂p₀` at the point. -/
theorem entropy_core {Ω : Set (Pt 4)} {g₀ : Pt 4 → Mat4} {u₀ : Pt 4 → Vec4} {p₀ r : Pt 4 → ℝ} (hΩ : IsOpen Ω)
    (sg : ContDiffOn ℝ ∞ g₀ Ω) (sp : ContDiffOn ℝ ∞ p₀ Ω) (sr : ContDiffOn ℝ ∞ r Ω) (su : ContDiffOn ℝ ∞ u₀ Ω)
    (hL : ∀ x ∈ Ω, IsLorentzian (g₀ x)) (hu : ∀ x ∈ Ω, ip (g₀ x) (u₀ x) (u₀ x) = -1) (hp : ∀ x ∈ Ω, 0 < p₀ x)
    (hE : ∀ y ∈ Ω, ∀ a b, einstein std g₀ y a b = 8 * Real.pi * (4 * p₀ y * (u₀ y a * u₀ y b) + r y * (g₀ y)⁻¹ a b))
    (c : ℝ) {x : Pt 4} (hx : x ∈ Ω) (hr : ∀ a, pd std a r x = pd std a p₀ x) :
    divDens std g₀ (fun y => (c * p₀ y ^ (3 / 4 : ℝ)) • u₀ y) x = 0 := by
  have hev := hΩ.mem_nhds hx
  have hd : ∀ y ∈ Ω, (g₀ y).det ≠ 0 := fun y hy => (hL y hy).isUnit_det.ne_zero
  have hsy : ∀ y ∈ Ω, (g₀ y).IsSymm := fun y hy => (hL y hy).symm
  have hgd : DifferentiableAt ℝ g₀ x := (sg.contDiffAt hev).differentiableAt (by simp)
  have dg : ∀ a b, DifferentiableAt ℝ (fun y => g₀ y a b) x := fun a b =>
    ((contDiffOn_entry sg a b).contDiffAt hev).differentiableAt (by simp)
  have du : ∀ a, DifferentiableAt ℝ (fun y => u₀ y a) x := fun a =>
    ((contDiffOn_coord su a).contDiffAt hev).differentiableAt (by simp)
  have dp : DifferentiableAt ℝ p₀ x := (sp.contDiffAt hev).differentiableAt (by simp)
  have dr : DifferentiableAt ℝ r x := (sr.contDiffAt hev).differentiableAt (by simp)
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
  have hUu : ∀ y ∈ Ω, ∑ e, u₀ y e * U e y = -1 := fun y hy => hu y hy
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
  have hB : ∀ e, ∑ c, pd std c (fun y => 4 * (W c y * U e y) + (if c = e then s y * r y else 0)) x
      = 2 * ∑ a, ∑ b, W a x * u₀ x b * pd std e (fun y => g₀ y a b) x + r x * pd std e s x := fun e => by
    have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
    have b1 := Bianchi.einstein_divergence std hΩ sg hsy hd hx e
    have b2 : ∀ c, pd std c (fun y => √|(g₀ y).det| * ∑ b, einstein std g₀ y c b * g₀ y b e) x
        = 8 * Real.pi * pd std c (fun y => 4 * (W c y * U e y) + (if c = e then s y * r y else 0)) x := fun c => by
      have d1 : DifferentiableAt ℝ (fun y => 4 * (W c y * U e y) + (if c = e then s y * r y else 0)) x := by
        refine (((dW c).fun_mul (dU e)).const_mul 4).add ?_
        by_cases h : c = e
        · simpa [h] using ds.fun_mul dr
        · simp [h]
      rw [← pd_const_mul std _ d1]
      refine pd_congr std (eventually_of_mem hev fun y hy => ?_)
      have i1 : ∑ b, (g₀ y)⁻¹ c b * g₀ y b e = if c = e then 1 else 0 := by
        rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hd y hy)), Matrix.one_apply]
      have i2 : ∑ b, einstein std g₀ y c b * g₀ y b e
          = 8 * Real.pi * (4 * p₀ y * u₀ y c * U e y + r y * if c = e then 1 else 0) := by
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
    have k1 : ∀ e, ∑ c, pd std c (fun y => 4 * (W c y * U e y) + (if c = e then s y * r y else 0)) x
        = ∑ c, 4 * (pd std c (W c) x * U e x + W c x * pd std c (U e) x) + (pd std e s x * r x + s x * pd std e p₀ x) :=
      fun e => by
        have k2 : ∀ c, pd std c (fun y => 4 * (W c y * U e y) + (if c = e then s y * r y else 0)) x
            = 4 * (pd std c (W c) x * U e x + W c x * pd std c (U e) x)
              + if c = e then pd std c s x * r x + s x * pd std c p₀ x else 0 := fun c => by
          have d1 := (dW c).fun_mul (dU e)
          by_cases h : c = e
          · subst h
            simp only [ite_true]
            rw [pd_add std (d1.const_mul 4) (ds.fun_mul dr), pd_const_mul std _ d1, pd_mul std (dW c) (dU c), pd_mul std ds dr, hr]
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
    have k8 : ∑ e, u₀ x e * (pd std e s x * r x) = ∑ e, u₀ x e * (r x * pd std e s x) :=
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

/-- **P2b.** -/
theorem entropyConserved : EntropyConserved := by
  intro Λ U g p u hU sg sp su h x hx
  have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
  have sr : ContDiffOn ℝ ∞ (fun y => p y - Λ / (8 * Real.pi)) U := sp.sub contDiffOn_const
  have h1 := entropy_core hU sg sp sr su (fun y hy => (h y hy).1) (fun y hy => (h y hy).2.1) (fun y hy => (h y hy).2.2.1)
    (fun y hy a b => by rw [(h y hy).2.2.2 a b]; field_simp; ring) 1 hx (fun a => by
      have dp : DifferentiableAt ℝ p x := (sp.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      rw [pd_sub std dp (differentiableAt_const _), pd_const, sub_zero])
  have h2 : entropyVec p u = fun y => (1 * p y ^ (3 / 4 : ℝ)) • u y := funext fun y => by rw [one_mul]; rfl
  rw [h2]; exact h1

/-! ## 2. The start -/

lemma fac_sq (y : ℝ) : fac y ^ 2 * (1 + 3 * y ^ 4) = 4 * y ^ 6 := by
  have h : 0 < 1 + 3 * y ^ 4 := by positivity
  rw [fac, div_pow, Real.sq_sqrt h.le, div_mul_cancel₀ _ h.ne']; ring

/-- There is more current than for the fluid: `y³ < fac y`. -/
lemma fac_gt {y : ℝ} (hy : 0 < y) (hy1 : y < 1) : y ^ 3 < fac y := by
  have h : 0 < 1 + 3 * y ^ 4 := by positivity
  have hy4 : y ^ 4 < 1 := pow_lt_one₀ hy.le hy1 (by norm_num)
  have h1 : √(1 + 3 * y ^ 4) < 2 := by rw [Real.sqrt_lt' two_pos]; linarith
  rw [fac, lt_div_iff₀ (Real.sqrt_pos.2 h)]
  have := mul_lt_mul_of_pos_left h1 (pow_pos hy 3)
  linarith

/-- The current is lower than the entropy current: `fac y < 1`. -/
lemma fac_lt_one {y : ℝ} (hy : 0 < y) (hy1 : y < 1) : fac y < 1 := by
  have h : 0 < 1 + 3 * y ^ 4 := by positivity
  have h0 : 0 < fac y := (pow_pos hy 3).trans (fac_gt hy hy1)
  have h1 := fac_sq y
  have h2 : 4 * y ^ 6 < 1 + 3 * y ^ 4 := by
    have a1 : y ^ 2 < 1 := pow_lt_one₀ hy.le hy1 (by norm_num)
    have a2 : 0 < 1 - y ^ 2 := by linarith
    have a3 : 1 + 3 * y ^ 4 - 4 * y ^ 6 = (1 - y ^ 2) * (1 + y ^ 2 + 4 * y ^ 4) := by ring
    have a4 : 0 < (1 - y ^ 2) * (1 + y ^ 2 + 4 * y ^ 4) := by positivity
    linarith
  by_contra h3
  have h4 : 1 ≤ fac y ^ 2 := one_le_pow₀ (not_lt.1 h3)
  nlinarith

lemma rpow_low {y p : ℝ} (hy : 0 < y) (hp : 0 < p) : (y ^ 4 * p) ^ (3 / 4 : ℝ) = y ^ 3 * p ^ (3 / 4 : ℝ) := by
  rw [Real.mul_rpow (by positivity) hp.le, ← Real.rpow_natCast y 4, ← Real.rpow_mul hy.le, ← Real.rpow_natCast y 3]
  norm_num

/-- **P2c**, without hypothesis. -/
theorem radStart' : RadStart := by
  intro Λ U g p u y hU sg sp su hy hy1 h
  have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
  have hy4 : y ^ 4 < 1 := pow_lt_one₀ hy.le hy1 (by norm_num)
  have hf := fac_gt hy hy1
  have hf0 : 0 < fac y := (pow_pos hy 3).trans hf
  have hf2 := fac_sq y
  have hp : ∀ x ∈ U, 0 < p x := fun x hx => (h x hx).2.2.2.1
  have hq : ∀ x ∈ U, 0 < p x ^ (3 / 4 : ℝ) := fun x hx => Real.rpow_pos_of_pos (hp x hx) _
  have hn : ∀ x ∈ U, (y ^ 4 * p x) ^ (3 / 4 : ℝ) = y ^ 3 * p x ^ (3 / 4 : ℝ) := fun x hx => rpow_low hy (hp x hx)
  have sq : ContDiffOn ℝ ∞ (fun x => p x ^ (3 / 4 : ℝ)) U := fun x hx => (sp x hx).rpow_const_of_ne (hp x hx).ne'
  have F : SmoothFluid U (fun x => p x - Λ / (8 * Real.pi)) (fun x => 4 * p x) g u :=
    ⟨sp.sub contDiffOn_const, contDiffOn_const.mul sp, sg, su, fun x hx => ⟨(h x hx).1, (h x hx).2.1⟩,
      fun x hx => (h x hx).2.2.1, fun x hx a b => by rw [(h x hx).2.2.2.2 a b]; field_simp; ring⟩
  have hJ : (fun x => fac y • entropyVec p u x) = fun x => (fac y * p x ^ (3 / 4 : ℝ)) • u x :=
    funext fun x => by rw [entropyVec, smul_smul]
  have hdiv : ∀ x ∈ U, divDens std g (fun x => (fac y * p x ^ (3 / 4 : ℝ)) • u x) x = 0 := fun x hx =>
    entropy_core hU sg sp (sp.sub contDiffOn_const) su (fun z hz => (h z hz).1) (fun z hz => (h z hz).2.2.1) hp
      F.einstein_eq (fac y) hx fun a => by
        have dp : DifferentiableAt ℝ p x := (sp.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
        rw [pd_sub std dp (differentiableAt_const _), pd_const, sub_zero]
  rw [hJ]
  refine ⟨background_sub F (contDiffOn_const.mul sq) ((contDiffOn_const.mul sp).sub contDiffOn_const)
    (contDiffOn_const.mul (contDiffOn_const.mul sp)) ((contDiffOn_const.mul sq).congr hn) hdiv
    (fun x hx => by have := hp x hx; positivity) (fun x hx => by have := hp x hx; positivity) (fun x _ => by ring)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_), fun x hx => ?_⟩
  · have := mul_lt_mul_of_pos_right hy4 (hp x hx)
    linarith
  · rw [hn x hx]; exact mul_lt_mul_of_pos_right hf (hq x hx)
  · rw [hn x hx]
    have h1 := hp x hx
    have h2 : 0 < p x * (p x ^ (3 / 4 : ℝ)) ^ 2 := by have := hq x hx; positivity
    have h3 : 4 * y ^ 4 * fac y ^ 2 < (3 + y ^ 4) * y ^ 6 := by
      have a1 : 0 < 1 + 3 * y ^ 4 := by positivity
      refine lt_of_mul_lt_mul_right ?_ a1.le
      have a2 : 0 < (1 - y ^ 4) ^ 2 := by have : 0 < 1 - y ^ 4 := by linarith
                                          positivity
      have a3 : 0 < y ^ 6 * (3 * (1 - y ^ 4) ^ 2) := by positivity
      calc 4 * y ^ 4 * fac y ^ 2 * (1 + 3 * y ^ 4) = 4 * y ^ 4 * (fac y ^ 2 * (1 + 3 * y ^ 4)) := by ring
        _ = 16 * y ^ 4 * y ^ 6 := by rw [hf2]; ring
        _ < 16 * y ^ 4 * y ^ 6 + y ^ 6 * (3 * (1 - y ^ 4) ^ 2) := by linarith
        _ = _ := by ring
    have h4 := mul_lt_mul_of_pos_left h3 h2
    calc _ = p x * (p x ^ (3 / 4 : ℝ)) ^ 2 * (4 * y ^ 4 * fac y ^ 2) := by ring
      _ < _ := h4
      _ = _ := by ring
  · have h1 := hp x hx
    have h2 := (hq x hx).ne'
    have hy0 := hy.ne'
    show presid (y ^ 4 * p x - Λ / (8 * Real.pi)) (4 * (y ^ 4 * p x)) ((y ^ 4 * p x) ^ (3 / 4 : ℝ)) ((1 - y ^ 4) * p x) (g x)
      (energy std g x) ((fac y * p x ^ (3 / 4 : ℝ)) • u x) = 0
    rw [presid, F.energy_eq hx, fluid, dyad_smul, hn x hx, sub_sub, sub_eq_zero]
    have e1 : (4 * (y ^ 4 * p x) + (1 - y ^ 4) * p x) / (y ^ 3 * p x ^ (3 / 4 : ℝ)) ^ 2 * (fac y * p x ^ (3 / 4 : ℝ)) ^ 2
        = 4 * p x := by
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      calc _ = p x * (p x ^ (3 / 4 : ℝ)) ^ 2 * (fac y ^ 2 * (1 + 3 * y ^ 4)) := by ring
        _ = _ := by rw [hf2]; ring
    rw [smul_smul, e1, add_comm]
    congr 2
    ring

/-- **P2c**, in the form that the theorem `milestone` needs. The hypothesis is not needed. -/
theorem radStart : EntropyConserved → RadStart := fun _ => radStart'

end RadShock
end Flexibility
