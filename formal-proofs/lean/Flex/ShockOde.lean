import Flex.ShockGas
import Mathlib.Analysis.ODE.ExistUnique

/-!
# One side of a shock with symmetry: ordinary differential equations

A gas moves in the direction `ξ` through the spacetime `-e^{α(ξ)} dτ² + dξ² + e^{β(ξ) + 2τ} (dy² + dz²)`. Einstein's equations are
ordinary differential equations in `ξ`. `exists_side`: for every state of the gas and every velocity through the surface `ξ = 0`
that is not the sound velocity there is a smooth solution near `ξ = 0`, on both sides of the surface.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Flexibility
namespace Shock

/-- A smooth autonomous differential equation has a smooth solution near `t = 0`. -/
theorem exists_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {D : Set E}
    (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ f D) {v₀ : E} (hv : v₀ ∈ D) : ∃ r > 0, ∃ φ : ℝ → E, φ 0 = v₀ ∧
      (∀ t ∈ Ioo (-r) r, φ t ∈ D ∧ HasDerivAt φ (f (φ t)) t) ∧ ContDiffOn ℝ ∞ φ (Ioo (-r) r) := by
  have h1 : ContDiffAt ℝ 1 f v₀ := (hf.contDiffAt (hD.mem_nhds hv)).of_le (by simp)
  obtain ⟨φ, h0, ε, hε, h2⟩ := h1.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at h2
  have hc : ContinuousAt φ 0 := (h2 0 ⟨by linarith, hε⟩).continuousAt
  have h3 : ∀ᶠ t in 𝓝 (0:ℝ), φ t ∈ D := hc.eventually (hD.mem_nhds (by rw [h0]; exact hv))
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 h3
  have h5 : ∀ t ∈ Ioo (-(min ε δ)) (min ε δ), φ t ∈ D ∧ HasDerivAt φ (f (φ t)) t := fun t ht => by
    have h6 := min_le_left ε δ; have h7 := min_le_right ε δ
    refine ⟨h4 ?_, h2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨min ε δ, lt_min hε hδ, φ, h0, h5, contDiffOn_infty.2 fun n => ?_⟩
  induction n with
  | zero => exact contDiffOn_zero.2 fun t ht => (h5 t ht).2.continuousAt.continuousWithinAt
  | succ n ih =>
    have h6 : ContDiffOn ℝ n (fun t => f (φ t)) (Ioo (-(min ε δ)) (min ε δ)) :=
      (hf.of_le (by exact_mod_cast le_top)).comp ih fun t ht => (h5 t ht).1
    have h7 := (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := (n : WithTop ℕ∞)) (f := φ) isOpen_Ioo).2
      ⟨fun t ht => (h5 t ht).2.differentiableAt.differentiableWithinAt, fun h => absurd h (by simp),
        h6.congr fun t ht => (h5 t ht).2.deriv⟩
    exact_mod_cast h7

/-! ## Isentropes in the variable `n` -/

/-- `ε = e(n)` on the isentrope `s = s₀`. -/
structure Iso (G : Gas) (s₀ : ℝ) (I : Set ℝ) (e : ℝ → ℝ) : Prop where
  isOpen : IsOpen I
  mem : ∀ n ∈ I, (e n, n) ∈ G.D
  entropy : ∀ n ∈ I, G.s (e n, n) = s₀
  smooth : ContDiffOn ℝ ∞ e I
  deriv : ∀ n ∈ I, HasDerivAt e ((e n + G.p (e n, n)) / n) n

theorem exists_iso (G : Gas) {z : ℝ × ℝ} (hz : z ∈ G.D) : ∃ I e, Iso G (G.s z) I e ∧ z.2 ∈ I ∧ e z.2 = z.1 := by
  have hf : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => ((z.1 + G.p z) / z.2, (1:ℝ))) G.D :=
    ((contDiffOn_fst.add G.smooth_p).div contDiffOn_snd fun z hz => (G.n_pos z hz).ne').prodMk contDiffOn_const
  obtain ⟨r, hr, φ, h0, h1, h2⟩ := exists_ode G.isOpen_D hf hz
  have hd1 : ∀ t ∈ Ioo (-r) r, HasDerivAt (fun t => (φ t).1) (((φ t).1 + G.p (φ t)) / (φ t).2) t := fun t ht => by
    exact (hasFDerivAt_fst (𝕜 := ℝ) (p := φ t)).comp_hasDerivAt t (h1 t ht).2
  have hd2 : ∀ t ∈ Ioo (-r) r, HasDerivAt (fun t => (φ t).2) 1 t := fun t ht => by
    exact (hasFDerivAt_snd (𝕜 := ℝ) (p := φ t)).comp_hasDerivAt t (h1 t ht).2
  have h0r : (0:ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hn : ∀ t ∈ Ioo (-r) r, (φ t).2 = z.2 + t := fun t ht => by
    have h3 := isOpen_Ioo.eqOn_of_deriv_eq (𝕜 := ℝ) (s := Ioo (-r) r) (f := fun t => (φ t).2) (g := fun t => z.2 + t)
      isPreconnected_Ioo (fun t ht => (hd2 t ht).differentiableAt.differentiableWithinAt)
      (fun t _ => ((hasDerivAt_id t).const_add z.2).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd2 t ht).deriv]; exact ((hasDerivAt_id t).const_add z.2).deriv.symm) h0r (by simp [h0])
    exact h3 ht
  have hs : ∀ t ∈ Ioo (-r) r, G.s (φ t) = G.s z := fun t ht => by
    have hd : ∀ t ∈ Ioo (-r) r, HasDerivAt (fun t => G.s (φ t)) 0 t := fun t ht => by
      have h3 := ((Gas.smoothAt_s (h1 t ht).1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (h1 t ht).2
      rw [Gas.ds (h1 t ht).1] at h3
      exact h3.congr_deriv (by simp)
    have h4 := isOpen_Ioo.is_const_of_deriv_eq_zero (𝕜 := ℝ) (s := Ioo (-r) r) (f := fun t => G.s (φ t)) isPreconnected_Ioo
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hd t ht).deriv) ht h0r
    simp only [h0] at h4; exact h4
  have hm : ∀ n ∈ Ioo (z.2 - r) (z.2 + r), n - z.2 ∈ Ioo (-r) r := fun n hn =>
    ⟨by linarith [hn.1], by linarith [hn.2]⟩
  have hp : ∀ n ∈ Ioo (z.2 - r) (z.2 + r), ((φ (n - z.2)).1, n) = φ (n - z.2) := fun n h => by
    ext
    · rfl
    · show n = _; rw [hn _ (hm n h)]; ring
  refine ⟨Ioo (z.2 - r) (z.2 + r), fun n => (φ (n - z.2)).1, ⟨isOpen_Ioo, fun n h => ?_, fun n h => ?_, ?_, fun n h => ?_⟩,
    ⟨by linarith, by linarith⟩, by simp [h0]⟩
  · rw [hp n h]; exact (h1 _ (hm n h)).1
  · rw [hp n h]; exact hs _ (hm n h)
  · exact (contDiff_fst.comp_contDiffOn h2).comp (contDiff_id.sub contDiff_const).contDiffOn hm
  · have h3 := (hd1 _ (hm n h)).comp n ((hasDerivAt_id n).sub_const z.2)
    rw [hp n h]
    have h4 : (φ (n - z.2)).2 = n := by rw [hn _ (hm n h)]; ring
    simp only [h4, mul_one] at h3
    exact h3

namespace Iso
variable {G : Gas} {s₀ : ℝ} {I : Set ℝ} {e : ℝ → ℝ}

lemma smooth_p (h : Iso G s₀ I e) : ContDiffOn ℝ ∞ (fun n => G.p (e n, n)) I :=
  G.smooth_p.comp (h.smooth.prodMk contDiffOn_id) h.mem

/-- `dp/dn = c_s² w/n` on the isentrope. -/
lemma deriv_p (h : Iso G s₀ I e) {n : ℝ} (hn : n ∈ I) :
    HasDerivAt (fun n => G.p (e n, n)) (G.cs2 (e n, n) * ((e n + G.p (e n, n)) / n)) n := by
  have h1 := HasFDerivAt.comp_hasDerivAt (f := fun n => (e n, n)) n
    ((Gas.smoothAt_p (h.mem n hn)).differentiableAt (by simp)).hasFDerivAt ((h.deriv n hn).prodMk (hasDerivAt_id n))
  rw [Gas.dp (h.mem n hn)] at h1
  refine h1.congr_deriv ?_
  ring

/-- The flux of energy and momentum through the surface, as functions of `(n, q)`: `(w q² + p, w q √(1+q²))`. -/
def flux (G : Gas) (e : ℝ → ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  ((e y.1 + G.p (e y.1, y.1)) * y.2 ^ 2 + G.p (e y.1, y.1), (e y.1 + G.p (e y.1, y.1)) * y.2 * √(1 + y.2 ^ 2))

lemma flux_contDiffAt (h : Iso G s₀ I e) {y : ℝ × ℝ} (hy : y.1 ∈ I) : ContDiffAt ℝ ∞ (flux G e) y := by
  have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => e y.1) y :=
    (h.smooth.contDiffAt (h.isOpen.mem_nhds hy)).comp y contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => G.p (e y.1, y.1)) y :=
    (h.smooth_p.contDiffAt (h.isOpen.mem_nhds hy)).comp y contDiffAt_fst
  have h3 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => √(1 + y.2 ^ 2)) y :=
    (contDiffAt_const.add (contDiffAt_snd.pow 2)).sqrt (by positivity)
  exact (((h1.add h2).mul (contDiffAt_snd.pow 2)).add h2).prodMk (((h1.add h2).mul contDiffAt_snd).mul h3)

/-- The flux determines state and velocity locally, if the velocity through the surface is not the sound velocity. -/
lemma flux_equiv (h : Iso G s₀ I e) {y : ℝ × ℝ} (hy : y.1 ∈ I) (hq : 0 < y.2)
    (hc : G.cs2 (e y.1, y.1) * (1 + y.2 ^ 2) ≠ y.2 ^ 2) :
    ∃ E : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), HasFDerivAt (flux G e) (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) y := by
  have hz := h.mem _ hy
  have hn : 0 < y.1 := G.n_pos _ hz
  have hw : 0 < e y.1 + G.p (e y.1, y.1) := G.w_pos _ hz
  set w := e y.1 + G.p (e y.1, y.1) with hwdef
  set c := G.cs2 (e y.1, y.1) with hcdef
  have hu : 0 < √(1 + y.2 ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hu2 : √(1 + y.2 ^ 2) * √(1 + y.2 ^ 2) = 1 + y.2 ^ 2 := Real.mul_self_sqrt (by positivity)
  set u := √(1 + y.2 ^ 2) with hudef
  set p₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  set p₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have d1 : HasFDerivAt (fun y : ℝ × ℝ => e y.1) ((w / y.1) • p₁) y := (h.deriv _ hy).comp_hasFDerivAt y hasFDerivAt_fst
  have d2 : HasFDerivAt (fun y : ℝ × ℝ => G.p (e y.1, y.1)) ((c * (w / y.1)) • p₁) y :=
    (h.deriv_p hy).comp_hasFDerivAt y hasFDerivAt_fst
  have d3 : HasFDerivAt (fun y : ℝ × ℝ => y.2 ^ 2) ((2 * y.2) • p₂) y := by
    have h1 : HasDerivAt (fun q : ℝ => q ^ 2) (2 * y.2) y.2 := (hasDerivAt_pow 2 y.2).congr_deriv (by simp)
    exact HasDerivAt.comp_hasFDerivAt (f := fun y : ℝ × ℝ => y.2) y h1 hasFDerivAt_snd
  have d4 : HasFDerivAt (fun y : ℝ × ℝ => √(1 + y.2 ^ 2)) ((y.2 / u) • p₂) y := by
    have h1 : HasDerivAt (fun q : ℝ => √(1 + q ^ 2)) (y.2 / u) y.2 := by
      have := ((hasDerivAt_pow 2 y.2).const_add 1).sqrt (by positivity)
      refine this.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      rw [← hudef]; field_simp
    exact HasDerivAt.comp_hasFDerivAt (f := fun y : ℝ × ℝ => y.2) y h1 hasFDerivAt_snd
  have d5 : HasFDerivAt (fun y : ℝ × ℝ => y.2) p₂ y := hasFDerivAt_snd
  have hA := (((d1.fun_add d2).fun_mul d3).fun_add d2).prodMk (((d1.fun_add d2).fun_mul d5).fun_mul d4)
  set A := ((w • (2 * y.2) • p₂ + y.2 ^ 2 • ((w / y.1) • p₁ + (c * (w / y.1)) • p₁)) + (c * (w / y.1)) • p₁).prod
    ((w * y.2) • (y.2 / u) • p₂ + u • (w • p₂ + y.2 • ((w / y.1) • p₁ + (c * (w / y.1)) • p₁))) with hAdef
  have hinj : Function.Injective A.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : A v = 0 := hv
    rw [hAdef] at h1
    simp only [ContinuousLinearMap.prod_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, Prod.mk_eq_zero, p₁, p₂,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h1
    obtain ⟨h1, h2⟩ := h1
    set x := w / y.1 * v.1 with hx
    have e1 : 2 * w * y.2 * v.2 + (y.2 ^ 2 * (1 + c) + c) * x = 0 := by rw [hx]; linear_combination h1
    have e2 : w * y.2 ^ 2 * v.2 + (1 + y.2 ^ 2) * (w * v.2 + y.2 * (1 + c) * x) = 0 := by
      have h3 : u * (w * y.2 * (y.2 / u * v.2)) = w * y.2 ^ 2 * v.2 := by field_simp
      rw [hx]
      linear_combination u * h2 - h3 - (w * v.2 + y.2 * (w / y.1 * v.1 + c * (w / y.1) * v.1)) * hu2
    have e3 : (c * (1 + y.2 ^ 2) - y.2 ^ 2) * x = 0 := by
      linear_combination (1 + 2 * y.2 ^ 2) * e1 - 2 * y.2 * e2
    have e4 : x = 0 := (mul_eq_zero.1 e3).resolve_left (sub_ne_zero.2 hc)
    have e5 : v.1 = 0 := (mul_eq_zero.1 (hx ▸ e4)).resolve_left (div_pos hw hn).ne'
    rw [e4] at e1
    have e6 : v.2 = 0 := by
      have : 2 * w * y.2 * v.2 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    exact Prod.ext e5 e6
  refine ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv, ?_⟩
  have : ((LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv : ℝ × ℝ →L[ℝ] ℝ × ℝ) = A := by
    ext <;> rfl
  rw [this]; exact hA

theorem flux_chart (h : Iso G s₀ I e) {y : ℝ × ℝ} (hy : y.1 ∈ I) (hq : 0 < y.2)
    (hc : G.cs2 (e y.1, y.1) * (1 + y.2 ^ 2) ≠ y.2 ^ 2) :
    ∃ (Ψ : ℝ × ℝ → ℝ × ℝ) (V : Set (ℝ × ℝ)), IsOpen V ∧ flux G e y ∈ V ∧ Ψ (flux G e y) = y ∧ ContDiffOn ℝ ∞ Ψ V ∧
      ∀ k ∈ V, (Ψ k).1 ∈ I ∧ 0 < (Ψ k).2 ∧ flux G e (Ψ k) = k := by
  obtain ⟨E, hE⟩ := h.flux_equiv hy hq hc
  let f := (h.flux_contDiffAt hy).toOpenPartialHomeomorph (flux G e) hE (by simp)
  have hys : y ∈ f.source := (h.flux_contDiffAt hy).mem_toOpenPartialHomeomorph_source hE (by simp)
  set D' := {y : ℝ × ℝ | y ∈ I ×ˢ Ioi (0:ℝ) ∧ G.cs2 (e y.1, y.1) * (1 + y.2 ^ 2) - y.2 ^ 2 ≠ 0} with hD'
  have hD'o : IsOpen D' := by
    have h1 : ContinuousOn (fun y : ℝ × ℝ => (e y.1, y.1)) (I ×ˢ Ioi (0:ℝ)) :=
      (h.smooth.continuousOn.comp continuousOn_fst fun y hy => hy.1).prodMk continuousOn_fst
    have h2 : ContinuousOn (fun y : ℝ × ℝ => G.cs2 (e y.1, y.1) * (1 + y.2 ^ 2) - y.2 ^ 2) (I ×ˢ Ioi (0:ℝ)) :=
      ((Gas.continuousOn_cs2.comp h1 fun y hy => h.mem _ hy.1).mul (by fun_prop)).sub (by fun_prop)
    exact h2.isOpen_inter_preimage (h.isOpen.prod isOpen_Ioi) isOpen_ne
  refine ⟨f.symm, f.target ∩ f.symm ⁻¹' D', f.isOpen_inter_preimage_symm hD'o, ⟨f.map_source hys, ?_⟩, f.left_inv hys,
    fun k hk => ?_, fun k hk => ⟨hk.2.1.1, hk.2.1.2, f.right_inv hk.1⟩⟩
  · have h1 : f.symm (f y) = y := f.left_inv hys
    show f.symm (f y) ∈ D'
    rw [h1]; exact ⟨⟨hy, hq⟩, sub_ne_zero.2 hc⟩
  · obtain ⟨E', hE'⟩ := h.flux_equiv hk.2.1.1 hk.2.1.2 (sub_ne_zero.1 hk.2.2)
    exact (f.contDiffAt_symm hk.1 hE' (h.flux_contDiffAt hk.2.1.1)).contDiffWithinAt

end Iso
end Shock
end Flexibility
