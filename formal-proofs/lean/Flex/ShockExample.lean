import Flex.ShockMetric
import Flex.ShockSide
import Flex.ShockPlane
import Flex.ShockTheorem

/-!
# Shocks that exist: explicit data

`exists_shock`: two states of a gas and two velocities through a surface that satisfy the jump conditions (equal flux of
energy, momentum and particles), neither with the velocity of sound, and larger entropy behind the surface: then there is a
solution of Einstein's equations with this shock, with the metric `-e^α dτ² + dξ² + e^{β+2τ}(dy² + dz²)`.
-/

open Matrix MeasureTheory Filter Topology Set
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Shock

/-- The strip `|x¹| < r`. -/
def strip (r : ℝ) : Set (Pt 4) := {x | x 1 ∈ Ioo (-r) r}

lemma isOpen_strip (r : ℝ) : IsOpen (strip r) := isOpen_Ioo.preimage (continuous_apply 1)

lemma comp_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f (Ioo (-r) r)) :
    ContDiffOn ℝ ∞ (fun x : Pt 4 => f (x 1)) (strip r) :=
  hf.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).contDiffOn fun _ hx => hx

lemma exp_smooth : ContDiff ℝ ∞ fun x : Pt 4 => Real.exp (2 * x 0) :=
  (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0)).exp

/-- The velocity `(√(1+q²) e^{-A/2}, q, 0, 0)`. -/
def vel (A q : ℝ) : Vec4 := ![Real.exp (-A / 2) * √(1 + q ^ 2), q, 0, 0]

lemma vel_unit (α β : ℝ → ℝ) (x : Pt 4) (q : ℝ) : ip (tilt α β x) (vel (α (x 1)) q) (vel (α (x 1)) q) = -1 := by
  have h1 : Real.exp (-α (x 1) / 2) ^ 2 * Real.exp (α (x 1)) = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf; simp
  have h2 : √(1 + q ^ 2) ^ 2 = 1 + q ^ 2 := Real.sq_sqrt (by positivity)
  simp [ip_eq_sum, tilt, tiltE, Fin.sum_univ_four, vel]
  linear_combination -(√(1 + q ^ 2) ^ 2) * h1 - h2

lemma sqrt_det_tilt (α β : ℝ → ℝ) (x : Pt 4) :
    √|(tilt α β x).det| = Real.exp (α (x 1) / 2 + β (x 1)) * Real.exp (2 * x 0) := by
  have h : (tilt α β x).det = -(Real.exp (α (x 1) / 2 + β (x 1)) * Real.exp (2 * x 0)) ^ 2 := by
    rw [tilt, tiltE, Matrix.det_diagonal, Fin.prod_univ_four]
    simp
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [h, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by positivity)]

namespace Side
variable {G : Gas} {s₀ r : ℝ} {α β a b : ℝ → ℝ} {z : ℝ → ℝ × ℝ} {q : ℝ → ℝ}

lemma smooth_g (h : Side G s₀ r α β a b z q) : ContDiffOn ℝ ∞ (tilt α β) (strip r) := by
  have h1 := comp_strip h.sα
  have h2 := comp_strip h.sβ
  have h3 : ContDiffOn ℝ ∞ (fun x : Pt 4 => β (x 1) + 2 * x 0) (strip r) :=
    h2.add (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0)).contDiffOn
  refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
  by_cases hij : i = j
  · subst hij
    fin_cases i
    · exact h1.exp.neg.congr fun x _ => by simp [tilt, tiltE]
    · exact contDiffOn_const (c := (1:ℝ)).congr fun x _ => by simp [tilt, tiltE]
    · exact h3.exp.congr fun x _ => by simp [tilt, tiltE]
    · exact h3.exp.congr fun x _ => by simp [tilt, tiltE]
  · exact contDiffOn_const (c := (0:ℝ)).congr fun x _ => by simp [tilt, tiltE, hij]

lemma smooth_vel (h : Side G s₀ r α β a b z q) : ContDiffOn ℝ ∞ (fun t => vel (α t) (q t)) (Ioo (-r) r) := by
  refine contDiffOn_pi.2 fun i => ?_
  fin_cases i
  · exact (h.sα.neg.div_const 2).exp.mul ((contDiffOn_const.add (h.sq.pow 2)).sqrt fun t _ => by positivity)
  · exact h.sq
  · exact contDiffOn_const (c := (0:ℝ))
  · exact contDiffOn_const (c := (0:ℝ))

/-- **Einstein's equations.** -/
theorem einstein (h : Side G s₀ r α β a b z q) {x : Pt 4} (hx : x ∈ strip r) (i j : Fin 4) :
    einstein std (tilt α β) x i j = 8 * Real.pi * (((z (x 1)).1 + G.p (z (x 1))) *
      (vel (α (x 1)) (q (x 1)) i * vel (α (x 1)) (q (x 1)) j) + G.p (z (x 1)) * (tilt α β x)⁻¹ i j) := by
  obtain ⟨a₁, b₁, h1, h2, h3, h4⟩ := h.eq00 _ hx
  have h5 := h.eq11 _ hx
  have h6 := h.eq01 _ hx
  rw [einstein_tilt isOpen_Ioo h.dα h.dβ hx h1 h2, show (tilt α β x)⁻¹ = _ from tiltE_inv (α (x 1)) (β (x 1) + 2 * x 0)]
  have hT : Real.exp (-α (x 1)) = Real.exp (-(α (x 1)) / 2) ^ 2 := by rw [pow_two, ← Real.exp_add]; ring_nf
  have hu : √(1 + q (x 1) ^ 2) ^ 2 = 1 + q (x 1) ^ 2 := Real.sq_sqrt (by positivity)
  rw [hT] at h3 h4 h5 ⊢
  set τ := Real.exp (-(α (x 1)) / 2)
  set u := √(1 + q (x 1) ^ 2)
  set w := (z (x 1)).1 + G.p (z (x 1))
  fin_cases i <;> fin_cases j <;> simp [vel]
  · linear_combination τ ^ 2 * h3 - 8 * Real.pi * w * τ ^ 2 * hu
  · linear_combination τ * h6
  · linear_combination τ * h6
  · linear_combination h5
  · linear_combination Real.exp (-(2 * x 0) + -β (x 1)) * h4
  · linear_combination Real.exp (-(2 * x 0) + -β (x 1)) * h4

/-- The current of the side as a density. -/
def cur (α β : ℝ → ℝ) (z : ℝ → ℝ × ℝ) (q : ℝ → ℝ) (x : Pt 4) : Vec4 :=
  ![Real.exp (β (x 1)) * ((z (x 1)).2 * √(1 + q (x 1) ^ 2)) * Real.exp (2 * x 0),
    Real.exp (α (x 1) / 2 + β (x 1)) * ((z (x 1)).2 * q (x 1)) * Real.exp (2 * x 0), 0, 0]

lemma dens_eq (α β : ℝ → ℝ) (z : ℝ → ℝ × ℝ) (q : ℝ → ℝ) (x : Pt 4) :
    dens (tilt α β) (fun x => (z (x 1)).2 • vel (α (x 1)) (q (x 1))) x = cur α β z q x := by
  have h1 : Real.exp (α (x 1) / 2 + β (x 1)) * Real.exp (-α (x 1) / 2) = Real.exp (β (x 1)) := by
    rw [← Real.exp_add]; ring_nf
  ext i
  rw [dens, sqrt_det_tilt]
  fin_cases i <;> simp [vel, cur]
  · linear_combination (Real.exp (2 * x 0) * (z (x 1)).2 * √(1 + q (x 1) ^ 2)) * h1
  · ring

lemma s0 (h : Side G s₀ r α β a b z q) :
    ContDiffOn ℝ ∞ (fun t => Real.exp (β t) * ((z t).2 * √(1 + q t ^ 2))) (Ioo (-r) r) :=
  h.sβ.exp.mul ((contDiff_snd.comp_contDiffOn h.sz).mul ((contDiffOn_const.add (h.sq.pow 2)).sqrt fun t _ => by positivity))

lemma s1 (h : Side G s₀ r α β a b z q) :
    ContDiffOn ℝ ∞ (fun t => Real.exp (α t / 2 + β t) * ((z t).2 * q t)) (Ioo (-r) r) :=
  ((h.sα.div_const 2).add h.sβ).exp.mul ((contDiff_snd.comp_contDiffOn h.sz).mul h.sq)

lemma smooth_cur (h : Side G s₀ r α β a b z q) (i : Fin 4) : ContDiffOn ℝ ∞ (fun x => cur α β z q x i) (strip r) := by
  fin_cases i
  · exact (comp_strip h.s0).mul exp_smooth.contDiffOn
  · exact (comp_strip h.s1).mul exp_smooth.contDiffOn
  · exact contDiffOn_const (c := (0:ℝ))
  · exact contDiffOn_const (c := (0:ℝ))

/-- The particle number is conserved. -/
lemma div_cur (h : Side G s₀ r α β a b z q) {x : Pt 4} (hx : x ∈ strip r) :
    ∑ i, pd std i (fun y => cur α β z q y i) x = 0 := by
  have h0 := ((h.s0.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have e0 := pd_tx h0 0
  have e1 := pd_tx (h.particles _ hx) 1
  rw [Fin.sum_univ_four]
  have c0 : pd std 0 (fun y => cur α β z q y 0) x = _ := e0
  have c1 : pd std 1 (fun y => cur α β z q y 1) x = _ := e1
  have c2 : pd std 2 (fun y => cur α β z q y 2) x = 0 := pd_const _ _ _ _
  have c3 : pd std 3 (fun y => cur α β z q y 3) x = 0 := pd_const _ _ _ _
  rw [c0, c1, c2, c3]
  simp; ring

end Side

/-- The two sides glued at `x¹ = 0`. -/
structure Pair (G : Gas) (r : ℝ) (s₀ : ℝ) (α β a b : ℝ → ℝ) (z : ℝ → ℝ × ℝ) (q : ℝ → ℝ) (s₁ : ℝ) (α' β' a' b' : ℝ → ℝ)
    (z' : ℝ → ℝ × ℝ) (q' : ℝ → ℝ) : Prop where
  r_pos : 0 < r
  left : Side G s₀ r α β a b z q
  right : Side G s₁ r α' β' a' b' z' q'
  hα : α 0 = α' 0
  hβ : β 0 = β' 0
  ha : a 0 = a' 0
  hb : b 0 = b' 0
  hn : (z 0).2 * q 0 = (z' 0).2 * q' 0
  hs : s₀ < s₁

/-- The fluid of a side. -/
def sideFluid (G : Gas) (s₀ : ℝ) (α : ℝ → ℝ) (z : ℝ → ℝ × ℝ) (q : ℝ → ℝ) : Fluid where
  ε x := (z (x 1)).1
  p x := G.p (z (x 1))
  n x := (z (x 1)).2
  s _ := s₀
  u x := vel (α (x 1)) (q (x 1))

/-- Two fluids glued at the plane. -/
def halfFluid (f f' : Fluid) : Fluid where
  ε := half f.ε f'.ε
  p := half f.p f'.p
  n := half f.n f'.n
  s := half f.s f'.s
  u := half f.u f'.u

namespace Pair
variable {G : Gas} {r s₀ s₁ : ℝ} {α β a b α' β' a' b' q q' : ℝ → ℝ} {z z' : ℝ → ℝ × ℝ}

lemma twoSides (h : Pair G r s₀ α β a b z q s₁ α' β' a' b' z' q') :
    TwoSides (strip r) (Side.cur α β z q) (Side.cur α' β' z' q') := by
  have h0 : (0:ℝ) ∈ Ioo (-r) r := ⟨by linarith [h.r_pos], h.r_pos⟩
  refine ⟨isOpen_strip r, h.left.smooth_cur, h.right.smooth_cur, fun x => h.left.div_cur, fun x => h.right.div_cur, ?_,
    fun x hx => ?_⟩
  · set D : ℝ → ℝ := fun t => Real.exp (α' t / 2 + β' t) * ((z' t).2 * q' t) - Real.exp (α t / 2 + β t) * ((z t).2 * q t)
      with hD
    have hDs : ContDiffOn ℝ ∞ D (Ioo (-r) r) := h.right.s1.sub h.left.s1
    have hD0 : D 0 = 0 := by simp only [hD, h.hα, h.hβ, h.hn, sub_self]
    have hc : ContinuousOn (dslope D 0) (Ioo (-r) r) := (continuousOn_dslope (isOpen_Ioo.mem_nhds h0)).2
      ⟨hDs.continuousOn, (hDs.contDiffAt (isOpen_Ioo.mem_nhds h0)).differentiableAt (by simp)⟩
    refine ⟨fun x => dslope D 0 (x 1) * Real.exp (2 * x 0),
      (ContinuousOn.comp (f := fun x : Pt 4 => x 1) hc (continuous_apply 1).continuousOn fun x hx => hx).mul
        exp_smooth.continuous.continuousOn, fun x _ => ?_⟩
    have h1 := sub_smul_dslope D 0 (x 1)
    rw [hD0, sub_zero, sub_zero, smul_eq_mul] at h1
    have h2 : D (x 1) = Real.exp (α' (x 1) / 2 + β' (x 1)) * ((z' (x 1)).2 * q' (x 1))
      - Real.exp (α (x 1) / 2 + β (x 1)) * ((z (x 1)).2 * q (x 1)) := rfl
    show Real.exp (α' (x 1) / 2 + β' (x 1)) * ((z' (x 1)).2 * q' (x 1)) * Real.exp (2 * x 0)
      - Real.exp (α (x 1) / 2 + β (x 1)) * ((z (x 1)).2 * q (x 1)) * Real.exp (2 * x 0)
      = x 1 * (dslope D 0 (x 1) * Real.exp (2 * x 0))
    linear_combination -(Real.exp (2 * x 0)) * h1 - Real.exp (2 * x 0) * h2
  · have h1 := G.n_pos _ (h.right.state _ hx)
    have h2 := h.right.q_pos _ hx
    show 0 ≤ Real.exp (α' (x 1) / 2 + β' (x 1)) * ((z' (x 1)).2 * q' (x 1)) * Real.exp (2 * x 0)
    positivity

/-- The metric is `C^{1,1}`. -/
lemma c11 (h : Pair G r s₀ α β a b z q s₁ α' β' a' b' z' q') (i j : Fin 4) :
    C11On (fun x => half (tilt α β) (tilt α' β') x i j) (strip r) := by
  have h0 : (0:ℝ) ∈ Ioo (-r) r := ⟨by linarith [h.r_pos], h.r_pos⟩
  have e : (fun x => half (tilt α β) (tilt α' β') x i j) = half (fun x => tilt α β x i j) (fun x => tilt α' β' x i j) := by
    funext x; unfold half; split_ifs <;> rfl
  rw [e]
  refine C11On.half (isOpen_strip r) (contDiffOn_entry h.left.smooth_g i j) (contDiffOn_entry h.right.smooth_g i j)
    (fun x _ hx => ?_) fun x hxM hx => ?_
  · simp only [tilt, hx, h.hα, h.hβ]
  · ext v
    rw [fderiv_eq_sum_pd, fderiv_eq_sum_pd]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [pd_tilt (a := a) (b := b) (h.left.dα _ hxM) (h.left.dβ _ hxM), pd_tilt (a := a') (b := b') (h.right.dα _ hxM)
      (h.right.dβ _ hxM)]
    simp only [hx, h.hα, h.hβ, h.ha, h.hb]

lemma current_eq : dens (half (tilt α β) (tilt α' β')) (halfFluid (sideFluid G s₀ α z q) (sideFluid G s₁ α' z' q')).J
    = half (Side.cur α β z q) (Side.cur α' β' z' q') := by
  funext x
  by_cases hx : x 1 < 0
  · rw [half_neg hx, ← Side.dens_eq]
    funext i
    simp only [dens, Fluid.J, halfFluid, half_neg hx, sideFluid]
  · have hx := not_lt.1 hx
    rw [half_pos hx, ← Side.dens_eq]
    funext i
    simp only [dens, Fluid.J, halfFluid, half_pos hx, sideFluid]

/-- **The glued fields are a solution of Einstein's equations.** -/
theorem solution (h : Pair G r s₀ α β a b z q s₁ α' β' a' b' z' q') :
    GasSolution G (strip r) (half (tilt α β) (tilt α' β')) (halfFluid (sideFluid G s₀ α z q) (sideFluid G s₁ α' z' q')) := by
  have hM := isOpen_strip r
  have z1 := comp_strip h.left.sz
  have z2 := comp_strip h.right.sz
  have p1 : ContinuousOn (fun x : Pt 4 => G.p (z (x 1))) (strip r) :=
    (G.smooth_p.comp z1 fun x hx => h.left.state _ hx).continuousOn
  have p2 : ContinuousOn (fun x : Pt 4 => G.p (z' (x 1))) (strip r) :=
    (G.smooth_p.comp z2 fun x hx => h.right.state _ hx).continuousOn
  have v1 := (comp_strip h.left.smooth_vel).continuousOn
  have v2 := (comp_strip h.right.smooth_vel).continuousOn
  have e1 : ContinuousOn (fun x : Pt 4 => (z (x 1)).1) (strip r) := continuous_fst.comp_continuousOn z1.continuousOn
  have e2 : ContinuousOn (fun x : Pt 4 => (z' (x 1)).1) (strip r) := continuous_fst.comp_continuousOn z2.continuousOn
  have n1 : ContinuousOn (fun x : Pt 4 => (z (x 1)).2) (strip r) := continuous_snd.comp_continuousOn z1.continuousOn
  have n2 : ContinuousOn (fun x : Pt 4 => (z' (x 1)).2) (strip r) := continuous_snd.comp_continuousOn z2.continuousOn
  have hbd : ∀ x ∈ strip r, ∃ K : ℝ, ∃ r' > 0, ∀ y ∈ Metric.ball x r', y ∈ strip r →
      (halfFluid (sideFluid G s₀ α z q) (sideFluid G s₁ α' z' q')).Le y K := fun x hx => by
    have hn := hM.mem_nhds hx
    obtain ⟨K1, b1⟩ := half_bdd (e1.continuousAt hn) (e2.continuousAt hn)
    obtain ⟨K2, b2⟩ := half_bdd (p1.continuousAt hn) (p2.continuousAt hn)
    obtain ⟨K3, b3⟩ := half_bdd (n1.continuousAt hn) (n2.continuousAt hn)
    obtain ⟨K4, b4⟩ := half_bdd (x := x) (A := fun _ => s₀) (B := fun _ => s₁) continuousAt_const continuousAt_const
    obtain ⟨K5, b5⟩ := half_bdd (v1.continuousAt hn) (v2.continuousAt hn)
    obtain ⟨r', hr', hb⟩ := Metric.eventually_nhds_iff_ball.1 (b1.and (b2.and (b3.and (b4.and b5))))
    refine ⟨max K1 (max K2 (max K3 (max K4 K5))), r', hr', fun y hy _ => ?_⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := hb y hy
    refine ⟨c1.trans ?_, c2.trans ?_, c3.trans ?_, c4.trans ?_, c5.trans ?_⟩ <;> simp only [le_max_iff, le_refl, true_or, or_true]
  have hc : ∀ i j, C11On (fun x => half (tilt α β) (tilt α' β') x i j) (strip r) := h.c11
  have hcg : ContinuousOn (half (tilt α β) (tilt α' β')) (strip r) :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (hc i j).diff.continuousOn
  have hJm : AEStronglyMeasurable (halfFluid (sideFluid G s₀ α z q) (sideFluid G s₁ α' z' q')).J (volume.restrict (strip r)) :=
    (half_meas hM.measurableSet n1 n2).smul (half_meas hM.measurableSet v1 v2)
  refine ⟨hc, fun x _ => ?_, fun x _ => ?_, fun x hx => ?_, half_meas hM.measurableSet e1 e2, half_meas hM.measurableSet p1 p2,
    half_meas hM.measurableSet n1 n2, half_meas hM.measurableSet continuousOn_const continuousOn_const,
    half_meas hM.measurableSet v1 v2, hbd, ?_, ⟨fun i => ?_, fun φ hφ => ?_⟩, fun φ hφ h0 => ?_⟩
  · unfold half; split_ifs <;> exact tiltE_lorentzian _ _
  · by_cases a : x 1 < 0
    · simp only [halfFluid, half_neg a]; exact vel_unit α β x _
    · simp only [halfFluid, half_pos (not_lt.1 a)]; exact vel_unit α' β' x _
  · by_cases a : x 1 < 0
    · simp only [halfFluid, half_neg a]; exact Or.inl ⟨h.left.state _ hx, rfl, (h.left.entropy _ hx).symm⟩
    · simp only [halfFluid, half_pos (not_lt.1 a)]; exact Or.inl ⟨h.right.state _ hx, rfl, (h.right.entropy _ hx).symm⟩
  · filter_upwards [plane_null] with x hx0 hx
    rcases lt_or_gt_of_ne hx0 with a | a
    · have h1 := (energy_congr std (half_eventually_neg (A := tilt α β) (B := tilt α' β') a)).1
      rw [energy_of_einstein (h.left.einstein hx)] at h1
      refine einstein_of_energy ?_
      simp only [halfFluid, half_neg a, sideFluid]; exact h1
    · have h1 := (energy_congr std (half_eventually_pos (A := tilt α β) (B := tilt α' β') a)).1
      rw [energy_of_einstein (h.right.einstein hx)] at h1
      refine einstein_of_energy ?_
      simp only [halfFluid, half_pos a.le, sideFluid]; exact h1
  · refine dens_locInt hM hcg hJm (fun x hx => ?_) i
    obtain ⟨K, r', hr', hK⟩ := hbd x hx
    refine ⟨K * K, r', hr', fun y hy hyM => ?_⟩
    obtain ⟨-, -, c3, -, c5⟩ := hK y hy hyM
    rw [Fluid.J, norm_smul]
    exact mul_le_mul c3 c5 (norm_nonneg _) ((abs_nonneg _).trans c3)
  · rw [current_eq]; exact h.twoSides.half_weak hφ
  · rw [current_eq]; exact h.twoSides.half_entropy hφ h0 h.hs.le

/-- Every point of the plane `x¹ = 0` is a shock point. -/
theorem shockPoint (h : Pair G r s₀ α β a b z q s₁ α' β' a' b' z' q') {x : Pt 4} (hx : x 1 = 0) :
    ShockPoint G (half (tilt α β) (tilt α' β')) (halfFluid (sideFluid G s₀ α z q) (sideFluid G s₁ α' z' q')) (fun x => x 1)
      (strip r) (tilt α' β') (fun x => z' (x 1)) (fun x => vel (α' (x 1)) (q' (x 1))) (fun x => z (x 1))
      (fun x => vel (α (x 1)) (q (x 1))) x := by
  have h0 : (0:ℝ) ∈ Ioo (-r) r := ⟨by linarith [h.r_pos], h.r_pos⟩
  have hd : ∀ A q : ℝ, fderiv ℝ (fun x : Pt 4 => x 1) x (vel A q) = q := fun A q => by
    have h1 : HasFDerivAt (fun x : Pt 4 => x 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt
    rw [h1.fderiv]; simp [vel]
  refine ⟨⟨isOpen_strip r, ?_, contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1, hx, h.right.smooth_g,
    fun y _ => (tiltE_lorentzian _ _).1, comp_strip h.right.sz, comp_strip h.right.smooth_vel, fun y _ hy => half_pos (le_of_lt hy),
    fun y _ hy => ⟨half_pos (le_of_lt hy), half_pos (le_of_lt hy), half_pos (le_of_lt hy)⟩, ?_, ?_⟩,
    (comp_strip h.left.sz).continuousOn, (comp_strip h.left.smooth_vel).continuousOn,
    fun y _ hy => ⟨half_neg hy, half_neg hy, half_neg hy⟩, ?_, ?_, ?_⟩
  · show x 1 ∈ Ioo (-r) r; rw [hx]; exact h0
  · rw [hx]; exact h.right.state _ h0
  · rw [hd, hx]; exact h.right.q_pos _ h0
  · rw [hx]; exact h.left.state _ h0
  · rw [hd, hx]; exact h.left.q_pos _ h0
  · rw [hx, h.left.entropy _ h0, h.right.entropy _ h0]; exact h.hs

end Pair

lemma Side.mono {G : Gas} {s₀ r r' : ℝ} {α β a b : ℝ → ℝ} {z : ℝ → ℝ × ℝ} {q : ℝ → ℝ} (h : Side G s₀ r α β a b z q)
    (hr : r' ≤ r) : Side G s₀ r' α β a b z q := by
  have hs : Ioo (-r') r' ⊆ Ioo (-r) r := Ioo_subset_Ioo (by linarith) hr
  exact ⟨h.sα.mono hs, h.sβ.mono hs, h.sz.mono hs, h.sq.mono hs, fun t ht => h.state t (hs ht), fun t ht => h.entropy t (hs ht),
    fun t ht => h.q_pos t (hs ht), fun t ht => h.dα t (hs ht), fun t ht => h.dβ t (hs ht), fun t ht => h.eq11 t (hs ht),
    fun t ht => h.eq01 t (hs ht), fun t ht => h.eq00 t (hs ht), fun t ht => h.particles t (hs ht)⟩

/-- **Every shock of the jump conditions occurs in a solution of Einstein's equations.** `zₐ`, `q_a` are the state and the velocity
component through the surface ahead of the shock, `z_b`, `q_b` behind it. -/
theorem exists_shock (G : Gas) {zₐ z_b : ℝ × ℝ} (ha : zₐ ∈ G.D) (hb : z_b ∈ G.D) {qₐ q_b : ℝ} (hqa : 0 < qₐ) (hqb : 0 < q_b)
    (hca : G.cs2 zₐ * (1 + qₐ ^ 2) ≠ qₐ ^ 2) (hcb : G.cs2 z_b * (1 + q_b ^ 2) ≠ q_b ^ 2)
    (momentum : (zₐ.1 + G.p zₐ) * qₐ ^ 2 + G.p zₐ = (z_b.1 + G.p z_b) * q_b ^ 2 + G.p z_b)
    (energy : (zₐ.1 + G.p zₐ) * qₐ * √(1 + qₐ ^ 2) = (z_b.1 + G.p z_b) * q_b * √(1 + q_b ^ 2))
    (particles : zₐ.2 * qₐ = z_b.2 * q_b) (entropy : G.s zₐ < G.s z_b) :
    ∃ (M : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid) (gb : Pt 4 → Mat4) (zb : Pt 4 → ℝ × ℝ) (ub : Pt 4 → Vec4)
      (za : Pt 4 → ℝ × ℝ) (ua : Pt 4 → Vec4), IsOpen M ∧ GasSolution G M g f ∧ ∀ x : Pt 4, x 1 = 0 →
        x ∈ M ∧ (za x = zₐ ∧ ua x 1 = qₐ ∧ zb x = z_b ∧ ub x 1 = q_b) ∧
          ShockPoint G g f (fun x => x 1) M gb zb ub za ua x := by
  obtain ⟨α₀, a₀, b₀, h1, h2⟩ := exists_initial (8 * Real.pi * ((zₐ.1 + G.p zₐ) * qₐ ^ 2 + G.p zₐ))
    (8 * Real.pi * ((zₐ.1 + G.p zₐ) * qₐ * √(1 + qₐ ^ 2)))
  obtain ⟨r, hr, α, β, a, b, z, q, h, e1, e2, e3, e4, e5, e6⟩ := exists_side G ha hqa hca (β₀ := 0) h1 h2
  rw [momentum] at h1
  rw [energy] at h2
  obtain ⟨r', hr', α', β', a', b', z', q', h', e1', e2', e3', e4', e5', e6'⟩ := exists_side G hb hqb hcb (β₀ := 0) h1 h2
  have P : Pair G (min r r') (G.s zₐ) α β a b z q (G.s z_b) α' β' a' b' z' q' :=
    ⟨lt_min hr hr', h.mono (min_le_left _ _), h'.mono (min_le_right _ _), by rw [e1, e1'], by rw [e2, e2'], by rw [e3, e3'],
      by rw [e4, e4'], by rw [e5, e6, e5', e6', particles], entropy⟩
  refine ⟨_, _, _, _, _, _, _, _, isOpen_strip _, P.solution, fun x hx =>
    ⟨(P.shockPoint hx).behind.mem_U, ⟨?_, ?_, ?_, ?_⟩, P.shockPoint hx⟩⟩
  · simp only [hx, e5]
  · show q (x 1) = qₐ; rw [hx, e6]
  · simp only [hx, e5']
  · show q' (x 1) = q_b; rw [hx, e6']

end Shock
end Flexibility
