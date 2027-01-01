import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.Connected
import Flex.Calc
import Flex.LocalVolume

/-!
# Isometries are determined by one open set

`rigid`: a `C²` map `ψ` with `ψ^* g = g` for a `C²` metric `g` on a connected open set `O ⊆ ℝ⁴` that is the identity on
a nonempty open subset is the identity on `O`.

Proof. The second derivatives of `ψ` are functions of `(x, ψ(x), Dψ(x))`: differentiate `ψ^* g = g` and solve as for
the Christoffel symbols (`hess_eq`). These functions are `C¹` and vanish for `ψ(x) = x`, `Dψ(x) = 1`. So
`w = (ψ - id, Dψ - 1)` satisfies `|Dw| ≤ C |w|` near a point where `w = 0`, hence `w = 0` near it.

`isPreconnected_diff_closedBall`: a connected open set minus a closed ball with a larger ball inside is connected.
-/

open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Loc

/-! ## Calculus in coordinates -/

lemma fderiv_eq_sum {F : Pt 4 → ℝ} (x v : Pt 4) : fderiv ℝ F x v = ∑ a, v a * pd std a F x := by
  conv_lhs => rw [show v = ∑ a, v a • (Pi.single a (1:ℝ) : Pt 4) by
    conv_lhs => rw [← Finset.univ_sum_single v]
    exact Finset.sum_congr rfl fun i _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

/-- Chain rule. -/
lemma pd_comp_std {F : Pt 4 → ℝ} {ψ : Pt 4 → Pt 4} {x : Pt 4} (hF : DifferentiableAt ℝ F (ψ x))
    (hψ : DifferentiableAt ℝ ψ x) (c : Fin 4) :
    pd std c (fun y => F (ψ y)) x = ∑ f, pd std f F (ψ x) * pd std c (fun y => ψ y f) x := by
  have h1 : pd std c (fun y => F (ψ y)) x = fderiv ℝ F (ψ x) (fderiv ℝ ψ x (std c)) := by
    rw [pd, show (fun y => F (ψ y)) = F ∘ ψ from rfl, fderiv_comp x hF hψ]; rfl
  rw [h1, fderiv_eq_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [mul_comm]
  congr 1
  rw [pd, (hasFDerivAt_pi'.1 hψ.hasFDerivAt f).fderiv]
  rfl

lemma pd_std_coord (a c : Fin 4) (x : Pt 4) : pd std a (fun y : Pt 4 => y c) x = if c = a then 1 else 0 := by
  have h : fderiv ℝ (fun y : Pt 4 => y c) x = ContinuousLinearMap.proj c :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c).hasFDerivAt.fderiv
  rw [pd, h]
  simp [std, Pi.single_apply]

/-- **Uniqueness.** Functions with `|Dw| ≤ C |w|` near `x₀` and `w(x₀) = 0` vanish near `x₀`. -/
theorem zero_of_deriv_le {ι : Type} [Fintype ι] {w : ι → Pt 4 → ℝ} {x₀ : Pt 4} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ᶠ x in 𝓝 x₀, ∀ i, DifferentiableAt ℝ (w i) x ∧ ∀ v, |fderiv ℝ (w i) x v| ≤ C * (∑ j, |w j x|) * ‖v‖)
    (h0 : ∀ i, w i x₀ = 0) : ∀ᶠ x in 𝓝 x₀, ∀ i, w i x = 0 := by
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hd
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set ρ : ℝ := min ρ₁ (2 * (n * C + 1))⁻¹ with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ (by positivity)
  have hsub : Metric.closedBall x₀ ρ ⊆ Metric.closedBall x₀ ρ₁ := Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hB := fun x (hx : x ∈ Metric.closedBall x₀ ρ) => hball (hsub hx)
  have hcont : ContinuousOn (fun x => ∑ j, |w j x|) (Metric.closedBall x₀ ρ) :=
    continuousOn_finsetSum _ fun j _ x hx => ((hB x hx j).1.continuousAt.continuousWithinAt).abs
  obtain ⟨x₁, hx₁, hmax⟩ := (isCompact_closedBall x₀ ρ).exists_isMaxOn ⟨x₀, Metric.mem_closedBall_self hρ0.le⟩ hcont
  set M := ∑ j, |w j x₁| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hMx : ∀ x ∈ Metric.closedBall x₀ ρ, ∑ j, |w j x| ≤ M := fun x hx => hmax hx
  have h1 : ∀ i, |w i x₁| ≤ C * M * ρ := fun i => by
    have h2 := (convex_closedBall x₀ ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := w i) (C := C * M)
      (fun x hx => (hB x hx i).1) (fun x hx => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        refine ((hB x hx i).2 v).trans ?_
        have := hMx x hx
        gcongr) (Metric.mem_closedBall_self hρ0.le) hx₁
    rw [h0 i, sub_zero, Real.norm_eq_abs] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← dist_eq_norm]; exact hx₁
  have h3 : M ≤ n * (C * M * ρ) := by
    calc M ≤ ∑ _ : ι, C * M * ρ := Finset.sum_le_sum fun i _ => h1 i
      _ = n * (C * M * ρ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h4 : n * C * ρ ≤ 1 / 2 := by
    have h5 : ρ ≤ (2 * (n * C + 1))⁻¹ := min_le_right _ _
    have h6 : 0 ≤ n * C := by positivity
    calc n * C * ρ ≤ n * C * (2 * (n * C + 1))⁻¹ := by gcongr
      _ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  have h5 : M ≤ 1 / 2 * M := by
    calc M ≤ n * (C * M * ρ) := h3
      _ = n * C * ρ * M := by ring
      _ ≤ 1 / 2 * M := by gcongr
  have h6 : M = 0 := by linarith
  filter_upwards [Metric.closedBall_mem_nhds x₀ hρ0] with x hx i
  have h7 := hMx x hx
  rw [h6] at h7
  have h8 := Finset.single_le_sum (f := fun j => |w j x|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  exact abs_eq_zero.1 (le_antisymm (h8.trans h7) (abs_nonneg _))

/-! ## The second derivatives of an isometry -/

/-- The trick of the Christoffel symbols: `H` symmetric in the first two indices is determined by
`H_{ca}·Q_b + H_{cb}·Q_a`. -/
lemma christoffel_trick (H : Fin 4 → Fin 4 → Vec4) (hH : ∀ c a, H c a = H a c) {Q : Mat4} (hQ : Q.det ≠ 0)
    {E : Fin 4 → Fin 4 → Fin 4 → ℝ} (h : ∀ c a b, (H c a ᵥ* Q) b + (H c b ᵥ* Q) a = E c a b) (c a n : Fin 4) :
    H c a n = ∑ b, (1 / 2 * (E c a b + E a c b - E b c a)) * Q⁻¹ b n := by
  have h1 : ∀ b, (H c a ᵥ* Q) b = 1 / 2 * (E c a b + E a c b - E b c a) := fun b => by
    have e1 := h c a b
    have e2 := h a c b
    have e3 := h b c a
    rw [hH a c] at e2
    rw [hH b c, hH b a] at e3
    linarith
  have h2 : (H c a ᵥ* Q) ᵥ* Q⁻¹ = H c a := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hQ), Matrix.vecMul_one]
  calc H c a n = ((H c a ᵥ* Q) ᵥ* Q⁻¹) n := by rw [h2]
    _ = ∑ b, (H c a ᵥ* Q) b * Q⁻¹ b n := rfl
    _ = _ := Finset.sum_congr rfl fun b _ => by rw [h1 b]

/-- `∂_c g_ab(x) - ∂_c (g_mn ∘ ψ) A^m_a A^n_b` as a function of `(x, ψ(x), A = Dψ(x))`. -/
def rE (g : Pt 4 → Mat4) (z : Pt 4 × Pt 4 × Mat4) (c a b : Fin 4) : ℝ :=
  pd std c (fun y => g y a b) z.1
    - ∑ k, ∑ l, (∑ f, pd std f (fun y => g y k l) z.2.1 * z.2.2 f c) * (z.2.2 k a * z.2.2 l b)

/-- `∂_c ∂_a ψ^n` as a function of `(x, ψ(x), Dψ(x))`. -/
def rF (g : Pt 4 → Mat4) (z : Pt 4 × Pt 4 × Mat4) (q : Fin 4 × Fin 4 × Fin 4) : ℝ :=
  ∑ b, (1 / 2 * (rE g z q.1 q.2.1 b + rE g z q.2.1 q.1 b - rE g z b q.1 q.2.1)) * (g z.2.1 * z.2.2)⁻¹ b q.2.2

/-- The derivative of `ψ` as a matrix. -/
def dM (ψ : Pt 4 → Pt 4) (x : Pt 4) : Mat4 := Matrix.of fun c a => pd std a (fun y => ψ y c) x

lemma rE_id (g : Pt 4 → Mat4) (x : Pt 4) (c a b : Fin 4) : rE g (x, x, 1) c a b = 0 := by
  simp [rE, Matrix.one_apply]

lemma rF_id (g : Pt 4 → Mat4) (x : Pt 4) : rF g (x, x, 1) = 0 := by
  funext q; simp [rF, rE_id]

lemma contDiffOn_pd_one {U : Set (Pt 4)} (hU : IsOpen U) {F : Pt 4 → ℝ} (hF : ContDiffOn ℝ 2 F U) (a : Fin 4) :
    ContDiffOn ℝ 1 (pd std a F) U := by
  have := contDiffOn_pd_nat std hU 1 (F := F) (by norm_num; exact hF) a
  exact_mod_cast this

/-- `rF` is `C¹`. -/
lemma rF_contDiff {U : Set (Pt 4)} (hU : IsOpen U) {g : Pt 4 → Mat4} (hg : ContDiffOn ℝ 2 g U) :
    ContDiffOn ℝ 1 (rF g) {z | z.1 ∈ U ∧ z.2.1 ∈ U ∧ (g z.2.1 * z.2.2).det ≠ 0} := by
  set N : Set (Pt 4 × Pt 4 × Mat4) := {z | z.1 ∈ U ∧ z.2.1 ∈ U ∧ (g z.2.1 * z.2.2).det ≠ 0}
  have p1 : ContDiffOn ℝ 1 (fun z : Pt 4 × Pt 4 × Mat4 => z.1) N := contDiff_fst.contDiffOn
  have p2 : ContDiffOn ℝ 1 (fun z : Pt 4 × Pt 4 × Mat4 => z.2.1) N := (contDiff_fst.comp contDiff_snd).contDiffOn
  have p3 : ContDiffOn ℝ 1 (fun z : Pt 4 × Pt 4 × Mat4 => z.2.2) N := (contDiff_snd.comp contDiff_snd).contDiffOn
  have hE : ∀ c a b, ContDiffOn ℝ 1 (fun z => rE g z c a b) N := fun c a b => by
    unfold rE
    refine ((contDiffOn_pd_one hU (contDiffOn_entry hg a b) c).comp p1 fun z hz => hz.1).sub ?_
    refine ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ => ContDiffOn.mul (ContDiffOn.sum fun f _ => ?_)
      ((contDiffOn_entry p3 k a).mul (contDiffOn_entry p3 l b))
    exact ((contDiffOn_pd_one hU (contDiffOn_entry hg k l) f).comp p2 fun z hz => hz.2.1).mul (contDiffOn_entry p3 f c)
  have hQ : ContDiffOn ℝ 1 (fun z : Pt 4 × Pt 4 × Mat4 => (g z.2.1 * z.2.2)⁻¹) N :=
    contDiffOn_inv (contDiffOn_matMul ((hg.of_le (by norm_num)).comp p2 fun z hz => hz.2.1) p3) fun z hz => hz.2.2
  refine contDiffOn_pi.2 fun q => ContDiffOn.sum fun b _ => ?_
  exact (contDiffOn_const.mul (((hE _ _ _).add (hE _ _ _)).sub (hE _ _ _))).mul (contDiffOn_entry hQ b q.2.2)

/-- **The second derivatives of an isometry are functions of the first ones.** -/
theorem hess_eq {U : Set (Pt 4)} (hU : IsOpen U) {g : Pt 4 → Mat4} (hg : ContDiffOn ℝ 2 g U)
    (hs : ∀ x ∈ U, (g x).IsSymm) {ψ : Pt 4 → Pt 4} (hψ : ContDiffOn ℝ 2 ψ U) {x : Pt 4} (hx : x ∈ U) (hψx : ψ x ∈ U)
    (hpull : ∀ᶠ y in 𝓝 x, ∀ a b, ∑ c, ∑ d, g (ψ y) c d * (dM ψ y c a * dM ψ y d b) = g y a b)
    (hQ : (g (ψ x) * dM ψ x).det ≠ 0) (c a n : Fin 4) :
    pd std c (fun y => dM ψ y n a) x = rF g (x, ψ x, dM ψ x) (c, a, n) := by
  have hN := hU.mem_nhds hx
  have hψ1 : DifferentiableAt ℝ ψ x := (hψ.contDiffAt hN).differentiableAt (by norm_num)
  have hψc : ∀ n, ContDiffOn ℝ 2 (fun y => ψ y n) U := fun n => contDiffOn_pi.1 hψ n
  have hdM : ∀ n a, DifferentiableAt ℝ (fun y => dM ψ y n a) x := fun n a =>
    ((contDiffOn_pd_one hU (hψc n) a).contDiffAt hN).differentiableAt (by norm_num)
  have hgd : ∀ k l, DifferentiableAt ℝ (fun y => g y k l) (ψ x) := fun k l =>
    ((contDiffOn_entry hg k l).contDiffAt (hU.mem_nhds hψx)).differentiableAt (by norm_num)
  have hgψ : ∀ k l, DifferentiableAt ℝ (fun y => g (ψ y) k l) x := fun k l =>
    (hgd k l).comp x hψ1
  let H : Fin 4 → Fin 4 → Vec4 := fun c a n => pd std c (fun y => dM ψ y n a) x
  have hH : ∀ c a, H c a = H a c := fun c a => by
    funext n
    exact pd_comm std ((hψc n).contDiffAt hN)
  refine christoffel_trick H hH hQ (E := rE g (x, ψ x, dM ψ x)) (fun c a b => ?_) c a n
  -- the derivative of the identity `ψ^* g = g`
  have h1 : pd std c (fun y => ∑ k, ∑ l, g (ψ y) k l * (dM ψ y k a * dM ψ y l b)) x
      = pd std c (fun y => g y a b) x := pd_congr std (by filter_upwards [hpull] with y hy using hy a b)
  have h2 : pd std c (fun y => ∑ k, ∑ l, g (ψ y) k l * (dM ψ y k a * dM ψ y l b)) x
      = ∑ k, ∑ l, ((∑ f, pd std f (fun y => g y k l) (ψ x) * dM ψ x f c) * (dM ψ x k a * dM ψ x l b)
        + g (ψ x) k l * (H c a k * dM ψ x l b + dM ψ x k a * H c b l)) := by
    have hT : ∀ k l, DifferentiableAt ℝ (fun y => g (ψ y) k l * (dM ψ y k a * dM ψ y l b)) x := fun k l =>
      (hgψ k l).mul ((hdM k a).mul (hdM l b))
    rw [pd_sum std _ (F := fun k y => ∑ l, g (ψ y) k l * (dM ψ y k a * dM ψ y l b)) fun k _ =>
      DifferentiableAt.fun_sum fun l _ => hT k l]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pd_sum std _ (F := fun l y => g (ψ y) k l * (dM ψ y k a * dM ψ y l b)) fun l _ => hT k l]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pd_mul std (G := fun y => dM ψ y k a * dM ψ y l b) (hgψ k l) ((hdM k a).mul (hdM l b)), pd_mul std (hdM k a) (hdM l b),
      pd_comp_std (F := fun y => g y k l) (hgd k l) hψ1]
    rfl
  have h3 : (H c a ᵥ* (g (ψ x) * dM ψ x)) b = ∑ k, ∑ l, g (ψ x) k l * (H c a k * dM ψ x l b) := by
    simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h4 : (H c b ᵥ* (g (ψ x) * dM ψ x)) a = ∑ k, ∑ l, g (ψ x) k l * (dM ψ x k a * H c b l) := by
    simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      rw [(hs _ hψx).apply k l]; ring
  rw [h2] at h1
  simp only [Finset.sum_add_distrib, mul_add] at h1
  rw [h3, h4, rE]
  linarith

/-! ## Rigidity -/

/-- A `C²` map with `ψ^* g = g`, `ψ(x₀) = x₀`, `Dψ(x₀) = 1` is the identity near `x₀`. -/
theorem rigid_local {U : Set (Pt 4)} (hU : IsOpen U) {g : Pt 4 → Mat4} (hg : ContDiffOn ℝ 2 g U)
    (hs : ∀ x ∈ U, (g x).IsSymm) (hdet : ∀ x ∈ U, (g x).det ≠ 0) {ψ : Pt 4 → Pt 4} (hψ : ContDiffOn ℝ 2 ψ U)
    (hpull : ∀ x ∈ U, ψ x ∈ U → ∀ a b, ∑ c, ∑ d, g (ψ x) c d * (dM ψ x c a * dM ψ x d b) = g x a b)
    {x₀ : Pt 4} (hx₀ : x₀ ∈ U) (h0 : ψ x₀ = x₀) (h1 : dM ψ x₀ = 1) : ∀ᶠ x in 𝓝 x₀, ψ x = x := by
  have hN := hU.mem_nhds hx₀
  have hψc : ∀ n, ContDiffOn ℝ 2 (fun y => ψ y n) U := fun n => contDiffOn_pi.1 hψ n
  have hdMc : ContinuousAt (dM ψ) x₀ := tendsto_mat.2 fun n a =>
    ((contDiffOn_pd_one hU (hψc n) a).continuousOn.continuousAt hN).tendsto
  have hψcont : ContinuousAt ψ x₀ := hψ.continuousOn.continuousAt hN
  -- `rF` is Lipschitz near `(x₀, x₀, 1)`
  set N : Set (Pt 4 × Pt 4 × Mat4) := {z | z.1 ∈ U ∧ z.2.1 ∈ U ∧ (g z.2.1 * z.2.2).det ≠ 0} with hNdef
  have hz₀ : N ∈ 𝓝 ((x₀, x₀, 1) : Pt 4 × Pt 4 × Mat4) := by
    have t1 : Tendsto (fun z : Pt 4 × Pt 4 × Mat4 => z.1) (𝓝 (x₀, x₀, 1)) (𝓝 x₀) := continuous_fst.tendsto (x₀, x₀, 1)
    have t2 : Tendsto (fun z : Pt 4 × Pt 4 × Mat4 => z.2.1) (𝓝 (x₀, x₀, 1)) (𝓝 x₀) :=
      (continuous_fst.comp continuous_snd).tendsto (x₀, x₀, 1)
    have t3 : Tendsto (fun z : Pt 4 × Pt 4 × Mat4 => z.2.2) (𝓝 (x₀, x₀, 1)) (𝓝 1) :=
      (continuous_snd.comp continuous_snd).tendsto (x₀, x₀, 1)
    have t4 : Tendsto (fun z : Pt 4 × Pt 4 × Mat4 => g z.2.1 * z.2.2) (𝓝 (x₀, x₀, 1)) (𝓝 (g x₀)) := by
      have t5 := (hg.continuousOn.continuousAt hN).tendsto.comp t2
      have := tendsto_mat.2 fun a b => tendsto_finsetSum Finset.univ fun c _ =>
        (tendsto_mat.1 t5 a c).mul (tendsto_mat.1 t3 c b)
      have h2 : g x₀ = Matrix.of fun a b => ∑ c, g x₀ a c * (1 : Mat4) c b := by
        ext a b; rw [Matrix.of_apply, ← Matrix.mul_apply, Matrix.mul_one]
      rw [h2]
      exact this
    filter_upwards [t1.eventually hN, t2.eventually hN,
      (tendsto_det t4).eventually (isOpen_ne.mem_nhds (hdet x₀ hx₀))] with z a b c using ⟨a, b, c⟩
  obtain ⟨C, t, ht, hLip⟩ := ((rF_contDiff hU hg).contDiffAt hz₀).exists_lipschitzOnWith
  -- the functions `ψ - id`, `Dψ - 1`
  let w : Fin 4 ⊕ Fin 4 × Fin 4 → Pt 4 → ℝ := Sum.elim (fun n x => ψ x n - x n) (fun q x => dM ψ x q.1 q.2 - (1 : Mat4) q.1 q.2)
  have hZ : Tendsto (fun x => ((x, ψ x, dM ψ x) : Pt 4 × Pt 4 × Mat4)) (𝓝 x₀) (𝓝 (x₀, x₀, 1)) := by
    have := tendsto_id.prodMk_nhds (hψcont.tendsto.prodMk_nhds hdMc.tendsto)
    rwa [h0, h1] at this
  have hZ1 : Tendsto (fun x => ((x, x, 1) : Pt 4 × Pt 4 × Mat4)) (𝓝 x₀) (𝓝 (x₀, x₀, 1)) :=
    tendsto_id.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have hψU : ∀ᶠ x in 𝓝 x₀, ψ x ∈ U := hψcont.tendsto.eventually (by rw [h0]; exact hN)
  have key : ∀ᶠ x in 𝓝 x₀, ∀ i, w i x = 0 := by
    refine zero_of_deriv_le (C := 4 * (1 + C)) (by positivity) ?_ ?_
    · filter_upwards [hN, hψU, hψU.eventually_nhds, hZ.eventually ht, hZ1.eventually ht, hZ.eventually hz₀]
        with x hxU hψx hψx' hz hz1 hzN
      have hNx := hU.mem_nhds hxU
      have hψd : ∀ n, DifferentiableAt ℝ (fun y => ψ y n) x := fun n =>
        ((hψc n).contDiffAt hNx).differentiableAt (by norm_num)
      have hdM : ∀ n a, DifferentiableAt ℝ (fun y => dM ψ y n a) x := fun n a =>
        ((contDiffOn_pd_one hU (hψc n) a).contDiffAt hNx).differentiableAt (by norm_num)
      have hproj : ∀ n, DifferentiableAt ℝ (fun y : Pt 4 => y n) x := fun n => differentiableAt_apply n x
      set s := ∑ j, |w j x| with hsdef
      have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => abs_nonneg _
      have hws : ∀ j, |w j x| ≤ s := fun j =>
        Finset.single_le_sum (f := fun j => |w j x|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
      -- the bound for the second derivatives
      have hF : ∀ q, |rF g (x, ψ x, dM ψ x) q| ≤ C * s := fun q => by
        have k1 := hLip.dist_le_mul _ hz _ hz1
        rw [rF_id, dist_zero_right] at k1
        have k2 : dist ((x, ψ x, dM ψ x) : Pt 4 × Pt 4 × Mat4) (x, x, 1) ≤ s := by
          rw [Prod.dist_eq, Prod.dist_eq]
          refine max_le (by simpa using hs0) (max_le ?_ ?_)
          · exact (dist_pi_le_iff hs0).2 fun n => by rw [Real.dist_eq]; exact hws (Sum.inl n)
          · rw [dist_eq_norm]
            exact (Matrix.norm_le_iff hs0).2 fun n a => by rw [Real.norm_eq_abs]; exact hws (Sum.inr (n, a))
        calc |rF g (x, ψ x, dM ψ x) q| ≤ ‖rF g (x, ψ x, dM ψ x)‖ := norm_le_pi_norm (rF g (x, ψ x, dM ψ x)) q
          _ ≤ C * dist ((x, ψ x, dM ψ x) : Pt 4 × Pt 4 × Mat4) (x, x, 1) := k1
          _ ≤ C * s := by gcongr
      have hbound : ∀ (f : Pt 4 → ℝ), (∀ e, |pd std e f x| ≤ (1 + C) * s) →
          ∀ v, |fderiv ℝ f x v| ≤ 4 * (1 + C) * s * ‖v‖ := fun f hf v => by
        rw [fderiv_eq_sum]
        calc |∑ a, v a * pd std a f x| ≤ ∑ a, |v a * pd std a f x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin 4, ‖v‖ * ((1 + C) * s) := Finset.sum_le_sum fun a _ => by
              rw [abs_mul]
              exact mul_le_mul (norm_le_pi_norm v a) (hf a) (abs_nonneg _) (norm_nonneg _)
          _ = 4 * (1 + C) * s * ‖v‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      have hC0 : (0:ℝ) ≤ C := C.2
      rintro (n | ⟨n, a⟩)
      · refine ⟨(hψd n).sub (hproj n), hbound _ fun e => ?_⟩
        have k1 : pd std e (w (Sum.inl n)) x = w (Sum.inr (n, e)) x := by
          show pd std e (fun y => ψ y n - y n) x = dM ψ x n e - (1 : Mat4) n e
          rw [pd_sub std (hψd n) (hproj n), pd_std_coord]
          rfl
        rw [k1]
        refine (hws _).trans ?_
        nlinarith
      · refine ⟨(hdM n a).sub_const _, hbound _ fun e => ?_⟩
        have k1 : pd std e (w (Sum.inr (n, a))) x = rF g (x, ψ x, dM ψ x) (e, a, n) := by
          rw [← hess_eq hU hg hs hψ hxU hψx (by
            filter_upwards [hNx, hψx'] with y hy hy' using hpull y hy hy') hzN.2.2 e a n]
          show pd std e (fun y => dM ψ y n a - (1 : Mat4) n a) x = _
          rw [pd_sub std (hdM n a) (differentiableAt_const _), pd_const, sub_zero]
        rw [k1]
        refine (hF _).trans ?_
        nlinarith
    · rintro (n | ⟨n, a⟩)
      · show ψ x₀ n - x₀ n = 0
        rw [h0, sub_self]
      · show dM ψ x₀ n a - (1 : Mat4) n a = 0
        rw [h1, sub_self]
  filter_upwards [key] with x hx
  funext n
  have := hx (Sum.inl n)
  exact sub_eq_zero.1 this

/-- **Rigidity.** Let `O ⊆ ℝ⁴` be open and connected, `g` a symmetric nondegenerate `C²` metric on `O`, and `ψ` a `C²`
map on `O` with `ψ^* g = g` at the points `x ∈ O` with `ψ(x) ∈ O`. If `ψ` is the identity on a nonempty open subset of
`O`, it is the identity on `O`. -/
theorem rigid {O : Set (Pt 4)} (hO : IsOpen O) (hc : IsPreconnected O) {g : Pt 4 → Mat4} (hg : ContDiffOn ℝ 2 g O)
    (hs : ∀ x ∈ O, (g x).IsSymm) (hdet : ∀ x ∈ O, (g x).det ≠ 0) {ψ : Pt 4 → Pt 4} (hψ : ContDiffOn ℝ 2 ψ O)
    (hpull : ∀ x ∈ O, ψ x ∈ O → ∀ a b, ∑ c, ∑ d, g (ψ x) c d * (dM ψ x c a * dM ψ x d b) = g x a b)
    {Z : Set (Pt 4)} (hZ : IsOpen Z) (hZO : (Z ∩ O).Nonempty) (hid : ∀ x ∈ Z ∩ O, ψ x = x) : ∀ x ∈ O, ψ x = x := by
  set A : Set (Pt 4) := {x | ∀ᶠ y in 𝓝 x, ψ y = y} with hA
  have hAo : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hsub : O ⊆ A := by
    refine hc.subset_of_closure_inter_subset hAo ?_ ?_
    · obtain ⟨x, hx⟩ := hZO
      refine ⟨x, hx.2, ?_⟩
      filter_upwards [(hZ.inter hO).mem_nhds hx] with y hy using hid y hy
    · rintro x ⟨hxA, hxO⟩
      have hN := hO.mem_nhds hxO
      have hne : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxA
      have h0 : ψ x = x := by
        have t1 := ((hψ.continuousOn.continuousAt hN).tendsto).mono_left (nhdsWithin_le_nhds (s := A))
        refine tendsto_nhds_unique (t1.congr' ?_) (tendsto_id.mono_left nhdsWithin_le_nhds)
        filter_upwards [self_mem_nhdsWithin] with y hy using Eventually.self_of_nhds (p := fun y => ψ y = y) hy
      have h1 : dM ψ x = 1 := by
        ext n a
        have t1 := (((contDiffOn_pd_one hO (contDiffOn_pi.1 hψ n) a).continuousOn.continuousAt hN).tendsto).mono_left
          (nhdsWithin_le_nhds (s := A))
        refine tendsto_nhds_unique (t1.congr' ?_) (tendsto_const_nhds (x := (1 : Mat4) n a))
        filter_upwards [self_mem_nhdsWithin] with y hy
        have h2 : pd std a (fun z => ψ z n) y = pd std a (fun z : Pt 4 => z n) y :=
          pd_congr std (Eventually.mono hy fun z hz => congrFun hz n)
        rw [h2, pd_std_coord]
        rfl
      exact rigid_local hO hg hs hdet hψ hpull hxO h0 h1
  exact fun x hx => Eventually.self_of_nhds (p := fun y => ψ y = y) (hsub hx)

/-! ## A connected set minus a ball -/

/-- The shell `s < |x - x₀| < r` in `ℝ⁴` is connected. -/
lemma isPreconnected_shell (x₀ : Pt 4) {s r : ℝ} (hs : 0 ≤ s) :
    IsPreconnected (Metric.ball x₀ r \ Metric.closedBall x₀ s) := by
  have hrank : 1 < Module.rank ℝ (Pt 4) := by
    rw [rank_fin_fun]; exact_mod_cast (by norm_num : (1:ℕ) < 4)
  have h1 : IsPreconnected ((Set.Ioo s r) ×ˢ (Metric.sphere (0 : Pt 4) 1)) :=
    isPreconnected_Ioo.prod (isPreconnected_sphere hrank 0 1)
  have h2 := h1.image (fun q : ℝ × Pt 4 => x₀ + q.1 • q.2) (by fun_prop)
  convert h2 using 1
  ext x
  simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, not_le, Set.mem_image, Set.mem_prod, Set.mem_Ioo,
    mem_sphere_zero_iff_norm, Prod.exists, dist_eq_norm]
  constructor
  · rintro ⟨a, b⟩
    have hpos : 0 < ‖x - x₀‖ := hs.trans_lt b
    refine ⟨‖x - x₀‖, ‖x - x₀‖⁻¹ • (x - x₀), ⟨⟨b, a⟩, ?_⟩, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]; abel
  · rintro ⟨q, y, ⟨⟨a, b⟩, c⟩, rfl⟩
    have hq : 0 < q := hs.trans_lt a
    rw [add_sub_cancel_left, norm_smul, c, mul_one, Real.norm_eq_abs, abs_of_pos hq]
    exact ⟨b, a⟩

/-- A connected open set in `ℝ⁴` minus a closed ball is connected, if a larger ball lies in the set. -/
lemma isPreconnected_diff_closedBall {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) {x₀ : Pt 4} {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s < r) (hB : Metric.ball x₀ r ⊆ Ω) : IsPreconnected (Ω \ Metric.closedBall x₀ s) := by
  have hO : IsOpen (Ω \ Metric.closedBall x₀ s) := hΩ.sdiff Metric.isClosed_closedBall
  have hshell : Metric.ball x₀ r \ Metric.closedBall x₀ s ⊆ Ω \ Metric.closedBall x₀ s := Set.sdiff_subset_sdiff_left hB
  -- if the shell lies in one part, the other part is empty
  have key : ∀ u v : Set (Pt 4), IsOpen u → IsOpen v → Ω \ Metric.closedBall x₀ s ⊆ u ∪ v →
      (Ω \ Metric.closedBall x₀ s) ∩ (u ∩ v) = ∅ → Metric.ball x₀ r \ Metric.closedBall x₀ s ⊆ u →
      Ω \ Metric.closedBall x₀ s ⊆ u := by
    intro u v hu hv huv hdis hsh
    have h1 : Ω ⊆ (u ∩ (Ω \ Metric.closedBall x₀ s) ∪ Metric.ball x₀ r) ∪ (v ∩ (Ω \ Metric.closedBall x₀ s)) := by
      intro x hx
      by_cases hxs : x ∈ Metric.closedBall x₀ s
      · exact Or.inl (Or.inr (Metric.closedBall_subset_ball hsr hxs))
      · rcases huv ⟨hx, hxs⟩ with h | h
        · exact Or.inl (Or.inl ⟨h, hx, hxs⟩)
        · exact Or.inr ⟨h, hx, hxs⟩
    have h2 : Ω ∩ ((u ∩ (Ω \ Metric.closedBall x₀ s) ∪ Metric.ball x₀ r) ∩ (v ∩ (Ω \ Metric.closedBall x₀ s))) = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro x ⟨-, h | h, h', h''⟩
      · exact (Set.eq_empty_iff_forall_notMem.1 hdis x) ⟨h'', h.1, h'⟩
      · exact (Set.eq_empty_iff_forall_notMem.1 hdis x) ⟨h'', hsh ⟨h, h''.2⟩, h'⟩
    have h3 := isPreconnected_iff_subset_of_disjoint.1 hc _ _ ((hu.inter hO).union Metric.isOpen_ball) (hv.inter hO) h1 h2
    have hx₀ : x₀ ∈ Metric.closedBall x₀ s := Metric.mem_closedBall_self hs
    rcases h3 with h3 | h3
    · intro x hx
      rcases h3 hx.1 with h | h
      · exact h.1
      · exact hsh ⟨h, hx.2⟩
    · exact absurd hx₀ (h3 (hB (Metric.mem_ball_self (hs.trans_lt hsr)))).2.2
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hdis => ?_
  have h4 := isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_shell x₀ (r := r) hs) u v hu hv
    (hshell.trans huv) (Set.eq_empty_of_forall_notMem fun x hx =>
      (Set.eq_empty_iff_forall_notMem.1 hdis x) ⟨hshell hx.1, hx.2⟩)
  rcases h4 with h4 | h4
  · exact Or.inl (key u v hu hv huv hdis h4)
  · exact Or.inr (key v u hv hu (by rwa [Set.union_comm]) (by rwa [Set.inter_comm v u]) h4)

end Loc
end Flexibility
