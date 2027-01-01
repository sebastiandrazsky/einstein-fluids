import Flex.IsomCov
import Flex.BoundaryGlue

/-!
# Isometries of `C^{1,1}` metrics are determined at one point

`rigid_c11`: let `O ⊆ ℝ⁴` be open and connected, `g` a metric on `O` with locally Lipschitz first derivatives and `ψ` a `C²` map with
`ψ^* g = g`. If `ψ(x₀) = x₀` and `Dψ(x₀) = 1` at one point `x₀ ∈ O`, then `ψ` is the identity on `O`. `LocalRigid.lean` has this for `C²`
metrics and an open set of fixed points. A metric with a shock is only `C^{1,1}`.

Proof. By `C2Iso.dQ`, `∂_c Q = Q Γ_c(x) - ∑_e Q_{ec} Γ_e(ψ(x)) Q`. The right side vanishes for `ψ(x) = x`, `Q = 1`, and `Γ` is locally
Lipschitz. So `w = (ψ - id, Q - 1)` satisfies `|Dw| ≤ C |w|` near a point where `w = 0`, and `w = 0` near it (`Loc.zero_of_deriv_le`).
-/

open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Isom
open Loc Bianchi

/-! ## Functions that are Lipschitz near a point -/

/-- `f` is bounded and Lipschitz near `x₀`. -/
def Lp (f : Pt 4 → ℝ) (x₀ : Pt 4) : Prop := ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p in 𝓝 (x₀, x₀),
  |f p.1 - f p.2| ≤ K * ‖p.1 - p.2‖ ∧ |f p.1| ≤ K ∧ |f p.2| ≤ K

section Lp
variable {f f' : Pt 4 → ℝ} {x₀ : Pt 4}

lemma Lp.sub (h : Lp f x₀) (h' : Lp f' x₀) : Lp (fun x => f x - f' x) x₀ := by
  obtain ⟨K, hK, h⟩ := h
  obtain ⟨K', hK', h'⟩ := h'
  refine ⟨K + K', by positivity, ?_⟩
  filter_upwards [h, h'] with p ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  rw [abs_le] at a1 a2 a3 b1 b2 b3
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith [a1.1, a1.2, b1.1, b1.2, a2.1, a2.2, b2.1, b2.2, a3.1, a3.2, b3.1, b3.2]

lemma Lp.add (h : Lp f x₀) (h' : Lp f' x₀) : Lp (fun x => f x + f' x) x₀ := by
  obtain ⟨K, hK, h⟩ := h
  obtain ⟨K', hK', h'⟩ := h'
  refine ⟨K + K', by positivity, ?_⟩
  filter_upwards [h, h'] with p ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  rw [abs_le] at a1 a2 a3 b1 b2 b3
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith [a1.1, a1.2, b1.1, b1.2, a2.1, a2.2, b2.1, b2.2, a3.1, a3.2, b3.1, b3.2]

lemma Lp.mul (h : Lp f x₀) (h' : Lp f' x₀) : Lp (fun x => f x * f' x) x₀ := by
  obtain ⟨K, hK, h⟩ := h
  obtain ⟨K', hK', h'⟩ := h'
  refine ⟨2 * K * K' + K * K', by positivity, ?_⟩
  filter_upwards [h, h'] with p ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  have hKK : 0 ≤ K * K' := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have e : f p.1 * f' p.1 - f p.2 * f' p.2 = (f p.1 - f p.2) * f' p.1 + f p.2 * (f' p.1 - f' p.2) := by ring
    have h1 : |(f p.1 - f p.2) * f' p.1| ≤ K * ‖p.1 - p.2‖ * K' := by
      rw [abs_mul]; exact mul_le_mul a1 b2 (abs_nonneg _) (by positivity)
    have h2 : |f p.2 * (f' p.1 - f' p.2)| ≤ K * (K' * ‖p.1 - p.2‖) := by
      rw [abs_mul]; exact mul_le_mul a3 b1 (abs_nonneg _) hK
    rw [e]
    have h3 := mul_nonneg hKK (norm_nonneg (p.1 - p.2))
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    nlinarith
  · rw [abs_mul]; exact (mul_le_mul a2 b2 (abs_nonneg _) hK).trans (by nlinarith)
  · rw [abs_mul]; exact (mul_le_mul a3 b3 (abs_nonneg _) hK).trans (by nlinarith)

lemma Lp.const (c : ℝ) : Lp (fun _ => c) x₀ :=
  ⟨|c|, abs_nonneg c, Eventually.of_forall fun p => ⟨by simp; positivity, le_rfl, le_rfl⟩⟩

lemma Lp.sum {ι : Type*} (s : Finset ι) {F : ι → Pt 4 → ℝ} (h : ∀ i, Lp (F i) x₀) : Lp (fun x => ∑ i ∈ s, F i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.const (x₀ := x₀) 0
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

/-- A function that is Lipschitz on a neighbourhood of `x₀`. -/
lemma Lp.of_lip {K : NNReal} {t : Set (Pt 4)} (ht : t ∈ 𝓝 x₀) (h : LipschitzOnWith K f t) : Lp f x₀ := by
  have hc : ContinuousAt f x₀ := h.continuousOn.continuousAt ht
  have h1 : ∀ᶠ x in 𝓝 x₀, |f x| < |f x₀| + 1 := hc.abs.eventually (gt_mem_nhds (by linarith))
  refine ⟨K + (|f x₀| + 1), by positivity, ?_⟩
  rw [nhds_prod_eq]
  filter_upwards [(Filter.eventually_of_mem ht fun _ h => h).prod_mk (Filter.eventually_of_mem ht fun _ h => h),
    h1.prod_mk h1] with p ⟨a, b⟩ ⟨c, d⟩
  have h2 := h.dist_le_mul p.1 a p.2 b
  rw [Real.dist_eq, dist_eq_norm] at h2
  have hK : (0:ℝ) ≤ K := K.2
  have := abs_nonneg (f x₀)
  exact ⟨h2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)), by linarith, by linarith⟩

lemma Lp.of_contDiffAt (h : ContDiffAt ℝ 1 f x₀) : Lp f x₀ := by
  obtain ⟨K, t, ht, h1⟩ := h.exists_lipschitzOnWith
  exact Lp.of_lip ht h1

/-- One constant for finitely many functions. -/
lemma Lp.unif {ι : Type*} [Fintype ι] {F : ι → Pt 4 → ℝ} (h : ∀ i, Lp (F i) x₀) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p in 𝓝 (x₀, x₀), ∀ i,
    |F i p.1 - F i p.2| ≤ K * ‖p.1 - p.2‖ ∧ |F i p.1| ≤ K ∧ |F i p.2| ≤ K := by
  choose K hK h using h
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ => hK i, ?_⟩
  filter_upwards [eventually_all.2 h] with p hp i
  have h1 : K i ≤ ∑ i, K i := Finset.single_le_sum (f := K) (fun i _ => hK i) (Finset.mem_univ i)
  obtain ⟨a, b, c⟩ := hp i
  exact ⟨a.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)), b.trans h1, c.trans h1⟩

end Lp

/-- **The Christoffel symbols of a `C^{1,1}` metric are locally Lipschitz.** -/
lemma gam_lp {O : Set (Pt 4)} (hO : IsOpen O) {g : Pt 4 → Mat4} (hg : ∀ a b, C11On (fun x => g x a b) O)
    (hd : ∀ x ∈ O, (g x).det ≠ 0) {x₀ : Pt 4} (hx₀ : x₀ ∈ O) (e a b : Fin 4) : Lp (fun x => Gam std g e x a b) x₀ := by
  have hN := hO.mem_nhds hx₀
  have h1 : ContDiffOn ℝ 1 g O := contDiffOn_mat.2 fun a b => (hg a b).contDiffOn hO
  have h2 : ∀ a b, Lp (fun x => (g x)⁻¹ a b) x₀ := fun a b =>
    Lp.of_contDiffAt ((contDiffOn_entry (contDiffOn_inv h1 hd) a b).contDiffAt hN)
  have h3 : ∀ c a b, Lp (fun x => pd std c (fun y => g y a b) x) x₀ := fun c a b => by
    obtain ⟨K, t, ht, h4⟩ := (hg a b).lip hx₀
    rw [hO.nhdsWithin_eq hx₀] at ht
    have h5 := (ContinuousLinearMap.apply ℝ ℝ (std c)).lipschitzWith.comp_lipschitzOnWith h4
    exact Lp.of_lip ht h5
  show Lp (fun x => christoffel std g x a e b) x₀
  unfold christoffel
  exact (Lp.const _).mul (Lp.sum _ fun d => (h2 a d).mul (((h3 _ _ _).add (h3 _ _ _)).sub (h3 _ _ _)))

/-! ## The estimate -/

lemma mul_le4 {A B : Mat4} {m n : ℝ} (hA : ∀ a b, |A a b| ≤ m) (hB : ∀ a b, |B a b| ≤ n) (a b : Fin 4) :
    |(A * B) a b| ≤ 4 * (m * n) := by
  have hm : 0 ≤ m := (abs_nonneg _).trans (hA a b)
  rw [Matrix.mul_apply]
  calc |∑ c, A a c * B c b| ≤ ∑ c, |A a c * B c b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 4, m * n := Finset.sum_le_sum fun c _ => by
        rw [abs_mul]; exact mul_le_mul (hA a c) (hB c b) (abs_nonneg _) hm
    _ = 4 * (m * n) := by simp

/-- The right side of `∂_c Q = Q Γ_c(x) - ∑_e Q_{ec} Γ_e(y) Q` is small if `Q` is near `1` and `y` near `x`. -/
lemma rhs_le {Q : Mat4} {S T : Fin 4 → Mat4} {K s : ℝ} (hs : 0 ≤ s) (hS : ∀ e a b, |S e a b| ≤ K)
    (hT : ∀ e a b, |T e a b| ≤ K) (hST : ∀ e a b, |S e a b - T e a b| ≤ K * s) (hQ : ∀ a b, |Q a b| ≤ 2)
    (hP : ∀ a b, |Q a b - (1 : Mat4) a b| ≤ s) (c a b : Fin 4) :
    |(Q * S c - (∑ e, Q e c • T e) * Q) a b| ≤ 41 * K * s := by
  set P : Mat4 := Q - 1 with hPd
  set N : Mat4 := ∑ e, P e c • T e with hN
  have hP' : ∀ a b, |P a b| ≤ s := hP
  have e1 : ∑ e, Q e c • T e = T c + N := by
    have : ∀ e, Q e c • T e = (1 : Mat4) e c • T e + P e c • T e := fun e => by
      rw [← add_smul, hPd, Matrix.sub_apply]; congr 1; ring
    simp only [this, Finset.sum_add_distrib, hN]
    congr 1
    simp [Matrix.one_apply]
  have hNle : ∀ a b, |N a b| ≤ 4 * (s * K) := fun a b => by
    rw [hN, Matrix.sum_apply]
    calc |∑ e, (P e c • T e) a b| ≤ ∑ e, |(P e c • T e) a b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 4, s * K := Finset.sum_le_sum fun e _ => by
          rw [Matrix.smul_apply, smul_eq_mul, abs_mul]; exact mul_le_mul (hP' e c) (hT e a b) (abs_nonneg _) hs
      _ = 4 * (s * K) := by simp
  have e2 : Q * S c - (∑ e, Q e c • T e) * Q = (S c - T c) + P * S c - T c * P - N * Q := by
    rw [e1, hPd]; noncomm_ring
  have b1 := hST c a b
  have b2 := mul_le4 hP' (hS c) a b
  have b3 := mul_le4 (hT c) hP' a b
  have b4 := mul_le4 hNle hQ a b
  rw [e2]
  simp only [Matrix.sub_apply, Matrix.add_apply]
  rw [abs_le] at b1 b2 b3 b4 ⊢
  constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

/-! ## Rigidity -/

/-- A `C²` map with `ψ^* g = g`, `ψ(x₀) = x₀`, `Dψ(x₀) = 1` is the identity near `x₀`; `g ∈ C^{1,1}`. -/
theorem rigid_local_c11 {O : Set (Pt 4)} (hO : IsOpen O) {g : Pt 4 → Mat4} (hg : ∀ a b, C11On (fun x => g x a b) O)
    (hs : ∀ x ∈ O, (g x).IsSymm) (hdet : ∀ x ∈ O, (g x).det ≠ 0) {ψ : Pt 4 → Pt 4} (hψ : ContDiffOn ℝ 2 ψ O)
    (hpull : ∀ x ∈ O, ψ x ∈ O → g x = (dM ψ x)ᵀ * g (ψ x) * dM ψ x)
    {x₀ : Pt 4} (hx₀ : x₀ ∈ O) (h0 : ψ x₀ = x₀) (h1 : dM ψ x₀ = 1) : ∀ᶠ x in 𝓝 x₀, ψ x = x := by
  have hN := hO.mem_nhds hx₀
  set A : Set (Pt 4) := O ∩ ψ ⁻¹' O with hA
  have hAo : IsOpen A := hψ.continuousOn.isOpen_inter_preimage hO hO
  have hI : C2Iso A O ψ g g := ⟨hAo, hO, hψ.mono Set.inter_subset_left, fun x hx => hx.2, fun x hx => hpull x hx.1 hx.2,
    fun x hx => ⟨hs x hx.1, hdet x hx.1⟩, fun x hx => ⟨hs x hx, hdet x hx⟩, fun a b => (hg a b).diff⟩
  have hx₀A : x₀ ∈ A := ⟨hx₀, by show ψ x₀ ∈ O; rw [h0]; exact hx₀⟩
  have hψcont : ContinuousAt ψ x₀ := hψ.continuousOn.continuousAt hN
  have hQc : ∀ n a, ContinuousAt (fun x => dM ψ x n a) x₀ := fun n a =>
    (contDiffOn_pd_one hO (contDiffOn_pi.1 hψ n) a).continuousOn.continuousAt hN
  -- the constant
  obtain ⟨K, hK, hKe⟩ := Lp.unif (F := fun (i : Fin 4 × Fin 4 × Fin 4) x => Gam std g i.1 x i.2.1 i.2.2)
    fun i => gam_lp hO hg hdet hx₀ i.1 i.2.1 i.2.2
  have hZ : Tendsto (fun x => (x, ψ x)) (𝓝 x₀) (𝓝 (x₀, x₀)) := by
    have := tendsto_id.prodMk_nhds hψcont.tendsto
    rwa [h0] at this
  have hQ2 : ∀ᶠ x in 𝓝 x₀, ∀ n a, |dM ψ x n a| ≤ 2 := by
    refine eventually_all.2 fun n => eventually_all.2 fun a => ?_
    have h2 : |dM ψ x₀ n a| < 2 := by rw [h1, Matrix.one_apply]; split <;> simp
    exact ((hQc n a).abs.eventually (gt_mem_nhds h2)).mono fun x hx => hx.le
  -- the functions `ψ - id`, `Dψ - 1`
  let w : Fin 4 ⊕ Fin 4 × Fin 4 → Pt 4 → ℝ := Sum.elim (fun n x => ψ x n - x n) (fun q x => dM ψ x q.1 q.2 - (1 : Mat4) q.1 q.2)
  have key : ∀ᶠ x in 𝓝 x₀, ∀ i, w i x = 0 := by
    refine zero_of_deriv_le (C := 4 * (1 + 41 * K)) (by positivity) ?_ ?_
    · filter_upwards [hAo.mem_nhds hx₀A, hZ.eventually hKe, hQ2] with x hxA hGx hQx
      have hψd : ∀ n, DifferentiableAt ℝ (fun y => ψ y n) x := differentiableAt_pi.1 (hI.diff hxA)
      have hdM := hI.dM_DM hxA
      have hproj : ∀ n, DifferentiableAt ℝ (fun y : Pt 4 => y n) x := fun n => differentiableAt_apply n x
      set s := ∑ j, |w j x| with hsdef
      have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => abs_nonneg _
      have hws : ∀ j, |w j x| ≤ s := fun j =>
        Finset.single_le_sum (f := fun j => |w j x|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
      have hxψ : ‖x - ψ x‖ ≤ s := by
        rw [norm_sub_rev]
        exact (pi_norm_le_iff_of_nonneg hs0).2 fun n => hws (Sum.inl n)
      -- the bound for the second derivatives
      have hF : ∀ e n a, |pdM std e (dM ψ) x n a| ≤ 41 * K * s := fun e n a => by
        rw [hI.dQ hxA e]
        exact rhs_le (S := fun e => Gam std g e x) (T := fun e => Gam std g e (ψ x)) hs0 (fun e a b => (hGx (e, a, b)).2.1)
          (fun e a b => (hGx (e, a, b)).2.2)
          (fun e a b => (hGx (e, a, b)).1.trans (mul_le_mul_of_nonneg_left hxψ hK)) hQx (fun a b => hws (Sum.inr (a, b))) e n a
      have hKs : 0 ≤ K * s := by positivity
      have hbound : ∀ (f : Pt 4 → ℝ), (∀ e, |pd std e f x| ≤ (1 + 41 * K) * s) →
          ∀ v, |fderiv ℝ f x v| ≤ 4 * (1 + 41 * K) * s * ‖v‖ := fun f hf v => by
        rw [fderiv_eq_sum]
        calc |∑ a, v a * pd std a f x| ≤ ∑ a, |v a * pd std a f x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin 4, ‖v‖ * ((1 + 41 * K) * s) := Finset.sum_le_sum fun a _ => by
              rw [abs_mul]
              exact mul_le_mul (norm_le_pi_norm v a) (hf a) (abs_nonneg _) (norm_nonneg _)
          _ = 4 * (1 + 41 * K) * s * ‖v‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      rintro (n | ⟨n, a⟩)
      · refine ⟨(hψd n).sub (hproj n), hbound _ fun e => ?_⟩
        have k1 : pd std e (w (Sum.inl n)) x = w (Sum.inr (n, e)) x := by
          show pd std e (fun y => ψ y n - y n) x = dM ψ x n e - (1 : Mat4) n e
          rw [Flexibility.pd_sub std (hψd n) (hproj n), pd_std_coord]
          rfl
        rw [k1]
        refine (hws _).trans ?_
        nlinarith
      · refine ⟨(hdM n a).sub_const _, hbound _ fun e => ?_⟩
        have k1 : pd std e (w (Sum.inr (n, a))) x = pdM std e (dM ψ) x n a := by
          show pd std e (fun y => dM ψ y n a - (1 : Mat4) n a) x = _
          rw [Flexibility.pd_sub std (hdM n a) (differentiableAt_const _), pd_const, sub_zero]
          rfl
        rw [k1]
        refine (hF _ _ _).trans ?_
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

/-- If `ψ` is the identity near `x`, then `Dψ(x) = 1`. -/
lemma dM_of_id {ψ : Pt 4 → Pt 4} {x : Pt 4} (h : ∀ᶠ y in 𝓝 x, ψ y = y) : dM ψ x = 1 := by
  ext n a
  have h2 : pd std a (fun z => ψ z n) x = pd std a (fun z : Pt 4 => z n) x :=
    pd_congr std (h.mono fun z hz => congrFun hz n)
  show pd std a (fun z => ψ z n) x = _
  rw [h2, pd_std_coord]
  rfl

/-- **Rigidity for `C^{1,1}` metrics.** Let `O ⊆ ℝ⁴` be open and connected, `g` a symmetric nondegenerate metric on `O` with locally
Lipschitz first derivatives, and `ψ` a `C²` map on `O` with `ψ^* g = g` at the points `x ∈ O` with `ψ(x) ∈ O`. If `ψ(x₀) = x₀` and
`Dψ(x₀) = 1` at one point `x₀ ∈ O`, then `ψ` is the identity on `O`. -/
theorem rigid_c11 {O : Set (Pt 4)} (hO : IsOpen O) (hc : IsPreconnected O) {g : Pt 4 → Mat4} (hg : ∀ a b, C11On (fun x => g x a b) O)
    (hs : ∀ x ∈ O, (g x).IsSymm) (hdet : ∀ x ∈ O, (g x).det ≠ 0) {ψ : Pt 4 → Pt 4} (hψ : ContDiffOn ℝ 2 ψ O)
    (hpull : ∀ x ∈ O, ψ x ∈ O → g x = (dM ψ x)ᵀ * g (ψ x) * dM ψ x)
    {x₀ : Pt 4} (hx₀ : x₀ ∈ O) (h0 : ψ x₀ = x₀) (h1 : dM ψ x₀ = 1) : ∀ x ∈ O, ψ x = x := by
  set A : Set (Pt 4) := {x | ∀ᶠ y in 𝓝 x, ψ y = y} with hA
  have hAo : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hloc := fun {x : Pt 4} (hx : x ∈ O) (h0 : ψ x = x) (h1 : dM ψ x = 1) => rigid_local_c11 hO hg hs hdet hψ hpull hx h0 h1
  have hsub : O ⊆ A := by
    refine hc.subset_of_closure_inter_subset hAo ⟨x₀, hx₀, hloc hx₀ h0 h1⟩ ?_
    rintro x ⟨hxA, hxO⟩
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
      exact congrFun (congrFun (dM_of_id hy) n) a
    exact hloc hxO h0 h1
  exact fun x hx => Eventually.self_of_nhds (p := fun y => ψ y = y) (hsub hx)

end Isom
end Flexibility
