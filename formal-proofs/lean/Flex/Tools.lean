import Flex.Defs

/-!
# Tools for all groups (complete, no `sorry`)

Smoothness and convergence of the pointwise operations `ip, gtr, dyad, mulVec, det, inverse, √|det|`, entry by entry.
Every group needs these; they are here so that nobody proves them twice. Statements for functions with values in
`Mat4` go through `contDiffOn_mat` (a matrix function is smooth if and only if its entries are).
-/

open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

/-! ## Smoothness -/

section smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {U : Set E}
  {g A B : E → Mat4} {u v : E → Vec4}

theorem contDiffOn_mat : ContDiffOn ℝ n g U ↔ ∀ a b, ContDiffOn ℝ n (fun x => g x a b) U :=
  ⟨fun h a b => contDiffOn_pi.1 (contDiffOn_pi.1 h a) b,
    fun h => contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => h a b⟩

theorem contDiffOn_vec : ContDiffOn ℝ n u U ↔ ∀ a, ContDiffOn ℝ n (fun x => u x a) U := contDiffOn_pi

theorem contDiffOn_entry (h : ContDiffOn ℝ n g U) (a b : Fin 4) : ContDiffOn ℝ n (fun x => g x a b) U :=
  contDiffOn_mat.1 h a b

theorem contDiffOn_coord (h : ContDiffOn ℝ n u U) (a : Fin 4) : ContDiffOn ℝ n (fun x => u x a) U :=
  contDiffOn_vec.1 h a

theorem contDiffOn_ip (hg : ContDiffOn ℝ n g U) (hu : ContDiffOn ℝ n u U) (hv : ContDiffOn ℝ n v U) :
    ContDiffOn ℝ n (fun x => ip (g x) (u x) (v x)) U := by
  simp only [ip_eq_sum]
  exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
    (contDiffOn_mat.1 hg a b).mul ((contDiffOn_vec.1 hu a).mul (contDiffOn_vec.1 hv b))

theorem contDiffOn_gtr (hg : ContDiffOn ℝ n g U) (hA : ContDiffOn ℝ n A U) :
    ContDiffOn ℝ n (fun x => gtr (g x) (A x)) U := by
  unfold gtr
  exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => (contDiffOn_mat.1 hg a b).mul (contDiffOn_mat.1 hA a b)

theorem contDiffOn_dyad (hu : ContDiffOn ℝ n u U) : ContDiffOn ℝ n (fun x => dyad (u x)) U :=
  contDiffOn_mat.2 fun a b => (contDiffOn_vec.1 hu a).mul (contDiffOn_vec.1 hu b)

theorem contDiffOn_dotProduct (hu : ContDiffOn ℝ n u U) (hv : ContDiffOn ℝ n v U) :
    ContDiffOn ℝ n (fun x => u x ⬝ᵥ v x) U := by
  unfold dotProduct
  exact ContDiffOn.sum fun a _ => (contDiffOn_vec.1 hu a).mul (contDiffOn_vec.1 hv a)

theorem contDiffOn_mulVec (hg : ContDiffOn ℝ n g U) (hu : ContDiffOn ℝ n u U) :
    ContDiffOn ℝ n (fun x => g x *ᵥ u x) U :=
  contDiffOn_vec.2 fun a => contDiffOn_dotProduct (u := fun x => g x a) (contDiffOn_pi.1 hg a) hu

theorem contDiffOn_matMul (hA : ContDiffOn ℝ n A U) (hB : ContDiffOn ℝ n B U) :
    ContDiffOn ℝ n (fun x => A x * B x) U := by
  refine contDiffOn_mat.2 fun a b => ?_
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun c _ => (contDiffOn_mat.1 hA a c).mul (contDiffOn_mat.1 hB c b)

theorem contDiffOn_det (hg : ContDiffOn ℝ n g U) : ContDiffOn ℝ n (fun x => (g x).det) U := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun a _ => contDiffOn_mat.1 hg _ _)

theorem contDiffOn_adjugate (hg : ContDiffOn ℝ n g U) : ContDiffOn ℝ n (fun x => (g x).adjugate) U := by
  refine contDiffOn_mat.2 fun a b => ?_
  simp only [Matrix.adjugate_apply]
  refine contDiffOn_det (contDiffOn_mat.2 fun c d => ?_)
  by_cases h : c = b
  · subst h; simp only [Matrix.updateRow_self]; exact contDiffOn_const
  · simp only [Matrix.updateRow_ne h]; exact contDiffOn_mat.1 hg c d

/-- The inverse matrix is smooth where `det g ≠ 0`. -/
theorem contDiffOn_inv (hg : ContDiffOn ℝ n g U) (hd : ∀ x ∈ U, (g x).det ≠ 0) :
    ContDiffOn ℝ n (fun x => (g x)⁻¹) U := by
  refine contDiffOn_mat.2 fun a b => ?_
  have h := ((contDiffOn_det hg).inv hd).mul (contDiffOn_mat.1 (contDiffOn_adjugate hg) a b)
  exact h.congr fun x _ => by rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl

/-- The factor `√|det g|` is smooth where `det g ≠ 0`. -/
theorem contDiffOn_sqrtDet (hg : ContDiffOn ℝ n g U) (hd : ∀ x ∈ U, (g x).det ≠ 0) :
    ContDiffOn ℝ n (fun x => √|(g x).det|) U := by
  have h1 : ContDiffOn ℝ n (fun x => √((g x).det ^ 2)) U := ((contDiffOn_det hg).pow 2).sqrt fun x hx => pow_ne_zero 2 (hd x hx)
  have h2 : ContDiffOn ℝ n (fun x => √√((g x).det ^ 2)) U := h1.sqrt fun x hx =>
    (Real.sqrt_pos.2 (by have := hd x hx; positivity)).ne'
  exact h2.congr fun x _ => by rw [Real.sqrt_sq_eq_abs]

end smooth

/-! ## Convergence -/

section conv
variable {α : Type*} {l : Filter α} {A B : α → Mat4} {A' B' : Mat4} {u v : α → Vec4} {u' v' : Vec4}

theorem tendsto_mat : Tendsto A l (𝓝 A') ↔ ∀ a b, Tendsto (fun n => A n a b) l (𝓝 (A' a b)) := by
  constructor
  · intro h a b; exact ((continuous_id.matrix_elem a b).tendsto A').comp h
  · intro h
    exact tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => h a b

theorem tendsto_entry (h : Tendsto A l (𝓝 A')) (a b : Fin 4) : Tendsto (fun n => A n a b) l (𝓝 (A' a b)) :=
  tendsto_mat.1 h a b

theorem tendsto_coord (h : Tendsto u l (𝓝 u')) (a : Fin 4) : Tendsto (fun n => u n a) l (𝓝 (u' a)) :=
  tendsto_pi_nhds.1 h a

theorem tendsto_gtr (hA : Tendsto A l (𝓝 A')) (hB : Tendsto B l (𝓝 B')) :
    Tendsto (fun n => gtr (A n) (B n)) l (𝓝 (gtr A' B')) := by
  unfold gtr
  exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
    (tendsto_entry hA a b).mul (tendsto_entry hB a b)

theorem tendsto_ip (hA : Tendsto A l (𝓝 A')) (hu : Tendsto u l (𝓝 u')) (hv : Tendsto v l (𝓝 v')) :
    Tendsto (fun n => ip (A n) (u n) (v n)) l (𝓝 (ip A' u' v')) := by
  simp only [ip_eq_sum]
  exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
    (tendsto_entry hA a b).mul ((tendsto_coord hu a).mul (tendsto_coord hv b))

theorem tendsto_dyad (hu : Tendsto u l (𝓝 u')) : Tendsto (fun n => dyad (u n)) l (𝓝 (dyad u')) :=
  tendsto_mat.2 fun a b => (tendsto_coord hu a).mul (tendsto_coord hu b)

theorem tendsto_det (hA : Tendsto A l (𝓝 A')) : Tendsto (fun n => (A n).det) l (𝓝 A'.det) :=
  ((continuous_id.matrix_det).tendsto A').comp hA

theorem tendsto_matInv (hA : Tendsto A l (𝓝 A')) (hd : A'.det ≠ 0) : Tendsto (fun n => (A n)⁻¹) l (𝓝 A'⁻¹) := by
  refine tendsto_mat.2 fun a b => ?_
  have h1 : Tendsto (fun n => (A n).adjugate a b) l (𝓝 (A'.adjugate a b)) :=
    (((continuous_id.matrix_adjugate).matrix_elem a b).tendsto A').comp hA
  have h2 := ((tendsto_det hA).inv₀ hd).mul h1
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact h2

end conv

/-! ## Compactness -/

/-- A function that is continuous on an open set `I` is uniformly continuous *near* a compact subset `I₀`: points
within `δ` of `I₀` are in `I`, and `F` changes by at most `ε`. For the functions `p, n, w` of the law (H1, H2, G4c). -/
theorem near_compact {I I₀ : Set ℝ} (hI : IsOpen I) (h₀ : IsCompact I₀) (h : I₀ ⊆ I) {F : ℝ → ℝ}
    (hF : ContinuousOn F I) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ I₀, ∀ t', |t' - t| ≤ δ → t' ∈ I ∧ |F t' - F t| ≤ ε := by
  obtain ⟨δ₁, h1, h2⟩ := h₀.exists_cthickening_subset_open hI h
  have h3 := h₀.uniformContinuousAt_of_continuousAt F (fun t ht => hF.continuousAt (hI.mem_nhds (h ht)))
    (Metric.dist_mem_uniformity hε)
  obtain ⟨δ₂, h4, h5⟩ := Metric.mem_uniformity_dist.1 h3
  refine ⟨min δ₁ (δ₂ / 2), by positivity, fun t ht t' htt => ⟨h2 ?_, ?_⟩⟩
  · exact Metric.mem_cthickening_of_dist_le t' t δ₁ I₀ ht (by rw [Real.dist_eq]; exact htt.trans (min_le_left _ _))
  · have h6 : dist t t' < δ₂ := by
      rw [dist_comm, Real.dist_eq]; exact (htt.trans (min_le_right _ _)).trans_lt (by linarith)
    have h7 := h5 h6 ht
    rw [← Real.dist_eq, dist_comm]; exact le_of_lt h7

/-- A continuous function on a compact set is bounded, with a bound `≥ 1`. -/
theorem exists_bound {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S) {F : X → ℝ}
    (hF : ContinuousOn F S) : ∃ B, 1 ≤ B ∧ ∀ x ∈ S, |F x| ≤ B := by
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hF
  exact ⟨max B 1, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩

/-- A positive continuous function on a compact set has a positive lower bound. -/
theorem exists_pos_lower {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S) {F : X → ℝ}
    (hF : ContinuousOn F S) (h0 : ∀ x ∈ S, 0 < F x) : ∃ c > 0, ∀ x ∈ S, c ≤ F x := by
  obtain ⟨c, hc, h⟩ := hS.exists_forall_le' hF h0
  exact ⟨c, hc, h⟩

/-! ## Sums -/

lemma gtr_sum_dyad {ι : Type} (s : Finset ι) (g : Mat4) (c : ι → ℝ) (f : ι → Vec4) :
    gtr g (∑ l ∈ s, c l • dyad (f l)) = ∑ l ∈ s, c l * ip g (f l) (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gtr]
  | insert l s hl ih => rw [Finset.sum_insert hl, Finset.sum_insert hl, gtr_add, gtr_smul, gtr_dyad, ih]

end Flexibility
