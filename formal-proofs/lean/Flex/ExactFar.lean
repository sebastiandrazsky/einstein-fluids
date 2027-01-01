import Flex.ExactStatement

/-!
# Package 5, part 2: compact sets and the decomposition far from a fluid, for prescribed `p, w, n`

`far_decomp` and `compact_values` of `Decomp.lean` again, with an arbitrary smooth symmetric field `T` instead of the
energy tensor, and with prescribed functions `p, w, n` instead of functions of the trace.
-/

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology
noncomputable section
namespace Flexibility
namespace Exact
namespace P5

/-! ## 1. Pointwise identities -/

/-- Dependence on `τ`. -/
theorem presid_eq (p w n τ : ℝ) (g T : Mat4) (J : Vec4) :
    presid p w n τ g T J = presid p w n 0 g T J - τ • (g⁻¹ + (n ^ 2)⁻¹ • dyad J) := by
  ext a b
  simp only [presid, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `tr (presid τ) = |J|² (w + τ)/n² - (w + 4τ)`. -/
theorem gtr_presid {p w n : ℝ} {g T : Mat4} {J : Vec4} (h : PStrict p w n g T J) (τ : ℝ) :
    gtr g (presid p w n τ g T J) = -(pb w n τ * ip g J J) - (w + 4 * τ) := by
  rw [presid, gtr_sub, gtr_sub, gtr_smul, gtr_smul, gtr_dyad, gtr_inv h.lor, h.trace, pb]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  ring

/-- The condition `|J| > n` says that the trace is positive. -/
theorem gtr_presid_pos {p w n : ℝ} {g T : Mat4} {J : Vec4} (h : PStrict p w n g T J) :
    0 < gtr g (presid p w n 0 g T J) := by
  have h1 : n ^ 2 < -ip g J J := by
    rw [← tlen_sq h.timelike]; exact pow_lt_pow_left₀ h.flow h.n_pos.le two_ne_zero
  have h2 : pb w n 0 * n ^ 2 = w := by
    have := h.n_pos.ne'
    rw [pb]; field_simp; ring
  have h3 : 0 < pb w n 0 := div_pos (by linarith [h.w_pos]) (pow_pos h.n_pos 2)
  rw [gtr_presid h]
  nlinarith [mul_lt_mul_of_pos_left h1 h3]

theorem presid_symm {p w n : ℝ} {g T : Mat4} {J : Vec4} (h : PStrict p w n g T J) (τ : ℝ) :
    (presid p w n τ g T J).IsSymm :=
  (h.symm.sub ((inv_isSymm h.lor.symm).smul _)).sub ((dyad_isSymm J).smul _)

theorem pb_pos {w n τ : ℝ} (hw : 0 < w) (hn : 0 < n) (hτ : 0 ≤ τ) : 0 < pb w n τ := div_pos (by linarith) (pow_pos hn 2)

/-! ## 2. Smooth fields -/

/-- Smooth fields that are strict at every point. -/
structure PField (Ω : Set (Pt 4)) (p w n : Pt 4 → ℝ) (g T : Pt 4 → Mat4) (J : Pt 4 → Vec4) : Prop where
  sp : ContDiffOn ℝ ∞ p Ω
  sw : ContDiffOn ℝ ∞ w Ω
  sn : ContDiffOn ℝ ∞ n Ω
  sg : ContDiffOn ℝ ∞ g Ω
  sT : ContDiffOn ℝ ∞ T Ω
  sJ : ContDiffOn ℝ ∞ J Ω
  strict : ∀ x ∈ Ω, PStrict (p x) (w x) (n x) (g x) (T x) (J x)

variable {Ω : Set (Pt 4)} {p w n : Pt 4 → ℝ} {g T : Pt 4 → Mat4} {J : Pt 4 → Vec4}

theorem PField.mono (h : PField Ω p w n g T J) {U : Set (Pt 4)} (hU : U ⊆ Ω) : PField U p w n g T J :=
  ⟨h.sp.mono hU, h.sw.mono hU, h.sn.mono hU, h.sg.mono hU, h.sT.mono hU, h.sJ.mono hU, fun x hx => h.strict x (hU hx)⟩

theorem PField.sinv (h : PField Ω p w n g T J) : ContDiffOn ℝ ∞ (fun x => (g x)⁻¹) Ω :=
  contDiffOn_inv h.sg fun x hx => (h.strict x hx).lor.isUnit_det.ne_zero

theorem PField.sn2 (h : PField Ω p w n g T J) : ∀ x ∈ Ω, n x ^ 2 ≠ 0 := fun x hx => (pow_pos (h.strict x hx).n_pos 2).ne'

theorem PField.sb (h : PField Ω p w n g T J) (τ : ℝ) : ContDiffOn ℝ ∞ (fun x => pb (w x) (n x) τ) Ω :=
  (h.sw.add contDiffOn_const).div (h.sn.pow 2) h.sn2

theorem PField.sR (h : PField Ω p w n g T J) (τ : ℝ) :
    ContDiffOn ℝ ∞ (fun x => presid (p x) (w x) (n x) τ (g x) (T x) (J x)) Ω :=
  (h.sT.sub ((h.sp.add contDiffOn_const).smul h.sinv)).sub ((h.sb τ).smul (contDiffOn_dyad h.sJ))

theorem PField.sD (h : PField Ω p w n g T J) :
    ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ + ((n x) ^ 2)⁻¹ • dyad (J x)) Ω :=
  h.sinv.add (((h.sn.pow 2).inv h.sn2).smul (contDiffOn_dyad h.sJ))

/-! ## 3. Compact sets -/

/-- **P5b.** Bounds on a compact set and positivity for small `τ'`. -/
theorem PField.compact (h : PField Ω p w n g T J) (hΩ : IsOpen Ω) {S : Set (Pt 4)} (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    ∃ M τ₀ : ℝ, 1 ≤ M ∧ 0 < τ₀ ∧ ∀ x ∈ S, PVal M (p x) (w x) (n x) (g x) (J x) ∧ ∀ τ', 0 < τ' → τ' < τ₀ →
      (presid (p x) (w x) (n x) τ' (g x) (T x) (J x)).PosSemidef ∧
      0 ≤ gtr (g x) (presid (p x) (w x) (n x) τ' (g x) (T x) (J x)) := by
  have sA := h.sR 0
  have sD := h.sD
  -- bounds
  obtain ⟨B₁, b1, hB₁⟩ := G4c_bound hS (F := fun (i : Fin 4 × Fin 4) x => g x i.1 i.2)
    fun i => (contDiffOn_entry h.sg i.1 i.2).continuousOn.mono hSΩ
  obtain ⟨B₂, b2, hB₂⟩ := G4c_bound hS (F := fun (i : Fin 4 × Fin 4) x => (g x)⁻¹ i.1 i.2)
    fun i => (contDiffOn_entry h.sinv i.1 i.2).continuousOn.mono hSΩ
  obtain ⟨B₃, b3, hB₃⟩ := G4c_bound hS (F := fun (i : Fin 4) x => J x i)
    fun i => (contDiffOn_coord h.sJ i).continuousOn.mono hSΩ
  obtain ⟨B₄, b4, hB₄⟩ := exists_bound hS (h.sn.continuousOn.mono hSΩ)
  obtain ⟨B₅, b5, hB₅⟩ := exists_bound hS (h.sw.continuousOn.mono hSΩ)
  obtain ⟨B₆, b6, hB₆⟩ := exists_bound hS (h.sp.continuousOn.mono hSΩ)
  obtain ⟨c₄, c4, hc₄⟩ := exists_pos_lower hS (h.sn.continuousOn.mono hSΩ) fun x hx => (h.strict x (hSΩ hx)).n_pos
  obtain ⟨c₅, c5, hc₅⟩ := exists_pos_lower hS (h.sw.continuousOn.mono hSΩ) fun x hx => (h.strict x (hSΩ hx)).w_pos
  have c4' := inv_pos.2 c4
  have c5' := inv_pos.2 c5
  -- positivity for small `τ`
  have hev : ∀ᶠ τ in 𝓝 (0:ℝ), ∀ x ∈ S, (presid (p x) (w x) (n x) τ (g x) (T x) (J x)).PosDef ∧
      0 < gtr (g x) (presid (p x) (w x) (n x) τ (g x) (T x) (J x)) := by
    refine hS.eventually_forall_of_forall_eventually fun x hx => ?_
    have hxΩ := hSΩ hx
    have hst := h.strict x hxΩ
    have hsnd : Filter.Tendsto (fun z : ℝ × Pt 4 => z.2) (𝓝 (0, x)) (𝓝 x) := continuous_snd.tendsto _
    have hfst : Filter.Tendsto (fun z : ℝ × Pt 4 => z.1) (𝓝 (0, x)) (𝓝 0) := continuous_fst.tendsto _
    have t1 : Filter.Tendsto (fun z : ℝ × Pt 4 => presid (p z.2) (w z.2) (n z.2) z.1 (g z.2) (T z.2) (J z.2)) (𝓝 (0, x))
        (𝓝 (presid (p x) (w x) (n x) 0 (g x) (T x) (J x))) := by
      refine tendsto_mat.2 fun a b => ?_
      have e1 := ((contDiffOn_entry sA a b).continuousOn.continuousAt (hΩ.mem_nhds hxΩ)).tendsto.comp hsnd
      have e2 := ((contDiffOn_entry sD a b).continuousOn.continuousAt (hΩ.mem_nhds hxΩ)).tendsto.comp hsnd
      have e3 := e1.sub (hfst.mul e2)
      rw [zero_mul, sub_zero] at e3
      refine e3.congr fun z => ?_
      rw [presid_eq _ _ _ z.1]; rfl
    have t2 : Filter.Tendsto (fun z : ℝ × Pt 4 => g z.2) (𝓝 (0, x)) (𝓝 (g x)) :=
      (h.sg.continuousOn.continuousAt (hΩ.mem_nhds hxΩ)).tendsto.comp hsnd
    have t3 := tendsto_gtr t2 t1
    filter_upwards [t1.eventually (G4c_posDef_eventually hst.posDef), t3.eventually (lt_mem_nhds (gtr_presid_pos hst)),
      hsnd.eventually (hΩ.mem_nhds hxΩ)] with z z1 z2 z3
    exact ⟨z1 (presid_symm (h.strict z.2 z3) _), z2⟩
  obtain ⟨τ₀, hτ₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨B₁ + B₂ + B₃ + B₄ + B₅ + B₆ + c₄⁻¹ + c₅⁻¹, τ₀, by linarith, hτ₀, fun x hx => ⟨?_, fun τ' h1 h2 => ?_⟩⟩
  · have hn := (abs_le.1 (hB₄ x hx)).2
    have hw := (abs_le.1 (hB₅ x hx)).2
    refine ⟨fun a b => (hB₁ x hx (a, b)).trans (by linarith), fun a b => (hB₂ x hx (a, b)).trans (by linarith),
      fun a => (hB₃ x hx a).trans (by linarith), (hB₆ x hx).trans (by linarith), ?_, by linarith, ?_, by linarith⟩
    · exact (inv_le_of_inv_le₀ c5 (by linarith)).trans (hc₅ x hx)
    · exact (inv_le_of_inv_le₀ c4 (by linarith)).trans (hc₄ x hx)
  · have h3 := hball (y := τ') (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos h1]; exact h2) x hx
    exact ⟨h3.1.posSemidef, h3.2.le⟩

/-- **P5b.** -/
theorem compactExact : CompactExact := fun _ _ _ _ _ _ _ _ hΩ hp hw hn hg hT hJ hs hS hSΩ =>
  PField.compact ⟨hp, hw, hn, hg, hT, hJ, hs⟩ hΩ hS hSΩ

/-! ## 4. The decomposition far from a fluid -/

/-- The local decomposition near one point `x₀ ∈ Ω`, on a closed ball `K ⊆ Ω`. -/
theorem PField.far_local (h : PField Ω p w n g T J) (hΩ : IsOpen Ω) {x₀ : Pt 4} (hx₀ : x₀ ∈ Ω) :
    ∃ (f : Fin 44 → Vec4) (c : Fin 44 → Mat4 → ℝ) (M r : ℝ) (U K : Set (Pt 4)), 1 ≤ M ∧ 0 < r ∧
      (∀ l, ContDiff ℝ ∞ (c l)) ∧ IsOpen U ∧ x₀ ∈ U ∧ U ⊆ K ∧ IsCompact K ∧ K ⊆ Ω ∧
      ∀ x ∈ K, ∀ A : Mat4, A.IsSymm → MLe (A - presid (p x) (w x) (n x) 0 (g x) (T x) (J x)) r →
        A = ∑ l, c l A • dyad (f l) ∧
        ∀ l, 0 ≤ c l A ∧ c l A ≤ M ∧ VLe (f l) M ∧ M⁻¹ ≤ ip (g x) (f l) (f l) := by
  have hst := h.strict x₀ hx₀
  obtain ⟨f, c, M, r, hM, hr, hc, hdec⟩ := local_decomp hst.posDef (gtr_presid_pos hst)
  have sA := h.sR 0
  have e1 : ∀ᶠ x in 𝓝 x₀, MLe (g x - g x₀) r := by
    simp only [MLe, Filter.eventually_all]
    intro a b
    have h1 := (contDiffOn_entry h.sg a b).continuousOn.continuousAt (hΩ.mem_nhds hx₀)
    filter_upwards [Metric.tendsto_nhds.1 h1.tendsto r hr] with x hx
    rw [Real.dist_eq] at hx; exact hx.le
  have e2 : ∀ᶠ x in 𝓝 x₀, MLe (presid (p x) (w x) (n x) 0 (g x) (T x) (J x)
      - presid (p x₀) (w x₀) (n x₀) 0 (g x₀) (T x₀) (J x₀)) (r / 2) := by
    simp only [MLe, Filter.eventually_all]
    intro a b
    have h1 := (contDiffOn_entry sA a b).continuousOn.continuousAt (hΩ.mem_nhds hx₀)
    filter_upwards [Metric.tendsto_nhds.1 h1.tendsto (r / 2) (by positivity)] with x hx
    rw [Real.dist_eq] at hx; exact hx.le
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((e1.and e2).and (hΩ.mem_nhds hx₀))
  refine ⟨f, c, M, r / 2, Metric.ball x₀ ε, Metric.closedBall x₀ ε, hM, by positivity, hc, Metric.isOpen_ball,
    Metric.mem_ball_self hε, Metric.ball_subset_closedBall, isCompact_closedBall _ _, fun x hx => (hball hx).2,
    fun x hx A hA hAr => hdec (g x) A hA (hball hx).1.1 fun a b => ?_⟩
  have h2 := (hball hx).1.2 a b
  have h3 := hAr a b
  rw [Matrix.sub_apply] at h2 h3 ⊢
  refine (abs_sub_le _ (presid (p x) (w x) (n x) 0 (g x) (T x) (J x) a b) _).trans ?_
  linarith

/-- **Decomposition on a compact set**, uniform in small `τ'`: finitely many constant vectors; the number of terms and
the bound do not depend on `τ'`. (`far_decomp` with prescribed `p, w, n` and an arbitrary field `T`.) -/
theorem PField.far (h : PField Ω p w n g T J) (hΩ : IsOpen Ω) {S₁ : Set (Pt 4)} (hS₁ : IsCompact S₁) (hS₁Ω : S₁ ⊆ Ω) :
    ∃ (N : ℕ) (S₂ : Set (Pt 4)) (f : Fin N → Vec4) (M τ₀ : ℝ), IsCompact S₂ ∧ S₂ ⊆ Ω ∧ 1 ≤ M ∧ 0 < τ₀ ∧
      ∀ τ', 0 < τ' → τ' < τ₀ → ∃ C : Fin N → Pt 4 → ℝ, (∀ l, ContDiffOn ℝ ∞ (C l) Ω) ∧ (∀ l, tsupport (C l) ⊆ S₂) ∧
        (∀ x l, 0 ≤ C l x) ∧ (∀ x ∈ S₂, ∀ l, x ∈ tsupport (C l) → VLe (f l) M ∧ M⁻¹ ≤ ip (g x) (f l) (f l)) ∧
        ∀ x ∈ S₁, presid (p x) (w x) (n x) τ' (g x) (T x) (J x)
          = pb (w x) (n x) τ' • ∑ l, C l x • dyad (f l) := by
  classical
  have sD := h.sD
  -- the local decompositions, a finite cover
  choose! f c M r U K hM hr hc hU hxU hUK hK hKΩ hdec using fun x₀ (hx₀ : x₀ ∈ Ω) => h.far_local hΩ hx₀
  obtain ⟨t, htS, htc⟩ := hS₁.elim_nhds_subcover U fun x hx => (hU x (hS₁Ω hx)).mem_nhds (hxU x (hS₁Ω hx))
  have htΩ : ∀ i : t, (i : Pt 4) ∈ Ω := fun i => hS₁Ω (htS i i.2)
  obtain ⟨χ, χ1, χ2, χ3, χ4⟩ := G4b_partition (ι := t) hS₁ (fun i => U i) (fun i => hU i (htΩ i)) (by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (htc hx)
    exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  set S₂ : Set (Pt 4) := ⋃ i : t, K i with hS₂
  have hS₂c : IsCompact S₂ := isCompact_iUnion fun i => hK i (htΩ i)
  have hS₂Ω : S₂ ⊆ Ω := Set.iUnion_subset fun i => hKΩ i (htΩ i)
  -- constants
  obtain ⟨B, hB1, hB⟩ := G4b_bound hS₂c
    (F := fun (i : Fin 4 × Fin 4) x => ((g x)⁻¹ + ((n x) ^ 2)⁻¹ • dyad (J x)) i.1 i.2)
    fun i => (contDiffOn_entry sD i.1 i.2).continuousOn.mono hS₂Ω
  have hB0 : 0 < B := by linarith
  obtain ⟨r₀, hr₀, hr₀'⟩ := G4b_min (fun i : t => r i) fun i => hr i (htΩ i)
  have hM0 : ∀ i : t, 0 ≤ M i := fun i => by have := hM i (htΩ i); linarith
  have hM' : ∀ i : t, M i ≤ 1 + ∑ i : t, M i := fun i => by
    have := Finset.single_le_sum (f := fun i : t => M i) (fun i _ => hM0 i) (Finset.mem_univ i)
    linarith
  -- the residual tensor is close to its value at `τ = 0` on `S₂`
  have hclose : ∀ τ', 0 < τ' → τ' < r₀ / B → ∀ i : t, ∀ x ∈ K i,
      MLe (presid (p x) (w x) (n x) τ' (g x) (T x) (J x) - presid (p x) (w x) (n x) 0 (g x) (T x) (J x)) (r i) := by
    intro τ' h1 h2 i x hx a b
    have h3 := hB x (Set.mem_iUnion.2 ⟨i, hx⟩) (a, b)
    rw [presid_eq _ _ _ τ', sub_sub_cancel_left, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, abs_neg, abs_mul,
      abs_of_pos h1]
    calc τ' * _ ≤ r₀ / B * B := by gcongr
      _ = r₀ := by field_simp
      _ ≤ r i := hr₀' i
  let φ : Fin (Fintype.card (t × Fin 44)) ≃ t × Fin 44 := (Fintype.equivFin _).symm
  refine ⟨Fintype.card (t × Fin 44), S₂, fun l => f (φ l).1 (φ l).2, 1 + ∑ i : t, M i, r₀ / B, hS₂c, hS₂Ω, ?_,
    by positivity, fun τ' h1 h2 => ?_⟩
  · have := Finset.sum_nonneg fun (i : t) (_ : i ∈ Finset.univ) => hM0 i
    linarith
  have sR1 := h.sR τ'
  have sb := h.sb τ'
  have hb0 : ∀ x ∈ Ω, 0 < pb (w x) (n x) τ' := fun x hx => pb_pos (h.strict x hx).w_pos (h.strict x hx).n_pos h1.le
  have hdec' : ∀ i : t, ∀ x ∈ K i, _ := fun i x hx => hdec i (htΩ i) x hx
    (presid (p x) (w x) (n x) τ' (g x) (T x) (J x)) (presid_symm (h.strict x (hKΩ i (htΩ i) hx)) τ') (hclose τ' h1 h2 i x hx)
  let C₀ : t × Fin 44 → Pt 4 → ℝ := fun l x =>
    χ l.1 x * (c l.1 l.2 (presid (p x) (w x) (n x) τ' (g x) (T x) (J x)) / pb (w x) (n x) τ')
  have hsupp : ∀ l, tsupport (C₀ l) ⊆ K l.1 := fun l => by
    refine (closure_mono fun y hy => ?_ : tsupport (C₀ l) ⊆ tsupport (χ l.1)).trans
      ((χ3 l.1).trans (hUK l.1 (htΩ l.1)))
    exact left_ne_zero_of_mul hy
  refine ⟨fun l => C₀ (φ l), fun l => ?_, fun l => (hsupp (φ l)).trans (Set.subset_iUnion (fun i : t => K i) (φ l).1),
    fun x l => ?_, fun x _ l hl => ?_, fun x hx => ?_⟩
  · exact (χ1 _).contDiffOn.mul (((hc _ (htΩ _) _).comp_contDiffOn sR1).div sb fun x hx => (hb0 x hx).ne')
  · by_cases hx : x ∈ tsupport (χ (φ l).1)
    · have hxK := hUK _ (htΩ _) (χ3 _ hx)
      exact mul_nonneg (χ2 _ x) (div_nonneg ((hdec' _ x hxK).2 (φ l).2).1 (hb0 x (hKΩ _ (htΩ _) hxK)).le)
    · show 0 ≤ C₀ (φ l) x
      simp only [C₀, image_eq_zero_of_notMem_tsupport hx, zero_mul, le_refl]
  · have h3 := (hdec' _ x (hsupp _ hl)).2 (φ l).2
    refine ⟨h3.2.2.1.mono (hM' _), le_trans ?_ h3.2.2.2⟩
    exact inv_anti₀ (by have := hM _ (htΩ (φ l).1); linarith) (hM' _)
  · have hxΩ := hS₁Ω hx
    have hb := (hb0 x hxΩ).ne'
    have h3 : ∑ l, C₀ (φ l) x • dyad (f (φ l).1 (φ l).2) = ∑ l : t × Fin 44, C₀ l x • dyad (f l.1 l.2) :=
      Equiv.sum_comp φ fun l : t × Fin 44 => C₀ l x • dyad (f l.1 l.2)
    rw [h3, Fintype.sum_prod_type]
    have h4 : ∀ i : t, ∑ l, C₀ (i, l) x • dyad (f i l)
        = (χ i x * (pb (w x) (n x) τ')⁻¹) • presid (p x) (w x) (n x) τ' (g x) (T x) (J x) := by
      intro i
      by_cases hxi : x ∈ tsupport (χ i)
      · conv_rhs => rw [(hdec' i x (hUK _ (htΩ _) (χ3 _ hxi))).1]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [smul_smul]; congr 1
        simp only [C₀]; ring
      · simp [C₀, image_eq_zero_of_notMem_tsupport hxi]
    rw [Finset.sum_congr rfl fun i _ => h4 i, ← Finset.sum_smul, ← Finset.sum_mul, χ4 x hx, one_mul, smul_smul,
      mul_inv_cancel₀ hb, one_smul]

end P5

/-- **P5b.** -/
theorem compactExact : CompactExact := P5.compactExact

end Exact
end Flexibility
