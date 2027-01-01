import Flex.ExactNear
import Flex.ExactFar

/-!
# Package 5, part 3: the decomposition used in one stage (`DecompExact`)

`θ` is a cutoff for `S₁` in `U`, `ζ` one for `L₀` in the interior of `S₀`, `ξ` one for the support of `ζ` in the interior
of `S₀`. Near terms: `ξ f_l`, `θ ζ C_l` with `near_exact` on the interior of `S₀`. Far terms: constant vectors `h_i`,
`θ (1 - ζ) C_i` with `PField.far` on the support of `θ`.
-/

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology
noncomputable section
namespace Flexibility
namespace Exact
namespace P5

/-! ## 1. Bounds at one point -/

/-- Bounds of the weight. -/
lemma pb_bounds {B p w n τ : ℝ} {g : Mat4} {J : Vec4} (hB : 1 ≤ B) (hv : PVal B p w n g J) (hw : 0 < w) (hn : 0 < n)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    (B ^ 3)⁻¹ ≤ pb w n τ ∧ pb w n τ ≤ 2 * B ^ 3 ∧ (B ^ 3)⁻¹ ≤ (w + 4 * τ) / pb w n τ := by
  have hB0 : 0 < B := by linarith
  have hw1 := hv.w_ge
  have hw2 := hv.w_le
  have hn3 : n ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hn.le hv.n_le 2
  have hn4 : B⁻¹ ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) hv.n_ge 2
  refine ⟨?_, ?_, ?_⟩
  · rw [pb, le_div_iff₀ (by positivity)]
    calc (B ^ 3)⁻¹ * n ^ 2 ≤ (B ^ 3)⁻¹ * B ^ 2 := by gcongr
      _ = B⁻¹ := by field_simp
      _ ≤ _ := by linarith
  · rw [pb, div_le_iff₀ (by positivity)]
    calc w + τ ≤ 2 * B := by linarith
      _ = 2 * B ^ 3 * B⁻¹ ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  · have h1 : (w + 4 * τ) / pb w n τ = n ^ 2 * ((w + 4 * τ) / (w + τ)) := by
      unfold pb; field_simp
    have h2 : 1 ≤ (w + 4 * τ) / (w + τ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : (B ^ 3)⁻¹ ≤ B⁻¹ ^ 2 := by
      rw [← inv_pow]
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hB) (by norm_num)
    rw [h1]
    nlinarith [sq_nonneg n]

/-- **The room.** If the terms give the part `θ` of `presid τ`, then
`|J|² - ∑ C_l f_l² = (1 - θ)|J|² + θ (w + 4τ)/b`, which is bounded below. -/
lemma room_bound {ι : Type} [Fintype ι] {B p w n τ θ : ℝ} {g T : Mat4} {J : Vec4} (h : PStrict p w n g T J)
    (hB : 1 ≤ B) (hv : PVal B p w n g J) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (htr : 0 ≤ gtr g (presid p w n τ g T J)) {c : ι → ℝ} {f : ι → Vec4}
    (hid : pb w n τ • ∑ l, c l • dyad (f l) = θ • presid p w n τ g T J) :
    (B ^ 3)⁻¹ ≤ -ip g J J - ∑ l, c l * ip g (f l) (f l) := by
  obtain ⟨b1, -, b3⟩ := pb_bounds hB hv h.w_pos h.n_pos hτ hτ1
  have hB0 : 0 < B := by linarith
  have hb0 : 0 < pb w n τ := (by positivity : (0:ℝ) < (B ^ 3)⁻¹).trans_le b1
  have h2 := congrArg (gtr g) hid
  rw [gtr_smul, gtr_smul, gtr_sum_dyad, gtr_presid h] at h2
  rw [gtr_presid h] at htr
  set Sf := ∑ l, c l * ip g (f l) (f l)
  set κ := pb w n τ
  set W := w + 4 * τ
  have h3 : W / κ ≤ -ip g J J := by rw [div_le_iff₀ hb0]; linarith
  have h4 : Sf = θ * (-ip g J J - W / κ) := by
    have h5 : κ * Sf = κ * (θ * (-ip g J J - W / κ)) := by
      rw [h2]; field_simp
    exact mul_left_cancel₀ hb0.ne' h5
  have h5 := mul_le_mul_of_nonneg_left (b3.trans h3) (sub_nonneg.2 h1)
  have h6 := mul_le_mul_of_nonneg_left b3 h0
  rw [h4]
  linarith

lemma tsupport_mul_sub_left {a b : Pt 4 → ℝ} : tsupport (fun x => a x * b x) ⊆ tsupport a :=
  closure_mono fun _ hy => left_ne_zero_of_mul hy

lemma tsupport_mul_sub_right {a b : Pt 4 → ℝ} : tsupport (fun x => a x * b x) ⊆ tsupport b :=
  closure_mono fun _ hy => right_ne_zero_of_mul hy

/-! ## 2. The constants -/

/-- The error allowed near a fluid. -/
def omE (M τ : ℝ) : ℝ := τ ^ 3 / (16384 * (M ^ 3) ^ 8)
/-- The constant `K(M)`. -/
def KE (M : ℝ) : ℝ := 1000 * (max M 1) ^ 8

lemma KE_const : IsConst KE := by
  refine ⟨fun M M' h => ?_, fun M => ?_⟩
  · have h1 := max_le_max_right (1:ℝ) h
    have h2 : (0:ℝ) ≤ max M 1 := by positivity
    show 1000 * (max M 1) ^ 8 ≤ 1000 * (max M' 1) ^ 8
    gcongr
  · have h1 : (1:ℝ) ≤ (max M 1) ^ 8 := one_le_pow₀ (le_max_right _ _)
    show 1 ≤ 1000 * (max M 1) ^ 8
    linarith

lemma omE_pos (M τ : ℝ) (hM : 1 ≤ M) (hτ : 0 < τ) : 0 < omE M τ := by
  have : 0 < M := by linarith
  unfold omE; positivity

/-! ## 3. The decomposition -/

/-- **P5.** -/
theorem decompExact : DecompExact := by
  refine ⟨omE, KE, KE_const, omE_pos, ?_⟩
  intro Ω U p w n g T J L₀ S₀ S₁ M τ hΩ hp hw hn hg hT hJ hs hU hUΩ hL₀ hS₀ hS₁ h01 h02 h03 hM hτ hsmall hnear
  have hK : KE M = 1000 * M ^ 8 := by rw [KE, max_eq_left hM]
  simp only [hK] at hsmall ⊢
  have hF : PField Ω p w n g T J := ⟨hp, hw, hn, hg, hT, hJ, hs⟩
  have hM0 : 0 < M := by linarith
  have hM8 : (1:ℝ) ≤ M ^ 8 := one_le_pow₀ hM
  have hsq0 := Real.sqrt_nonneg τ
  have hτ1 : τ ≤ 1 := by
    have h1 : √τ ≤ 1 := by nlinarith
    calc τ = √τ ^ 2 := (Real.sq_sqrt hτ.le).symm
      _ ≤ 1 := pow_le_one₀ hsq0 h1
  have hIU : interior S₀ ⊆ U := interior_subset.trans (h02.trans h03)
  have hI : interior S₀ ⊆ Ω := hIU.trans hUΩ
  -- cutoff functions
  obtain ⟨θ, t1, t2, t3, t4, V₁, -, t6, t7⟩ := exists_cutoff hS₁ hU h03
  obtain ⟨ζ, z1, z2, z3, z4, V₀, z5, z6, z7⟩ := exists_cutoff hL₀ (isOpen_interior (s := S₀)) h01
  obtain ⟨ξ, x1, x2, x3, x4, V₂, -, x6, x7⟩ := exists_cutoff z3 (isOpen_interior (s := S₀)) z4
  obtain ⟨N, S₂', ff, Mf, τf, f1, f2, f3, f4, hfar⟩ := (hF.mono hUΩ).far hU t3 t4
  set S₂ := S₂' ∪ tsupport θ with hS₂
  have hS₂c : IsCompact S₂ := f1.union t3
  have hS₂U : S₂ ⊆ U := Set.union_subset f2 t4
  have hS₁θ : S₁ ⊆ tsupport θ := fun x hx => subset_tsupport _ (by simp [t7 x (t6 hx)])
  obtain ⟨Mv, τv, v1, v2, hval⟩ := hF.compact hΩ hS₂c (hS₂U.trans hUΩ)
  have hMv3 : (1:ℝ) ≤ Mv ^ 3 := one_le_pow₀ v1
  refine ⟨N, S₂, 1000 * M ^ 8 + Mf + 2 * Mv ^ 3, min (τ / 2) (min τf τv), ff, hS₂c, hS₁θ.trans Set.subset_union_right,
    hS₂U, by linarith, by positivity, fun τ' hτ' hτ'0 => ?_⟩
  have q1 : τ' ≤ τ / 2 := (hτ'0.trans_le (min_le_left _ _)).le
  have q2 : τ' < τf := hτ'0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have q3 : τ' < τv := hτ'0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have q4 : τ' ≤ 1 := by linarith
  have hFI := hF.mono hI
  obtain ⟨fn, Cn, n1, n2⟩ := near_exact hFI.sp hFI.sw hFI.sn hFI.sg hFI.sT hFI.sJ hFI.strict hM hτ hsmall
    (fun x hx => hnear x (interior_subset hx)) hτ' q1
  obtain ⟨Cf, c1, c2, c3, c4, c5⟩ := hfar τ' hτ' q2
  -- the terms
  let f : Idx12 → Pt 4 → Vec4 := fun l x => ξ x • fn l x
  let C : Idx12 → Pt 4 → ℝ := fun l x => θ x * (ζ x * Cn l x)
  let D : Fin N → Pt 4 → ℝ := fun i x => θ x * ((1 - ζ x) * Cf i x)
  have hCθ : ∀ l, tsupport (C l) ⊆ tsupport θ := fun l => tsupport_mul_sub_left
  have hCζ : ∀ l, tsupport (C l) ⊆ tsupport ζ := fun l => tsupport_mul_sub_right.trans tsupport_mul_sub_left
  have hDθ : ∀ i, tsupport (D i) ⊆ tsupport θ := fun i => tsupport_mul_sub_left
  have hDf : ∀ i, tsupport (D i) ⊆ tsupport (Cf i) := fun i => tsupport_mul_sub_right.trans tsupport_mul_sub_right
  have hfξ : ∀ l, ∀ x ∈ tsupport ζ, f l x = fn l x := fun l x hx => by
    show ξ x • fn l x = fn l x
    rw [x7 x (x6 hx), one_smul]
  have hζ0 : ∀ x, x ∉ tsupport ζ → ζ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hC0 : ∀ l x, 0 ≤ C l x := fun l x => by
    by_cases h1 : x ∈ tsupport ζ
    · exact mul_nonneg (t2 x).1 (mul_nonneg (z2 x).1 ((n2 x (z4 h1)).2 l).1)
    · simp [C, hζ0 x h1]
  have hD0 : ∀ i x, 0 ≤ D i x := fun i x =>
    mul_nonneg (t2 x).1 (mul_nonneg (by linarith [(z2 x).2]) (c3 x i))
  -- the identities
  have hidn : ∀ x, pb (w x) (n x) τ' • ∑ l, C l x • dyad (f l x)
      = (θ x * ζ x) • presid (p x) (w x) (n x) τ' (g x) (T x) (J x) := by
    intro x
    by_cases h1 : x ∈ tsupport ζ
    · rw [(n2 x (z4 h1)).1, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hfξ l x h1, smul_smul, smul_smul, smul_smul]
      congr 1
      simp only [C]; ring
    · simp [C, hζ0 x h1]
  have hidf : ∀ x, pb (w x) (n x) τ' • ∑ i, D i x • dyad (ff i)
      = (θ x * (1 - ζ x)) • presid (p x) (w x) (n x) τ' (g x) (T x) (J x) := by
    intro x
    by_cases h1 : x ∈ tsupport θ
    · rw [c5 x h1, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, smul_smul, smul_smul]
      congr 1
      simp only [D]; ring
    · have h2 : θ x = 0 := image_eq_zero_of_notMem_tsupport h1
      simp [D, h2]
  have hid : ∀ x, pb (w x) (n x) τ' • (∑ l, C l x • dyad (f l x) + ∑ i, D i x • dyad (ff i))
      = θ x • presid (p x) (w x) (n x) τ' (g x) (T x) (J x) := fun x => by
    rw [smul_add, hidn, hidf, ← add_smul]; congr 1; ring
  refine ⟨θ, f, C, D, fun l => ⟨?_, ?_, (hCθ l).trans Set.subset_union_right⟩,
    fun i => ⟨?_, (hDθ i).trans Set.subset_union_right⟩, t2, fun x hx => t7 x (t6 hx), fun x hx => ⟨hid x, ?_⟩,
    fun l x hx => ?_, fun x hx i => ?_⟩
  · exact (contDiff_cutoff_smul isOpen_interior x1 x4 (n1 l).1).contDiffOn
  · exact (t1.mul (contDiff_cutoff_smul isOpen_interior z1 z4 (n1 l).2)).contDiffOn
  · exact (contDiff_cutoff_smul hU t1 t4 ((contDiffOn_const.sub z1.contDiffOn).mul (c1 i))).contDiffOn
  · -- admissible on `S₂`
    have hst := hs x (hUΩ (hS₂U hx))
    obtain ⟨hv, hv'⟩ := hval x hx
    obtain ⟨b1, b2, -⟩ := pb_bounds v1 hv hst.w_pos hst.n_pos hτ' q4
    have hr := room_bound (c := Sum.elim (fun l => C l x) fun i => D i x) (f := Sum.elim (fun l => f l x) ff)
      hst v1 hv hτ' q4 (t2 x).1 (t2 x).2 (hv' τ' hτ' q3).2 (by
        rw [Fintype.sum_sum_type]; simpa only [Sum.elim_inl, Sum.elim_inr] using hid x)
    set B := 1000 * M ^ 8 + Mf + 2 * Mv ^ 3 with hB
    have hMv0 : 0 < Mv := by linarith
    have hB1 : 1000 * M ^ 8 ≤ B := by linarith
    have hB2 : Mf ≤ B := by linarith
    have hB3 : 2 * Mv ^ 3 ≤ B := by linarith
    have hB4 : Mv ≤ B := by
      have : Mv ≤ Mv ^ 3 := le_self_pow₀ v1 (by norm_num)
      linarith
    have hB5 : B⁻¹ ≤ (Mv ^ 3)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    refine ⟨hst.lor, hv.g_le.mono hB4, hv.inv_le.mono hB4, hv.J_le.mono hB4, ?_, ?_, hB5.trans b1, b2.trans hB3,
      ?_, ?_, hB5.trans hr⟩
    · rintro (l | i) hl
      · have h1 := hCζ l hl
        simp only [Sum.elim_inl, hfξ l x h1]
        exact ((n2 x (z4 h1)).2 l).2.1.mono hB1
      · have h1 := hDf i hl
        exact (c4 x (c2 i h1) i h1).1.mono hB2
    · rintro (l | i) hl
      · have h1 := hCζ l hl
        simp only [Sum.elim_inl, hfξ l x h1]
        exact (inv_anti₀ (by positivity) hB1).trans ((n2 x (z4 h1)).2 l).2.2.1
      · have h1 := hDf i hl
        exact (inv_anti₀ (by linarith) hB2).trans (c4 x (c2 i h1) i h1).2
    · rintro (l | i)
      exacts [hC0 l x, hD0 i x]
    · rintro (l | i) hl
      · exact image_eq_zero_of_notMem_tsupport (f := C l) hl
      · exact image_eq_zero_of_notMem_tsupport (f := D i) hl
  · -- the near terms, with the constant `K(M)`
    have hxζ := hCζ l hx
    have hxI := z4 hxζ
    have hst := hs x (hI hxI)
    obtain ⟨hv, -⟩ := hnear x (interior_subset hxI)
    obtain ⟨b1, b2, -⟩ := pb_bounds hM hv hst.w_pos hst.n_pos hτ' q4
    have hx2 : x ∈ S₂ := Or.inr (hCθ l hx)
    have hr := room_bound (c := fun l => C l x) (f := fun l => f l x)
      hst hM hv hτ' q4 (mul_nonneg (t2 x).1 (z2 x).1) ((mul_le_of_le_one_left (z2 x).1 (t2 x).2).trans (z2 x).2)
      ((hval x hx2).2 τ' hτ' q3).2 (hidn x)
    have hB3 : 2 * M ^ 3 ≤ 1000 * M ^ 8 := by
      have : M ^ 3 ≤ M ^ 8 := pow_le_pow_right₀ hM (by norm_num)
      linarith
    have hB4 : M ≤ 1000 * M ^ 8 := by
      have : M ≤ M ^ 8 := le_self_pow₀ hM (by norm_num)
      linarith
    have hB5 : (1000 * M ^ 8)⁻¹ ≤ (M ^ 3)⁻¹ := inv_anti₀ (by positivity) (by
      have : 0 < M ^ 3 := by positivity
      linarith)
    refine ⟨⟨hst.lor, hv.g_le.mono hB4, hv.inv_le.mono hB4, hv.J_le.mono hB4, fun l' _ => ?_, fun l' _ => ?_,
      hB5.trans b1, b2.trans hB3, fun l' => hC0 l' x, fun l' hl' => image_eq_zero_of_notMem_tsupport hl', hB5.trans hr⟩,
      ?_, ?_⟩
    · simp only [hfξ l' x hxζ]
      exact ((n2 x hxI).2 l').2.1
    · simp only [hfξ l' x hxζ]
      exact ((n2 x hxI).2 l').2.2.1
    · rw [hfξ l x hxζ]
      exact ((n2 x hxI).2 l).2.2.2.2
    · rw [hfξ l x hxζ]
      refine le_trans ?_ ((n2 x hxI).2 l).2.2.2.1
      have h1 := ((n2 x hxI).2 l).1
      have h2 : C l x ≤ Cn l x := by
        show θ x * (ζ x * Cn l x) ≤ Cn l x
        rw [← mul_assoc]
        exact mul_le_of_le_one_left h1 ((mul_le_of_le_one_left (z2 x).1 (t2 x).2).trans (z2 x).2)
      have h3 := Real.sqrt_le_sqrt h2
      linarith
  · -- no far term near `L₀`
    refine notMem_tsupport_iff_eventuallyEq.2 ?_
    filter_upwards [z5.mem_nhds (z6 hx)] with y hy
    simp [D, z7 y hy]

end P5

/-- **P5.** -/
theorem decompExact : DecompExact := P5.decompExact

end Exact
end Flexibility
