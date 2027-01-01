import Flex.RadShockStatement
import Flex.RadStageAlg
import Flex.RadStageTerms

/-!
# Stage with a variable parameter, part 3: `NearStage`

`nearStage : NearStage`, without hypotheses. A cut-off function `ψ`, equal to 1 on `L`, with support in `S`;
`λ' = λ (1 - (15/16) ψ)`; `χ = 0` for `ψ ≤ 0.6`, `χ = 1` for `ψ ≥ 0.7`. The twelve terms of `rad_decomp` remove
`(λ - λ') X + χ E(λ)`, so the new deviation is `(1 - χ) E(λ)` up to a small error (`dev_after`). Where `χ < 1`, `λ' ≥ λ/4`, so the
new deviation is small against `λ'²`, and the new state is strict by `near_strict`. In the tube outside `S` the same argument
applies with `λ' = λ`, `χ = 0`; outside the tube nothing changes.
-/

open Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
namespace Stg
open Exact Exact.P5

/-! ## 1. The cut-off functions -/

/-- `χ` as a function of `ψ`. -/
def chi (y : ℝ) : ℝ := Real.smoothTransition (10 * y - 6)

lemma chi_smooth : ContDiff ℝ ∞ chi :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
lemma chi_nonneg (y : ℝ) : 0 ≤ chi y := Real.smoothTransition.nonneg _
lemma chi_le_one (y : ℝ) : chi y ≤ 1 := Real.smoothTransition.le_one _
lemma chi_zero {y : ℝ} (h : y ≤ 3 / 5) : chi y = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
lemma chi_one {y : ℝ} (h : 7 / 10 ≤ y) : chi y = 1 := Real.smoothTransition.one_of_one_le (by linarith)

/-- The new parameter. -/
def lamNew (lam ψ : Pt 4 → ℝ) (x : Pt 4) : ℝ := lam x * (1 - 15 / 16 * ψ x)

lemma lamNew_pos {lam ψ : Pt 4 → ℝ} {x : Pt 4} (hl : 0 < lam x) (h1 : ψ x ≤ 1) : 0 < lamNew lam ψ x :=
  mul_pos hl (by linarith)

lemma lamNew_le {lam ψ : Pt 4 → ℝ} {x : Pt 4} (hl : 0 < lam x) (h0 : 0 ≤ ψ x) : lamNew lam ψ x ≤ lam x :=
  mul_le_of_le_one_right hl.le (by linarith)

/-- `χ λ ≤ 2 (λ - λ')`. -/
lemma chi_mul_le {lam ψ : Pt 4 → ℝ} {x : Pt 4} (hl : 0 < lam x) (h0 : 0 ≤ ψ x) :
    chi (ψ x) * lam x ≤ 2 * (lam x - lamNew lam ψ x) := by
  have h1 : lam x - lamNew lam ψ x = 15 / 16 * (ψ x * lam x) := by rw [lamNew]; ring
  have h2 : 0 ≤ ψ x * lam x := mul_nonneg h0 hl.le
  rw [h1]
  by_cases h : ψ x ≤ 3 / 5
  · rw [chi_zero h]; linarith
  · have h3 := mul_le_mul_of_nonneg_right (chi_le_one (ψ x)) hl.le
    have h4 : 3 / 5 * lam x ≤ ψ x * lam x := mul_le_mul_of_nonneg_right (not_le.1 h).le hl.le
    linarith

/-- Where `χ < 1`, the parameter goes down at most by the factor 4. -/
lemma quarter_le {lam ψ : Pt 4 → ℝ} {x : Pt 4} (hl : 0 < lam x) (h : ψ x < 7 / 10) : lam x / 4 ≤ lamNew lam ψ x := by
  have h1 : ψ x * lam x ≤ 7 / 10 * lam x := mul_le_mul_of_nonneg_right h.le hl.le
  have h2 : lamNew lam ψ x = lam x - 15 / 16 * (ψ x * lam x) := by rw [lamNew]; ring
  rw [h2]; linarith

/-! ## 2. The constants -/

/-- The bound of the deviation that is allowed, divided by `λ³`. -/
def cSt (κ : ℝ → ℝ) (M : ℝ) : ℝ := min (1 / (65536 * M ^ 8)) (κ (6 * M) / 32)

lemma cSt_pos {κ : ℝ → ℝ} (hκ : ∀ M, 1 ≤ M → 0 < κ M) {M : ℝ} (hM : 1 ≤ M) : 0 < cSt κ M := by
  have h1 := hκ (6 * M) (by linarith)
  have h2 : 0 < M := by linarith
  unfold cSt; positivity

lemma KE_eq {M : ℝ} (hM : 1 ≤ M) : KE M = 1000 * M ^ 8 := by rw [KE, max_eq_left hM]

/-- From `K √λ ≤ 1` with `K ≥ 1`: `λ ≤ 1`. -/
lemma le_one_of_sqrt {K l : ℝ} (hK : 1 ≤ K) (hl : 0 < l) (h : K * √l ≤ 1) : l ≤ 1 := by
  have h0 := Real.sqrt_nonneg l
  have h1 : √l ≤ 1 := (le_mul_of_one_le_left h0 hK).trans h
  calc l = √l ^ 2 := (Real.sq_sqrt hl.le).symm
    _ ≤ 1 := pow_le_one₀ h0 h1

/-- The new deviation is small against `λ'²` where it is not reset. -/
lemma small_old {κ c l l' : ℝ} (hκ : 0 < κ) (hc : c ≤ κ / 32) (hl : 0 < l) (hl1 : l ≤ 1) (h : l / 4 ≤ l') :
    c * l ^ 3 ≤ κ * l' ^ 2 / 2 := by
  have h1 : l ^ 3 ≤ l ^ 2 := pow_le_pow_of_le_one hl.le hl1 (by norm_num)
  have h2 : (l / 4) ^ 2 ≤ l' ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  calc c * l ^ 3 ≤ κ / 32 * l ^ 3 := by gcongr
    _ ≤ κ / 32 * l ^ 2 := by gcongr
    _ = κ * (l / 4) ^ 2 / 2 := by ring
    _ ≤ κ * l' ^ 2 / 2 := by gcongr

/-! ## 3. The stage -/

/-- The factor `1 - χ` does not increase bounds. -/
lemma mle_one_sub {A : Mat4} {B c : ℝ} (h : MLe A B) (h0 : 0 ≤ c) (h1 : c ≤ 1) : MLe ((1 - c) • A) B := fun a b => by
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (h a b)

/-- One stage with a variable parameter. -/
theorem nearStage : NearStage := by
  classical
  obtain ⟨H, hH, hnear⟩ := near_terms_fun (termExactT (patchExact nullGeometry oscOde)) (Finset.univ : Finset Idx12)
  obtain ⟨κ, hκ, hstr⟩ := near_strict
  have hH0 : ∀ M, 0 < H M := fun M => by have := hH.2 M; linarith
  have hKE0 : ∀ M, 0 < KE M := fun M => by have := KE_const.2 M; linarith
  refine ⟨cSt κ, fun M => H (KE M) * KE M, ⟨fun M M' h => ?_, fun M => ?_⟩, fun M hM => cSt_pos hκ hM, ?_⟩
  · exact mul_le_mul (hH.1 (KE_const.1 h)) (KE_const.1 h) (hKE0 _).le (hH0 _).le
  · exact one_le_mul_of_one_le_of_one_le (hH.2 _) (KE_const.2 M)
  intro M b Ω p w n lam g J L S hM hΩ hF hS hlam hx hL hSc hLS hSU
  have hM0 : 0 < M := by linarith
  have hA1 : 1 ≤ KE M := KE_const.2 M
  have hκ6 : 0 < κ (6 * M) := hκ _ (by linarith)
  have hSΩ : S ⊆ Ω := hSU.trans Set.inter_subset_left
  have hSb : ∀ x ∈ S, x 0 < b := fun x h => (hSU h).2
  have hlor : ∀ x ∈ Ω, IsLorentzian (g x) ∧ NullG (g x) := fun x h => ⟨(hS.strict x h).lor, (hS.strict x h).null⟩
  have hdet : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x h => (hlor x h).1.isUnit_det.ne_zero
  have hTs := (contDiffOn_energy std hΩ hS.smooth_g hdet).1
  have hPF : PField Ω p w n g (energy std g) J :=
    ⟨hS.smooth_p, hS.smooth_w, hS.smooth_n, hS.smooth_g, hTs, hS.smooth_J, hS.strict⟩
  -- the size
  have hsz : ∀ x ∈ Ω, H (KE M) * (KE M * √(lam x)) ≤ 1 := fun x h => by rw [← mul_assoc]; exact (hx x h).2.1
  have hsz' : ∀ x, 0 ≤ KE M * √(lam x) := fun x => mul_nonneg (hKE0 M).le (Real.sqrt_nonneg _)
  have hsz1 : ∀ x ∈ Ω, KE M * √(lam x) ≤ 1 := fun x h => (le_mul_of_one_le_left (hsz' x) (hH.2 _)).trans (hsz x h)
  have hl1 : ∀ x ∈ Ω, lam x ≤ 1 := fun x h => le_one_of_sqrt hA1 (hx x h).1 (hsz1 x h)
  -- the new parameter
  obtain ⟨ψ, t1, t2, -, t4, V, -, t6, t7⟩ := exists_cutoff hL (isOpen_interior (s := S)) hLS
  have hψS : ∀ x, x ∉ S → ψ x = 0 := fun x h =>
    image_eq_zero_of_notMem_tsupport fun h' => h (interior_subset (t4 h'))
  have hsm' : ContDiffOn ℝ ∞ (lamNew lam ψ) Ω :=
    hlam.mul (contDiffOn_const.sub (contDiffOn_const.mul t1.contDiffOn))
  have hoff : ∀ x, ψ x = 0 → lamNew lam ψ x = lam x := fun x h => by rw [lamNew, h]; ring
  have hpos' : ∀ x ∈ Ω, 0 < lamNew lam ψ x := fun x h => lamNew_pos (hx x h).1 (t2 x).2
  have hle' : ∀ x ∈ Ω, lamNew lam ψ x ≤ lam x := fun x h => lamNew_le (hx x h).1 (t2 x).1
  refine ⟨lamNew lam ψ, hsm', fun x h => ⟨hpos' x h, hle' x h⟩, fun x h => ?_, fun x h => hoff x (hψS x h), ?_⟩
  · rw [lamNew, t7 x (t6 h)]; ring
  intro e he
  -- the decomposition
  obtain ⟨f, C, hfC, hC0, hdec⟩ := rad_decomp hPF hlam hsm' (χ := fun x => chi (ψ x)) (chi_smooth.comp t1).contDiffOn hM
    (fun x h => ⟨(hx x h).1, by rw [← KE_eq hM]; exact hsz1 x h, (hx x h).2.2.1, (hx x h).2.2.2.mono (by
      have h1 : cSt κ M ≤ 1 / (65536 * M ^ 8) := min_le_left _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos (hx x h).1 3).le
      rwa [one_div_mul_eq_div] at h2)⟩)
    (fun x h => ⟨hpos' x h, hle' x h, chi_nonneg _, chi_le_one _, chi_mul_le (hx x h).1 (t2 x).1⟩)
  have hCS : ∀ l, tsupport (C l) ⊆ S := fun l => by
    refine (closure_mono fun x h => ?_ : tsupport (C l) ⊆ tsupport ψ).trans (t4.trans interior_subset)
    intro h0
    exact h (hC0 x (hoff x h0) (chi_zero (by rw [h0]; norm_num)) l)
  have hbs : ContDiffOn ℝ ∞ (fun x => pb (w x) (n x) (lamNew lam ψ x)) Ω := (hS.smooth_w.add hsm').div (hPF.sn.pow 2) hPF.sn2
  -- the accuracy
  have htΩ : tube S b ⊆ Ω := tube_subset hF hSΩ
  have hSt : S ⊆ tube S b := fun x h => subset_tube h (hSb x h).le
  obtain ⟨m, hm0, hm⟩ := exists_pos_lower (tube_compact hSc b) (hsm'.continuousOn.mono htΩ) fun x h => hpos' x (htΩ h)
  set t : ℝ := min e (min (32 * (3 * M))⁻¹ (κ (6 * M) * m ^ 2 / 2)) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ e := min_le_left _ _
  have ht2 : t ≤ (32 * (3 * M))⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have ht3 : t ≤ κ (6 * M) * m ^ 2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have ht4 : (32 * (3 * M))⁻¹ ≤ (32 * M)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have ht5 : (32 * (3 * M))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set e' : ℝ := t / ((1 + 64 * M ^ 3) * (1 + 16 * M ^ 2)) with he'
  have he0 : 0 < e' := by positivity
  have hM3 : 0 < M ^ 3 := by positivity
  have hM2 : 0 < M ^ 2 := by positivity
  have he2 : (1 + 64 * M ^ 3) * ((1 + 16 * M ^ 2) * e') = t := by rw [he']; field_simp
  have he4 : e' ≤ (1 + 16 * M ^ 2) * e' := le_mul_of_one_le_left he0.le (by linarith)
  have he3 : (1 + 16 * M ^ 2) * e' ≤ t := by
    rw [← he2]; exact le_mul_of_one_le_left (by positivity) (by linarith)
  have he5 : e' ≤ t := he4.trans he3
  obtain ⟨g', J', hmove, hstep⟩ := hnear (KE M) M b (fun x => KE M * √(lam x)) Ω S g J
    (fun x => pb (w x) (n x) (lamNew lam ψ x)) f C hA1 hM (fun x h => ⟨hsz' x, hsz x (hSΩ h)⟩)
    ⟨hΩ, hF, hS.smooth_g, hS.smooth_J, hbs, hlor⟩ hSc hSΩ hSb (fun l => ⟨(hfC l).1, (hfC l).2, hCS l⟩)
    (fun x h => (hx x (hSΩ h)).2.2.1.J_le) (fun l x h => by
      obtain ⟨-, d2, d3⟩ := hdec x (hSΩ (hCS l h))
      rw [KE_eq hM]
      exact ⟨d2 _ fun l' h' => image_eq_zero_of_notMem_tsupport h', (d3 l).1, (d3 l).2⟩) e' he0
  -- the new deviation
  have key : ∀ x ∈ Ω, x 0 < b → ∀ B, MLe ((1 - chi (ψ x)) • dev p w n lam g J x) B →
      MLe (dev p w n (lamNew lam ψ) g' J' x) (B + t) := fun x hxΩ hxb B hB => by
    have hv := (hx x hxΩ).2.2.1
    have hc := (hmove.close x hxΩ hxb).1.mono he4
    have hl' : lamNew lam ψ x ≤ 1 := (hle' x hxΩ).trans (hl1 x hxΩ)
    have he6 : (1 + 16 * M ^ 2) * e' ≤ (32 * M)⁻¹ := he3.trans (ht2.trans ht4)
    rw [← he2]
    by_cases hxS : x ∈ S
    · exact dev_after hM hv (hlor x hxΩ).1 (hmove.lorentz x hxΩ).1 (hpos' x hxΩ) hl' (hdec x hxΩ).1 hc he6
        ((hstep x hxS).1.tensor.mono he4) hB
    · obtain ⟨-, -, q, -⟩ := hmove.quiet_step hxΩ hxb hxS hv.J_le (pb (w x) (n x) (lamNew lam ψ x))
      have h0 := hψS x hxS
      refine dev_after (R := 0) (χ := chi (ψ x)) hM hv (hlor x hxΩ).1 (hmove.lorentz x hxΩ).1 (hpos' x hxΩ) hl' ?_ hc he6
        q.tensor hB
      rw [hoff x h0, chi_zero (by rw [h0]; norm_num)]
      simp
  have hreset : ∀ x ∈ Ω, x 0 < b → 7 / 10 ≤ ψ x → MLe (dev p w n (lamNew lam ψ) g' J' x) t := fun x hxΩ hxb h => by
    have h1 := key x hxΩ hxb 0 (by
      rw [chi_one h, sub_self, zero_smul]; intro a c; simp)
    rwa [zero_add] at h1
  -- the new state is strict
  have hsymm' : ∀ x ∈ Ω, (energy std g' x).IsSymm := fun x hxΩ => by
    have hx' := hΩ.mem_nhds hxΩ
    refine energy_isSymm std ((hmove.smooth_g.contDiffAt hx').of_le (WithTop.coe_le_coe.2 le_top)) ?_
      (hmove.lorentz x hxΩ).1.isUnit_det.ne_zero
    filter_upwards [hx'] with y hy using (hmove.lorentz y hy).1.symm
  have hJ' : ∀ x ∈ Ω, VLe (J' x) (3 * M) := fun x hxΩ => by
    have hv := (hx x hxΩ).2.2.1
    by_cases hxS : x ∈ S
    · intro a
      have h1 : J' x a = J x a + (J' x - J x) a := by simp
      rw [h1]
      have h2 := (hstep x hxS).2.cur a
      have h3 := hsz x hxΩ
      have h4 := hv.J_le a
      exact (abs_add_le _ _).trans (by linarith)
    · rw [hmove.off_J x hxS]; exact hv.J_le.mono (by linarith)
  have hst' : ∀ x ∈ tube S b, x 0 < b → PStrict (p x) (w x) (n x) (g' x) (energy std g' x) (J' x) := fun x hxt hxb => by
    have hxΩ := htΩ hxt
    have hs := hS.strict x hxΩ
    have hv := ((hx x hxΩ).2.2.1.mono hM (by linarith : M ≤ 3 * M)).after (by linarith) hs.lor (hmove.lorentz x hxΩ).1
      ((hmove.close x hxΩ hxb).1.mono (he5.trans ht2)) (hJ' x hxΩ)
    rw [show 2 * (3 * M) = 6 * M by ring] at hv
    have hm1 : m ^ 2 ≤ lamNew lam ψ x ^ 2 := pow_le_pow_left₀ hm0.le (hm x hxt) 2
    have hm2 : κ (6 * M) * m ^ 2 / 2 ≤ κ (6 * M) * lamNew lam ψ x ^ 2 / 2 := by gcongr
    have hdev : MLe (dev p w n (lamNew lam ψ) g' J' x) (κ (6 * M) * lamNew lam ψ x ^ 2) := by
      by_cases h : 7 / 10 ≤ ψ x
      · refine (hreset x hxΩ hxb h).mono ?_
        have : 0 ≤ κ (6 * M) * lamNew lam ψ x ^ 2 := by positivity
        linarith
      · have h1 := small_old (c := cSt κ M) hκ6 (min_le_right _ _) (hx x hxΩ).1 (hl1 x hxΩ)
          (quarter_le (hx x hxΩ).1 (not_le.1 h))
        refine (key x hxΩ hxb _ (mle_one_sub (hx x hxΩ).2.2.2 (chi_nonneg _) (chi_le_one _))).mono ?_
        linarith
    exact hstr (6 * M) (p x) (w x) (n x) (lamNew lam ψ x) (g' x) (energy std g' x) (J' x) (by linarith)
      (hmove.lorentz x hxΩ).1 (hmove.lorentz x hxΩ).2 (hsymm' x hxΩ) ((hmove.trace x hxΩ hxb).trans hs.trace) hs.w_pos
      hs.n_pos hv (hpos' x hxΩ) ((hle' x hxΩ).trans (hl1 x hxΩ)) hdev
  refine ⟨g', J', ⟨hS.smooth_p.mono Set.inter_subset_left, hS.smooth_w.mono Set.inter_subset_left,
    hS.smooth_n.mono Set.inter_subset_left, hmove.toMove.smooth_g, hmove.toMove.smooth_J, ?_, fun x h => ?_⟩,
    hmove.mono subset_rfl (he5.trans ht1), fun x h => p4_size_mono (hstep x h).2 ?_, fun x h => ?_, fun x hxΩ hxb => ?_⟩
  · exact hmove.toMove.conserved std (hΩ.inter (isOpen_level b)) (hS.smooth_g.mono Set.inter_subset_left)
      (hS.smooth_J.mono Set.inter_subset_left) (fun x h => (hlor x h.1).1) fun x h => hS.conserved x h.1
  · by_cases hxt : x ∈ tube S b
    · exact hst' x hxt h.2
    · have h1 := hmove.eventually_eq hΩ hSc h.1 h.2 hxt
      rw [(energy_congr std h1).1, h1.self_of_nhds, hmove.off_J x fun h' => hxt (hSt h')]
      exact hS.strict x h.1
  · rw [mul_assoc]; linarith
  · have hxS := interior_subset (hLS h)
    exact (hreset x (hSΩ hxS) (hSb x hxS) (by rw [t7 x (t6 h)]; norm_num)).mono ht1
  · by_cases h : 7 / 10 ≤ ψ x
    · exact Or.inl ((hreset x hxΩ hxb h).mono ht1)
    · refine Or.inr ⟨quarter_le (hx x hxΩ).1 (not_le.1 h), fun B hB => ?_⟩
      exact (key x hxΩ hxb B (mle_one_sub hB (chi_nonneg _) (chi_le_one _))).mono (by linarith)

end Stg

/-- **P1.** The proposition of Package 1, without hypotheses. -/
theorem nearStage : NearStage := Stg.nearStage

end RadShock
end Flexibility
