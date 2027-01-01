import Flex.ExactTerms

/-!
# Stage with a variable parameter, part 2: the twelve near terms with a size that depends on the point

`near_terms_fun` is `near_terms` of `ExactTerms.lean` with a function `ψ(x)` instead of the constant `ψ`. All estimates in that
proof are made at one point, so the proof is the same.
-/

open Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
namespace Stg
open Exact

/-- **The near terms in `s`, one after the other, with a size `ψ(x)`.** `H` depends on the set `s`. `B` bounds `J` on all of
`S` and enters only the accuracy. The change of `J` and of the second derivatives at `x` is at most `H(M) ψ(x) + e`. -/
theorem near_terms_fun (hT : TermExactT) {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    ∃ H : ℝ → ℝ, IsConst H ∧ ∀ (M B b : ℝ) (ψ : Pt 4 → ℝ) (Ω S : Set (Pt 4)) (g : Pt 4 → Mat4) (J : Pt 4 → Vec4) (β : Pt 4 → ℝ)
      (f : ι → Pt 4 → Vec4) (C : ι → Pt 4 → ℝ), 1 ≤ M → 1 ≤ B → (∀ x ∈ S, 0 ≤ ψ x ∧ H M * ψ x ≤ 1) → TData b Ω g J β →
      IsCompact S → S ⊆ Ω → (∀ x ∈ S, x 0 < b) →
      (∀ l, ContDiffOn ℝ ∞ (f l) Ω ∧ ContDiffOn ℝ ∞ (C l) Ω ∧ tsupport (C l) ⊆ S) → (∀ x ∈ S, VLe (J x) B) →
      (∀ l, ∀ x ∈ tsupport (C l), AdmN M (g x) (J x) (β x) (fun l => x ∈ tsupport (C l)) (fun l => f l x)
        (fun l => C l x) ∧ Trans M (J x) (f l x) ∧ |ip (g x) (J x) (f l x)| + √(C l x) ≤ ψ x) →
      ∀ e : ℝ, 0 < e → ∃ (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4), XMove Ω S b e g J g' J' ∧
        ∀ x ∈ S, StepErr std g J g' J' (β x) (∑ l ∈ s, C l x • dyad (f l x)) x e ∧
          StepSize std g J g' J' x (H M * ψ x + e) := by
  obtain ⟨Kt, Ht, hKt, hHt, hT⟩ := hT
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, p4const_const le_rfl, ?_⟩
    intro M B b ψ Ω S g J β f C hM hB hψ D hS hSΩ hSb hfC hJB hA e he
    refine ⟨g, J, XMove.refl he.le D.hg D.hJ D.lor, fun x hx => ⟨?_, p4_size_refl (by linarith [(hψ x hx).1])⟩⟩
    rw [Finset.sum_empty]; exact p4_err_refl he.le
  | insert l₀ s hls ih =>
    obtain ⟨H, hH, ih⟩ := ih
    have hA3 : IsConst fun M => gam (max M 1 + 2) :=
      p4const_comp gam_const (p4const_add p4const_max (p4const_const (by norm_num)))
    have hTc : IsConst fun M => Ht (2 * gam (max M 1 + 2) + 4 * max M 1) := p4const_comp hHt (p4const_add
      (p4const_mul (p4const_const (by norm_num)) hA3) (p4const_mul (p4const_const (by norm_num)) p4const_max))
    refine ⟨fun M => H M + Ht (2 * gam (max M 1 + 2) + 4 * max M 1) * (1 + 32 * gam (max M 1 + 2) ^ 2 * H M)
        + 1088 * gam (max M 1 + 2) ^ 7 * max M 1 * H M,
      p4const_add (p4const_add hH (p4const_mul hTc (p4const_add (p4const_const le_rfl) (p4const_mul (p4const_mul
        (p4const_const (by norm_num)) (p4const_pow hA3 2)) hH)))) (p4const_mul (p4const_mul (p4const_mul
        (p4const_const (by norm_num)) (p4const_pow hA3 7)) p4const_max) hH), ?_⟩
    intro M B b ψ Ω S g J β f C hM hB hψ D hS hSΩ hSb hfC hJB hA e he
    simp only [max_eq_left hM] at hψ ⊢
    have hM0 : 0 < M := by linarith
    set A := gam (M + 2) with hAdef
    have hA1 : 1 ≤ A := one_le_gam _
    have hA0 : 0 < A := by linarith
    have hMA : M + 2 ≤ A := le_gam _
    have hH1 : 1 ≤ H M := hH.2 M
    set T := Ht (2 * A + 4 * M) with hTdef
    have hT1 : 1 ≤ T := hHt.2 _
    have hT0 : 0 ≤ T := by linarith
    have q1 : ∀ x ∈ S, 0 ≤ T * (1 + 32 * A ^ 2 * H M) * ψ x := fun x hx => mul_nonneg (by positivity) (hψ x hx).1
    have q2 : ∀ x ∈ S, 0 ≤ 1088 * A ^ 7 * M * H M * ψ x := fun x hx => mul_nonneg (by positivity) (hψ x hx).1
    have q3 : ∀ x ∈ S, 0 ≤ H M * ψ x := fun x hx => mul_nonneg (by linarith) (hψ x hx).1
    have hψ2 : ∀ x ∈ S, H M * ψ x + T * (1 + 32 * A ^ 2 * H M) * ψ x + 1088 * A ^ 7 * M * H M * ψ x ≤ 1 := fun x hx =>
      le_trans (le_of_eq (by ring)) (hψ x hx).2
    -- the accuracies
    set e' := min e 1 with he'
    have he'0 : 0 < e' := lt_min he one_pos
    have he'e : e' ≤ e := min_le_left _ _
    have he'1 : e' ≤ 1 := min_le_right _ _
    set W := 2 * (1 + 256 * A ^ 6 + 64 * A ^ 2 * T + A + 544 * A ^ 7 * M) with hW
    have hW0 : 0 < W := by positivity
    set e₁ := e' / W with he₁
    have he₁0 : 0 < e₁ := div_pos he'0 hW0
    have hWe : W * e₁ = e' := by rw [he₁]; field_simp
    have hsplit : W * e₁ = 2 * e₁ + 2 * (256 * A ^ 6 * e₁) + 2 * (64 * A ^ 2 * T * e₁) + 2 * (A * e₁)
      + 2 * (544 * A ^ 7 * M * e₁) := by rw [hW]; ring
    have p1 : 0 ≤ 256 * A ^ 6 * e₁ := by positivity
    have p2 : 0 ≤ 64 * A ^ 2 * T * e₁ := by positivity
    have p3 : 0 ≤ A * e₁ := by positivity
    have p4 : 0 ≤ 544 * A ^ 7 * M * e₁ := by positivity
    set e₂ := e' / (2 * (1 + 16 * (B + 2) ^ 2)) with he₂
    have he₂0 : 0 < e₂ := by positivity
    have he₂a : (1 + 16 * (B + 2) ^ 2) * e₂ = e' / 2 := by rw [he₂]; field_simp
    have p5 : 0 ≤ 16 * (B + 2) ^ 2 * e₂ := by positivity
    have hsm : e₁ ≤ A⁻¹ := by rw [← one_div, le_div_iff₀ hA0]; linarith
    obtain ⟨g₁, J₁, hm₁, hst₁⟩ := ih M B b ψ Ω S g J β f C hM hB (fun x hx => ⟨(hψ x hx).1, by
      have := q1 x hx; have := q2 x hx; have := hψ2 x hx; linarith⟩) D hS hSΩ hSb hfC hJB hA e₁ he₁0
    have hsub : tsupport (C l₀) ⊆ S := (hfC l₀).2.2
    have hJ₁ : ∀ x ∈ S, ∀ B', VLe (J x) B' → VLe (J₁ x) (B' + 2) := fun x hx B' hB' a => by
      have h1 : J₁ x a = J x a + (J₁ x - J x) a := by simp
      rw [h1]
      have h2 := (hst₁ x hx).2.cur a
      exact (abs_add_le _ _).trans (by linarith [hB' a, q1 x hx, q2 x hx, hψ2 x hx])
    have hA₁ : ∀ x ∈ tsupport (C l₀), Adm A (g₁ x) (J₁ x) (f l₀ x) (β x) (C l₀ x) := fun x hx => by
      have hxS := hsub hx
      have h0 := (hA l₀ x hx).1
      have h1 := admN_after s (by linarith : 1 ≤ M + 2) (h0.mono hM (by linarith)) (hm₁.lorentz x (hSΩ hxS)).1
        ((hm₁.close x (hSΩ hxS) (hSb x hxS)).1.mono hsm) (J' := J₁ x)
        ((hJ₁ x hxS M h0.J_le).mono hMA) (by
          have h2 := (hst₁ x hxS).1.norm
          rw [gtr_sum_dyad] at h2
          exact h2.trans hsm)
      have h2 := h1.adm hA1 (l := l₀) ⟨hx, hls⟩
      simpa only [ite_eq_right hls] using h2
    have hTr : ∀ x ∈ tsupport (C l₀), Trans (4 * M) (J₁ x) (f l₀ x) := fun x hx => by
      refine trans_perturb hA1 hM (hA₁ x hx) (hA l₀ x hx).2.1 (hst₁ x (hsub hx)).2.cur ?_
      have h1 : 544 * A ^ 7 * M * (H M * ψ x + e₁) = 1088 * A ^ 7 * M * H M * ψ x / 2 + 544 * A ^ 7 * M * e₁ := by ring
      rw [h1]; linarith [q1 x (hsub hx), q3 x (hsub hx), hψ2 x (hsub hx)]
    obtain ⟨g₂, J₂, hm₂, hst₂⟩ := hT (2 * A) (4 * M) b Ω g₁ J₁ (f l₀) β (C l₀) (by linarith) (by linarith) D.op D.fwd
      hm₁.smooth_g hm₁.smooth_J (hfC l₀).1 D.hβ (hfC l₀).2.1 hm₁.lorentz
      (hS.of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans hSΩ) (fun x hx => hSb x (hsub hx))
      (fun x hx => ⟨(hA₁ x hx).mono hA1 (by linarith), hTr x hx⟩) e₂ he₂0
    refine ⟨g₂, J₂, (hm₁.trans hm₂).mono (Set.union_subset subset_rfl hsub) (by linarith), fun x hx => ?_⟩
    have hxΩ := hSΩ hx
    have hxb := hSb x hx
    have r1 := q1 x hx
    have r2 := q2 x hx
    have r3 := q3 x hx
    have r4 := hψ2 x hx
    obtain ⟨s1, s2⟩ := hst₁ x hx
    have hsum : ∑ l ∈ insert l₀ s, C l x • dyad (f l x)
        = ∑ l ∈ s, C l x • dyad (f l x) + C l₀ x • dyad (f l₀ x) := by
      rw [Finset.sum_insert hls, add_comm]
    rw [hsum]
    by_cases hxi : x ∈ tsupport (C l₀)
    · obtain ⟨t1, t2, -⟩ := hst₂ x hxi
      have hx1 := hA₁ x hxi
      have hcl := (hm₁.close x hxΩ hxb).1
      refine ⟨p4_err_mono (s1.trans std t1 (F3b_trace hx1.f_le hx1.c_nonneg (F3b_amp_le hx1 hA1) hcl) p1)
        (by linarith), p4_size_mono (s2.trans std t2) ?_⟩
      have h1 := F3b_cross hA1 hx1.g_le hx1.J_le hx1.f_le he₁0.le (by linarith) hcl s2.cur
      have h2 := (hA l₀ x hxi).2.2
      have h3 : T * (|ip (g₁ x) (J₁ x) (f l₀ x)| + √(C l₀ x))
          ≤ T * (ψ x + 32 * A ^ 2 * (e₁ + (H M * ψ x + e₁))) := mul_le_mul_of_nonneg_left (by linarith) hT0
      rw [← hTdef]
      linarith
    · have h0 : C l₀ x = 0 := image_eq_zero_of_notMem_tsupport hxi
      obtain ⟨-, -, t1, t2⟩ := hm₂.quiet_step hxΩ hxb hxi (hJ₁ x hx B (hJB x hx)) (β x)
      rw [h0, zero_smul]
      refine ⟨p4_err_mono (s1.trans std t1 (e₂ := 0) (by simp [gtr]) le_rfl) (by linarith),
        p4_size_mono (s2.trans std t2) (by linarith)⟩

end Stg
end RadShock
end Flexibility
