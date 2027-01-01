import Flex.BoundaryState
import Flex.Master

/-!
# Boundary step, part 1e: one stage of the iteration, with the bounds in units

`master_step_scaled` is `master_step` with two additions: the change is supported in a given open set `U ⊇ S₁`, and at
every point a state of the class `M₁` goes to a state of the class `F(M₁)`, while the current changes by at most
`F(M₁) n(x)` and the second derivatives of the metric by at most `F(M₁) w(x)`.
-/

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

/-- The new `resid τ'` is `(1-θ)` times the old one, up to `ε`. (Part of the proof of `strict_after`.) -/
theorem split_small (L : Law) {I₀ : Set ℝ} (hI₀ : IsCompact I₀) (hI : I₀ ⊆ L.I) {M τ' ε : ℝ} (hM : 1 ≤ M)
    (hτ' : 0 < τ') (hε0 : 0 < ε) :
    ∃ η₀ > 0, ∀ (g T g' T' : Mat4) (J J' : Vec4) (θ : ℝ), IsLorentzian g → IsLorentzian g' →
      gtr g T ∈ I₀ → MLe g⁻¹ M → VLe J' M → MLe (g' - g) η₀ → |gtr g' T' - gtr g T| ≤ η₀ →
      MLe (T' - L.bfun τ' (gtr g T) • dyad J' - (T - L.bfun τ' (gtr g T) • dyad J
        - L.bfun τ' (gtr g T) • ((θ * (L.bfun τ' (gtr g T))⁻¹) • L.resid τ' g T J))) η₀ →
      MLe (L.resid τ' g' T' J' - (1 - θ) • L.resid τ' g T J) ε := by
  have hM0 : 0 < M := by linarith
  have cp : ContinuousOn L.p L.I := L.smooth_p.continuousOn
  have cn : ContinuousOn L.n L.I := L.smooth_n.continuousOn
  have cw : ContinuousOn L.w L.I := (L.smooth_ε.add L.smooth_p).continuousOn
  have cb : ContinuousOn (L.bfun τ') L.I :=
    (cw.add continuousOn_const).div (cn.pow 2) fun t ht => (pow_pos (L.n_pos t ht) 2).ne'
  obtain ⟨P, hP, bP⟩ := exists_bound hI₀ (cp.mono hI)
  set δ : ℝ := ε / (8 * M ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ * (8 * M ^ 2) = ε := by rw [hδ]; field_simp
  obtain ⟨δp, hδp, Np⟩ := near_compact L.isOpen_I hI₀ hI cp hδ0
  obtain ⟨δb, hδb, Nb⟩ := near_compact L.isOpen_I hI₀ hI cb hδ0
  have hPτ : 0 < P + τ' := by linarith
  set η₀ : ℝ := min (min (32 * M)⁻¹ (ε / 4)) (min (ε / (128 * M ^ 2 * (P + τ'))) (min δp δb)) with hη
  have a1 : η₀ ≤ (32 * M)⁻¹ := (min_le_left _ _).trans (min_le_left _ _)
  have a2 : η₀ ≤ ε / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have a3 : η₀ ≤ ε / (128 * M ^ 2 * (P + τ')) := (min_le_right _ _).trans (min_le_left _ _)
  have a5 : η₀ ≤ δp := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have a6 : η₀ ≤ δb := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have a0 : 0 < η₀ := by positivity
  have a9 : η₀ * (128 * M ^ 2 * (P + τ')) ≤ ε := (le_div_iff₀ (by positivity)).1 a3
  clear_value η₀ δ
  refine ⟨η₀, a0, ?_⟩
  intro g T g' T' J J' θ hg hg' ht hgi hJ' hgg htt hten
  have htI := hI ht
  obtain ⟨-, p1⟩ := Np _ ht _ (htt.trans a5)
  obtain ⟨-, b1⟩ := Nb _ ht _ (htt.trans a6)
  have hn := L.n_pos _ htI
  have hw := L.w_pos htI
  have hb : 0 < L.bfun τ' (gtr g T) := div_pos (by linarith) (by positivity)
  have hgi' : MLe g'⁻¹ (2 * M) := inv_bound hM hg.isUnit_det hg'.isUnit_det hgi (hgg.mono a1)
  have hsplit := H1_split L τ' θ g T g' T' J J' hb.ne'
  rw [hsplit, add_sub_cancel_left]
  have s1 := (H1_inv_diff hg.isUnit_det hg'.isUnit_det hgi hgi' hgg).smul (L.p (gtr g T) + τ')
  have s2 := hgi'.smul (L.p (gtr g T) - L.p (gtr g' T'))
  have s3 := hJ'.dyad.smul (L.bfun τ' (gtr g T) - L.bfun τ' (gtr g' T'))
  refine (((hten.add s1).add s2).add s3).mono ?_
  have r1 : |L.p (gtr g T) + τ'| ≤ P + τ' := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hτ']; linarith [bP _ ht]
  have r2 : |L.p (gtr g T) - L.p (gtr g' T')| ≤ δ := by rw [abs_sub_comm]; exact p1
  have r3 : |L.bfun τ' (gtr g T) - L.bfun τ' (gtr g' T')| ≤ δ := by rw [abs_sub_comm]; exact b1
  have q1 : |L.p (gtr g T) + τ'| * (32 * M ^ 2 * η₀) ≤ (P + τ') * (32 * M ^ 2 * η₀) := by gcongr
  have q2 : |L.p (gtr g T) - L.p (gtr g' T')| * (2 * M) ≤ δ * (2 * M) := by gcongr
  have q3 : |L.bfun τ' (gtr g T) - L.bfun τ' (gtr g' T')| * (M * M) ≤ δ * (M * M) := by gcongr
  have q4 : δ * (2 * M) ≤ δ * (2 * M ^ 2) := by
    gcongr; nlinarith
  have q5 : (P + τ') * (32 * M ^ 2 * η₀) = η₀ * (128 * M ^ 2 * (P + τ')) / 4 := by ring
  have q6 : δ * (2 * M ^ 2) = δ * (8 * M ^ 2) / 4 := by ring
  have q7 : δ * (M * M) = δ * (8 * M ^ 2) / 8 := by ring
  linarith

/-- The trace of `A` in terms of the trace of `resid τ`: `(w+τ) tr A = w (tr resid τ + 3τ)`. -/
theorem gtr_A_of_resid (L : Law) (τ : ℝ) {g T : Mat4} (J : Vec4) (hg : IsLorentzian g) (ht : gtr g T ∈ L.I) :
    (L.w (gtr g T) + τ) * gtr g (L.A g T J) = L.w (gtr g T) * (gtr g (L.resid τ g T J) + 3 * τ) := by
  have hn := L.n_pos _ ht
  have h1 := L.gtr_resid τ J hg ht
  have h2 := L.gtr_resid 0 J hg ht
  have h3 : L.resid 0 g T J = L.A g T J := by simp [Law.resid]
  rw [h3] at h2
  rw [h1, h2]
  unfold Law.bfun
  field_simp
  ring

set_option maxHeartbeats 1600000 in
/-- **The class after a step.** `|J'| ≤ k n`; the new class is `12 (M₁ + k)²`. -/
theorem cl_after (L : Law) {I₀ : Set ℝ} (hI₀ : IsCompact I₀) (hI : I₀ ⊆ L.I) {M τ' : ℝ} (hM : 1 ≤ M) (hτ' : 0 < τ') :
    ∃ η₀ > 0, ∀ (g T g' T' : Mat4) (J J' : Vec4) (θ : ℝ), IsLorentzian g → IsLorentzian g' →
      gtr g T ∈ I₀ → L.Cl M g T J → VLe J' M → 0 ≤ θ → θ ≤ 1 → τ' ≤ L.w (gtr g T) →
      gtr g (L.A g T J) / 2 ≤ gtr g (L.resid τ' g T J) → MLe (g' - g) η₀ →
      |gtr g' T' - gtr g T| ≤ η₀ →
      MLe (T' - L.bfun τ' (gtr g T) • dyad J' - (T - L.bfun τ' (gtr g T) • dyad J
        - L.bfun τ' (gtr g T) • ((θ * (L.bfun τ' (gtr g T))⁻¹) • L.resid τ' g T J))) η₀ →
      ∀ M₁ k, 1 ≤ M₁ → 1 ≤ k → L.Cl M₁ g T J → VLe J' (k * L.n (gtr g T)) → L.Cl (12 * (M₁ + k) ^ 2) g' T' J' := by
  have hM0 : 0 < M := by linarith
  have cn : ContinuousOn L.n L.I := L.smooth_n.continuousOn
  have cw : ContinuousOn L.w L.I := (L.smooth_ε.add L.smooth_p).continuousOn
  obtain ⟨q, hq, bq⟩ := exists_pos_lower hI₀ (cn.mono hI) fun t ht => L.n_pos t (hI ht)
  obtain ⟨p, hp, bp⟩ := exists_pos_lower hI₀ (cw.mono hI) fun t ht => L.w_pos (hI ht)
  obtain ⟨δn, hδn, Nn⟩ := near_compact L.isOpen_I hI₀ hI cn (half_pos hq)
  obtain ⟨δw, hδw, Nw⟩ := near_compact L.isOpen_I hI₀ hI cw (half_pos hp)
  set ε : ℝ := τ' / (128 * M) with hε
  have hε0 : 0 < ε := by positivity
  have hεM : ε * (128 * M) = τ' := by rw [hε]; field_simp
  have hε1 : ε ≤ τ' := div_le_self hτ'.le (by linarith)
  obtain ⟨η₁, hη₁, Hs⟩ := split_small L hI₀ hI hM hτ' hε0
  set η₀ : ℝ := min η₁ (min (min δn δw) (512 * M ^ 2)⁻¹) with hη
  have a1 : η₀ ≤ η₁ := min_le_left _ _
  have a2 : η₀ ≤ δn := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have a3 : η₀ ≤ δw := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have a4 : η₀ ≤ (512 * M ^ 2)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have a0 : 0 < η₀ := by positivity
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hMM : M ≤ M ^ 2 := by nlinarith
  have a5 : η₀ * (512 * M ^ 2) ≤ 1 := by
    calc η₀ * (512 * M ^ 2) ≤ (512 * M ^ 2)⁻¹ * (512 * M ^ 2) := mul_le_mul_of_nonneg_right a4 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have a6 : η₀ ≤ 1 := by nlinarith only [a5, a0, hM2]
  clear_value η₀ ε
  refine ⟨η₀, a0, ?_⟩
  intro g T g' T' J J' θ hg hg' ht hcM hJ' hθ0 hθ1 hτw hhalf hgg htt hten M₁ k hM₁ hk hc hJk
  have htI := hI ht
  obtain ⟨ht'I, n1⟩ := Nn _ ht _ (htt.trans a2)
  obtain ⟨-, w1⟩ := Nw _ ht _ (htt.trans a3)
  have hS := Hs g T g' T' J J' θ hg hg' ht hcM.inv_le hJ' (hgg.mono a1) (htt.trans a1) (hten.mono a1)
  have hn := L.n_pos _ htI
  have hw := L.w_pos htI
  have hn' := L.n_pos _ ht'I
  have hw' := L.w_pos ht'I
  have n2 : L.n (gtr g T) ≤ 2 * L.n (gtr g' T') := by
    have := (abs_le.1 n1).1; have := bq _ ht; linarith
  have w2 : L.w (gtr g T) ≤ 2 * L.w (gtr g' T') := by
    have := (abs_le.1 w1).1; have := bp _ ht; linarith
  set n := L.n (gtr g T) with hndef
  set n' := L.n (gtr g' T') with hn'def
  set w := L.w (gtr g T) with hwdef
  set w' := L.w (gtr g' T') with hw'def
  have hAeq : ∀ (G U : Mat4) (V : Vec4), L.A G U V = L.resid τ' G U V + τ' • (G⁻¹ + (L.n (gtr G U) ^ 2)⁻¹ • dyad V) :=
    fun G U V => by rw [Law.resid]; abel
  have hR : L.resid τ' g T J = L.A g T J - τ' • (g⁻¹ + (n ^ 2)⁻¹ • dyad J) := rfl
  set A := L.A g T J with hA
  set R := L.resid τ' g T J with hRdef
  set S := L.resid τ' g' T' J' - (1 - θ) • R with hSdef
  have hres' : L.resid τ' g' T' J' = (1 - θ) • R + S := by rw [hSdef]; abel
  set a := gtr g A with ha
  have ha0 : 0 ≤ a := hc.tr_nonneg hM₁
  -- bound of `R` for a class
  have hRb : ∀ N, 1 ≤ N → L.Cl N g T J → MLe R (N * a + τ' * (2 * N ^ 2)) := fun N hN hcN => by
    have h1 : MLe ((n ^ 2)⁻¹ • dyad J) (N ^ 2) := by
      refine (hcN.J_le.dyad.smul _).mono (le_of_eq ?_)
      rw [abs_of_pos (inv_pos.2 (by positivity))]
      show (n ^ 2)⁻¹ * (N * n * (N * n)) = N ^ 2
      field_simp
    have h2 : MLe (g⁻¹ + (n ^ 2)⁻¹ • dyad J) (2 * N ^ 2) :=
      (hcN.inv_le.add h1).mono (by nlinarith only [hN])
    have h3 := hcN.cone.add (h2.smul (-τ'))
    rw [abs_neg, abs_of_pos hτ'] at h3
    have h4 : R = A + -τ' • (g⁻¹ + (n ^ 2)⁻¹ • dyad J) := by rw [hR, neg_smul]; abel
    rw [h4]; exact h3
  -- the trace
  have hgM' : MLe g' (2 * M) := fun x y => by
    have h1 := hcM.g_le x y
    have h2 := hgg x y
    have h3 : g' x y = g x y + (g' - g) x y := by simp
    rw [h3]
    calc _ ≤ |g x y| + |(g' - g) x y| := abs_add_le _ _
      _ ≤ 2 * M := by linarith
  have t1 : |gtr g' S| ≤ τ' / 4 := by
    refine (hgM'.gtr hS).trans (le_of_eq ?_)
    rw [← hεM]; ring
  have t2 : |gtr g' R - gtr g R| ≤ a / 8 + τ' / 8 := by
    have h1 : gtr g' R - gtr g R = gtr (g' - g) R := by
      simp only [gtr, Matrix.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [h1]
    refine (hgg.gtr (hRb M hM hcM)).trans ?_
    have h2 : η₀ * (M * a) ≤ a / 512 := by
      have : η₀ * M ≤ 1 / 512 := by
        have := mul_le_mul_of_nonneg_left hMM a0.le
        linarith only [this, a5]
      calc η₀ * (M * a) = η₀ * M * a := by ring
        _ ≤ 1 / 512 * a := mul_le_mul_of_nonneg_right this ha0
        _ = a / 512 := by ring
    have h3 : η₀ * (τ' * (2 * M ^ 2)) ≤ τ' / 256 := by
      calc η₀ * (τ' * (2 * M ^ 2)) = τ' * (η₀ * (512 * M ^ 2)) / 256 := by ring
        _ ≤ τ' * 1 / 256 := by gcongr
        _ = τ' / 256 := by ring
    have : 16 * (η₀ * (M * a + τ' * (2 * M ^ 2))) = 16 * (η₀ * (M * a)) + 16 * (η₀ * (τ' * (2 * M ^ 2))) := by ring
    rw [this]; linarith
  have t3 : (1 - θ) * (3 / 8 * a) + 2 * τ' ≤ gtr g' (L.resid τ' g' T' J') + 3 * τ' := by
    rw [hres', gtr_add, gtr_smul]
    have h1 := (abs_le.1 t1).1
    have h2 := (abs_le.1 t2).1
    have h3 : (1 - θ) * (3 / 8 * a - τ' / 8) ≤ (1 - θ) * gtr g' R :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, hhalf]) (by linarith only [hθ1])
    have h4 : 0 ≤ θ * τ' := mul_nonneg hθ0 hτ'.le
    have h5 : (1 - θ) * (3 / 8 * a - τ' / 8) = (1 - θ) * (3 / 8 * a) - τ' / 8 + θ * τ' / 8 := by ring
    linarith only [h1, h3, h4, h5, hτ']
  set a' := gtr g' (L.A g' T' J') with ha'
  have t4 : (1 - θ) * a / 8 + 2 / 3 * τ' ≤ a' := by
    have h1 := gtr_A_of_resid L τ' J' hg' ht'I
    rw [← hw'def] at h1
    set X := gtr g' (L.resid τ' g' T' J') + 3 * τ'
    have hX0 : 0 ≤ X := le_trans (by have := mul_nonneg (sub_nonneg.2 hθ1) ha0; linarith) t3
    have h2 : (w' + τ') * (X / 3) ≤ (w' + τ') * a' := by
      rw [h1]
      have h5 : 0 ≤ X * (2 * w' - τ') := mul_nonneg hX0 (by linarith only [hτw, w2])
      linarith only [h5]
    have h3 : X / 3 ≤ a' := le_of_mul_le_mul_left h2 (by linarith only [hw', hτ'])
    linarith only [h3, t3]
  have ha'0 : 0 ≤ a' := le_trans (by have := mul_nonneg (sub_nonneg.2 hθ1) ha0; linarith) t4
  -- the bounds
  set N := M₁ + k with hN
  have hN2 : 2 ≤ N := by linarith only [hN, hM₁, hk]
  have hNN : N ≤ N ^ 2 := by nlinarith only [hN2]
  have hM₁N : M₁ ≤ N := by linarith only [hN, hk]
  have hkN : k ≤ N := by linarith only [hN, hM₁]
  have hF : N ≤ 12 * N ^ 2 := by linarith only [hNN, hN2]
  have hgi' : MLe g'⁻¹ (2 * M₁) := by
    rcases le_total M₁ M with h | h
    · refine inv_bound hM₁ hg.isUnit_det hg'.isUnit_det hc.inv_le (hgg.mono (a4.trans ?_))
      exact inv_anti₀ (by positivity) (by linarith only [h, hMM, hM])
    · refine (inv_bound hM hg.isUnit_det hg'.isUnit_det hcM.inv_le (hgg.mono (a4.trans ?_))).mono (by linarith only [h])
      exact inv_anti₀ (by positivity) (by linarith only [hMM, hM2])
  have hJ'n : VLe J' (2 * k * n') := hJk.mono (by nlinarith only [n2, hk])
  refine ⟨fun x y => ?_, hgi'.mono (by linarith only [hNN, hM₁N, hN2]), hJ'n.mono (mul_le_mul_of_nonneg_right
    (by linarith only [hNN, hkN, hN2]) hn'.le), ?_⟩
  · have h1 := hc.g_le x y
    have h2 := hgg x y
    have h3 : g' x y = g x y + (g' - g) x y := by simp
    rw [h3]
    calc _ ≤ |g x y| + |(g' - g) x y| := abs_add_le _ _
      _ ≤ 12 * N ^ 2 := by linarith only [h1, h2, a6, hNN, hM₁N, hN2]
  · have h1 : MLe ((n' ^ 2)⁻¹ • dyad J') (4 * k ^ 2) := by
      refine (hJ'n.dyad.smul _).mono (le_of_eq ?_)
      rw [abs_of_pos (inv_pos.2 (by positivity))]
      field_simp
      ring
    have h2 : MLe (g'⁻¹ + (n' ^ 2)⁻¹ • dyad J') (5 * N ^ 2) := by
      refine (hgi'.add h1).mono ?_
      rw [hN]; nlinarith only [hM₁, hk]
    have h3 : MLe ((1 - θ) • R) ((1 - θ) * (N * a) + τ' * (2 * N ^ 2)) := by
      refine ((hRb M₁ hM₁ hc).smul _).mono ?_
      rw [abs_of_nonneg (sub_nonneg.2 hθ1), mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM₁N ha0) (by linarith only [hθ1])) ?_
      calc (1 - θ) * (τ' * (2 * M₁ ^ 2)) ≤ 1 * (τ' * (2 * N ^ 2)) := by
            refine mul_le_mul (by linarith only [hθ0]) (mul_le_mul_of_nonneg_left ?_ hτ'.le) (by positivity) zero_le_one
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hM₁]) hM₁N 2) two_pos.le
        _ = _ := one_mul _
    suffices hfin : MLe (L.A g' T' J') (12 * N ^ 2 * a') from hfin
    rw [hAeq g' T' J', hres']
    refine ((h3.add hS).add (h2.smul τ')).mono ?_
    rw [abs_of_pos hτ']
    have h4 : 12 * N ^ 2 * ((1 - θ) * a / 8 + 2 / 3 * τ') ≤ 12 * N ^ 2 * a' := mul_le_mul_of_nonneg_left t4 (by positivity)
    have h5 : (1 - θ) * (N * a) ≤ N ^ 2 * ((1 - θ) * a) := by
      have h6 := mul_nonneg (sub_nonneg.2 hθ1) ha0
      calc (1 - θ) * (N * a) = N * ((1 - θ) * a) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hNN h6
    have h6 : 0 ≤ N ^ 2 * ((1 - θ) * a) := mul_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.2 hθ1) ha0)
    have h7 : ε ≤ N ^ 2 * τ' := hε1.trans (le_mul_of_one_le_left hτ'.le (by linarith only [hNN, hN2]))
    have h8 : 12 * N ^ 2 * ((1 - θ) * a / 8 + 2 / 3 * τ')
        = 3 / 2 * (N ^ 2 * ((1 - θ) * a)) + 8 * (N ^ 2 * τ') := by ring
    have h9 : τ' * (2 * N ^ 2) = 2 * (N ^ 2 * τ') := by ring
    have h10 : τ' * (5 * N ^ 2) = 5 * (N ^ 2 * τ') := by ring
    rw [h9, h10]
    rw [h8] at h4
    linarith only [h4, h5, h6, h7]

end Flexibility
