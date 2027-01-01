import Flex.BoundaryStage
import Flex.LocalMain
import Flex.Oriented

/-!
# Boundary step, part 1g: Theorem A with bounds up to the boundary

`flexibility_bounded`: the solution of Theorem A satisfies in addition, at every point `x ∈ Ω` and for every `M ≥ 1` with
`|g₀|, |g₀⁻¹| ≤ M`, `|J₀| ≤ M n₀`, `|A₀| ≤ M tr A₀` at `x`: `|∂∂(g - g₀)|(x) ≤ K(M) w₀(x)` `|u(x)| ≤ K(M)`, `|n u|(x) ≤ K(M) n₀(x)`. The function
`K` depends on the dimension and the directions `P` only. (Lemma 5.4 of the paper.)
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

/-! ## The bookkeeping at one point -/

/-- The class at the stages up to the last big one. `j` is the first compact set that contains the point; the stages
`n < j - 2` do not reach the point, the stages `j-2, j-1, j` are big. -/
theorem track_class {F : ℝ → ℝ} (hFM : ∀ M, M ≤ F M) {j : ℕ} {C : ℕ → ℝ → Prop} {M : ℝ} (hM : 1 ≤ M)
    (hmono : ∀ n M₁ M₂, 1 ≤ M₁ → M₁ ≤ M₂ → C n M₁ → C n M₂) (h0 : C 0 M)
    (hout : ∀ n, n + 2 < j → ∀ M₁, C n M₁ → C (n + 1) M₁) (hbig : ∀ n M₁, 1 ≤ M₁ → C n M₁ → C (n + 1) (F M₁)) :
    ∀ n, n ≤ j + 1 → C n (F^[n + 2 - j] M) := by
  have h1 : ∀ k, M ≤ F^[k] M := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hFM _)
  intro n
  induction n with
  | zero => exact fun _ => hmono 0 M _ hM (h1 _) h0
  | succ n ih =>
    intro hn
    have h2 := ih (by omega)
    by_cases h : n + 2 < j
    · have h3 : n + 1 + 2 - j = n + 2 - j := by omega
      rw [h3]; exact hout n h _ h2
    · have h3 : n + 1 + 2 - j = (n + 2 - j) + 1 := by omega
      rw [h3, Function.iterate_succ_apply']
      exact hbig n _ (hM.trans (h1 _)) h2

/-- The sum of the changes: at most three big ones, then a geometric series. -/
theorem track_sum {F : ℝ → ℝ} (hFM : ∀ M, M ≤ F M) {j : ℕ} {C : ℕ → ℝ → Prop} {M W : ℝ}
    (hM : 1 ≤ M) (hW : 0 ≤ W) (hC : ∀ n, n ≤ j + 1 → C n (F^[n + 2 - j] M)) {u : ℕ → ℝ}
    (hout : ∀ n, n + 2 < j → u (n + 1) = u n)
    (hbig : ∀ n M₁, 1 ≤ M₁ → C n M₁ → |u (n + 1) - u n| ≤ F M₁ * W)
    (hsmall : ∀ n, j + 1 ≤ n → |u (n + 1) - u n| ≤ 4 * (1 / 2) ^ n * W) (n : ℕ) :
    |u n - u 0| ≤ (3 * F^[3] M + 8) * W := by
  have h1 : ∀ k, M ≤ F^[k] M := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hFM _)
  have hmon : ∀ k l, k ≤ l → F^[k] M ≤ F^[l] M := fun k l hkl => by
    induction l, hkl using Nat.le_induction with
    | base => exact le_rfl
    | succ l _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (hFM _)
  set A := F^[3] M with hA
  have hA1 : 1 ≤ A := hM.trans (h1 3)
  have key : ∀ n, |u n - u 0| ≤ ((min (n + 2 - j) 3 : ℕ) * A + 8 * (1 - (1 / 2) ^ n)) * W := by
    intro n
    induction n with
    | zero =>
      rw [sub_self, abs_zero, pow_zero, sub_self, mul_zero, add_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hW
    | succ n ih =>
      have hp : (0:ℝ) < (1 / 2) ^ n := by positivity
      have hs : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n / 2 := by rw [pow_succ]; ring
      have ht : |u (n + 1) - u 0| ≤ |u (n + 1) - u n| + |u n - u 0| := by
        have := abs_add_le (u (n + 1) - u n) (u n - u 0)
        rwa [sub_add_sub_cancel] at this
      have hpW : 0 ≤ (1 / 2 : ℝ) ^ n * W := mul_nonneg hp.le hW
      by_cases ha : n + 2 < j
      · have e1 : n + 1 + 2 - j = 0 := by omega
        have e2 : n + 2 - j = 0 := by omega
        rw [e2] at ih
        rw [e1, hout n ha, hs]
        refine ih.trans (mul_le_mul_of_nonneg_right ?_ hW)
        linarith
      · by_cases hb : n ≤ j
        · have e1 : min (n + 1 + 2 - j) 3 = min (n + 2 - j) 3 + 1 := by omega
          have e2 : n + 2 - j + 1 ≤ 3 := by omega
          have h2 := hbig n _ (hM.trans (h1 _)) (hC n (by omega))
          have h3 : F (F^[n + 2 - j] M) ≤ A := by
            rw [← Function.iterate_succ_apply' F]; exact hmon _ _ e2
          have h4 := mul_le_mul_of_nonneg_right h3 hW
          rw [e1, hs]
          rw [Nat.cast_add, Nat.cast_one]
          linarith
        · have e1 : min (n + 1 + 2 - j) 3 = min (n + 2 - j) 3 := by omega
          have h2 := hsmall n (by omega)
          rw [e1, hs]
          linarith
  refine (key n).trans (mul_le_mul_of_nonneg_right ?_ hW)
  have h2 : ((min (n + 2 - j) 3 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast min_le_right _ _
  have h3 : (0:ℝ) < (1 / 2) ^ n := by positivity
  have h4 := mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ A)
  linarith

variable {m : ℕ} (P : Fin 4 → Pt m)

/-! ## The stages -/

/-- The additional information on the change from stage `q` to stage `q + 1`: big changes in units, no change far
outside, small changes in units inside. -/
structure NextB (L : Law) (Ω : Set (Pt m)) (F : ℝ → ℝ) (Ks : ℕ → Set (Pt m)) (q : ℕ) (s s' : IterState m) : Prop where
  out : ∀ x, x ∉ Ks (q + 2) → s'.1 x = s.1 x ∧ s'.2.1 x = s.2.1 x ∧ j2 P s'.1 x = j2 P s.1 x ∧
    energy P s'.1 x = energy P s.1 x
  big : ∀ x ∈ Ω, ∀ M, 1 ≤ M → SCl P L M s.1 s.2.1 x → SCl P L (F M) s'.1 s'.2.1 x ∧
    VLe (s'.2.1 x - s.2.1 x) (F M * stn P L s.1 x) ∧ D2Le P s.1 s'.1 x (F M * stw P L s.1 x)
  small : ∀ x ∈ Ks (q - 1), VLe (s'.2.1 x - s.2.1 x) (2 * (1 / 2) ^ q * stn P L s.1 x) ∧
    D2Le P s.1 s'.1 x (2 * (1 / 2) ^ q * stw P L s.1 x)

/-- One stage, by `master_step_scaled`. -/
theorem stage_scaled {om : ℝ → ℝ → ℝ} {K F : ℝ → ℝ} (hK : IsConst K) (hom : ∀ M τ, 1 ≤ M → 0 < τ → 0 < om M τ)
    {L : Law} {Ω : Set (Pt m)} {Ks : ℕ → Set (Pt m)} {ρ : Pt m → ℝ}
    (step : ∀ (U : Set (Pt m)) (g : Pt m → Mat4) (J : Pt m → Vec4) (L₀ S₀ S₁ : Set (Pt m)) (M τ : ℝ),
      StrictSub P L Ω g J → IsCompact L₀ → IsCompact S₀ → IsCompact S₁ →
      L₀ ⊆ interior S₀ → S₀ ⊆ S₁ → S₁ ⊆ U → IsOpen U → U ⊆ Ω → 1 ≤ M → 0 < τ → K M * √τ ≤ 1 →
      (∀ x ∈ S₀, L.Val M (g x) (J x) (trT P g x) ∧ MLe (L.resid τ (g x) (energy P g x) (J x)) (om M τ)) →
      ∃ (S₂ : Set (Pt m)) (M' τ₀ : ℝ), IsCompact S₂ ∧ S₂ ⊆ U ∧ 1 ≤ M' ∧ 0 < τ₀ ∧
        ∀ τ' η : ℝ, 0 < τ' → τ' < τ₀ → 0 < η → ∃ (g' : Pt m → Mat4) (J' : Pt m → Vec4),
          StrictSub P L Ω g' J' ∧ Move P Ω S₂ η g J g' J' ∧ (∀ x ∈ Ω, |trT P g' x - trT P g x| ≤ η) ∧
          (∀ x, x ∉ S₂ → trT P g' x = trT P g x) ∧
          (∀ x ∈ S₁, L.Val M' (g' x) (J' x) (trT P g' x) ∧ MLe (L.resid τ' (g' x) (energy P g' x) (J' x)) η) ∧
          (∀ x ∈ Ω, ∀ M₁, 1 ≤ M₁ → SCl P L M₁ g J x → SCl P L (F M₁) g' J' x ∧
            VLe (J' x - J x) (F M₁ * stn P L g x) ∧ D2Le P g g' x (F M₁ * stw P L g x)) ∧
          ∀ x ∈ L₀, VLe (J' x - J x) (stn P L g x * (K M * √τ) + η) ∧
            D2Le P g g' x (stw P L g x * (K M * √τ) + η))
    (h0 : Ks 0 = ∅) (hKc : ∀ q, IsCompact (Ks q)) (hKi : ∀ q, Ks q ⊆ interior (Ks (q + 1))) (hKΩ : ∀ q, Ks q ⊆ Ω)
    (hρ : ContinuousOn ρ Ω) (hρ0 : ∀ x ∈ Ω, 0 < ρ x) (q : ℕ) (s : IterState m)
    (hs : Good P L Ω om (fun M => max M 1 * K M) Ks q s) :
    ∃ s', Good P L Ω om (fun M => max M 1 * K M) Ks (q + 1) s' ∧ Next P Ω ρ Ks q s s' ∧ NextB P L Ω F Ks q s s' := by
  have hp : ∀ n : ℕ, (0:ℝ) < (1 / 2) ^ n := fun n => by positivity
  have hp1 : ∀ n : ℕ, ((1:ℝ) / 2) ^ n ≤ 1 := fun n => pow_le_one₀ (by norm_num) (by norm_num)
  have hK0 : ∀ M, 0 < K M := fun M => by have := hK.2 M; linarith
  have hsub : Ks (q - 1) ⊆ interior (Ks q) := by
    cases q with
    | zero => simp [h0]
    | succ q => exact hKi q
  obtain ⟨g, J, M, τ⟩ := s
  obtain ⟨hs1, hM, hτ, hsm, hτq, hval, hnear, herr⟩ := hs
  simp only at hs1 hM hτ hsm hτq hval hnear herr
  have hM0 : 0 < M := by linarith
  rw [max_eq_left hM] at hsm
  have hsq := Real.sqrt_nonneg τ
  have hsm' : K M * √τ ≤ (1 / 2) ^ q := by
    refine le_trans ?_ hsm
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hK0 M).le hM) hsq
  obtain ⟨S₂, M', τ₀, hS₂, hS₂U, hM', hτ₀, H⟩ := step (interior (Ks (q + 2))) g J (Ks (q - 1)) (Ks q) (Ks (q + 1)) M τ
    hs1 (hKc _) (hKc _) (hKc _) hsub ((hKi q).trans interior_subset) (hKi (q + 1)) isOpen_interior
    (interior_subset.trans (hKΩ _)) hM hτ (hsm'.trans (hp1 q)) (fun x hx => ⟨hval x hx, hnear x hx⟩)
  have hS₂Ω : S₂ ⊆ Ω := hS₂U.trans (interior_subset.trans (hKΩ _))
  obtain ⟨τ', hτ'0, hτ'1, hτ'2, hτ'3⟩ := exists_small_tau (k := max M' 1 * K M')
    (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (hK.2 M')) (hp (q + 1)) hτ₀
  obtain ⟨c, hc, hcρ⟩ := hS₂.exists_forall_le' (hρ.mono hS₂Ω) (a := 0) (fun x hx => hρ0 x (hS₂Ω hx))
  have hom' := hom M' τ' hM' hτ'0
  have hMi : 0 < M⁻¹ := inv_pos.2 hM0
  have hMi1 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  obtain ⟨g', J', h1, h2, h3, h4, h5, h7, h6⟩ := H τ' (min (om M' τ') (min ((1 / 2) ^ (q + 2) * c)
    ((1 / 2) ^ (q + 1) * M⁻¹))) hτ'0 hτ'1 (lt_min hom' (lt_min (mul_pos (hp _) hc) (mul_pos (hp _) hMi)))
  set e := min (om M' τ') (min ((1 / 2) ^ (q + 2) * c) ((1 / 2) ^ (q + 1) * M⁻¹))
  have e1 : e ≤ om M' τ' := min_le_left _ _
  have e2 : e ≤ (1 / 2) ^ (q + 2) * c := (min_le_right _ _).trans (min_le_left _ _)
  have e3' : e ≤ (1 / 2) ^ (q + 1) * M⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have e3 : e ≤ (1 / 2) ^ (q + 1) := e3'.trans (mul_le_of_le_one_right (hp _).le hMi1)
  have hhalf : (1 / 2 : ℝ) ^ (q + 1) = (1 / 2) ^ q / 2 := by rw [pow_succ]; ring
  have e4 : ∀ x ∈ S₂, e ≤ (1 / 2) ^ (q + 2) * ρ x := fun x hx =>
    e2.trans (mul_le_mul_of_nonneg_left (hcρ x hx) (hp _).le)
  have e5 : ∀ x ∈ Ω, 0 ≤ (1 / 2) ^ (q + 2) * ρ x := fun x hx => (mul_pos (hp _) (hρ0 x hx)).le
  have hsub' : Ks (q - 1) ⊆ Ks q := hsub.trans interior_subset
  -- the small changes, in units
  have e7 : ∀ v, M⁻¹ ≤ v → v * (K M * √τ) + e ≤ 2 * (1 / 2) ^ q * v := fun v hv => by
    have hv0 : 0 < v := hMi.trans_le hv
    have g1 := mul_le_mul_of_nonneg_left hsm' hv0.le
    have g2 : (1 / 2 : ℝ) ^ (q + 1) * M⁻¹ ≤ (1 / 2) ^ (q + 1) * v := mul_le_mul_of_nonneg_left hv (hp _).le
    have g3 := mul_pos (hp q) hv0
    rw [hhalf] at g2 e3'
    nlinarith
  -- the small changes, absolute
  have e6 : ∀ v, 0 ≤ v → v ≤ M → v * (K M * √τ) + e ≤ 2 * (1 / 2) ^ q := fun v hv0 hv => by
    have g1 : v * (K M * √τ) ≤ M * (K M * √τ) := mul_le_mul_of_nonneg_right hv (mul_nonneg (hK0 M).le hsq)
    have g2 : M * (K M * √τ) = M * K M * √τ := by ring
    have := hp q
    rw [hhalf] at e3
    linarith
  refine ⟨(g', J', M', τ'), ⟨h1, hM', hτ'0, hτ'2, hτ'3, fun x hx => (h5 x hx).1,
    fun x hx => (h5 x hx).2.mono e1, fun x hx => (h5 x hx).2.mono e3⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, h7, ?_⟩⟩
  · obtain ⟨β, b1, b2, b3, b4, b5⟩ := h2.current
    refine ⟨β, b1, b2, fun x hx => ?_, b5⟩
    by_cases hxS : x ∈ S₂
    · exact (b4 x).mono (e4 x hxS)
    · intro a b; rw [b3 x hxS]; simpa using e5 x hx
  · intro x hx
    by_cases hxS : x ∈ S₂
    · exact ⟨(h2.close x hx).1.mono (e4 x hxS), fun c' a b => ((h2.close x hx).2 c' a b).trans (e4 x hxS)⟩
    · obtain ⟨o1, -, o2, -⟩ := h2.off_all P hS₂.isClosed hxS
      refine ⟨fun a b => ?_, fun c' a b => ?_⟩
      · change |g' x a b - g x a b| ≤ _
        rw [show g' x = g x from o1]; simpa using e5 x hx
      · have := congrFun (congrFun (congrFun o2 c') a) b
        simp only [j1] at this
        rw [show pd P c' (fun y => g' y a b) x = pd P c' (fun y => g y a b) x from this]
        simpa using e5 x hx
  · intro x hx
    by_cases hxS : x ∈ S₂
    · exact (h3 x hx).trans (e4 x hxS)
    · rw [show trT P g' x = trT P g x from h4 x hxS]; simpa using e5 x hx
  · intro x hx
    have hv := hval x (hsub' hx)
    exact (h6 x hx).1.mono (e6 _ (L.n_pos _ hv.mem).le hv.n_le)
  · intro x hx c' d a b
    have hv := hval x (hsub' hx)
    exact ((h6 x hx).2 c' d a b).trans (e6 _ (L.w_pos hv.mem).le hv.w_le)
  · intro x hx
    have hx2 : x ∉ S₂ := fun h => hx (interior_subset (hS₂U h))
    obtain ⟨o1, o2, -, o3, o4, -⟩ := h2.off_all P hS₂.isClosed hx2
    exact ⟨o1, o2, o3, o4⟩
  · intro x hx
    have hv := hval x (hsub' hx)
    exact ⟨(h6 x hx).1.mono (e7 _ hv.n_ge), fun c' d a b => ((h6 x hx).2 c' d a b).trans (e7 _ hv.w_ge)⟩

/-- An infinite sequence of states. -/
lemma exists_states_general {α : Type*} {G : ℕ → α → Prop} {N : ℕ → α → α → Prop}
    (hst : ∀ q s, G q s → ∃ s', G (q + 1) s' ∧ N q s s') {s₀ : α} (h₀ : G 0 s₀) :
    ∃ s : ℕ → α, s 0 = s₀ ∧ ∀ q, G q (s q) ∧ N q (s q) (s (q + 1)) := by
  choose F hF using hst
  let S : ∀ q, {s : α // G q s} := fun q =>
    Nat.rec ⟨s₀, h₀⟩ (fun q s => ⟨F q s.1 s.2, (hF q s.1 s.2).1⟩) q
  exact ⟨fun q => (S q).1, rfl, fun q => ⟨(S q).2, (hF q (S q).1 (S q).2).2⟩⟩

/-- A continuous radius for the trace on which `n` and `w` change by at most the factor 2. -/
theorem exists_unit_radius (L : Law) {Ω : Set (Pt m)} {t : Pt m → ℝ} (ht : ContinuousOn t Ω) (htI : ∀ x ∈ Ω, t x ∈ L.I) :
    ∃ r : Pt m → ℝ, ContinuousOn r Ω ∧ ∀ x ∈ Ω, 0 < r x ∧ ∀ s, |s - t x| ≤ r x →
      L.n s ≤ 2 * L.n (t x) ∧ L.n (t x) ≤ 2 * L.n s ∧ L.w s ≤ 2 * L.w (t x) := by
  refine exists_continuous_radius (p := fun x r => ∀ s, |s - t x| ≤ r →
      L.n s ≤ 2 * L.n (t x) ∧ L.n (t x) ≤ 2 * L.n s ∧ L.w s ≤ 2 * L.w (t x))
    (fun x _ r s hrs h1 u hu => h1 u (hu.trans hrs)) fun x₀ hx₀ => ?_
  have hI := htI x₀ hx₀
  have hn := L.n_pos _ hI
  have hw := L.w_pos hI
  have cn : ContinuousAt L.n (t x₀) := L.smooth_n.continuousOn.continuousAt (L.isOpen_I.mem_nhds hI)
  have cw : ContinuousAt L.w (t x₀) :=
    (L.smooth_ε.add L.smooth_p).continuousOn.continuousAt (L.isOpen_I.mem_nhds hI)
  have h1 : ∀ᶠ s in 𝓝 (t x₀), |L.n s - L.n (t x₀)| < L.n (t x₀) / 4 ∧ |L.w s - L.w (t x₀)| < L.w (t x₀) / 4 := by
    have e1 := Metric.tendsto_nhds.1 cn _ (by positivity : 0 < L.n (t x₀) / 4)
    have e2 := Metric.tendsto_nhds.1 cw _ (by positivity : 0 < L.w (t x₀) / 4)
    filter_upwards [e1, e2] with s h1 h2 using ⟨h1, h2⟩
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨δ / 2, by positivity, ?_⟩
  have h3 := Metric.tendsto_nhds.1 (ht x₀ hx₀) (δ / 2) (by positivity)
  filter_upwards [h3] with y hy s hs
  rw [Real.dist_eq] at hy
  have a1 := h2 (y := t y) (by rw [Real.dist_eq]; linarith)
  have a2 := h2 (y := s) (by
    rw [Real.dist_eq]
    have := abs_sub_le s (t y) (t x₀)
    linarith)
  obtain ⟨b1, b2⟩ := a1
  obtain ⟨b3, b4⟩ := a2
  rw [abs_lt] at b1 b2 b3 b4
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `|∂∂(g - g₀)| ≤ K w₀`, `|u| ≤ K` and `|n u| ≤ K n₀` at a point with data in the class `M`. -/
def BoundedBy (L : Law) (K : ℝ → ℝ) (g₀ : Pt m → Mat4) (J₀ : Pt m → Vec4) (g : Pt m → Mat4) (u : Pt m → Vec4)
    (x : Pt m) : Prop :=
  ∀ M, 1 ≤ M → SCl P L M g₀ J₀ x → D2Le P g₀ g x (K M * L.w (trT P g₀ x)) ∧ VLe (u x) (K M) ∧
    VLe (current P L g u x) (K M * L.n (trT P g₀ x))

/-- **Theorem A with bounds up to the boundary** (general directions). The function `K` depends on `P` only. -/
theorem flexibility_bounded (hP : Dirs P) : ∃ K : ℝ → ℝ, IsConst K ∧ ∀ (L : Law) (Ω : Set (Pt m)) (g₀ : Pt m → Mat4)
    (J₀ : Pt m → Vec4) (η : Pt m → ℝ), IsOpen Ω → StrictSub P L Ω g₀ J₀ → ContinuousOn η Ω → (∀ x ∈ Ω, 0 < η x) →
    ∃ g u B, Conclusion P L Ω g₀ J₀ η g u B ∧ ∀ x ∈ Ω, BoundedBy P L K g₀ J₀ g u x := by
  obtain ⟨om, K, F, hK, hF, hFM, hom, step⟩ := master_step_scaled P hP
  have hK1 : IsConst fun M => max M 1 * K M := by
    refine ⟨fun M M' h => ?_, fun M => one_le_mul_of_one_le_of_one_le (le_max_right _ _) (hK.2 M)⟩
    have h1 := hK.2 M
    exact mul_le_mul (max_le_max_right 1 h) (hK.1 h) (by linarith) (by positivity)
  have hF3 : Monotone F^[3] := hF.1.iterate 3
  have hF31 : ∀ M, 1 ≤ F^[3] M := fun M => by rw [Function.iterate_succ_apply']; exact hF.2 _
  have hF3M : ∀ M, M ≤ F^[3] M := fun M => by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
    exact (hFM M).trans ((hFM _).trans (hFM _))
  refine ⟨fun M => 2 * (7 * F^[3] M + 16), ⟨fun M M' h => ?_, fun M => ?_⟩, ?_⟩
  · have := hF3 h
    show 2 * (7 * F^[3] M + 16) ≤ 2 * (7 * F^[3] M' + 16)
    linarith
  · have := hF31 M
    show 1 ≤ 2 * (7 * F^[3] M + 16)
    linarith
  intro L Ω g₀ J₀ η hΩ h hη hη0
  obtain ⟨Ks, hK0, hKc, hKi, hKΩ, hex⟩ := exists_exhaustion hΩ
  have hd₀ : ∀ x ∈ Ω, (g₀ x).det ≠ 0 := fun x hx => (h.lorentz x hx).isUnit_det.ne_zero
  have ht₀ := (contDiffOn_energy P hΩ h.smooth_g hd₀).2.continuousOn
  obtain ⟨r, hrc, hr, hsafe⟩ := safe_radius L h.smooth_g.continuousOn ht₀ h.lorentz (fun x hx => (h.strict x hx).mem)
  obtain ⟨r₂, hr₂c, hr₂⟩ := exists_unit_radius L ht₀ (fun x hx => (h.strict x hx).mem)
  set ρ : Pt m → ℝ := fun x => min (min (r x) (r₂ x)) (η x) with hρ
  have hρc : ContinuousOn ρ Ω := (hrc.inf hr₂c).inf hη
  have hρ0 : ∀ x ∈ Ω, 0 < ρ x := fun x hx => lt_min (lt_min (hr x hx).1 (hr₂ x hx).1) (hη0 x hx)
  have hρr : ∀ x, ρ x ≤ r x := fun x => (min_le_left _ _).trans (min_le_left _ _)
  have hρr₂ : ∀ x, ρ x ≤ r₂ x := fun x => (min_le_left _ _).trans (min_le_right _ _)
  have hρη : ∀ x, ρ x ≤ η x := fun x => min_le_right _ _
  obtain ⟨τ₁, hg0⟩ := good_zero P (om := om) hK1 hK0 h
  obtain ⟨s, hs0, hs⟩ := exists_states_general (G := fun q s => Good P L Ω om (fun M => max M 1 * K M) Ks q s)
    (N := fun q s s' => Next P Ω ρ Ks q s s' ∧ NextB P L Ω F Ks q s s')
    (fun q s hs => stage_scaled P hK hom (fun U g J L₀ S₀ S₁ M τ => step L Ω U g J L₀ S₀ S₁ M τ hΩ)
      hK0 hKc hKi hKΩ hρc hρ0 q s hs) hg0
  have hhalf : ∀ n : ℕ, 2 * ((1:ℝ) / 2) ^ (n + 1) = (1 / 2) ^ n := fun n => by rw [pow_succ]; ring
  have hgood := fun n => (hs n).1
  have hnext := fun n => (hs n).2.1
  have hnextB := fun n => (hs n).2.2
  choose β b1 b2 b3 b4 using fun n => (hnext n).pot
  have hρ1 : ∀ x ∈ Ω, ρ x ≤ 1 := fun x hx => (hρr x).trans (hr x hx).2
  have key := Loc.limit_solution_tendsto P hP L hΩ hKi hKΩ hex (ρ := ρ) (η := ρ)
    (g := fun n => (s n).1) (J := fun n => (s n).2.1) (τ := fun n => (s n).2.2.2) hρ0
    hρ1 (fun x _ => le_rfl) (fun n => (hgood n).sub)
    (fun x hx g' t h1 h2 h3 => by
      rw [hs0] at h2 h3
      exact hsafe x hx g' t h1 (h2.mono (hρr x)) (h3.trans (hρr x)))
    (fun n => (hgood n).pos) (fun n => (hgood n).le) (fun n => (hgood n).err) (fun n => (hnext n).close)
    (fun n => (hnext n).trace) (fun n x hx => ((hnext (n + 1)).cur x hx).mono (hhalf n).le)
    (fun n x hx c d a b => ((hnext (n + 1)).d2 x hx c d a b).trans (hhalf n).le) b1 b2 b3 b4
  obtain ⟨g, u, B, hC, hgt, hJt⟩ := key
  have hs01 : (s 0).1 = g₀ := by rw [hs0]
  have hs02 : (s 0).2.1 = J₀ := by rw [hs0]
  simp only [hs01, hs02] at hC
  refine ⟨g, u, B, hC.mono fun x _ => hρη x, fun x hx M hM hcl => ?_⟩
  -- the limit of the second derivatives
  have hsm : ∀ n : ℕ, ∀ x ∈ Ω, (1 / 2 : ℝ) ^ (n + 1 + 2) * ρ x ≤ (1 / 2) ^ n := fun n x hx => by
    have h1 : (0:ℝ) < (1 / 2) ^ n := by positivity
    have h2 := hρ1 x hx
    have h3 := hρ0 x hx
    calc (1 / 2 : ℝ) ^ (n + 1 + 2) * ρ x = (1 / 2) ^ n * (ρ x / 8) := by ring
      _ ≤ (1 / 2) ^ n * 1 := mul_le_mul_of_nonneg_left (by linarith) h1.le
      _ = _ := mul_one _
  obtain ⟨g', -, -, hg'p⟩ := limit_metric P hP hΩ hKi hKΩ hex (g := fun n => (s n).1)
    (fun n => (hgood n).sub.smooth_g)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num) : Summable fun n : ℕ => ((1:ℝ) / 2) ^ n)
    (fun n x hx => by
      have hxΩ := hKΩ n hx
      exact ⟨⟨((hnext (n + 1)).close x hxΩ).1.mono (hsm n x hxΩ),
        fun c a b => (((hnext (n + 1)).close x hxΩ).2 c a b).trans (hsm n x hxΩ)⟩,
        fun c d a b => ((hnext (n + 1)).d2 x hx c d a b).trans (hhalf n).le⟩)
  have hgg' : ∀ y ∈ Ω, g y = g' y := fun y hy => tendsto_nhds_unique (hgt y hy) (hg'p y hy).1
  have hd2t : ∀ c d a b, Tendsto (fun n => pd P c (pd P d fun y => (s n).1 y a b) x) atTop
      (𝓝 (pd P c (pd P d fun y => g y a b) x)) := fun c d a b => by
    have h1 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hg'p x hx).2.2 c) d) a) b
    have h2 : (fun y => g y a b) =ᶠ[𝓝 x] fun y => g' y a b := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      rw [hgg' y hy]
    have h3 : pd P c (pd P d fun y => g y a b) x = pd P c (pd P d fun y => g' y a b) x := by
      refine pd_congr P ?_
      filter_upwards [h2.eventuallyEq_nhds] with y hy
      exact pd_congr P hy
    rw [h3]; exact h1
  -- the units at the stages
  have htr : ∀ n, |trT P (s n).1 x - trT P g₀ x| ≤ ρ x := fun n => by
    have h1 := telescope_bound (hρ0 x hx).le (u := fun n => trT P (s n).1 x) (fun n => (hnext n).trace x hx) n
    simp only [hs01] at h1
    exact h1
  have hun : ∀ n, L.n (trT P (s n).1 x) ≤ 2 * L.n (trT P g₀ x) ∧ L.w (trT P (s n).1 x) ≤ 2 * L.w (trT P g₀ x) :=
    fun n => ⟨((hr₂ x hx).2 _ ((htr n).trans (hρr₂ x))).1, ((hr₂ x hx).2 _ ((htr n).trans (hρr₂ x))).2.2⟩
  have hn₀ : 0 < L.n (trT P g₀ x) := L.n_pos _ (h.strict x hx).mem
  have hw₀ : 0 < L.w (trT P g₀ x) := L.w_pos (h.strict x hx).mem
  -- the first compact set that contains the point
  have hexK : ∃ q, x ∈ Ks q := by obtain ⟨q, hq⟩ := hex x hx; exact ⟨q, interior_subset hq⟩
  classical
  set j := Nat.find hexK with hj
  have hjx : x ∈ Ks j := Nat.find_spec hexK
  have hjn : ∀ q, q < j → x ∉ Ks q := fun q hq => Nat.find_min hexK hq
  have hKm : Monotone Ks := monotone_nat_of_le_succ fun q => (hKi q).trans interior_subset
  have hcls := track_class (C := fun n M => SCl P L M (s n).1 (s n).2.1 x) hFM (j := j) hM
    (fun n M₁ M₂ h1 h2 h3 => Law.Cl.mono h3 h1 h2 (L.n_pos _ ((hgood n).sub.strict x hx).mem).le)
    (by simpa only [hs01, hs02] using hcl)
    (fun n hn M₁ h1 => by
      obtain ⟨o1, o2, -, o4⟩ := (hnextB n).out x (hjn _ hn)
      show L.Cl M₁ ((s (n + 1)).1 x) (energy P (s (n + 1)).1 x) ((s (n + 1)).2.1 x)
      rw [o1, o2, o4]; exact h1)
    (fun n M₁ h1 h2 => ((hnextB n).big x hx M₁ h1 h2).1)
  have hF0 : ∀ M, 0 ≤ F M := fun M => by have := hF.2 M; linarith
  have hsumD : ∀ c d a b n, |pd P c (pd P d fun y => (s n).1 y a b) x - pd P c (pd P d fun y => (s 0).1 y a b) x|
      ≤ (3 * F^[3] M + 8) * (2 * L.w (trT P g₀ x)) := fun c d a b n =>
    track_sum (u := fun n => pd P c (pd P d fun y => (s n).1 y a b) x) hFM hM (by positivity) hcls
      (fun n hn => congrFun (congrFun (congrFun (congrFun ((hnextB n).out x (hjn _ hn)).2.2.1 c) d) a) b)
      (fun n M₁ h1 h2 => (((hnextB n).big x hx M₁ h1 h2).2.2 c d a b).trans
        (mul_le_mul_of_nonneg_left (hun n).2 (hF0 _)))
      (fun n hn => (((hnextB n).small x (hKm (by omega) hjx)).2 c d a b).trans (by
        have h1 : (0:ℝ) < (1 / 2) ^ n := by positivity
        have h2 := mul_le_mul_of_nonneg_left (hun n).2 (by positivity : (0:ℝ) ≤ 2 * (1 / 2) ^ n)
        have h3 : 0 ≤ (1 / 2 : ℝ) ^ n * L.w (trT P g₀ x) := by positivity
        show 2 * (1 / 2) ^ n * L.w (trT P (s n).1 x) ≤ _
        linarith)) n
  have hsumJ : ∀ a n, |(s n).2.1 x a - (s 0).2.1 x a| ≤ (3 * F^[3] M + 8) * (2 * L.n (trT P g₀ x)) := fun a n =>
    track_sum (u := fun n => (s n).2.1 x a) hFM hM (by positivity) hcls
      (fun n hn => congrFun ((hnextB n).out x (hjn _ hn)).2.1 a)
      (fun n M₁ h1 h2 => (((hnextB n).big x hx M₁ h1 h2).2.1 a).trans
        (mul_le_mul_of_nonneg_left (hun n).1 (hF0 _)))
      (fun n hn => (((hnextB n).small x (hKm (by omega) hjx)).1 a).trans (by
        have h1 : (0:ℝ) < (1 / 2) ^ n := by positivity
        have h2 := mul_le_mul_of_nonneg_left (hun n).1 (by positivity : (0:ℝ) ≤ 2 * (1 / 2) ^ n)
        have h3 : 0 ≤ (1 / 2 : ℝ) ^ n * L.n (trT P g₀ x) := by positivity
        show 2 * (1 / 2) ^ n * L.n (trT P (s n).1 x) ≤ _
        linarith)) n
  have hA := hF31 M
  refine ⟨fun c d a b => ?_, forall_and.1 fun a => ?_⟩
  · have h1 := le_of_tendsto (((hd2t c d a b).sub_const _).abs) (Eventually.of_forall fun n => hsumD c d a b n)
    rw [hs01] at h1
    refine h1.trans ?_
    have h2 : (3 * F^[3] M + 8) * (2 * L.w (trT P g₀ x)) = 2 * (3 * F^[3] M + 8) * L.w (trT P g₀ x) := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (by linarith) hw₀.le
  · -- the velocity
    have h1 := le_of_tendsto (((tendsto_pi_nhds.1 (hJt x hx) a).sub_const _).abs)
      (Eventually.of_forall fun n => hsumJ a n)
    rw [hs02] at h1
    have h2 : |J₀ x a| ≤ M * L.n (trT P g₀ x) := hcl.J_le a
    have h3 : L.n (trT P g₀ x) ≤ 2 * L.n (trT P g x) :=
      ((hr₂ x hx).2 _ ((hC.close_t x hx).trans (hρr₂ x))).2.1
    have h4 : current P L g u x a = L.n (trT P g x) * u x a := rfl
    have hn := L.n_pos _ (hC.trace_mem x hx)
    rw [h4] at h1
    have h5 : |L.n (trT P g x) * u x a| ≤ |L.n (trT P g x) * u x a - J₀ x a| + |J₀ x a| := by
      have := abs_add_le (L.n (trT P g x) * u x a - J₀ x a) (J₀ x a)
      rwa [sub_add_cancel] at this
    rw [abs_mul, abs_of_pos hn] at h5
    have h7 := hF3M M
    have h8 : M * L.n (trT P g₀ x) ≤ F^[3] M * L.n (trT P g₀ x) := mul_le_mul_of_nonneg_right h7 hn₀.le
    have h9 : L.n (trT P g x) * |u x a| ≤ (7 * F^[3] M + 16) * L.n (trT P g₀ x) := by linarith
    have h6 : L.n (trT P g x) * |u x a| ≤ L.n (trT P g x) * (2 * (7 * F^[3] M + 16)) := by
      have h10 := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ 7 * F^[3] M + 16)
      have h11 : (7 * F^[3] M + 16) * (2 * L.n (trT P g x)) = L.n (trT P g x) * (2 * (7 * F^[3] M + 16)) := by ring
      rw [h11] at h10
      exact h9.trans h10
    refine ⟨le_of_mul_le_mul_left h6 hn, ?_⟩
    rw [h4, abs_mul, abs_of_pos hn]
    exact h9.trans (mul_le_mul_of_nonneg_right (by linarith) hn₀.le)

/-- **Theorem A with bounds up to the boundary**, for an open `Ω ⊆ ℝ⁴`. -/
theorem theoremA_bounded : ∃ K : ℝ → ℝ, IsConst K ∧ ∀ (L : Law) (Ω : Set (Pt 4)) (g₀ : Pt 4 → Mat4)
    (J₀ : Pt 4 → Vec4) (η : Pt 4 → ℝ), IsOpen Ω → StrictSub std L Ω g₀ J₀ → ContinuousOn η Ω → (∀ x ∈ Ω, 0 < η x) →
    ∃ g u B, Conclusion std L Ω g₀ J₀ η g u B ∧ ∀ x ∈ Ω, BoundedBy std L K g₀ J₀ g u x :=
  flexibility_bounded std dirs_std

end Flexibility
