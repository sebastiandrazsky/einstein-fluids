import Flex.BoundaryScale

/-!
# Boundary step, part 1b: finitely many terms, with units that depend on the point

`many_terms_scaled` is `many_terms` for data whose particle density `ν(x)` and energy density `σ(x)` may tend to zero.
Every term `l` has its own constant units `ν_l, σ_l`, comparable with `ν(x), σ(x)` on the support of the term. The size
of the step at `x` is `≤ ν(x) K` for the current and `≤ σ(x) K` for the second derivatives of the metric, where `K`
depends only on the values at `x` in the units `ν(x), σ(x)` and on the number of terms that are active at `x`.
-/

open Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

variable {m : ℕ} (P : Fin 4 → Pt m)

/-- `AdmN` in the units `ν, σ`. -/
def HAdmN {ι : Type} [Fintype ι] (M ν σ : ℝ) (g : Mat4) (J : Vec4) (b : ℝ) (act : ι → Prop) (f : ι → Vec4)
    (c : ι → ℝ) : Prop :=
  AdmN M g (ν⁻¹ • J) (ν ^ 2 * σ⁻¹ * b) act f (fun l => (ν ^ 2)⁻¹ * c l)

/-- Change of the units by factors at most 2. -/
theorem Adm.units {M ν σ ν' σ' : ℝ} {g : Mat4} {J f : Vec4} {b c : ℝ} (h : Adm M g (ν⁻¹ • J) f (ν ^ 2 * σ⁻¹ * b) ((ν ^ 2)⁻¹ * c))
    (hM : 1 ≤ M) (hν : 0 < ν) (hσ : 0 < σ) (hν' : 0 < ν') (hσ' : 0 < σ') (h1 : ν ≤ 2 * ν') (h2 : ν' ≤ 2 * ν)
    (h3 : σ ≤ 2 * σ') (h4 : σ' ≤ 2 * σ) : HAdm (8 * M) ν' σ' g J f b c := by
  have hM0 : 0 < M := by linarith
  have hr1 : ν / ν' ≤ 2 := (div_le_iff₀ hν').2 h1
  have hr2 : 1 / 2 ≤ ν / ν' := by rw [div_le_div_iff₀ two_pos hν']; linarith
  have hr0 : 0 < ν / ν' := div_pos hν hν'
  have hq1 : σ / σ' ≤ 2 := (div_le_iff₀ hσ').2 h3
  have hq2 : 1 / 2 ≤ σ / σ' := by rw [div_le_div_iff₀ two_pos hσ']; linarith
  have hq0 : 0 < σ / σ' := div_pos hσ hσ'
  have hp1 : ν' / ν ≤ 2 := (div_le_iff₀ hν).2 h2
  have hp2 : 1 / 2 ≤ ν' / ν := by rw [div_le_div_iff₀ two_pos hν]; linarith
  have hp0 : 0 < ν' / ν := div_pos hν' hν
  have h8 : M ≤ 8 * M := by linarith
  have hinv : (8 * M)⁻¹ = M⁻¹ / 8 := by field_simp
  have hMi : 0 < M⁻¹ := inv_pos.2 hM0
  have hJ : ν'⁻¹ • J = (ν / ν') • (ν⁻¹ • J) := by rw [smul_smul]; congr 1; field_simp
  have hb : ν' ^ 2 * σ'⁻¹ * b = (ν' / ν) ^ 2 * (σ / σ') * (ν ^ 2 * σ⁻¹ * b) := by field_simp
  have hc : (ν' ^ 2)⁻¹ * c = (ν / ν') ^ 2 * ((ν ^ 2)⁻¹ * c) := by field_simp
  have hp3 : (ν' / ν) ^ 2 ≤ 4 := by nlinarith
  have hp4 : 1 / 4 ≤ (ν' / ν) ^ 2 := by nlinarith
  have hr3 : 1 / 4 ≤ (ν / ν') ^ 2 := by nlinarith
  have hfac1 : (ν' / ν) ^ 2 * (σ / σ') ≤ 8 := by
    calc _ ≤ 4 * 2 := mul_le_mul hp3 hq1 hq0.le (by norm_num)
      _ = 8 := by norm_num
  have hfac2 : 1 / 8 ≤ (ν' / ν) ^ 2 * (σ / σ') := by
    calc (1:ℝ) / 8 = 1 / 4 * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul hp4 hq2 (by norm_num) (sq_nonneg _)
  have hb0 : 0 < ν ^ 2 * σ⁻¹ * b := hMi.trans_le h.b_ge
  unfold HAdm
  rw [hJ, hb, hc]
  refine ⟨h.lor, h.g_le.mono h8, h.inv_le.mono h8, ?_, h.f_le.mono h8, ?_, ?_, ?_, ?_, ?_⟩
  · refine (h.J_le.smul _).mono ?_
    rw [abs_of_pos hr0]; nlinarith
  · rw [hinv]; linarith [h.f_sp]
  · rw [hinv]
    calc M⁻¹ / 8 = 1 / 8 * M⁻¹ := by ring
      _ ≤ _ := mul_le_mul hfac2 h.b_ge hMi.le (by positivity)
  · exact mul_le_mul hfac1 h.b_le hb0.le (by norm_num)
  · exact mul_nonneg (sq_nonneg _) h.c_nonneg
  · have h5 : -ip g ((ν / ν') • ν⁻¹ • J) ((ν / ν') • ν⁻¹ • J) - (ν / ν') ^ 2 * ((ν ^ 2)⁻¹ * c) * ip g f f
        = (ν / ν') ^ 2 * (-ip g (ν⁻¹ • J) (ν⁻¹ • J) - (ν ^ 2)⁻¹ * c * ip g f f) := by
      rw [ip_smul_left (g := g) (c := ν / ν'), ip_smul_right (g := g) (c := ν / ν')]; ring
    rw [h5, hinv]
    calc M⁻¹ / 8 ≤ 1 / 4 * M⁻¹ := by linarith
      _ ≤ _ := mul_le_mul hr3 h.room hMi.le (sq_nonneg _)

theorem Adm.units_back {M ν σ ν' : ℝ} {g : Mat4} {J f : Vec4} {b c : ℝ} (h : Adm M g (ν⁻¹ • J) f (ν ^ 2 * σ⁻¹ * b) ((ν ^ 2)⁻¹ * c))
    (hν : 0 < ν) (hν' : 0 < ν') (h1 : ν ≤ 2 * ν') :
    |ip g (ν'⁻¹ • J) f| + √((ν' ^ 2)⁻¹ * c) ≤ 2 * (|ip g (ν⁻¹ • J) f| + √((ν ^ 2)⁻¹ * c)) := by
  have hr1 : ν / ν' ≤ 2 := (div_le_iff₀ hν').2 h1
  have hr0 : 0 < ν / ν' := div_pos hν hν'
  have hJ : ν'⁻¹ • J = (ν / ν') • (ν⁻¹ • J) := by rw [smul_smul]; congr 1; field_simp
  have hc : (ν' ^ 2)⁻¹ * c = (ν / ν') ^ 2 * ((ν ^ 2)⁻¹ * c) := by field_simp
  have := h.c_nonneg
  rw [hJ, hc, ip_smul_left, abs_mul, abs_of_pos hr0, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr0.le, ← mul_add]
  exact mul_le_mul_of_nonneg_right hr1 (by positivity)

/-- The condition at one point `y` after the terms in `s`, `n` of them active: functions `g, J` before, `g₁, J₁` after. -/
structure TInv {ι : Type} [Fintype ι] [DecidableEq ι] (g : Pt m → Mat4) (J : Pt m → Vec4) (y : Pt m) (b : ℝ)
    (act : ι → Prop) (f : ι → Vec4) (c : ι → ℝ) (G : ℝ → ℝ) (M e : ℝ) (s : Finset ι) (g₁ : Pt m → Mat4)
    (J₁ : Pt m → Vec4) (n : ℕ) : Prop where
  close : MLe (g₁ y - g y) e
  err : StepErr P g J g₁ J₁ b (∑ l ∈ s, c l • dyad (f l)) y e
  adm : ∀ M₁, 1 ≤ M₁ → M₁ ≤ M → AdmN M₁ (g y) (J y) b act f c →
    AdmN (G^[n] M₁) (g₁ y) (J₁ y) b (fun l => act l ∧ l ∉ s) f (fun l => if l ∈ s then 0 else c l) ∧
    ∀ ψ, 0 ≤ ψ → (∀ l, act l → |ip (g y) (J y) (f l)| + √(c l) ≤ ψ) →
      StepSize P g J g₁ J₁ y (sizeConst G n M₁ * ψ + e)

/-- The start. -/
theorem TInv.start {ι : Type} [Fintype ι] [DecidableEq ι] (g : Pt m → Mat4) (J : Pt m → Vec4) (y : Pt m) (b : ℝ)
    (act : ι → Prop) (f : ι → Vec4) (c : ι → ℝ) (G : ℝ → ℝ) (M : ℝ) {e : ℝ} (he : 0 ≤ e) :
    TInv P g J y b act f c G M e ∅ g J 0 := by
  refine ⟨fun a a' => by simpa using he, ⟨fun a a' => ?_, ?_, ?_⟩, fun M₁ h1 h2 h3 => ⟨?_, fun ψ h4 h5 => ?_⟩⟩
  · simpa using he
  · have : gtr (g y) (0 : Mat4) = 0 := by simp [gtr]
    simpa [this] using he
  · simpa using he
  · simpa using h3
  · refine ⟨fun a => ?_, fun c d' a a' => ?_⟩
    · simpa [sizeConst] using he
    · simpa [sizeConst] using he

/-- One more term that is active at the point. -/
theorem TInv.step {ι : Type} [Fintype ι] [DecidableEq ι] {K₁ G : ℝ → ℝ} (hG : IsConst G) (hG' : ∀ M, M ≤ G M)
    (hch : ∀ {m : ℕ} (P : Fin 4 → Pt m) (ι : Type) [Fintype ι] [DecidableEq ι] (x : Pt m) (g g₁ g₂ : Pt m → Mat4)
      (J J₁ J₂ : Pt m → Vec4) (act : ι → Prop) (f : ι → Vec4) (c : ι → ℝ) (l₀ : ι) (R : Mat4) (M₁ b e η s ψ : ℝ),
      1 ≤ M₁ → AdmN M₁ (g₁ x) (J₁ x) b act f c → act l₀ → IsLorentzian (g₂ x) → 0 < e → G M₁ * e ≤ 1 → 0 ≤ η →
      η ≤ e → 0 ≤ s → 0 ≤ ψ → |ip (g x) (J x) (f l₀)| + √(c l₀) ≤ ψ →
      MLe (g₁ x - g x) e → StepErr P g J g₁ J₁ b R x e → StepSize P g J g₁ J₁ x s → MLe (g₂ x - g₁ x) η →
      StepErr P g₁ J₁ g₂ J₂ b (c l₀ • dyad (f l₀)) x η →
      StepSize P g₁ J₁ g₂ J₂ x (K₁ M₁ * (|ip (g₁ x) (J₁ x) (f l₀)| + √(c l₀)) + η) →
        AdmN (G M₁) (g₂ x) (J₂ x) b (fun l => act l ∧ l ≠ l₀) f (Function.update c l₀ 0) ∧
        MLe (g₂ x - g x) (G M₁ * e) ∧ StepErr P g J g₂ J₂ b (R + c l₀ • dyad (f l₀)) x (G M₁ * e) ∧
        StepSize P g J g₂ J₂ x (G M₁ * (ψ + s + e)))
    {g g₁ g₂ : Pt m → Mat4} {J J₁ J₂ : Pt m → Vec4} {y : Pt m} {b : ℝ} {act : ι → Prop} {f : ι → Vec4} {c : ι → ℝ}
    {M e e' η : ℝ} {s : Finset ι} {n : ℕ} (h : TInv P g J y b act f c G M e s g₁ J₁ n) {l₀ : ι} (hls : l₀ ∉ s)
    (hl₀ : act l₀) (hM : 1 ≤ M) (hA : AdmN M (g y) (J y) b act f c) (hlor : IsLorentzian (g₂ y)) (he : 0 < e)
    (hη : 0 ≤ η) (hηe : η ≤ e) (hsucc : G (G^[n] M) * (2 * e) ≤ e') (he' : e' ≤ 1) (hcl : MLe (g₂ y - g₁ y) η)
    (herr : StepErr P g₁ J₁ g₂ J₂ b (c l₀ • dyad (f l₀)) y η)
    (hsz : ∀ M₁, 1 ≤ M₁ → Adm M₁ (g₁ y) (J₁ y) (f l₀) b (c l₀) →
      StepSize P g₁ J₁ g₂ J₂ y (K₁ M₁ * (|ip (g₁ y) (J₁ y) (f l₀)| + √(c l₀)) + η)) :
    TInv P g J y b act f c G M e' (insert l₀ s) g₂ J₂ (n + 1) := by
  have hit := iterate_isConst hG hG' n
  have hG0 : ∀ z, 0 < G z := fun z => by have := hG.2 z; linarith
  have hesucc : ∀ M₁, M₁ ≤ M → G (G^[n] M₁) * (2 * e) ≤ e' := fun M₁ h1 =>
    (mul_le_mul_of_nonneg_right (hG.1 (hit.1 h1)) (by positivity)).trans hsucc
  have hesucc' : ∀ M₁, M₁ ≤ M → G (G^[n] M₁) * e ≤ e' := fun M₁ h1 =>
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (hG0 _).le) (hesucc M₁ h1)
  have hsum : ∑ l ∈ insert l₀ s, c l • dyad (f l) = ∑ l ∈ s, c l • dyad (f l) + c l₀ • dyad (f l₀) := by
    rw [Finset.sum_insert hls, add_comm]
  have hact : (fun l => act l ∧ l ∉ insert l₀ s) = fun l => (act l ∧ l ∉ s) ∧ l ≠ l₀ := by
    funext l; simp only [Finset.mem_insert, not_or, eq_iff_iff]; tauto
  have hupd : (fun l => if l ∈ insert l₀ s then 0 else c l) = Function.update (fun l => if l ∈ s then 0 else c l) l₀ 0 := by
    funext l
    by_cases h : l = l₀
    · subst h; simp
    · simp [Finset.mem_insert, h]
  have main : ∀ M₁ ψ, 1 ≤ M₁ → M₁ ≤ M → AdmN M₁ (g y) (J y) b act f c → 0 ≤ ψ →
      (∀ l, act l → |ip (g y) (J y) (f l)| + √(c l) ≤ ψ) →
      AdmN (G (G^[n] M₁)) (g₂ y) (J₂ y) b (fun l => (act l ∧ l ∉ s) ∧ l ≠ l₀) f
        (Function.update (fun l => if l ∈ s then 0 else c l) l₀ 0) ∧
      MLe (g₂ y - g y) (G (G^[n] M₁) * e) ∧
      StepErr P g J g₂ J₂ b (∑ l ∈ s, c l • dyad (f l) + c l₀ • dyad (f l₀)) y (G (G^[n] M₁) * e) ∧
      StepSize P g J g₂ J₂ y (G (G^[n] M₁) * (ψ + (sizeConst G n M₁ * ψ + e) + e)) := by
    intro M₁ ψ h1 h2 h3 h4 h5
    have hMν : 1 ≤ G^[n] M₁ := h1.trans (hit.2.1 M₁)
    have hAA := h.adm M₁ h1 h2 h3
    have hadm := hAA.1.adm hMν (l := l₀) ⟨hl₀, hls⟩
    simp only [ite_eq_right hls] at hadm
    have := hch P ι y g g₁ g₂ J J₁ J₂ (fun l => act l ∧ l ∉ s) f
      (fun l => if l ∈ s then 0 else c l) l₀ (∑ l ∈ s, c l • dyad (f l)) (G^[n] M₁) b e η
      (sizeConst G n M₁ * ψ + e) ψ hMν hAA.1 ⟨hl₀, hls⟩ hlor he ((hesucc' M₁ h2).trans he') hη hηe
      (add_nonneg (mul_nonneg ((sizeConst_props hG hG' n).1 M₁) h4) he.le) h4
      (by simpa only [ite_eq_right hls] using h5 l₀ hl₀) h.close h.err (hAA.2 ψ h4 h5) hcl
      (by simpa only [ite_eq_right hls] using herr) (by simpa only [ite_eq_right hls] using hsz _ hMν hadm)
    simpa only [ite_eq_right hls] using this
  obtain ⟨ψ₀, hψ₀, hψ₁⟩ : ∃ ψ : ℝ, 0 ≤ ψ ∧ ∀ l, act l → |ip (g y) (J y) (f l)| + √(c l) ≤ ψ :=
    ⟨20 * M ^ 3, by positivity, fun l hl => hA.psi_le hM hl⟩
  obtain ⟨-, r2, r3, -⟩ := main M ψ₀ hM le_rfl hA hψ₀ hψ₁
  have h4 := hesucc' M le_rfl
  refine ⟨r2.mono h4, ?_, fun M₁ h1 h2 h3 => ?_⟩
  · rw [hsum]
    exact ⟨r3.tensor.mono h4, r3.norm.trans h4, r3.trace.trans h4⟩
  · rw [Function.iterate_succ_apply', hact, hupd]
    refine ⟨(main M₁ ψ₀ h1 h2 h3 hψ₀ hψ₁).1, fun ψ h5 h6 => ?_⟩
    have t4 := (main M₁ ψ h1 h2 h3 h5 h6).2.2.2
    have h8 : G (G^[n] M₁) * (ψ + (sizeConst G n M₁ * ψ + e) + e) ≤ sizeConst G (n + 1) M₁ * ψ + e' := by
      have h7 := hesucc M₁ h2
      simp only [sizeConst]
      linarith [h7]
    exact ⟨t4.cur.mono h8, fun c d' a a' => (t4.d2 c d' a a').trans h8⟩

/-- A term that is not active at the point changes nothing there. -/
theorem TInv.same {ι : Type} [Fintype ι] [DecidableEq ι] {G : ℝ → ℝ} {g g₁ g₂ : Pt m → Mat4} {J J₁ J₂ : Pt m → Vec4}
    {y : Pt m} {b : ℝ} {act : ι → Prop} {f : ι → Vec4} {c : ι → ℝ} {M e : ℝ} {s : Finset ι} {n : ℕ}
    (h : TInv P g J y b act f c G M e s g₁ J₁ n) {l₀ : ι} (hls : l₀ ∉ s) (hl₀ : ¬act l₀) (hc : c l₀ = 0)
    (o1 : g₂ y = g₁ y) (o2 : J₂ y = J₁ y)
    (o4 : ∀ c d a a', pd P c (pd P d fun z => g₂ z a a') y = pd P c (pd P d fun z => g₁ z a a') y)
    (o5 : energy P g₂ y = energy P g₁ y) : TInv P g J y b act f c G M e (insert l₀ s) g₂ J₂ n := by
  have hsum : ∑ l ∈ insert l₀ s, c l • dyad (f l) = ∑ l ∈ s, c l • dyad (f l) := by
    rw [Finset.sum_insert hls, hc, zero_smul, zero_add]
  have o6 : trT P g₂ y = trT P g₁ y := by unfold trT; rw [o1, o5]
  have hact : (fun l => act l ∧ l ∉ insert l₀ s) = fun l => act l ∧ l ∉ s := by
    funext l
    by_cases h : l = l₀
    · subst h; simp [hl₀]
    · simp [Finset.mem_insert, h]
  have hupd : (fun l => if l ∈ insert l₀ s then 0 else c l) = fun l => if l ∈ s then 0 else c l := by
    funext l
    by_cases h : l = l₀
    · subst h; simp [hc]
    · simp [Finset.mem_insert, h]
  refine ⟨by rw [o1]; exact h.close, ?_, fun M₁ h1 h2 h3 => ?_⟩
  · rw [hsum]
    refine ⟨?_, ?_, ?_⟩
    · rw [o2, o5]; exact h.err.tensor
    · rw [o1, o2]; exact h.err.norm
    · rw [o6]; exact h.err.trace
  · rw [hact, hupd, o1, o2]
    obtain ⟨u1, u2⟩ := h.adm M₁ h1 h2 h3
    refine ⟨u1, fun ψ h5 h6 => ⟨by rw [o2]; exact (u2 ψ h5 h6).cur, fun c d' a a' => ?_⟩⟩
    rw [o4]; exact (u2 ψ h5 h6).d2 c d' a a'

/-- **Finitely many terms, in units that depend on the point.** -/
theorem many_terms_scaled (hP : Dirs P) : ∃ K : ℕ → ℝ → ℝ, (∀ n, IsConst (K n)) ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℝ) (Ω S : Set (Pt m)) (g : Pt m → Mat4) (J : Pt m → Vec4)
    (b : Pt m → ℝ) (f : ι → Pt m → Vec4) (C : ι → Pt m → ℝ) (ν σ : Pt m → ℝ) (νl σl : ι → ℝ), 1 ≤ M → IsOpen Ω →
    IsCompact S → S ⊆ Ω → ContDiffOn ℝ ∞ g Ω → ContDiffOn ℝ ∞ J Ω → ContDiffOn ℝ ∞ b Ω →
    (∀ l, ContDiffOn ℝ ∞ (f l) Ω) → (∀ l, ContDiffOn ℝ ∞ (C l) Ω) → (∀ x ∈ Ω, IsLorentzian (g x)) →
    (∀ l, tsupport (C l) ⊆ S) → (∀ x ∈ S, M⁻¹ ≤ ν x ∧ ν x ≤ M ∧ M⁻¹ ≤ σ x ∧ σ x ≤ M) →
    (∀ l, 0 < νl l ∧ 0 < σl l) →
    (∀ l, ∀ x ∈ tsupport (C l), ν x ≤ 2 * νl l ∧ νl l ≤ 2 * ν x ∧ σ x ≤ 2 * σl l ∧ σl l ≤ 2 * σ x) →
    (∀ x ∈ S, HAdmN M (ν x) (σ x) (g x) (J x) (b x) (fun l => x ∈ tsupport (C l)) (fun l => f l x)
      (fun l => C l x)) →
    ∀ η : ℝ, 0 < η → ∃ (g' : Pt m → Mat4) (J' : Pt m → Vec4), Move P Ω S η g J g' J' ∧
      ∀ x ∈ S, StepErr P g J g' J' (b x) (∑ l, C l x • dyad (f l x)) x η ∧
        ∀ (M₁ ψ : ℝ) (n : ℕ), 1 ≤ M₁ → 0 ≤ ψ →
          HAdmN M₁ (ν x) (σ x) (g x) (J x) (b x) (fun l => x ∈ tsupport (C l)) (fun l => f l x) (fun l => C l x) →
          (∀ s : Finset ι, (∀ l ∈ s, x ∈ tsupport (C l)) → s.card ≤ n) →
          (∀ l, x ∈ tsupport (C l) → |ip (g x) ((ν x)⁻¹ • J x) (f l x)| + √((ν x ^ 2)⁻¹ * C l x) ≤ ψ) →
          VLe (J' x - J x) (ν x * (K n M₁ * ψ) + η) ∧ D2Le P g g' x (σ x * (K n M₁ * ψ) + η) := by
  classical
  obtain ⟨K, hK, hF⟩ := one_term_scaled P hP
  have hK₁ : IsConst fun M => 4 * K (8 * M) := by
    refine ⟨fun M M' h => ?_, fun M => ?_⟩
    · have := hK.1 (show 8 * M ≤ 8 * M' by linarith)
      show 4 * K (8 * M) ≤ 4 * K (8 * M'); linarith
    · have := hK.2 (8 * M)
      show 1 ≤ 4 * K (8 * M); linarith
  obtain ⟨G, hG, hG', hch⟩ := terms_chain hK₁
  refine ⟨fun n M => 1 + sizeConst G n M, fun n => ⟨fun M M' h => ?_, fun M => ?_⟩, ?_⟩
  · have := (sizeConst_props hG hG' n).2.1 h; simpa using this
  · have := (sizeConst_props hG hG' n).1 M; linarith
  intro ι _ _ M Ω S g J b f C ν σ νl σl hM hΩ hS hSΩ hg hJ hb hf hC hlor hsupp hνσ hl0 hcmp hadm η hη
  have hM0 : 0 < M := by linarith
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hM20 : 0 < M ^ 2 := by positivity
  have hν0 : ∀ x ∈ S, 0 < ν x := fun x hx => (inv_pos.2 hM0).trans_le (hνσ x hx).1
  have hσ0 : ∀ x ∈ S, 0 < σ x := fun x hx => (inv_pos.2 hM0).trans_le (hνσ x hx).2.2.1
  set d := Fintype.card ι with hd
  set Mt := G^[d] M with hMt
  have hMt1 : 1 ≤ Mt := hM.trans ((iterate_isConst hG hG' d).2.1 M)
  set E := 2 * G Mt with hE
  have hGMt := hG.2 Mt
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hEp : ∀ n : ℕ, 0 < E ^ n := fun n => pow_pos hE0 n
  set η₁ := min (η / M ^ 2) 1 with hη₁
  have hη₁0 : 0 < η₁ := lt_min (div_pos hη hM20) one_pos
  have hη₁η : M ^ 2 * η₁ ≤ η := by
    calc M ^ 2 * η₁ ≤ M ^ 2 * (η / M ^ 2) := mul_le_mul_of_nonneg_left (min_le_left _ _) hM20.le
      _ = η := by field_simp
  set ζ := η₁ / E ^ (d + 1) with hζ
  have hζ0 : 0 < ζ := div_pos hη₁0 (hEp _)
  have hsmall : ∀ n ≤ d + 1, E ^ n * ζ ≤ η₁ := fun n hn => by
    calc E ^ n * ζ ≤ E ^ (d + 1) * ζ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE1 hn) hζ0.le
      _ = η₁ := by rw [hζ]; field_simp
  have hN0 : (0:ℝ) < d + 1 := by positivity
  set ηp := ζ / ((d + 1) * (2 * M ^ 2)) with hηp
  have hηp0 : 0 < ηp := by positivity
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hηpd : (d + 1) * (2 * M ^ 2) * ηp = ζ := by rw [hηp]; field_simp
  have hηp2 : 2 * M ^ 2 * ηp ≤ ζ := by
    have : 0 ≤ (d:ℝ) * (2 * M ^ 2 * ηp) := by positivity
    linarith
  have hηp3 : 2 * ηp ≤ ζ := by nlinarith
  have hηp4 : M ^ 2 * ηp ≤ ζ := by nlinarith
  have hηp1 : ηp ≤ ζ := by linarith
  let cnt : Finset ι → Pt m → ℕ := fun s x => (s.filter fun l => x ∈ tsupport (C l)).card
  have hcnt : ∀ s x, cnt s x ≤ d := fun s x => Finset.card_le_univ _
  let sx : Pt m → ℝ := fun x => (√(σ x))⁻¹
  have hs0 : ∀ x ∈ S, 0 < sx x := fun x hx => inv_pos.2 (Real.sqrt_pos.2 (hσ0 x hx))
  have hs2 : ∀ x ∈ S, sx x ^ 2 = (σ x)⁻¹ := fun x hx => by
    show (√(σ x))⁻¹ ^ 2 = _
    rw [inv_pow, Real.sq_sqrt (hσ0 x hx).le]
  have hpt : ∀ x ∈ S, sx x • ((sx x)⁻¹ • x) = x := fun x hx => by
    rw [smul_smul, mul_inv_cancel₀ (hs0 x hx).ne', one_smul]
  have hvg : ∀ x ∈ S, ∀ G₀ : Pt m → Mat4, rg (sx x) G₀ ((sx x)⁻¹ • x) = G₀ x := fun x hx G₀ => by
    simp only [rg, hpt x hx]
  have hvJ : ∀ x ∈ S, ∀ V : Pt m → Vec4, rJ (sx x) (ν x) V ((sx x)⁻¹ • x) = (ν x)⁻¹ • V x := fun x hx V => by
    simp only [rJ, hpt x hx]
  have hσM : ∀ x ∈ S, (σ x)⁻¹ ≤ M ^ 2 := fun x hx =>
    (inv_le_of_inv_le₀ hM0 (hνσ x hx).2.2.1).trans hM2
  have hνM : ∀ x ∈ S, (ν x ^ 2)⁻¹ ≤ M ^ 2 := fun x hx => by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 (hν0 x hx).le) (inv_le_of_inv_le₀ hM0 (hνσ x hx).1) 2
  have key : ∀ s : Finset ι, ∃ (g₁ : Pt m → Mat4) (J₁ : Pt m → Vec4), Move P Ω S (s.card * ηp) g J g₁ J₁ ∧
      ∀ x ∈ S, TInv P (rg (sx x) g) (rJ (sx x) (ν x) J) ((sx x)⁻¹ • x) (ν x ^ 2 * (σ x)⁻¹ * b x)
        (fun l => x ∈ tsupport (C l)) (fun l => f l x) (fun l => (ν x ^ 2)⁻¹ * C l x) G M (E ^ cnt s x * ζ) s
        (rg (sx x) g₁) (rJ (sx x) (ν x) J₁) (cnt s x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨g, J, Move.refl P (by simp) hg hJ hlor, fun x hx => ?_⟩
      have h0 : cnt ∅ x = 0 := by simp [cnt]
      rw [h0]
      exact TInv.start P _ _ _ _ _ _ _ _ _ (by positivity)
    | insert l₀ s hls ih =>
      obtain ⟨g₁, J₁, hm, hinv⟩ := ih
      have hcount : ∀ x, x ∈ tsupport (C l₀) → cnt (insert l₀ s) x = cnt s x + 1 := fun x hx => by
        simp only [cnt]
        rw [Finset.filter_insert, ite_eq_left hx, Finset.card_insert_of_notMem]
        simp [hls]
      have hcount' : ∀ x, x ∉ tsupport (C l₀) → cnt (insert l₀ s) x = cnt s x := fun x hx => by
        simp only [cnt]
        rw [Finset.filter_insert, ite_eq_right hx]
      have hlt : ∀ x, x ∈ tsupport (C l₀) → cnt s x + 1 ≤ d := fun x hx => by
        rw [← hcount x hx]; exact hcnt _ _
      have hA : ∀ x ∈ S, AdmN M (rg (sx x) g ((sx x)⁻¹ • x)) (rJ (sx x) (ν x) J ((sx x)⁻¹ • x))
          (ν x ^ 2 * (σ x)⁻¹ * b x) (fun l => x ∈ tsupport (C l)) (fun l => f l x)
          (fun l => (ν x ^ 2)⁻¹ * C l x) := fun x hx => by
        rw [hvg x hx, hvJ x hx]; exact hadm x hx
      have hadm₁ : ∀ x ∈ tsupport (C l₀), HAdm (8 * Mt) (νl l₀) (σl l₀) (g₁ x) (J₁ x) (f l₀ x) (b x) (C l₀ x) :=
        fun x hx => by
        have hxS := hsupp l₀ hx
        have hit := iterate_isConst hG hG' (cnt s x)
        have h4 := (((hinv x hxS).adm M hM le_rfl (hA x hxS)).1).adm (l := l₀) (hM.trans (hit.2.1 M)) ⟨hx, hls⟩
        simp only [ite_eq_right hls] at h4
        rw [hvg x hxS, hvJ x hxS] at h4
        obtain ⟨c1, c2, c3, c4⟩ := hcmp l₀ x hx
        exact Adm.units (h4.mono (hM.trans (hit.2.1 M)) (hit.2.2 d (hcnt s x) M)) hMt1 (hν0 x hxS) (hσ0 x hxS)
          (hl0 l₀).1 (hl0 l₀).2 c1 c2 c3 c4
      obtain ⟨g₂, J₂, hm₂, hst⟩ := hF (8 * Mt) (νl l₀) (σl l₀) Ω g₁ J₁ (f l₀) b (C l₀) (by linarith) (hl0 l₀).1
        (hl0 l₀).2 hΩ hm.smooth_g hm.smooth_J (hf l₀) hb (hC l₀) hm.lorentz
        (hS.of_isClosed_subset (isClosed_tsupport _) (hsupp l₀)) ((hsupp l₀).trans hSΩ) hadm₁ ηp hηp0
      refine ⟨g₂, J₂, ?_, fun x hx => ?_⟩
      · exact (hm.trans P hm₂ hΩ hg).mono P (Set.union_subset subset_rfl (hsupp l₀))
          (by rw [Finset.card_insert_of_notMem hls]; push_cast; linarith)
      · have hI := hinv x hx
        have hxΩ := hSΩ hx
        by_cases hxi : x ∈ tsupport (C l₀)
        · rw [hcount x hxi]
          set n := cnt s x with hn
          have hnd := hlt x hxi
          have he0 : 0 < E ^ n * ζ := mul_pos (hEp _) hζ0
          obtain ⟨c1, c2, c3, c4⟩ := hcmp l₀ x hxi
          obtain ⟨t1, t2⟩ := hst x hxi
          refine hI.step P hG hG' hch hls hxi hM (hA x hx) (by rw [hvg x hx]; exact hm₂.lorentz x hxΩ) he0 hζ0.le
            (le_mul_of_one_le_left hζ0.le (one_le_pow₀ hE1)) ?_ ((hsmall _ (by omega)).trans (min_le_right _ _)) ?_ ?_ ?_
          · have h5 := hG.1 ((iterate_isConst hG hG' n).2.2 d (by omega) M)
            calc _ ≤ G Mt * (2 * (E ^ n * ζ)) := mul_le_mul_of_nonneg_right h5 (by positivity)
              _ = E ^ (n + 1) * ζ := by rw [hE]; ring
          · rw [hvg x hx, hvg x hx]; exact (hm₂.close x hxΩ).1.mono hηp1
          · have h5 := StepErr.scale P (s := sx x) (ν := ν x) (y := (sx x)⁻¹ • x) (Lam := M ^ 2) (hν0 x hx).ne'
              (by rw [hpt x hx]; exact t1) (by rw [hs2 x hx]; exact hσM x hx) (hνM x hx)
            rw [hs2 x hx, smul_smul] at h5
            exact ⟨h5.tensor.mono hηp4, h5.norm.trans hηp4, h5.trace.trans hηp4⟩
          · intro M₁ hM₁ hA₁
            rw [hvg x hx, hvJ x hx] at hA₁ ⊢
            have h5 := t2 (8 * M₁) (by linarith) (Adm.units hA₁ hM₁ (hν0 x hx) (hσ0 x hx) (hl0 l₀).1 (hl0 l₀).2 c1 c2 c3 c4)
            have h6 := hA₁.units_back (hν0 x hx) (hl0 l₀).1 c1
            set ψ := |ip (g₁ x) ((ν x)⁻¹ • J₁ x) (f l₀ x)| + √((ν x ^ 2)⁻¹ * C l₀ x)
            set ψ' := |ip (g₁ x) ((νl l₀)⁻¹ • J₁ x) (f l₀ x)| + √((νl l₀ ^ 2)⁻¹ * C l₀ x)
            have h7 := hK.2 (8 * M₁)
            have hψ' : 0 ≤ ψ' := by positivity
            have h8 : K (8 * M₁) * ψ' + ηp ≤ K (8 * M₁) * (2 * ψ) + ηp :=
              add_le_add_left (mul_le_mul_of_nonneg_left h6 (by linarith)) _
            have h9 : 0 ≤ K (8 * M₁) * ψ' + ηp := by positivity
            have h10 : 2 * (K (8 * M₁) * ψ' + ηp) ≤ 4 * K (8 * M₁) * ψ + ζ := by linarith
            refine (stepSize_scale P (hs0 x hx) (hν0 x hx)).2 ?_
            rw [hpt x hx, hs2 x hx, inv_inv]
            refine ⟨h5.1.mono ?_, fun c d' a a' => (h5.2 c d' a a').trans ?_⟩
            · calc νl l₀ * (K (8 * M₁) * ψ' + ηp) ≤ 2 * ν x * (K (8 * M₁) * ψ' + ηp) :=
                    mul_le_mul_of_nonneg_right c2 h9
                _ = ν x * (2 * (K (8 * M₁) * ψ' + ηp)) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left h10 (hν0 x hx).le
            · calc σl l₀ * (K (8 * M₁) * ψ' + ηp) ≤ 2 * σ x * (K (8 * M₁) * ψ' + ηp) :=
                    mul_le_mul_of_nonneg_right c4 h9
                _ = σ x * (2 * (K (8 * M₁) * ψ' + ηp)) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left h10 (hσ0 x hx).le
        · rw [hcount' x hxi]
          obtain ⟨o1, o2, -, o4, o5, o6⟩ := hm₂.off_all P (isClosed_tsupport _) hxi
          have h0 : C l₀ x = 0 := image_eq_zero_of_notMem_tsupport hxi
          refine hI.same P hls hxi (by simp only [h0, mul_zero]) (by rw [hvg x hx, hvg x hx, o1])
            (by rw [hvJ x hx, hvJ x hx, o2]) (fun c d' a a' => ?_) (by rw [energy_rg, energy_rg, hpt x hx, o5])
          rw [pd2_rg, pd2_rg, hpt x hx]
          congr 1
          exact congrFun (congrFun (congrFun (congrFun o4 c) d') a) a'
  obtain ⟨g₁, J₁, hm, hinv⟩ := key Finset.univ
  have hM21 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  refine ⟨g₁, J₁, hm.mono P subset_rfl ?_, fun x hx => ?_⟩
  · have h1 := hsmall 0 (Nat.zero_le _)
    rw [Finset.card_univ, ← hd]
    have h2 : (d:ℝ) * ηp ≤ ζ := by nlinarith
    rw [pow_zero, one_mul] at h1
    nlinarith
  · have hI := hinv x hx
    have h1 : E ^ cnt Finset.univ x * ζ ≤ η₁ := hsmall _ ((hcnt Finset.univ x).trans (Nat.le_succ _))
    have h1' : 0 ≤ E ^ cnt Finset.univ x * ζ := by positivity
    have h2 : M ^ 2 * (E ^ cnt Finset.univ x * ζ) ≤ η := (mul_le_mul_of_nonneg_left h1 hM20.le).trans hη₁η
    have h3 : M * (E ^ cnt Finset.univ x * ζ) ≤ η := (mul_le_mul_of_nonneg_right hM2 h1').trans h2
    refine ⟨?_, fun M₁ ψ n hM₁ hψ hA hn hψ' => ?_⟩
    · have h4 := hI.err.scale P (s := (sx x)⁻¹) (ν := (ν x)⁻¹) (y := x) (Lam := M ^ 2) (inv_ne_zero (hν0 x hx).ne')
        (by rw [inv_pow, hs2 x hx, inv_inv]; exact (hνσ x hx).2.2.2.trans hM2)
        (by rw [inv_pow, inv_inv]; exact pow_le_pow_left₀ (hν0 x hx).le (hνσ x hx).2.1 2)
      rw [rg_inv (hs0 x hx).ne', rg_inv (hs0 x hx).ne', rJ_inv (hs0 x hx).ne' (hν0 x hx).ne',
        rJ_inv (hs0 x hx).ne' (hν0 x hx).ne', inv_pow (sx x), hs2 x hx, inv_inv] at h4
      have hνx := (hν0 x hx).ne'
      have hσx := (hσ0 x hx).ne'
      have e1 : (ν x)⁻¹ ^ 2 * σ x * (ν x ^ 2 * (σ x)⁻¹ * b x) = b x := by field_simp
      have e2 : ((ν x)⁻¹ ^ 2)⁻¹ • ∑ l, ((ν x ^ 2)⁻¹ * C l x) • dyad (f l x) = ∑ l, C l x • dyad (f l x) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [smul_smul]; congr 1; field_simp
      rw [e1, e2] at h4
      exact ⟨h4.tensor.mono h2, h4.norm.trans h2, h4.trace.trans h2⟩
    · obtain ⟨M₂, m1, m2, m3, m4⟩ : ∃ M₂, 1 ≤ M₂ ∧ M₂ ≤ M ∧ M₂ ≤ M₁ ∧
          HAdmN M₂ (ν x) (σ x) (g x) (J x) (b x) (fun l => x ∈ tsupport (C l)) (fun l => f l x) (fun l => C l x) := by
        rcases le_total M₁ M with h | h
        · exact ⟨M₁, hM₁, h, le_rfl, hA⟩
        · exact ⟨M, hM, le_rfl, h, hadm x hx⟩
      have h4 := (hI.adm M₂ m1 m2 (by rw [hvg x hx, hvJ x hx]; exact m4)).2 ψ hψ
        (fun l hl => by rw [hvg x hx, hvJ x hx]; exact hψ' l hl)
      have hcn : cnt Finset.univ x ≤ n := hn _ fun l hl => (Finset.mem_filter.1 hl).2
      have h5 : sizeConst G (cnt Finset.univ x) M₂ ≤ 1 + sizeConst G n M₁ := by
        have h6 := (sizeConst_props hG hG' _).2.2 n hcn M₂
        have h7 := (sizeConst_props hG hG' n).2.1 m3
        linarith
      have h8 := (stepSize_scale P (hs0 x hx) (hν0 x hx)).1 h4
      rw [hpt x hx, hs2 x hx, inv_inv] at h8
      have h9 : ∀ t, 0 ≤ t → t ≤ M → t * (sizeConst G (cnt Finset.univ x) M₂ * ψ + E ^ cnt Finset.univ x * ζ)
          ≤ t * ((1 + sizeConst G n M₁) * ψ) + η := fun t ht htM => by
        have e1 : t * (sizeConst G (cnt Finset.univ x) M₂ * ψ) ≤ t * ((1 + sizeConst G n M₁) * ψ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 hψ) ht
        have e2 : t * (E ^ cnt Finset.univ x * ζ) ≤ η := (mul_le_mul_of_nonneg_right htM h1').trans h3
        rw [mul_add]; linarith
      exact ⟨h8.1.mono (h9 _ (hν0 x hx).le (hνσ x hx).2.1),
        fun c d' a a' => (h8.2 c d' a a').trans (h9 _ (hσ0 x hx).le (hνσ x hx).2.2.2)⟩

end Flexibility
