import Flex.ExactStatement

/-!
# Package 4, part 1: one term with transversality (`PatchExact → TermExact`)

`TermExactT` below is `TermExact` with a general monotone constant `H (M + M₁)` in the estimate of the size instead of
`K M * M₁²`. Reason: `PatchExact` bounds the change of the current by `K ψ / k_0²`, and this change enters the size of
the next patch, so each of the 81 colours of patches adds a power of `M₁`. For `TermsExact` this makes no difference,
because there `M₁` is a function of `M`.

Proof. The patches are divided into 81 colours, patches of one colour are disjoint (`exists_grid_col`). `colour_step`
does all patches of one colour: at every point at most one of them is active, the others change the metric by an amount
that is as small as desired, and `J` not at all. Then induction over the colours (`colours`).
-/

open Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Exact

/-! ## Constants -/

lemma p4const_max : IsConst fun M => max M 1 := ⟨fun _ _ h => max_le_max_right 1 h, fun _ => le_max_right _ _⟩

lemma p4const_comp {K L : ℝ → ℝ} (hK : IsConst K) (hL : IsConst L) : IsConst fun M => K (L M) :=
  ⟨fun _ _ h => hK.1 (hL.1 h), fun _ => hK.2 _⟩

lemma p4const_mul {K L : ℝ → ℝ} (hK : IsConst K) (hL : IsConst L) : IsConst fun M => K M * L M :=
  ⟨fun _ _ h => mul_le_mul (hK.1 h) (hL.1 h) (zero_le_one.trans (hL.2 _)) (zero_le_one.trans (hK.2 _)),
    fun M => one_le_mul_of_one_le_of_one_le (hK.2 M) (hL.2 M)⟩

lemma p4const_add {K L : ℝ → ℝ} (hK : IsConst K) (hL : IsConst L) : IsConst fun M => K M + L M :=
  ⟨fun _ _ h => add_le_add (hK.1 h) (hL.1 h), fun M => by linarith [hK.2 M, hL.2 M]⟩

lemma p4const_const {c : ℝ} (hc : 1 ≤ c) : IsConst fun _ => c := ⟨fun _ _ _ => le_rfl, fun _ => hc⟩

/-- The constant of D5. -/
def gam (M : ℝ) : ℝ := 1000 * max M 1 ^ 7

lemma gam_const : IsConst gam := D5_isConst
lemma le_gam (M : ℝ) : M ≤ gam M := D5_le_const M
lemma one_le_gam (M : ℝ) : 1 ≤ gam M := gam_const.2 M
lemma gam_eq {M : ℝ} (hM : 1 ≤ M) : gam M = 1000 * M ^ 7 := by rw [gam, max_eq_left hM]

/-! ## Admissible values after some terms, relative to the first state -/

/-- As `D5_core`, for any set `s` of terms that are done, with a bound `B` for `J'` itself. The smallness of the
changes does not depend on `B`. -/
theorem admN_after_bound {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℝ} {g g' : Mat4} {J J' : Vec4} {b : ℝ} {act : ι → Prop}
    {f : ι → Vec4} {c : ι → ℝ} {B : ℝ} (s : Finset ι) (hM : 1 ≤ M)
    (hB : gam M ≤ B) (h : AdmN M g J b act f c) (hg' : IsLorentzian g')
    (h1 : MLe (g' - g) (gam M)⁻¹) (h2 : VLe J' B)
    (h3 : |ip g' J' J' - (ip g J J + ∑ l ∈ s, c l * ip g (f l) (f l))| ≤ (gam M)⁻¹) :
    AdmN B g' J' b (fun l => act l ∧ l ∉ s) f (fun l => if l ∈ s then 0 else c l) := by
  rw [gam_eq hM] at *
  have hM0 : 0 < M := by linarith
  have hp : ∀ k, 1 ≤ M ^ k := fun k => one_le_pow₀ hM
  have hM7 : M ≤ M ^ 7 := by
    have := pow_le_pow_right₀ hM (show 1 ≤ 7 by norm_num)
    rwa [pow_one] at this
  have hK0 : 0 < 1000 * M ^ 7 := by positivity
  have hMK : 32 * M ≤ 1000 * M ^ 7 := by linarith
  set e := (1000 * M ^ 7)⁻¹ with he
  have he0 : 0 < e := inv_pos.2 hK0
  have he32 : e ≤ (32 * M)⁻¹ := inv_anti₀ (by positivity) hMK
  have he1 : e ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hMe : M⁻¹ = 1000 * M ^ 6 * e := by rw [he]; field_simp
  have heM : e ≤ M⁻¹ := by rw [hMe]; nlinarith [hp 6]
  have hBe : B⁻¹ ≤ e := inv_anti₀ hK0 hB
  have hd : ∀ l, act l → |ip g' (f l) (f l) - ip g (f l) (f l)| ≤ 16 * (e * (M * M)) := fun l hl =>
    D5_ip_diff h1 (h.f_le l hl)
  have h26 : M * M ≤ M ^ 6 := by
    have := pow_le_pow_right₀ hM (show 2 ≤ 6 by norm_num)
    calc M * M = M ^ 2 := by ring
      _ ≤ M ^ 6 := this
  refine ⟨hg', fun i j => ?_, ?_, h2, fun l hl => (h.f_le l hl.1).mono (by linarith), fun l hl => ?_,
    hBe.trans (heM.trans h.b_ge), h.b_le.trans (by linarith), fun l => ?_, fun l hl => ?_, ?_⟩
  · have h4 : g' i j = g i j + (g' - g) i j := by simp
    rw [h4]
    have h5 := (abs_add_le (g i j) ((g' - g) i j)).trans (add_le_add (h.g_le i j) (h1 i j))
    linarith
  · exact (inv_bound hM h.lor.isUnit_det hg'.isUnit_det h.inv_le (h1.mono he32)).mono (by linarith)
  · have h4 := (abs_le.1 (hd l hl.1)).1
    have h5 := h.f_sp l hl.1
    rw [hMe] at h5
    have h6 : e * (M * M) ≤ e * M ^ 6 := mul_le_mul_of_nonneg_left h26 he0.le
    have h7 : e * 1 ≤ e * M ^ 6 := mul_le_mul_of_nonneg_left (hp 6) he0.le
    linarith
  · by_cases hl : l ∈ s
    · simp [hl]
    · simpa only [ite_eq_right hl] using h.c_nonneg l
  · by_cases hl' : l ∈ s
    · simp [hl']
    · simpa only [ite_eq_right hl'] using h.c_zero l fun ha => hl ⟨ha, hl'⟩
  · have h4 : ∑ l, (if l ∈ s then 0 else c l) * ip g' (f l) (f l) ≤
        ∑ l, ((c l * ip g (f l) (f l) - if l ∈ s then c l * ip g (f l) (f l) else 0)
          + c l * (16 * (e * (M * M)))) := by
      refine Finset.sum_le_sum fun l _ => ?_
      have h0 : 0 ≤ c l * (16 * (e * (M * M))) := mul_nonneg (h.c_nonneg l) (by positivity)
      by_cases hl : l ∈ s
      · simp only [ite_eq_left hl]; linarith
      · simp only [ite_eq_right hl]
        by_cases ha : act l
        · have h5 := (abs_le.1 (hd l ha)).2
          have h6 : c l * ip g' (f l) (f l) ≤ c l * (ip g (f l) (f l) + 16 * (e * (M * M))) :=
            mul_le_mul_of_nonneg_left (by linarith) (h.c_nonneg l)
          linarith
        · simp [h.c_zero l ha]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul] at h4
    have h5 : (∑ l, c l) * (16 * (e * (M * M))) ≤ 16 * M ^ 4 * (16 * (e * (M * M))) :=
      mul_le_mul_of_nonneg_right (D5_sum_le h hM) (by positivity)
    have h6 : 16 * M ^ 4 * (16 * (e * (M * M))) = 256 * (e * M ^ 6) := by ring
    have h7 := (abs_le.1 h3).2
    have h8 := h.room
    rw [hMe] at h8
    have h9 : e * 1 ≤ e * M ^ 6 := mul_le_mul_of_nonneg_left (hp 6) he0.le
    linarith

/-- The case `B = gam M`. -/
theorem admN_after {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℝ} {g g' : Mat4} {J J' : Vec4} {b : ℝ} {act : ι → Prop}
    {f : ι → Vec4} {c : ι → ℝ} (s : Finset ι) (hM : 1 ≤ M) (h : AdmN M g J b act f c) (hg' : IsLorentzian g')
    (h1 : MLe (g' - g) (gam M)⁻¹) (h2 : VLe J' (gam M))
    (h3 : |ip g' J' J' - (ip g J J + ∑ l ∈ s, c l * ip g (f l) (f l))| ≤ (gam M)⁻¹) :
    AdmN (gam M) g' J' b (fun l => act l ∧ l ∉ s) f (fun l => if l ∈ s then 0 else c l) :=
  admN_after_bound s hM le_rfl h hg' h1 h2 h3

/-- The same for a part `c₁` of the amplitude of one term. -/
theorem adm_after {M : ℝ} {g g' : Mat4} {J J' f : Vec4} {b c c₁ : ℝ} (hM : 1 ≤ M) (h : Adm M g J f b c) (h0 : 0 ≤ c₁)
    (hc : c₁ ≤ c) (hg' : IsLorentzian g') (h1 : MLe (g' - g) (gam M)⁻¹) (h2 : VLe J' (gam M))
    (h3 : |ip g' J' J' - (ip g J J + c₁ * ip g f f)| ≤ (gam M)⁻¹) : Adm (gam M) g' J' f b (c - c₁) := by
  have h4 : AdmN M g J b (fun _ : Bool => True) (fun _ => f) (fun l => if l then c₁ else c - c₁) := by
    refine ⟨h.lor, h.g_le, h.inv_le, h.J_le, fun _ _ => h.f_le, fun _ _ => h.f_sp, h.b_ge, h.b_le, fun l => ?_,
      fun l hl => absurd trivial hl, ?_⟩
    · cases l
      · simpa using hc
      · simpa using h0
    · have h5 := h.room
      simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
      linarith
  have h6 := admN_after {true} hM h4 hg' h1 h2 (by simpa using h3)
  have h8 := h6.adm (one_le_gam M) (l := false) ⟨trivial, by simp⟩
  simpa using h8

/-! ## Steps at one point -/

section Point
variable {g g₁ g₂ : Pt 4 → Mat4} {J J₁ J₂ : Pt 4 → Vec4} {x : Pt 4}

lemma p4_err_mono {b e e' : ℝ} {R : Mat4} (h : StepErr std g J g₁ J₁ b R x e) (he : e ≤ e') :
    StepErr std g J g₁ J₁ b R x e' := ⟨h.tensor.mono he, h.norm.trans he, h.trace.trans he⟩

lemma p4_size_mono {e e' : ℝ} (h : StepSize std g J g₁ J₁ x e) (he : e ≤ e') : StepSize std g J g₁ J₁ x e' :=
  ⟨h.cur.mono he, fun c d a a' => (h.d2 c d a a').trans he⟩

lemma p4_err_refl {b e : ℝ} (he : 0 ≤ e) : StepErr std g J g J b 0 x e := by
  refine ⟨fun a a' => ?_, ?_, ?_⟩
  · simpa using he
  · simpa [gtr] using he
  · simpa using he

lemma p4_size_refl {e : ℝ} (he : 0 ≤ e) : StepSize std g J g J x e :=
  ⟨fun a => by simpa using he, fun c d a a' => by simpa using he⟩

/-- A point outside the support of an exact move: `J` does not change, the metric and `T` change by at most `e`. -/
theorem XMove.quiet_step {Ω S : Set (Pt 4)} {b₀ e : ℝ} (h : XMove Ω S b₀ e g J g₁ J₁) (hx : x ∈ Ω) (hb : x 0 < b₀)
    (hS : x ∉ S) {B : ℝ} (hB : VLe (J x) B) (b : ℝ) :
    0 ≤ e ∧ J₁ x = J x ∧ StepErr std g J g₁ J₁ b 0 x ((1 + 16 * B ^ 2) * e) ∧ StepSize std g J g₁ J₁ x e := by
  have he : 0 ≤ e := (abs_nonneg _).trans ((h.close x hx hb).1 0 0)
  have hJ := h.off_J x hS
  obtain ⟨q1, q2⟩ := h.quiet x hx hb hS
  have h2 : 0 ≤ 16 * B ^ 2 * e := by positivity
  refine ⟨he, hJ, ⟨fun a c => ?_, ?_, ?_⟩, ⟨fun a => ?_, q1⟩⟩
  · have h1 : (energy std g₁ x - b • dyad (J₁ x) - (energy std g x - b • dyad (J x) - b • (0 : Mat4))) a c
        = (energy std g₁ x - energy std g x) a c := by
      rw [hJ]; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
    rw [h1]
    exact (q2 a c).trans (by linarith)
  · have h1 : gtr (g x) (0 : Mat4) = 0 := by simp [gtr]
    rw [h1, add_zero, hJ]
    have h3 := D5_ip_diff (h.close x hx hb).1 hB
    linarith
  · rw [h.trace x hx hb, sub_self, abs_zero]; linarith
  · rw [hJ]; simpa using he

/-- The estimates of a step with the term `c f f`, whose phase has the defect `κ`. -/
structure StepAct (K T κ e : ℝ) (g : Pt 4 → Mat4) (J : Pt 4 → Vec4) (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4) (f : Vec4)
    (b c : ℝ) (x : Pt 4) : Prop where
  err : StepErr std g J g' J' b (c • dyad f) x (T * κ + e)
  size : StepSize std g J g' J' x (T * (|ip (g x) (J x) f| + √c) + e)
  dual : ∀ v, VLe v 1 → |v ⬝ᵥ J' x| ≤ K * (|v ⬝ᵥ J x| + |v ⬝ᵥ f|) + (K * κ + e)

theorem StepAct.mono {K T κ e e' : ℝ} {f : Vec4} {b c : ℝ} (h : StepAct K T κ e g J g₁ J₁ f b c x) (he : e ≤ e') :
    StepAct K T κ e' g J g₁ J₁ f b c x :=
  ⟨p4_err_mono h.err (by linarith), p4_size_mono h.size (by linarith), fun v hv => (h.dual v hv).trans (by linarith)⟩

lemma p4_single_le (a : Fin 4) : VLe (Pi.single a 1) 1 := fun c => by
  by_cases h : c = a
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- The bound of `J'` that follows from the last estimate. -/
theorem p4_dual_bound {K E M : ℝ} {J J' f : Vec4} (hK : 0 ≤ K) (hJ : VLe J M) (hf : VLe f M)
    (h : ∀ v, VLe v 1 → |v ⬝ᵥ J'| ≤ K * (|v ⬝ᵥ J| + |v ⬝ᵥ f|) + E) : VLe J' (2 * K * M + E) := fun a => by
  have h1 := h _ (p4_single_le a)
  simp only [single_dotProduct, one_mul] at h1
  have h2 : K * (|J a| + |f a|) ≤ K * (M + M) := mul_le_mul_of_nonneg_left (add_le_add (hJ a) (hf a)) hK
  linarith

theorem StepAct.then_quiet {Ω S : Set (Pt 4)} {b₀ K T κ e e₂ : ℝ} {f : Vec4} {b c : ℝ}
    (h : StepAct K T κ e g J g₁ J₁ f b c x) (h' : XMove Ω S b₀ e₂ g₁ J₁ g₂ J₂) (hx : x ∈ Ω) (hb : x 0 < b₀) (hS : x ∉ S)
    {B : ℝ} (hB : VLe (J₁ x) B) : StepAct K T κ (e + (1 + 16 * B ^ 2) * e₂) g J g₂ J₂ f b c x := by
  obtain ⟨he, hJ, q1, q2⟩ := h'.quiet_step hx hb hS hB b
  have h2 : 0 ≤ 16 * B ^ 2 * e₂ := by positivity
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · have h1 := h.err.trans std q1 (e₂ := 0) (by simp [gtr]) le_rfl
    rw [add_zero] at h1
    exact p4_err_mono h1 (by linarith)
  · exact p4_size_mono (h.size.trans std q2) (by linarith)
  · rw [hJ]; exact (h.dual v hv).trans (by linarith)

theorem p4_quiet_then_act {Ω S : Set (Pt 4)} {b₀ K T κ e e₁ M : ℝ} {f : Vec4} {b c : ℝ} (hM : 1 ≤ M) (hT : 0 ≤ T)
    (hA : Adm M (g x) (J x) f b c) (h' : XMove Ω S b₀ e₁ g J g₁ J₁) (hx : x ∈ Ω) (hb : x 0 < b₀) (hS : x ∉ S)
    (h : StepAct K T κ e g₁ J₁ g₂ J₂ f b c x) :
    StepAct K T κ (e + (1 + 16 * M ^ 2 + 256 * M ^ 6 + 16 * M ^ 2 * T) * e₁) g J g₂ J₂ f b c x := by
  obtain ⟨he, hJ, q1, q2⟩ := h'.quiet_step hx hb hS hA.J_le b
  have hcl := (h'.close x hx hb).1
  have p1 : 0 ≤ 16 * M ^ 2 * e₁ := by positivity
  have p2 : 0 ≤ 256 * M ^ 6 * e₁ := by positivity
  have p3 : 0 ≤ 16 * M ^ 2 * T * e₁ := by positivity
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · have h1 := q1.trans std h.err (F3b_trace hA.f_le hA.c_nonneg (F3b_amp_le hA hM) hcl) p2
    rw [zero_add] at h1
    exact p4_err_mono h1 (by linarith)
  · refine p4_size_mono (q2.trans std h.size) ?_
    have h1 : |ip (g₁ x) (J₁ x) f| ≤ |ip (g x) (J x) f| + 16 * M ^ 2 * e₁ := by
      have h2 : ip (g₁ x) (J₁ x) f = ip (g x) (J x) f + ip (g₁ x - g x) (J x) f := by
        rw [hJ]; simp only [ip, sub_mulVec, dotProduct_sub]; ring
      rw [h2]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((hcl.ip hA.J_le hA.f_le).trans (le_of_eq (by ring))))
    have h3 : T * (|ip (g₁ x) (J₁ x) f| + √c) ≤ T * (|ip (g x) (J x) f| + 16 * M ^ 2 * e₁ + √c) :=
      mul_le_mul_of_nonneg_left (by linarith) hT
    linarith
  · have h1 := h.dual v hv
    rw [hJ] at h1
    exact h1.trans (by linarith)

/-- A quiet step is a step with amplitude 0. -/
theorem p4_quiet_act {Ω S : Set (Pt 4)} {b₀ K T κ e M : ℝ} (f : Vec4) (b : ℝ) (hK : 1 ≤ K) (hT : 0 ≤ T) (hκ : 0 ≤ κ)
    (hJ : VLe (J x) M) (h : XMove Ω S b₀ e g J g₁ J₁) (hx : x ∈ Ω) (hb : x 0 < b₀) (hS : x ∉ S) :
    StepAct K T κ ((1 + 16 * M ^ 2) * e) g J g₁ J₁ f b 0 x := by
  obtain ⟨he, hJ', q1, q2⟩ := h.quiet_step hx hb hS hJ b
  have p1 : 0 ≤ 16 * M ^ 2 * e := by positivity
  have p2 : 0 ≤ T * κ := mul_nonneg hT hκ
  refine ⟨?_, p4_size_mono q2 ?_, fun v _ => ?_⟩
  · rw [zero_smul]; exact p4_err_mono q1 (by linarith)
  · have : 0 ≤ T * (|ip (g x) (J x) f| + √0) := by positivity
    linarith
  · rw [hJ']
    have h1 : 0 ≤ |v ⬝ᵥ J x| := abs_nonneg _
    have h2 : 0 ≤ |v ⬝ᵥ f| := abs_nonneg _
    have h3 : |v ⬝ᵥ J x| + |v ⬝ᵥ f| ≤ K * (|v ⬝ᵥ J x| + |v ⬝ᵥ f|) := le_mul_of_one_le_left (by linarith) hK
    have h4 : 0 ≤ K * κ := by positivity
    linarith

end Point

/-! ## All patches of one colour -/

/-- The statement of `PatchExact` for the constant `K`. -/
def PatchSpec (K : ℝ → ℝ) : Prop := ∀ (M b : ℝ) (Ω : Set (Pt 4)) (g : Pt 4 → Mat4) (J f : Pt 4 → Vec4)
    (β C : Pt 4 → ℝ) (ℓ : Pt 4 →L[ℝ] ℝ), 1 ≤ M → IsOpen Ω → Fwd Ω b → ContDiffOn ℝ ∞ g Ω → ContDiffOn ℝ ∞ J Ω →
    ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ β Ω → ContDiffOn ℝ ∞ C Ω → (∀ x ∈ Ω, IsLorentzian (g x) ∧ NullG (g x)) →
    IsCompact (tsupport C) → tsupport C ⊆ Ω → (∀ x ∈ tsupport C, x 0 < b) →
    (∀ x ∈ tsupport C, Adm M (g x) (J x) (f x) (β x) (C x)) → ‖kvec std ℓ‖ = 1 → kvec std ℓ 0 ≠ 0 →
    (∀ x ∈ tsupport C, K M * (|kvec std ℓ ⬝ᵥ J x| + |kvec std ℓ ⬝ᵥ f x|) ≤ 1) →
    ∀ e : ℝ, 0 < e → ∃ (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4), XMove Ω (tsupport C) b e g J g' J' ∧
      ∀ x ∈ tsupport C,
        StepErr std g J g' J' (β x) (C x • dyad (f x)) x
          (K M * (|kvec std ℓ ⬝ᵥ J x| + |kvec std ℓ ⬝ᵥ f x|) / kvec std ℓ 0 ^ 2 + e) ∧
        StepSize std g J g' J' x (K M * (|ip (g x) (J x) (f x)| + √(C x)) / kvec std ℓ 0 ^ 2 + e) ∧
        ∀ v, VLe v 1 → |v ⬝ᵥ J' x| ≤
          K M * (|v ⬝ᵥ J x| + |v ⬝ᵥ f x| + |kvec std ℓ ⬝ᵥ J x| + |kvec std ℓ ⬝ᵥ f x|) + e

/-- The data that all statements of this package have in common. -/
structure TData (b : ℝ) (Ω : Set (Pt 4)) (g : Pt 4 → Mat4) (J : Pt 4 → Vec4) (β : Pt 4 → ℝ) : Prop where
  op : IsOpen Ω
  fwd : Fwd Ω b
  hg : ContDiffOn ℝ ∞ g Ω
  hJ : ContDiffOn ℝ ∞ J Ω
  hβ : ContDiffOn ℝ ∞ β Ω
  lor : ∀ x ∈ Ω, IsLorentzian (g x) ∧ NullG (g x)

theorem TData.move {b b' e : ℝ} {Ω S : Set (Pt 4)} {g g' : Pt 4 → Mat4} {J J' : Pt 4 → Vec4} {β : Pt 4 → ℝ}
    (h : TData b Ω g J β) (h' : XMove Ω S b' e g J g' J') : TData b Ω g' J' β :=
  ⟨h.op, h.fwd, h'.smooth_g, h'.smooth_J, h.hβ, h'.lorentz⟩

lemma p4_div_sq_le {a m t : ℝ} (ha : 0 ≤ a) (hm : 1 ≤ m) (h : m⁻¹ ≤ |t|) : a / t ^ 2 ≤ a * m ^ 2 := by
  have hm0 : 0 < m := by linarith
  have h1 : 0 < |t| := (inv_pos.2 hm0).trans_le h
  have h2 : 1 ≤ m * |t| := by rwa [inv_le_iff_one_le_mul₀' hm0] at h
  have h3 : 1 ≤ m ^ 2 * t ^ 2 := by
    rw [← sq_abs t, ← mul_pow]; exact one_le_pow₀ h2
  rw [div_le_iff₀ (by rw [← sq_abs]; positivity)]
  nlinarith

/-- **All patches of one colour.** Their supports are disjoint. `K₁ = K₀(gam M)`. -/
theorem colour_step {K₀ : ℝ → ℝ} (hK₀ : IsConst K₀) (hP : PatchSpec K₀) {M m b κ : ℝ} {Ω : Set (Pt 4)}
    {g : Pt 4 → Mat4} {J f : Pt 4 → Vec4} {β : Pt 4 → ℝ} (hM : 1 ≤ M) (hm : 1 ≤ m) (D : TData b Ω g J β)
    (hf : ContDiffOn ℝ ∞ f Ω) {N : ℕ} {C : Fin N → Pt 4 → ℝ} {ℓ : Fin N → Pt 4 →L[ℝ] ℝ}
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) Ω) (hc : ∀ i, IsCompact (tsupport (C i))) (hΩ : ∀ i, tsupport (C i) ⊆ Ω)
    (hb : ∀ i, ∀ x ∈ tsupport (C i), x 0 < b)
    (hℓ : ∀ i, ‖kvec std (ℓ i)‖ = 1 ∧ m⁻¹ ≤ |kvec std (ℓ i) 0|)
    (hκ : ∀ i, ∀ x ∈ tsupport (C i), |kvec std (ℓ i) ⬝ᵥ J x| + |kvec std (ℓ i) ⬝ᵥ f x| ≤ κ)
    (hκ1 : K₀ (gam M) * κ ≤ 1) (s : Finset (Fin N))
    (hA : ∀ i ∈ s, ∀ x ∈ tsupport (C i), Adm M (g x) (J x) (f x) (β x) (C i x))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (tsupport (C i)) (tsupport (C j))) :
    ∀ e : ℝ, 0 < e → ∃ (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4), XMove Ω (⋃ i ∈ s, tsupport (C i)) b e g J g' J' ∧
      ∀ i ∈ s, ∀ x ∈ tsupport (C i),
        StepAct (K₀ (gam M)) (K₀ (gam M) * m ^ 2) κ e g J g' J' (f x) (β x) (C i x) x := by
  classical
  have hK1 := hK₀.2 (gam M)
  set K₁ := K₀ (gam M) with hK₁
  have hK0 : 0 ≤ K₁ := by linarith
  set T := K₁ * m ^ 2 with hTdef
  have hT : 0 ≤ T := by positivity
  induction s using Finset.induction_on with
  | empty => exact fun e he => ⟨g, J, XMove.refl he.le D.hg D.hJ D.lor, by simp⟩
  | insert i s his ih =>
    intro e he
    have hs' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (tsupport (C i)) (tsupport (C j)) := fun j hj j' hj' =>
      hs j (Finset.mem_insert_of_mem hj) j' (Finset.mem_insert_of_mem hj')
    -- the two accuracies
    set W := 2 * (1 + 16 * M ^ 2 + 256 * M ^ 6 + 16 * M ^ 2 * T + 16 * M ^ 2 * gam M + gam M) with hW
    have hG1 := one_le_gam M
    have hW0 : 0 < W := by positivity
    set e' := min e 1 with he'
    have he'0 : 0 < e' := lt_min he one_pos
    have he'e : e' ≤ e := min_le_left _ _
    have he'1 : e' ≤ 1 := min_le_right _ _
    set e₁ := e' / W with he₁
    have he₁0 : 0 < e₁ := div_pos he'0 hW0
    have hWe : W * e₁ = e' := by rw [he₁]; field_simp
    set B := 2 * K₁ * M + 2 with hB
    set e₂ := e' / (2 * (1 + 16 * B ^ 2)) with he₂
    have he₂0 : 0 < e₂ := by positivity
    have hBe : (1 + 16 * B ^ 2) * e₂ = e' / 2 := by rw [he₂]; field_simp
    have p1 : 0 ≤ 16 * M ^ 2 * e₁ := by positivity
    have p2 : 0 ≤ 256 * M ^ 6 * e₁ := by positivity
    have p3 : 0 ≤ 16 * M ^ 2 * T * e₁ := by positivity
    have p4 : 0 ≤ 16 * M ^ 2 * gam M * e₁ := by positivity
    have p5 : 0 ≤ gam M * e₁ := by positivity
    have p6 : 0 ≤ 16 * B ^ 2 * e₂ := by positivity
    have hsplit : W * e₁ = 2 * e₁ + 2 * (16 * M ^ 2 * e₁) + 2 * (256 * M ^ 6 * e₁) + 2 * (16 * M ^ 2 * T * e₁)
      + 2 * (16 * M ^ 2 * gam M * e₁) + 2 * (gam M * e₁) := by rw [hW]; ring
    obtain ⟨g₁, J₁, hm₁, hst₁⟩ := ih (fun j hj => hA j (Finset.mem_insert_of_mem hj)) hs' e₁ he₁0
    have hout : ∀ x ∈ tsupport (C i), x ∉ ⋃ j ∈ s, tsupport (C j) := fun x hx h => by
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (hs i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun h => his (h ▸ hj))) hx hxj
    have hJ₁ : ∀ x ∈ tsupport (C i), J₁ x = J x := fun x hx => hm₁.off_J x (hout x hx)
    have D₁ := D.move hm₁
    -- admissible values on the next patch
    have hA₁ : ∀ x ∈ tsupport (C i), Adm (gam M) (g₁ x) (J₁ x) (f x) (β x) (C i x) := fun x hx => by
      have hA0 := hA i (Finset.mem_insert_self _ _) x hx
      have hcl := (hm₁.close x (hΩ i hx) (hb i x hx)).1
      have hsm : ∀ y, y * gam M ≤ 1 → y ≤ (gam M)⁻¹ := fun y hy => by
        rwa [← one_div, le_div_iff₀ (by linarith)]
      have h1 := adm_after (c₁ := 0) hM hA0 le_rfl hA0.c_nonneg (hm₁.lorentz x (hΩ i hx)).1
        (hcl.mono (hsm e₁ (by linarith)))
        (J' := J₁ x) (by rw [hJ₁ x hx]; exact hA0.J_le.mono (le_gam M)) (by
          rw [hJ₁ x hx, zero_mul, add_zero]
          exact (D5_ip_diff hcl hA0.J_le).trans (hsm _ (by linarith)))
      simpa using h1
    have hκ₁ : ∀ x ∈ tsupport (C i), |kvec std (ℓ i) ⬝ᵥ J₁ x| + |kvec std (ℓ i) ⬝ᵥ f x| ≤ κ := fun x hx => by
      rw [hJ₁ x hx]; exact hκ i x hx
    have hk0 : kvec std (ℓ i) 0 ≠ 0 := fun h => by
      have h1 := (hℓ i).2
      rw [h, abs_zero] at h1
      exact absurd h1 (not_le.2 (inv_pos.2 (by linarith)))
    obtain ⟨g₂, J₂, hm₂, hst₂⟩ := hP (gam M) b Ω g₁ J₁ f β (C i) (ℓ i) hG1 D.op D.fwd D₁.hg D₁.hJ hf D.hβ (hC i)
      D₁.lor (hc i) (hΩ i) (hb i) hA₁ (hℓ i).1 hk0
      (fun x hx => (mul_le_mul_of_nonneg_left (hκ₁ x hx) hK0).trans hκ1) e₂ he₂0
    refine ⟨g₂, J₂, (hm₁.trans hm₂).mono ?_ ?_, fun j hj x hx => ?_⟩
    · refine Set.union_subset (fun x hx => ?_) (fun x hx => ?_)
      · obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx
        exact Set.mem_iUnion₂.2 ⟨j, Finset.mem_insert_of_mem hj, hxj⟩
      · exact Set.mem_iUnion₂.2 ⟨i, Finset.mem_insert_self _ _, hx⟩
    · linarith
    · have hxΩ := hΩ j hx
      have hxb := hb j x hx
      rcases Finset.mem_insert.1 hj with rfl | hj
      · -- a point of the new patch
        obtain ⟨r1, r2, r3⟩ := hst₂ x hx
        have hkk := hκ₁ x hx
        have h3 : StepAct K₁ T κ e₂ g₁ J₁ g₂ J₂ (f x) (β x) (C j x) x := by
          refine ⟨p4_err_mono r1 ?_, p4_size_mono r2 ?_, fun v hv => (r3 v hv).trans ?_⟩
          · have h4 := p4_div_sq_le (mul_nonneg hK0 (add_nonneg (abs_nonneg (kvec std (ℓ j) ⬝ᵥ J₁ x))
              (abs_nonneg (kvec std (ℓ j) ⬝ᵥ f x)))) hm (hℓ j).2
            have h5 : K₁ * (|kvec std (ℓ j) ⬝ᵥ J₁ x| + |kvec std (ℓ j) ⬝ᵥ f x|) * m ^ 2 ≤ T * κ := by
              calc _ = T * (|kvec std (ℓ j) ⬝ᵥ J₁ x| + |kvec std (ℓ j) ⬝ᵥ f x|) := by rw [hTdef]; ring
                _ ≤ T * κ := mul_le_mul_of_nonneg_left hkk hT
            linarith
          · have h4 := p4_div_sq_le (mul_nonneg hK0 (add_nonneg (abs_nonneg (ip (g₁ x) (J₁ x) (f x)))
              (Real.sqrt_nonneg (C j x)))) hm (hℓ j).2
            have h5 : K₁ * (|ip (g₁ x) (J₁ x) (f x)| + √(C j x)) * m ^ 2
                = T * (|ip (g₁ x) (J₁ x) (f x)| + √(C j x)) := by rw [hTdef]; ring
            linarith
          · have h4 := mul_le_mul_of_nonneg_left hkk hK0
            linarith
        exact (p4_quiet_then_act hM hT (hA j (Finset.mem_insert_self _ _) x hx) hm₁ hxΩ hxb (hout x hx) h3).mono (by linarith)
      · -- a point of an earlier patch
        have hxi : x ∉ tsupport (C i) := fun h => hout x h (Set.mem_iUnion₂.2 ⟨j, hj, hx⟩)
        have h3 := hst₁ j hj x hx
        have hA0 := hA j (Finset.mem_insert_of_mem hj) x hx
        have h4 : VLe (J₁ x) B := (p4_dual_bound hK0 hA0.J_le hA0.f_le h3.dual).mono (by linarith)
        exact (h3.then_quiet hm₂ hxΩ hxb hxi h4).mono (by linarith)

/-! ## The grid with 81 colours -/

/-- `exists_grid` in dimension 4 with a colouring: the colour of the lattice point `i` is `i mod 3`. Two different
patches of the same colour are disjoint. -/
theorem exists_grid_col {ρ : ℝ} (hρ : 0 < ρ) {S : Set (Pt 4)} (hS : IsCompact S) :
    ∃ (N : ℕ) (χ : Fin N → Pt 4 → ℝ) (col : Fin N → ℕ), (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i x, 0 ≤ χ i x) ∧
      (∀ i, ∀ x ∈ tsupport (χ i), ∀ y ∈ tsupport (χ i), ‖x - y‖ ≤ ρ) ∧ (∀ x, ∑ i, χ i x ≤ 1) ∧
      (∀ x ∈ S, ∑ i, χ i x = 1) ∧ (∀ i, col i < 81) ∧
      ∀ i j, i ≠ j → col i = col j → Disjoint (tsupport (χ i)) (tsupport (χ j)) := by
  classical
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  set σ := ρ / 2 with hσ
  have hσ0 : 0 < σ := by positivity
  obtain ⟨L, hL⟩ := exists_nat_ge (R / σ)
  let e := (Fintype.equivFin (Fin 4 → Fin (2 * L + 1))).symm
  let q : (Fin 4 → Fin (2 * L + 1)) → Fin 4 → Fin 3 := fun i a => ⟨(i a : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩
  have hsum : ∀ x, ∑ i, F1_chi σ L (e i) x = ∑ i, F1_chi σ L i x := fun x =>
    Equiv.sum_comp e fun i => F1_chi σ L i x
  refine ⟨_, fun i => F1_chi σ L (e i), fun i => (Fintype.equivFin (Fin 4 → Fin 3) (q (e i)) : ℕ),
    fun i => F1_chi_contDiff _ _ _, fun i x => F1_chi_nonneg _ _ _ _,
    fun i x hx y hy => ?_, fun x => ?_, fun x hx => ?_, fun i => ?_, fun i j hij hc => ?_⟩
  · rw [pi_norm_le_iff_of_nonneg hρ.le]
    intro a
    have h1 := abs_le.1 (F1_chi_supp σ L (e i) hx a)
    have h2 := abs_le.1 (F1_chi_supp σ L (e i) hy a)
    have h3 : x a = x a / σ * σ := by field_simp
    have h4 : y a = y a / σ * σ := by field_simp
    have h5 : ρ = 2 * σ := by rw [hσ]; ring
    rw [Real.norm_eq_abs, Pi.sub_apply, h3, h4, h5, ← sub_mul, abs_mul, abs_of_pos hσ0]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hσ0.le <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [hsum, F1_chi_sum]
    refine Finset.prod_le_one₀ (fun a _ => sub_nonneg.2 (Real.smoothTransition.monotone ?_)) fun a _ => ?_
    · push_cast; linarith [(Nat.cast_nonneg L : (0:ℝ) ≤ L)]
    · linarith [Real.smoothTransition.le_one (x a / σ + L + 1),
        Real.smoothTransition.nonneg (x a / σ + L + 1 - (2 * L + 1 : ℕ))]
  · rw [hsum, F1_chi_sum]
    refine Finset.prod_eq_one fun a _ => ?_
    have h1 : |x a| ≤ R := (norm_le_pi_norm x a).trans (hR x hx)
    have h2 : |x a / σ| ≤ L := by
      rw [abs_div, abs_of_pos hσ0]
      exact (div_le_div_of_nonneg_right h1 hσ0.le).trans hL
    have h3 := abs_le.1 h2
    rw [Real.smoothTransition.one_of_one_le (by linarith [h3.1]),
      Real.smoothTransition.zero_of_nonpos (by push_cast; linarith [h3.2]), sub_zero]
  · exact (Fintype.equivFin (Fin 4 → Fin 3) (q (e i))).isLt.trans_eq (by simp)
  · rw [Set.disjoint_left]
    intro x hx hy
    refine hij (e.injective (funext fun a => Fin.ext ?_))
    have h1 := abs_le.1 (F1_chi_supp σ L (e i) hx a)
    have h2 := abs_le.1 (F1_chi_supp σ L (e j) hy a)
    have h3 : ((e i a : ℕ) : ℝ) ≤ ((e j a : ℕ) : ℝ) + 2 := by linarith [h1.1, h1.2, h2.1, h2.2]
    have h4 : ((e j a : ℕ) : ℝ) ≤ ((e i a : ℕ) : ℝ) + 2 := by linarith [h1.1, h1.2, h2.1, h2.2]
    have h5 : (e i a : ℕ) ≤ (e j a : ℕ) + 2 := by exact_mod_cast h3
    have h6 : (e j a : ℕ) ≤ (e i a : ℕ) + 2 := by exact_mod_cast h4
    have h7 := congrArg Fin.val (congrFun ((Fintype.equivFin (Fin 4 → Fin 3)).injective (Fin.ext hc)) a)
    have h8 : (e i a : ℕ) % 3 = (e j a : ℕ) % 3 := h7
    omega

lemma p4_exists_lin (k : Vec4) : ∃ ℓ : Pt 4 →L[ℝ] ℝ, kvec std ℓ = k := by
  refine ⟨LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ k), funext fun a => ?_⟩
  show k ⬝ᵥ (Pi.single a 1 : Pt 4) = k a
  rw [dotProduct_single, mul_one]

/-- The patches with their phases; the phase of a patch comes from `Trans` at one of its points. -/
theorem exists_patches_col {S : Set (Pt 4)} (hS : IsCompact S) {J f : Pt 4 → Vec4} (hJ : ContinuousOn J S)
    (hf : ContinuousOn f S) {m ζ : ℝ} (hm : 1 ≤ m) (hT : ∀ x ∈ S, Trans m (J x) (f x)) (hζ : 0 < ζ) :
    ∃ (N : ℕ) (χ : Fin N → Pt 4 → ℝ) (ℓ : Fin N → Pt 4 →L[ℝ] ℝ) (col : Fin N → ℕ), (∀ i, ContDiff ℝ ∞ (χ i)) ∧
      (∀ i x, 0 ≤ χ i x) ∧ (∀ x, ∑ i, χ i x ≤ 1) ∧ (∀ x ∈ S, ∑ i, χ i x = 1) ∧ (∀ i, col i < 81) ∧
      (∀ i j, i ≠ j → col i = col j → Disjoint (tsupport (χ i)) (tsupport (χ j))) ∧
      (∀ i, ‖kvec std (ℓ i)‖ = 1 ∧ m⁻¹ ≤ |kvec std (ℓ i) 0|) ∧
      ∀ i, ∀ x ∈ tsupport (χ i), x ∈ S → |kvec std (ℓ i) ⬝ᵥ J x| + |kvec std (ℓ i) ⬝ᵥ f x| ≤ ζ := by
  obtain ⟨δ₁, hδ₁, h1⟩ := F3a_unif hS hJ (show 0 < ζ / 8 by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := F3a_unif hS hf (show 0 < ζ / 8 by positivity)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  obtain ⟨N, χ, col, c1, c2, c3, c4, c5, c6, c7⟩ := exists_grid_col (half_pos hδ) hS
  have hsmall : ∀ i, ∀ x ∈ tsupport (χ i), ∀ y ∈ tsupport (χ i), ‖x - y‖ < min δ₁ δ₂ := fun i x hx y hy =>
    (c3 i x hx y hy).trans_lt (half_lt_self hδ)
  have hphase : ∀ i, ∃ ℓ : Pt 4 →L[ℝ] ℝ, (‖kvec std ℓ‖ = 1 ∧ m⁻¹ ≤ |kvec std ℓ 0|) ∧
      ∀ x ∈ tsupport (χ i), x ∈ S → |kvec std ℓ ⬝ᵥ J x| + |kvec std ℓ ⬝ᵥ f x| ≤ ζ := fun i => by
    by_cases hne : ∃ y ∈ tsupport (χ i), y ∈ S
    · obtain ⟨y, hy, hyS⟩ := hne
      obtain ⟨k, l1, l2, l3, l4⟩ := hT y hyS
      obtain ⟨ℓ, rfl⟩ := p4_exists_lin k
      refine ⟨ℓ, ⟨l1, l4⟩, fun x hx hxS => ?_⟩
      have h3 := hsmall i x hx y hy
      have h4 := F3a_dot hζ l1 l2 (h1 x hxS y hyS (h3.trans_le (min_le_left _ _)))
      have h5 := F3a_dot hζ l1 l3 (h2 x hxS y hyS (h3.trans_le (min_le_right _ _)))
      linarith
    · obtain ⟨ℓ, hℓ⟩ := p4_exists_lin (Pi.single 0 1)
      refine ⟨ℓ, ?_, fun x hx hxS => absurd ⟨x, hx, hxS⟩ hne⟩
      rw [hℓ]
      refine ⟨le_antisymm ((vLe_iff zero_le_one).1 (p4_single_le 0))
        (by simpa using norm_le_pi_norm (Pi.single 0 1 : Vec4) 0), ?_⟩
      simpa using inv_le_one_of_one_le₀ hm
  choose ℓ l1 l2 using hphase
  exact ⟨N, χ, ℓ, col, c1, c2, c4, c5, c6, c7, l1, l2⟩

/-! ## The induction over the colours -/

/-- The state after a part `c₀` of the amplitude `c`, at one point, relative to the first state. `K` does not depend on
the bound of the transversality, `H` does. -/
structure ColInv (K H e : ℝ) (g : Pt 4 → Mat4) (J : Pt 4 → Vec4) (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4) (f : Vec4)
    (b c c₀ : ℝ) (x : Pt 4) : Prop where
  adm : Adm K (g' x) (J' x) f b (c - c₀)
  err : StepErr std g J g' J' b (c₀ • dyad f) x e
  size : StepSize std g J g' J' x (H * (|ip (g x) (J x) f| + √c) + e)
  dual : ∀ v, VLe v 1 → |v ⬝ᵥ J' x| ≤ K * (|v ⬝ᵥ J x| + |v ⬝ᵥ f|) + e

theorem ColInv.mono {K K' H H' e e' : ℝ} {g g' : Pt 4 → Mat4} {J J' : Pt 4 → Vec4} {f : Vec4} {b c c₀ : ℝ} {x : Pt 4}
    (h : ColInv K H e g J g' J' f b c c₀ x) (hK : 1 ≤ K) (hKK : K ≤ K') (hH : H ≤ H') (he : e ≤ e') :
    ColInv K' H' e' g J g' J' f b c c₀ x := by
  refine ⟨h.adm.mono hK hKK, p4_err_mono h.err he, p4_size_mono h.size ?_, fun v hv => (h.dual v hv).trans ?_⟩
  · have : 0 ≤ |ip (g x) (J x) f| + √c := by positivity
    exact add_le_add (mul_le_mul_of_nonneg_right hH this) he
  · have : 0 ≤ |v ⬝ᵥ J x| + |v ⬝ᵥ f| := by positivity
    exact add_le_add (mul_le_mul_of_nonneg_right hKK this) he

/-- One more colour, at one point. -/
theorem ColInv.step {K H K₁ T κ e₁ e₂ b c c₀ c₁ : ℝ} {g g₁ g₂ : Pt 4 → Mat4} {J J₁ J₂ : Pt 4 → Vec4} {f : Vec4}
    {x : Pt 4} (hK : 1 ≤ K) (hK₁ : 1 ≤ K₁) (hT : 0 ≤ T) (hκ : 0 ≤ κ)
    (h : ColInv K H e₁ g J g₁ J₁ f b c c₀ x) (h0 : 0 ≤ c₀) (hcl : MLe (g₁ x - g x) e₁)
    (h' : StepAct K₁ T κ e₂ g₁ J₁ g₂ J₂ f b c₁ x) (h1 : 0 ≤ c₁) (h1c : c₁ ≤ c - c₀) (hl : IsLorentzian (g₂ x))
    (hcl' : MLe (g₂ x - g₁ x) e₂) (he₁ : 0 ≤ e₁) (he₁1 : e₁ ≤ 1)
    (hη : gam (2 * K₁ * K + K + 1) * ((T + K₁) * κ + e₂) ≤ 1) :
    ColInv (gam (2 * K₁ * K + K + 1)) (H + T * (1 + 32 * (K * K) * H))
      (e₁ * (1 + 256 * K ^ 6 + 64 * K ^ 2 * T + K₁) + ((T + K₁) * κ + e₂)) g J g₂ J₂ f b c (c₀ + c₁) x := by
  set A := 2 * K₁ * K + K + 1 with hAdef
  have hK0 : 0 < K := by linarith
  have hKK : 0 ≤ K₁ * K := by positivity
  have hA1 : 1 ≤ A := by linarith
  have hKA : K ≤ A := by linarith
  have hG1 := one_le_gam A
  have hAG := le_gam A
  have q1 : 0 ≤ T * κ := by positivity
  have q2 : 0 ≤ K₁ * κ := by positivity
  have hsm : ∀ y, y ≤ (T + K₁) * κ + e₂ → y ≤ (gam A)⁻¹ := fun y hy => by
    refine hy.trans ?_
    rw [← one_div, le_div_iff₀ (by linarith), mul_comm]
    exact hη
  have hη1 : (T + K₁) * κ + e₂ ≤ 1 := (hsm _ le_rfl).trans (inv_le_one_of_one_le₀ hG1)
  have had := h.adm
  have p1 : 0 ≤ 256 * K ^ 6 * e₁ := by positivity
  have p2 : 0 ≤ 64 * K ^ 2 * T * e₁ := by positivity
  have p3 : 0 ≤ K₁ * e₁ := by positivity
  refine ⟨?_, ?_, ?_, fun v hv => ?_⟩
  · rw [← sub_sub]
    refine adm_after hA1 (had.mono hK hKA) h1 h1c hl (hcl'.mono (hsm _ (by linarith))) ?_ ?_
    · refine (p4_dual_bound (by linarith) had.J_le had.f_le h'.dual).mono ?_
      linarith
    · have h2 := h'.err.norm
      rw [gtr_smul, gtr_dyad] at h2
      exact h2.trans (hsm _ (by linarith))
  · have h2 := h.err.trans std h'.err (F3b_trace had.f_le h1 (h1c.trans (F3b_amp_le had hK)) hcl) p1
    rw [← add_smul] at h2
    exact p4_err_mono h2 (by linarith)
  · refine p4_size_mono (h.size.trans std h'.size) ?_
    have h2 := F3b_cross hK had.g_le had.J_le had.f_le he₁ he₁1 hcl h.size.cur
    have h3 : √c₁ ≤ √c := Real.sqrt_le_sqrt (by linarith)
    set ψ := |ip (g x) (J x) f| + √c with hψ
    have h4 : T * (|ip (g₁ x) (J₁ x) f| + √c₁) ≤ T * (ψ + 32 * K ^ 2 * (e₁ + (H * ψ + e₁))) :=
      mul_le_mul_of_nonneg_left (by linarith) hT
    linarith
  · have h2 := h'.dual v hv
    have h3 := h.dual v hv
    set y := |v ⬝ᵥ J x| + |v ⬝ᵥ f| with hy
    have hy0 : 0 ≤ y := by positivity
    have h4 : |v ⬝ᵥ f| ≤ y := by have := abs_nonneg (v ⬝ᵥ J x); linarith
    have h5 : K₁ * (|v ⬝ᵥ J₁ x| + |v ⬝ᵥ f|) ≤ K₁ * (K * y + e₁ + y) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : (K₁ * K + K₁) * y ≤ gam A * y := mul_le_mul_of_nonneg_right (by nlinarith) hy0
    linarith

/-- The part of the partition of unity with colours `< n`. -/
def colDone {N : ℕ} (χ : Fin N → Pt 4 → ℝ) (col : Fin N → ℕ) (n : ℕ) (x : Pt 4) : ℝ :=
  ∑ i ∈ Finset.univ.filter fun i => col i < n, χ i x

lemma colDone_succ {N : ℕ} (χ : Fin N → Pt 4 → ℝ) (col : Fin N → ℕ) (n : ℕ) (x : Pt 4) :
    colDone χ col (n + 1) x = colDone χ col n x + ∑ i ∈ Finset.univ.filter fun i => col i = n, χ i x := by
  simp only [colDone, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (col i) n with h | h | h
  · simp [h, h.ne, h.trans (Nat.lt_succ_self n)]
  · simp [h]
  · simp [h.ne', not_lt.2 h.le, show ¬ col i < n + 1 by omega]

/-- **The first `n` colours.** For every accuracy `e` there is a defect `ζ` of the phases that is small enough, for
every partition of unity with colours. -/
theorem colours {K₀ : ℝ → ℝ} (hK₀ : IsConst K₀) (hP : PatchSpec K₀) (n : ℕ) : ∃ K H : ℝ → ℝ, IsConst K ∧ IsConst H ∧
    ∀ (M m b : ℝ) (Ω : Set (Pt 4)) (g : Pt 4 → Mat4) (J f : Pt 4 → Vec4) (β C : Pt 4 → ℝ), 1 ≤ M → 1 ≤ m →
    TData b Ω g J β → ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ C Ω → IsCompact (tsupport C) → tsupport C ⊆ Ω →
    (∀ x ∈ tsupport C, x 0 < b) → (∀ x ∈ tsupport C, Adm M (g x) (J x) (f x) (β x) (C x)) → ∀ e : ℝ, 0 < e →
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ (N : ℕ) (χ : Fin N → Pt 4 → ℝ) (ℓ : Fin N → Pt 4 →L[ℝ] ℝ) (col : Fin N → ℕ),
      (∀ i, ContDiff ℝ ∞ (χ i)) → (∀ i x, 0 ≤ χ i x) → (∀ x, ∑ i, χ i x ≤ 1) →
      (∀ i j, i ≠ j → col i = col j → Disjoint (tsupport (χ i)) (tsupport (χ j))) →
      (∀ i, ‖kvec std (ℓ i)‖ = 1 ∧ m⁻¹ ≤ |kvec std (ℓ i) 0|) →
      (∀ i, ∀ x ∈ tsupport (χ i), x ∈ tsupport C → |kvec std (ℓ i) ⬝ᵥ J x| + |kvec std (ℓ i) ⬝ᵥ f x| ≤ ζ) →
      ∃ (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4), XMove Ω (tsupport C) b e g J g' J' ∧
        ∀ x ∈ tsupport C, ColInv (K M) (H (M + m)) e g J g' J' (f x) (β x) (C x) (colDone χ col n x * C x) x := by
  classical
  induction n with
  | zero =>
    refine ⟨fun M => max M 1, fun _ => 1, p4const_max, p4const_const le_rfl, ?_⟩
    intro M m b Ω g J f β C hM hm D hf hC hS hSΩ hSb hA e he
    refine ⟨1, one_pos, fun N χ ℓ col _ _ _ _ _ _ => ⟨g, J, XMove.refl he.le D.hg D.hJ D.lor, fun x hx => ?_⟩⟩
    have h0 : colDone χ col 0 x = 0 := by simp [colDone]
    rw [h0, zero_mul]
    refine ⟨?_, ?_, ?_, fun v hv => ?_⟩
    · rw [sub_zero]; exact (hA x hx).mono hM (le_max_left _ _)
    · rw [zero_smul]; exact p4_err_refl he.le
    · exact p4_size_refl (by positivity)
    · have h1 : 0 ≤ |v ⬝ᵥ J x| := abs_nonneg _
      have h2 : 0 ≤ |v ⬝ᵥ f x| := abs_nonneg _
      have h3 : |v ⬝ᵥ J x| + |v ⬝ᵥ f x| ≤ max M 1 * (|v ⬝ᵥ J x| + |v ⬝ᵥ f x|) :=
        le_mul_of_one_le_left (by linarith) (le_max_right _ _)
      linarith
  | succ n ih =>
    obtain ⟨K, H, hK, hH, hn⟩ := ih
    have hL : IsConst fun M => K₀ (gam (K M)) := p4const_comp hK₀ (p4const_comp gam_const hK)
    refine ⟨fun M => gam (2 * K₀ (gam (K M)) * K M + K M + 1),
      fun y => H y + K₀ (gam (K y)) * (max y 1 * max y 1) * (1 + 32 * (K y * K y) * H y),
      p4const_comp gam_const (p4const_add (p4const_add (p4const_mul (p4const_mul (p4const_const one_le_two) hL) hK) hK)
        (p4const_const le_rfl)),
      p4const_add hH (p4const_mul (p4const_mul hL (p4const_mul p4const_max p4const_max))
        (p4const_add (p4const_const le_rfl) (p4const_mul (p4const_mul (p4const_const (by norm_num)) (p4const_mul hK hK)) hH))), ?_⟩
    intro M m b Ω g J f β C hM hm D hf hC hS hSΩ hSb hA e he
    set A := K M with hAdef
    have hA1 : 1 ≤ A := hK.2 M
    have hA0 : 0 < A := by linarith
    set K₁ := K₀ (gam A) with hK₁def
    have hK₁ : 1 ≤ K₁ := hK₀.2 _
    set T := K₁ * m ^ 2 with hTdef
    have hT : 0 ≤ T := by positivity
    set Hm := H (M + m) with hHm
    have hHm1 : 1 ≤ Hm := hH.2 _
    set G := gam (2 * K₁ * A + A + 1) with hGdef
    have hG1 : 1 ≤ G := one_le_gam _
    have hsize : Hm + T * (1 + 32 * (A * A) * Hm)
        ≤ H (M + m) + K₀ (gam (K (M + m))) * (max (M + m) 1 * max (M + m) 1)
          * (1 + 32 * (K (M + m) * K (M + m)) * H (M + m)) := by
      have h1 : A ≤ K (M + m) := hK.1 (by linarith)
      have h2 : K₁ ≤ K₀ (gam (K (M + m))) := hL.1 (show M ≤ M + m by linarith)
      have h3 : m ≤ max (M + m) 1 := le_trans (by linarith) (le_max_left _ _)
      have h4 : T ≤ K₀ (gam (K (M + m))) * (max (M + m) 1 * max (M + m) 1) := by
        rw [hTdef, sq]
        exact mul_le_mul h2 (mul_le_mul h3 h3 (by linarith) (by linarith)) (by positivity) (by linarith)
      have h5 : A * A ≤ K (M + m) * K (M + m) := mul_le_mul h1 h1 hA0.le (by linarith)
      have h6 : 1 + 32 * (A * A) * Hm ≤ 1 + 32 * (K (M + m) * K (M + m)) * H (M + m) := by
        have := mul_le_mul_of_nonneg_right h5 (by linarith : (0:ℝ) ≤ Hm)
        linarith
      exact add_le_add le_rfl (mul_le_mul h4 h6 (by positivity) (hT.trans h4))
    -- the accuracies
    set q := (T + K₁) * 2 + 1 with hq
    have hq0 : 0 < q := by positivity
    set r := 1 + 256 * A ^ 6 + 64 * A ^ 2 * T + K₁ with hr
    have hr0 : 0 < r := by positivity
    set W := G * q + r + q + 2 + K₁ * 2 with hW
    have hW0 : 0 < W := by positivity
    set e' := min e 1 with he'
    have he'0 : 0 < e' := lt_min he one_pos
    have he'e : e' ≤ e := min_le_left _ _
    have he'1 : e' ≤ 1 := min_le_right _ _
    set e₁ := e' / W with he₁
    have he₁0 : 0 < e₁ := div_pos he'0 hW0
    have hWe : W * e₁ = e' := by rw [he₁]; field_simp
    have hsplit : W * e₁ = G * (q * e₁) + r * e₁ + q * e₁ + 2 * e₁ + K₁ * (2 * e₁) := by rw [hW]; ring
    have p1 : 0 ≤ G * (q * e₁) := by positivity
    have p2 : 0 ≤ r * e₁ := by positivity
    have p3 : 0 ≤ q * e₁ := by positivity
    have p4 : 0 ≤ K₁ * (2 * e₁) := by positivity
    have hqe : (T + K₁) * (2 * e₁) + e₁ = q * e₁ := by rw [hq]; ring
    set em := e₁ / (1 + 16 * A ^ 2) with hem
    have hem0 : 0 < em := by positivity
    have hem1 : (1 + 16 * A ^ 2) * em = e₁ := by rw [hem]; field_simp
    have hem2 : em ≤ e₁ := by
      have : 0 ≤ 16 * A ^ 2 * em := by positivity
      linarith
    obtain ⟨ζ₁, hζ₁, hn1⟩ := hn M m b Ω g J f β C hM hm D hf hC hS hSΩ hSb hA e₁ he₁0
    refine ⟨min ζ₁ (e₁ / (2 * A)), lt_min hζ₁ (by positivity), ?_⟩
    intro N χ ℓ col c1 c2 c3 c4 hℓ hph
    obtain ⟨g₁, J₁, hm₁, hinv⟩ := hn1 N χ ℓ col c1 c2 c3 c4 hℓ fun i x hx hxS =>
      (hph i x hx hxS).trans (min_le_left _ _)
    set Ci : Fin N → Pt 4 → ℝ := fun i y => χ i y * C y with hCi
    have hsub1 : ∀ i, tsupport (Ci i) ⊆ tsupport (χ i) := fun i => tsupport_mul_subset_left
    have hsub2 : ∀ i, tsupport (Ci i) ⊆ tsupport C := fun i => tsupport_mul_subset_right
    set s : Finset (Fin N) := Finset.univ.filter fun i => col i = n with hs
    have hC0 : ∀ x ∈ tsupport C, 0 ≤ C x := fun x hx => (hA x hx).c_nonneg
    have hd0 : ∀ k x, 0 ≤ colDone χ col k x := fun k x => Finset.sum_nonneg fun i _ => c2 i x
    have hd1 : ∀ k x, colDone χ col k x ≤ 1 := fun k x =>
      (Finset.sum_le_univ_sum_of_nonneg fun i => c2 i x).trans (c3 x)
    have hs0 : ∀ x, 0 ≤ ∑ i ∈ s, χ i x := fun x => Finset.sum_nonneg fun i _ => c2 i x
    have hs1 : ∀ x ∈ tsupport C, (∑ i ∈ s, χ i x) * C x ≤ C x - colDone χ col n x * C x := fun x hx => by
      have h1 := hd1 (n + 1) x
      rw [colDone_succ] at h1
      nlinarith [hC0 x hx]
    have hκ : ∀ i, ∀ x ∈ tsupport (Ci i), |kvec std (ℓ i) ⬝ᵥ J₁ x| + |kvec std (ℓ i) ⬝ᵥ f x| ≤ 2 * e₁ := by
      intro i x hx
      have h1 := (hph i x (hsub1 i hx) (hsub2 i hx)).trans (min_le_right _ _)
      have h2 := (hinv x (hsub2 i hx)).dual _ ((vLe_iff zero_le_one).2 (hℓ i).1.le)
      have h3 : A * (|kvec std (ℓ i) ⬝ᵥ J x| + |kvec std (ℓ i) ⬝ᵥ f x|) ≤ A * (e₁ / (2 * A)) :=
        mul_le_mul_of_nonneg_left h1 hA0.le
      have h4 : A * (e₁ / (2 * A)) = e₁ / 2 := by field_simp
      have h5 : e₁ / (2 * A) ≤ e₁ / 2 := div_le_div_of_nonneg_left he₁0.le two_pos (by linarith)
      have h6 : 0 ≤ |kvec std (ℓ i) ⬝ᵥ J x| := abs_nonneg _
      linarith
    obtain ⟨g₂, J₂, hm₂, hst⟩ := colour_step hK₀ hP (M := A) (κ := 2 * e₁) hA1 hm (D.move hm₁) hf (C := Ci) (ℓ := ℓ)
      (fun i => (c1 i).contDiffOn.mul hC) (fun i => hS.of_isClosed_subset (isClosed_tsupport _) (hsub2 i))
      (fun i => (hsub2 i).trans hSΩ) (fun i x hx => hSb x (hsub2 i hx)) hℓ hκ (by linarith) s
      (fun i hi x hx => by
        have hxS := hsub2 i hx
        refine (hinv x hxS).adm.of_le hA1 (mul_nonneg (c2 i x) (hC0 x hxS)) ((mul_le_mul_of_nonneg_right ?_
          (hC0 x hxS)).trans (hs1 x hxS))
        exact Finset.single_le_sum (f := fun i => χ i x) (fun i _ => c2 i x) hi)
      (fun i hi j hj hij => (c4 i j hij (((Finset.mem_filter.1 hi).2).trans ((Finset.mem_filter.1 hj).2).symm)).mono
        (hsub1 i) (hsub1 j)) em hem0
    have hU : (⋃ i ∈ s, tsupport (Ci i)) ⊆ tsupport C := Set.iUnion₂_subset fun i _ => hsub2 i
    refine ⟨g₂, J₂, (hm₁.trans hm₂).mono (Set.union_subset subset_rfl hU) (by linarith), fun x hx => ?_⟩
    have hxΩ := hSΩ hx
    have hxb := hSb x hx
    have hI := hinv x hx
    -- every point of the support, active or not
    have hact : StepAct K₁ T (2 * e₁) e₁ g₁ J₁ g₂ J₂ (f x) (β x) ((∑ i ∈ s, χ i x) * C x) x := by
      by_cases hxU : x ∈ ⋃ i ∈ s, tsupport (Ci i)
      · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 hxU
        have h1 : (∑ i ∈ s, χ i x) * C x = Ci i x := by
          rw [Finset.sum_mul]
          refine Finset.sum_eq_single_of_mem i hi fun j hj hji => ?_
          have h2 := (c4 i j hji.symm (((Finset.mem_filter.1 hi).2).trans ((Finset.mem_filter.1 hj).2).symm))
          have h3 : x ∉ tsupport (χ j) := Set.disjoint_left.1 h2 (hsub1 i hxi)
          rw [image_eq_zero_of_notMem_tsupport h3, zero_mul]
        rw [h1]
        exact (hst i hi x hxi).mono hem2
      · have h1 : (∑ i ∈ s, χ i x) * C x = 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_eq_zero fun j hj => ?_
          exact image_eq_zero_of_notMem_tsupport (f := Ci j) fun h => hxU (Set.mem_iUnion₂.2 ⟨j, hj, h⟩)
        rw [h1, ← hem1]
        exact p4_quiet_act (f x) (β x) hK₁ hT (by positivity) hI.adm.J_le hm₂ hxΩ hxb hxU
    have hfin := hI.step hA1 hK₁ hT (by positivity) (mul_nonneg (hd0 n x) (hC0 x hx))
      (hm₁.close x hxΩ hxb).1 hact (mul_nonneg (hs0 x) (hC0 x hx)) (hs1 x hx) (hm₂.lorentz x hxΩ).1
      ((hm₂.close x hxΩ hxb).1.mono hem2) he₁0.le (by linarith) (by rw [hqe]; linarith)
    rw [colDone_succ, add_mul]
    refine hfin.mono hG1 le_rfl hsize ?_
    rw [hqe]
    have h1 : e₁ * r = r * e₁ := mul_comm _ _
    linarith

/-! ## One term -/

/-- **P4a, corrected.** As `TermExact`, but with a monotone constant `H (M + M₁)` instead of `K M * M₁²` in the
estimate of the size. The last clause has a constant that does not depend on `M₁`, as in `TermExact`. -/
def TermExactT : Prop := ∃ K H : ℝ → ℝ, IsConst K ∧ IsConst H ∧ ∀ (M M₁ b : ℝ) (Ω : Set (Pt 4)) (g : Pt 4 → Mat4)
    (J f : Pt 4 → Vec4) (β C : Pt 4 → ℝ), 1 ≤ M → 1 ≤ M₁ → IsOpen Ω → Fwd Ω b → ContDiffOn ℝ ∞ g Ω →
    ContDiffOn ℝ ∞ J Ω → ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ β Ω → ContDiffOn ℝ ∞ C Ω →
    (∀ x ∈ Ω, IsLorentzian (g x) ∧ NullG (g x)) → IsCompact (tsupport C) → tsupport C ⊆ Ω →
    (∀ x ∈ tsupport C, x 0 < b) → (∀ x ∈ tsupport C, Adm M (g x) (J x) (f x) (β x) (C x) ∧ Trans M₁ (J x) (f x)) →
    ∀ e : ℝ, 0 < e → ∃ (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4), XMove Ω (tsupport C) b e g J g' J' ∧
      ∀ x ∈ tsupport C, StepErr std g J g' J' (β x) (C x • dyad (f x)) x e ∧
        StepSize std g J g' J' x (H (M + M₁) * (|ip (g x) (J x) (f x)| + √(C x)) + e) ∧
        ∀ v, VLe v 1 → |v ⬝ᵥ J' x| ≤ K M * (|v ⬝ᵥ J x| + |v ⬝ᵥ f x|) + e

/-- `TermExact` is at least as strong. -/
theorem TermExact.toT (h : TermExact) : TermExactT := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨K, fun y => K y * (max y 1 * max y 1), hK, p4const_mul hK (p4const_mul p4const_max p4const_max), ?_⟩
  intro M M₁ b Ω g J f β C hM hM₁ hΩ hF hg hJ hf hβ hC hl hS hSΩ hSb hA e he
  obtain ⟨g', J', h1, h2⟩ := h M M₁ b Ω g J f β C hM hM₁ hΩ hF hg hJ hf hβ hC hl hS hSΩ hSb hA e he
  refine ⟨g', J', h1, fun x hx => ⟨(h2 x hx).1, p4_size_mono (h2 x hx).2.1 ?_, (h2 x hx).2.2⟩⟩
  have h3 : K M ≤ K (M + M₁) := hK.1 (by linarith)
  have h4 : M₁ ≤ max (M + M₁) 1 := le_trans (by linarith) (le_max_left _ _)
  have h5 : M₁ ^ 2 ≤ max (M + M₁) 1 * max (M + M₁) 1 := by
    rw [sq]; exact mul_le_mul h4 h4 (by linarith) (by linarith)
  have h6 : K M * M₁ ^ 2 ≤ K (M + M₁) * (max (M + M₁) 1 * max (M + M₁) 1) :=
    mul_le_mul h3 h5 (by positivity) (by linarith [hK.2 (M + M₁)])
  exact add_le_add (mul_le_mul_of_nonneg_right h6 (by positivity)) le_rfl

/-- **P4a. One term with transversality.** -/
theorem termExactT (hP : PatchExact) : TermExactT := by
  obtain ⟨K₀, hK₀, hP⟩ := hP
  obtain ⟨K, H, hK, hH, h⟩ := colours hK₀ hP 81
  refine ⟨K, H, hK, hH, ?_⟩
  intro M M₁ b Ω g J f β C hM hM₁ hΩ hF hg hJ hf hβ hC hl hS hSΩ hSb hA e he
  obtain ⟨ζ, hζ, h1⟩ := h M M₁ b Ω g J f β C hM hM₁ ⟨hΩ, hF, hg, hJ, hβ, hl⟩ hf hC hS hSΩ hSb
    (fun x hx => (hA x hx).1) e he
  obtain ⟨N, χ, ℓ, col, c1, c2, c3, c4, c5, c6, c7, c8⟩ := exists_patches_col hS (hJ.continuousOn.mono hSΩ)
    (hf.continuousOn.mono hSΩ) hM₁ (fun x hx => (hA x hx).2) hζ
  obtain ⟨g', J', h2, h3⟩ := h1 N χ ℓ col c1 c2 c3 c6 c7 c8
  refine ⟨g', J', h2, fun x hx => ?_⟩
  have h4 := h3 x hx
  have h5 : colDone χ col 81 x * C x = C x := by
    have : colDone χ col 81 x = 1 := by
      rw [← c4 x hx, colDone, Finset.filter_true_of_mem fun i _ => c5 i]
    rw [this, one_mul]
  rw [h5] at h4
  exact ⟨h4.err, h4.size, h4.dual⟩

end Exact
end Flexibility
