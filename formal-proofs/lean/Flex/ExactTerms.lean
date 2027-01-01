import Flex.ExactFarTerm
import Flex.ExactMaster

/-!
# Package 4, part 3: all terms (`PatchExact → TermsExactB → TermsExact`)

`TermsExactB` (defined in `Flex/ExactMaster.lean`) is `TermsExact` with a bound of the new current; package 6 needs it.

The near terms come first, one after the other. All values are compared with the first state: the metric and the errors
change by as little as desired, the current by at most `H(M) ψ`, which is small. So the property `Trans` persists
(`trans_perturb`), and the constants depend on `M` only, because the number of near terms is fixed. Then the far terms
(`far_terms`). Their number is not bounded in advance, so the bound `farBd` of the current grows with it. The other
bounds do not grow, because they are taken relative to the first state (`admN_after_bound`).
-/

open Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Exact

lemma p4const_pow {K : ℝ → ℝ} (hK : IsConst K) (n : ℕ) : IsConst fun M => K M ^ n :=
  ⟨fun M _ h => pow_le_pow_left₀ (zero_le_one.trans (hK.2 M)) (hK.1 h) n, fun M => one_le_pow₀ (hK.2 M)⟩

/-- **Transversality persists** under small changes of `J`. The phase `k` is corrected by a multiple of the covector
`g(w, ·)`, where `w` is the part of `J₁` orthogonal to `f`. -/
theorem trans_perturb {M m r b c : ℝ} {g : Mat4} {J J₁ f : Vec4} (hM : 1 ≤ M) (hm : 1 ≤ m) (H : Adm M g J₁ f b c)
    (hT : Trans m J f) (hr : VLe (J₁ - J) r) (hs : 544 * M ^ 7 * m * r ≤ 1) : Trans (4 * m) J₁ f := by
  obtain ⟨k, k1, k2, k3, k4⟩ := hT
  have hM0 : 0 < M := by linarith
  have hm0 : 0 < m := by linarith
  have hp : ∀ n, 1 ≤ M ^ n := fun n => one_le_pow₀ hM
  have hMi : 0 < M⁻¹ := inv_pos.2 hM0
  have hr0 : 0 ≤ r := (abs_nonneg _).trans (hr 0)
  have hc := ip_comm H.lor.symm
  set a := ip g f f with ha
  have ha0 : 0 < a := hMi.trans_le H.f_sp
  have hai : a⁻¹ ≤ M := by rw [← inv_inv M]; exact inv_anti₀ hMi H.f_sp
  have hai0 : 0 < a⁻¹ := inv_pos.2 ha0
  set y := ip g J₁ f with hy
  have hyb : |y| ≤ 16 * (M * (M * M)) := H.g_le.ip H.J_le H.f_le
  set w : Vec4 := J₁ - (y * a⁻¹) • f with hw
  set s := ip g J₁ w with hsdef
  have hfw : ip g f w = 0 := by
    rw [hw, ip_sub_right, ip_smul_right, hc f J₁, ← hy, ← ha]; field_simp; ring
  have hs1 : s ≤ -M⁻¹ := by
    have h1 : s = ip g J₁ J₁ - y ^ 2 * a⁻¹ := by
      rw [hsdef, hw, ip_sub_right, ip_smul_right, ← hy]; ring
    have h2 := H.room
    have h3 : 0 ≤ c * a := mul_nonneg H.c_nonneg ha0.le
    have h4 : 0 ≤ y ^ 2 * a⁻¹ := by positivity
    linarith
  have hsa : M⁻¹ ≤ |s| := le_trans (by linarith) (neg_le_abs s)
  have hs0 : s ≠ 0 := fun h => by rw [h, abs_zero] at hsa; linarith
  -- bounds
  have hwb : VLe w (17 * M ^ 5) := by
    have h1 : VLe ((y * a⁻¹) • f) (16 * (M * (M * M)) * M * M) := fun i =>
      D1_mul (D1_mul hyb (by rw [abs_of_pos hai0]; exact hai)) (H.f_le i)
    intro i
    have h2 : w i = J₁ i - ((y * a⁻¹) • f) i := rfl
    rw [h2]
    refine (abs_sub _ _).trans ((add_le_add (H.J_le i) (h1 i)).trans ?_)
    have h3 : M ≤ M ^ 5 := le_self_pow₀ hM (by norm_num)
    linarith
  set n : Vec4 := g *ᵥ w with hn
  have hnb : VLe n (68 * M ^ 6) := (H.g_le.mulVec hwb).mono (le_of_eq (by ring))
  have hndot : ∀ v : Vec4, n ⬝ᵥ v = ip g v w := fun v => dotProduct_comm _ _
  set t := (k ⬝ᵥ J₁) / s with ht
  have hkJ : |k ⬝ᵥ J₁| ≤ 4 * r := by
    have h1 : k ⬝ᵥ J₁ = k ⬝ᵥ (J₁ - J) := by rw [dotProduct_sub, k2, sub_zero]
    rw [h1]
    exact (VLe.dot ((vLe_iff zero_le_one).2 k1.le) hr).trans (le_of_eq (by ring))
  have htb : |t| ≤ 4 * r * M := by
    rw [ht, abs_div, div_le_iff₀ (hMi.trans_le hsa)]
    have h1 : 1 ≤ M * |s| := by rwa [inv_le_iff_one_le_mul₀' hM0] at hsa
    calc |k ⬝ᵥ J₁| ≤ 4 * r * 1 := by linarith
      _ ≤ 4 * r * (M * |s|) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = _ := by ring
  set k' : Vec4 := k - t • n with hk'
  have hdiff : ∀ i, |k' i - k i| ≤ 1 / (2 * m) := fun i => by
    have h1 : k' i - k i = -(t * n i) := by rw [hk']; simp
    rw [h1, abs_neg]
    refine (D1_mul htb (hnb i)).trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc 4 * r * M * (68 * M ^ 6) * (2 * m) = 544 * M ^ 7 * m * r := by ring
      _ ≤ 1 := hs
  have h2m : 1 / (2 * m) = m⁻¹ / 2 := by field_simp
  have hmi : 0 < m⁻¹ := inv_pos.2 hm0
  have hmi1 : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm
  have hk0 : m⁻¹ / 2 ≤ |k' 0| := by
    have h1 := abs_sub_abs_le_abs_sub (k 0) (k' 0)
    rw [abs_sub_comm] at h1
    have h2 := hdiff 0
    rw [h2m] at h2
    linarith
  have hk2 : ‖k'‖ ≤ 2 := by
    refine (vLe_iff (by norm_num)).1 fun i => ?_
    have h1 := abs_sub_abs_le_abs_sub (k' i) (k i)
    have h2 := hdiff i
    have h3 := (vLe_iff zero_le_one).2 k1.le i
    rw [h2m] at h2
    linarith
  have hkp : 0 < ‖k'‖ := by
    have h1 := norm_le_pi_norm k' 0
    rw [Real.norm_eq_abs] at h1
    linarith
  refine ⟨‖k'‖⁻¹ • k', ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hkp.ne']
  · have h1 : k' ⬝ᵥ J₁ = 0 := by
      rw [hk', sub_dotProduct, smul_dotProduct, hndot, ← hsdef, smul_eq_mul, ht, div_mul_cancel₀ _ hs0, sub_self]
    rw [smul_dotProduct, h1, smul_zero]
  · have h1 : k' ⬝ᵥ f = 0 := by
      rw [hk', sub_dotProduct, smul_dotProduct, hndot, hfw, k3, smul_zero, sub_zero]
    rw [smul_dotProduct, h1, smul_zero]
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hkp)]
    have h1 : (2:ℝ)⁻¹ ≤ ‖k'‖⁻¹ := inv_anti₀ hkp hk2
    have h2 : (4 * m)⁻¹ = 2⁻¹ * (m⁻¹ / 2) := by field_simp; norm_num
    rw [h2]
    exact mul_le_mul h1 hk0 (by positivity) (inv_nonneg.2 hkp.le)

/-! ## The near terms -/

/-- **The near terms in `s`, one after the other.** `H` depends on the set `s` (it is a set of indices, so its size is
bounded). `B` bounds `J` on all of `S` and enters only the accuracy. -/
theorem near_terms (hT : TermExactT) {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    ∃ H : ℝ → ℝ, IsConst H ∧ ∀ (M B ψ b : ℝ) (Ω S : Set (Pt 4)) (g : Pt 4 → Mat4) (J : Pt 4 → Vec4) (β : Pt 4 → ℝ)
      (f : ι → Pt 4 → Vec4) (C : ι → Pt 4 → ℝ), 1 ≤ M → 1 ≤ B → 0 ≤ ψ → H M * ψ ≤ 1 → TData b Ω g J β →
      IsCompact S → S ⊆ Ω → (∀ x ∈ S, x 0 < b) →
      (∀ l, ContDiffOn ℝ ∞ (f l) Ω ∧ ContDiffOn ℝ ∞ (C l) Ω ∧ tsupport (C l) ⊆ S) → (∀ x ∈ S, VLe (J x) B) →
      (∀ l, ∀ x ∈ tsupport (C l), AdmN M (g x) (J x) (β x) (fun l => x ∈ tsupport (C l)) (fun l => f l x)
        (fun l => C l x) ∧ Trans M (J x) (f l x) ∧ |ip (g x) (J x) (f l x)| + √(C l x) ≤ ψ) →
      ∀ e : ℝ, 0 < e → ∃ (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4), XMove Ω S b e g J g' J' ∧
        ∀ x ∈ S, StepErr std g J g' J' (β x) (∑ l ∈ s, C l x • dyad (f l x)) x e ∧
          StepSize std g J g' J' x (H M * ψ + e) := by
  obtain ⟨Kt, Ht, hKt, hHt, hT⟩ := hT
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, p4const_const le_rfl, ?_⟩
    intro M B ψ b Ω S g J β f C hM hB hψ hψ1 D hS hSΩ hSb hfC hJB hA e he
    refine ⟨g, J, XMove.refl he.le D.hg D.hJ D.lor, fun x hx => ⟨?_, p4_size_refl (by linarith)⟩⟩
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
    intro M B ψ b Ω S g J β f C hM hB hψ hψ1 D hS hSΩ hSb hfC hJB hA e he
    simp only [max_eq_left hM] at hψ1 ⊢
    have hM0 : 0 < M := by linarith
    set A := gam (M + 2) with hAdef
    have hA1 : 1 ≤ A := one_le_gam _
    have hA0 : 0 < A := by linarith
    have hMA : M + 2 ≤ A := le_gam _
    have hH1 : 1 ≤ H M := hH.2 M
    set T := Ht (2 * A + 4 * M) with hTdef
    have hT1 : 1 ≤ T := hHt.2 _
    have hT0 : 0 ≤ T := by linarith
    have q1 : 0 ≤ T * (1 + 32 * A ^ 2 * H M) * ψ := by positivity
    have q2 : 0 ≤ 1088 * A ^ 7 * M * H M * ψ := by positivity
    have q3 : 0 ≤ H M * ψ := by positivity
    have hψ2 : H M * ψ + T * (1 + 32 * A ^ 2 * H M) * ψ + 1088 * A ^ 7 * M * H M * ψ ≤ 1 := by linarith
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
    obtain ⟨g₁, J₁, hm₁, hst₁⟩ := ih M B ψ b Ω S g J β f C hM hB hψ (by linarith) D hS hSΩ hSb hfC hJB hA e₁ he₁0
    have hsub : tsupport (C l₀) ⊆ S := (hfC l₀).2.2
    have hJ₁ : ∀ x ∈ S, ∀ B', VLe (J x) B' → VLe (J₁ x) (B' + 2) := fun x hx B' hB' a => by
      have h1 : J₁ x a = J x a + (J₁ x - J x) a := by simp
      rw [h1]
      have h2 := (hst₁ x hx).2.cur a
      exact (abs_add_le _ _).trans (by linarith [hB' a])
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
      have h1 : 544 * A ^ 7 * M * (H M * ψ + e₁) = 1088 * A ^ 7 * M * H M * ψ / 2 + 544 * A ^ 7 * M * e₁ := by ring
      rw [h1]; linarith
    obtain ⟨g₂, J₂, hm₂, hst₂⟩ := hT (2 * A) (4 * M) b Ω g₁ J₁ (f l₀) β (C l₀) (by linarith) (by linarith) D.op D.fwd
      hm₁.smooth_g hm₁.smooth_J (hfC l₀).1 D.hβ (hfC l₀).2.1 hm₁.lorentz
      (hS.of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans hSΩ) (fun x hx => hSb x (hsub hx))
      (fun x hx => ⟨(hA₁ x hx).mono hA1 (by linarith), hTr x hx⟩) e₂ he₂0
    refine ⟨g₂, J₂, (hm₁.trans hm₂).mono (Set.union_subset subset_rfl hsub) (by linarith), fun x hx => ?_⟩
    have hxΩ := hSΩ hx
    have hxb := hSb x hx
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
          ≤ T * (ψ + 32 * A ^ 2 * (e₁ + (H M * ψ + e₁))) := mul_le_mul_of_nonneg_left (by linarith) hT0
      rw [← hTdef]
      linarith
    · have h0 : C l₀ x = 0 := image_eq_zero_of_notMem_tsupport hxi
      obtain ⟨-, -, t1, t2⟩ := hm₂.quiet_step hxΩ hxb hxi (hJ₁ x hx B (hJB x hx)) (β x)
      rw [h0, zero_smul]
      refine ⟨p4_err_mono (s1.trans std t1 (e₂ := 0) (by simp [gtr]) le_rfl) (by linarith),
        p4_size_mono (s2.trans std t2) (by linarith)⟩

/-! ## The far terms -/

/-- `tr (∑ c_l f_l f_l)` changes by at most `256 M⁶ e` if the metric changes by `e`. -/
theorem sum_trace {ι : Type} [Fintype ι] {M e b : ℝ} {g g₁ : Mat4} {J : Vec4} {act : ι → Prop} {f : ι → Vec4}
    {c : ι → ℝ} (hM : 1 ≤ M) (H : AdmN M g J b act f c) (he : 0 ≤ e) (h : MLe (g₁ - g) e) :
    |gtr g₁ (∑ l, c l • dyad (f l)) - gtr g (∑ l, c l • dyad (f l))| ≤ 256 * M ^ 6 * e := by
  rw [gtr_sum_dyad, gtr_sum_dyad, ← Finset.sum_sub_distrib]
  have h1 : ∀ l, |c l * ip g₁ (f l) (f l) - c l * ip g (f l) (f l)| ≤ c l * (16 * (e * (M * M))) := fun l => by
    rw [← mul_sub, abs_mul, abs_of_nonneg (H.c_nonneg l)]
    by_cases hl : act l
    · exact mul_le_mul_of_nonneg_left (D5_ip_diff h (H.f_le l hl)) (H.c_nonneg l)
    · simp [H.c_zero l hl]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => h1 l).trans ?_)
  rw [← Finset.sum_mul]
  have h2 : (∑ l, c l) * (16 * (e * (M * M))) ≤ 16 * M ^ 4 * (16 * (e * (M * M))) :=
    mul_le_mul_of_nonneg_right (D5_sum_le H hM) (by positivity)
  exact h2.trans (le_of_eq (by ring))

/-- The bound of the current after `n` far terms. -/
def farBd (Kf : ℝ → ℝ) (M : ℝ) : ℕ → ℝ
  | 0 => gam M
  | n + 1 => max (farBd Kf M n) (Kf (farBd Kf M n))

lemma gam_le_farBd (Kf : ℝ → ℝ) (M : ℝ) (n : ℕ) : gam M ≤ farBd Kf M n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

/-- The statement of `TermFarB` for the function `Kf`. -/
def FarSpec (Kf : ℝ → ℝ) : Prop := ∀ (M b : ℝ) (Ω : Set (Pt 4)) (g : Pt 4 → Mat4) (J : Pt 4 → Vec4) (h : Vec4)
    (β C : Pt 4 → ℝ), 1 ≤ M → IsOpen Ω → Fwd Ω b → ContDiffOn ℝ ∞ g Ω → ContDiffOn ℝ ∞ J Ω →
    ContDiffOn ℝ ∞ β Ω → ContDiffOn ℝ ∞ C Ω → (∀ x ∈ Ω, IsLorentzian (g x) ∧ NullG (g x)) →
    IsCompact (tsupport C) → tsupport C ⊆ Ω → (∀ x ∈ tsupport C, x 0 < b) →
    (∀ x ∈ tsupport C, Adm M (g x) (J x) h (β x) (C x)) →
    ∀ e : ℝ, 0 < e → ∃ (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4), XMove Ω (tsupport C) b e g J g' J' ∧
      ∀ x ∈ tsupport C, StepErr std g J g' J' (β x) (C x • dyad h) x e ∧ VLe (J' x) (Kf M)

/-- **The far terms in `s`, one after the other.** -/
theorem far_terms {Kf : ℝ → ℝ} (hT : FarSpec Kf) {ι : Type} [Fintype ι] [DecidableEq ι] {M b : ℝ} {Ω S : Set (Pt 4)}
    {g : Pt 4 → Mat4} {J : Pt 4 → Vec4} {β : Pt 4 → ℝ} {h : ι → Vec4} {C : ι → Pt 4 → ℝ} (hM : 1 ≤ M)
    (D : TData b Ω g J β) (hS : IsCompact S) (hSΩ : S ⊆ Ω) (hSb : ∀ x ∈ S, x 0 < b)
    (hC : ∀ l, ContDiffOn ℝ ∞ (C l) Ω ∧ tsupport (C l) ⊆ S)
    (hA : ∀ x ∈ S, AdmN M (g x) (J x) (β x) (fun l => x ∈ tsupport (C l)) h (fun l => C l x)) (s : Finset ι) :
    ∀ e : ℝ, 0 < e → ∃ (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4), XMove Ω S b e g J g' J' ∧
      (∀ x ∈ S, VLe (J' x) (farBd Kf M s.card)) ∧
      ∀ x ∈ S, StepErr std g J g' J' (β x) (∑ l ∈ s, C l x • dyad (h l)) x e ∧
        ((∀ l, x ∉ tsupport (C l)) → StepSize std g J g' J' x e) := by
  induction s using Finset.induction_on with
  | empty =>
    intro e he
    refine ⟨g, J, XMove.refl he.le D.hg D.hJ D.lor, fun x hx => (hA x hx).J_le.mono (le_gam M),
      fun x _ => ⟨?_, fun _ => p4_size_refl he.le⟩⟩
    rw [Finset.sum_empty]; exact p4_err_refl he.le
  | insert l₀ s hls ih =>
    intro e he
    have hG1 := one_le_gam M
    have hG0 : 0 < gam M := by linarith
    set e' := min e 1 with he'
    have he'0 : 0 < e' := lt_min he one_pos
    have he'e : e' ≤ e := min_le_left _ _
    have he'1 : e' ≤ 1 := min_le_right _ _
    set W := 2 * (1 + 256 * M ^ 6 + gam M) with hW
    have hW0 : 0 < W := by positivity
    set e₁ := e' / W with he₁
    have he₁0 : 0 < e₁ := div_pos he'0 hW0
    have hWe : W * e₁ = e' := by rw [he₁]; field_simp
    have hsplit : W * e₁ = 2 * e₁ + 2 * (256 * M ^ 6 * e₁) + 2 * (gam M * e₁) := by rw [hW]; ring
    have p1 : 0 ≤ 256 * M ^ 6 * e₁ := by positivity
    have p2 : 0 ≤ gam M * e₁ := by positivity
    have hsm : e₁ ≤ (gam M)⁻¹ := by rw [← one_div, le_div_iff₀ hG0]; linarith
    obtain ⟨g₁, J₁, hm₁, hJ₁, hst₁⟩ := ih e₁ he₁0
    have hsub : tsupport (C l₀) ⊆ S := (hC l₀).2
    set B := farBd Kf M s.card with hB
    have hBG : gam M ≤ B := gam_le_farBd _ _ _
    have hB1 : 1 ≤ B := hG1.trans hBG
    set e₂ := e' / (2 * (1 + 16 * B ^ 2)) with he₂
    have he₂0 : 0 < e₂ := by positivity
    have he₂a : (1 + 16 * B ^ 2) * e₂ = e' / 2 := by rw [he₂]; field_simp
    have p5 : 0 ≤ 16 * B ^ 2 * e₂ := by positivity
    have hA₁ : ∀ x ∈ tsupport (C l₀), Adm B (g₁ x) (J₁ x) (h l₀) (β x) (C l₀ x) := fun x hx => by
      have hxS := hsub hx
      have h1 := admN_after_bound s hM hBG (hA x hxS) (hm₁.lorentz x (hSΩ hxS)).1
        ((hm₁.close x (hSΩ hxS) (hSb x hxS)).1.mono hsm) (hJ₁ x hxS) (by
          have h2 := (hst₁ x hxS).1.norm
          rw [gtr_sum_dyad] at h2
          exact h2.trans hsm)
      have h2 := h1.adm hB1 (l := l₀) ⟨hx, hls⟩
      simpa only [ite_eq_right hls] using h2
    obtain ⟨g₂, J₂, hm₂, hst₂⟩ := hT B b Ω g₁ J₁ (h l₀) β (C l₀) hB1 D.op D.fwd hm₁.smooth_g hm₁.smooth_J D.hβ
      (hC l₀).1 hm₁.lorentz (hS.of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans hSΩ)
      (fun x hx => hSb x (hsub hx)) hA₁ e₂ he₂0
    refine ⟨g₂, J₂, (hm₁.trans hm₂).mono (Set.union_subset subset_rfl hsub) (by linarith), fun x hx => ?_,
      fun x hx => ?_⟩
    · rw [Finset.card_insert_of_notMem hls]
      by_cases hxi : x ∈ tsupport (C l₀)
      · exact (hst₂ x hxi).2.mono (le_max_right _ _)
      · rw [hm₂.off_J x hxi]; exact (hJ₁ x hx).mono (le_max_left _ _)
    have hxΩ := hSΩ hx
    have hxb := hSb x hx
    obtain ⟨s1, s2⟩ := hst₁ x hx
    have hsum : ∑ l ∈ insert l₀ s, C l x • dyad (h l) = ∑ l ∈ s, C l x • dyad (h l) + C l₀ x • dyad (h l₀) := by
      rw [Finset.sum_insert hls, add_comm]
    rw [hsum]
    refine ⟨?_, fun hno => ?_⟩
    · by_cases hxi : x ∈ tsupport (C l₀)
      · have hx0 := (hA x hx).adm hM (l := l₀) hxi
        exact p4_err_mono (s1.trans std (hst₂ x hxi).1 (F3b_trace hx0.f_le hx0.c_nonneg (F3b_amp_le hx0 hM)
          (hm₁.close x hxΩ hxb).1) p1) (by linarith)
      · have h0 : C l₀ x = 0 := image_eq_zero_of_notMem_tsupport hxi
        obtain ⟨-, -, t1, -⟩ := hm₂.quiet_step hxΩ hxb hxi (hJ₁ x hx) (β x)
        rw [h0, zero_smul]
        exact p4_err_mono (s1.trans std t1 (e₂ := 0) (by simp [gtr]) le_rfl) (by linarith)
    · obtain ⟨-, -, -, t2⟩ := hm₂.quiet_step hxΩ hxb (hno l₀) (hJ₁ x hx) (β x)
      exact p4_size_mono ((s2 hno).trans std t2) (by linarith)

/-! ## All terms -/

/-- The second part of a family on a sum, when the terms of the first part are done. -/
theorem admN_right {ι κ : Type} [Fintype ι] [Fintype κ] {M b : ℝ} {g : Mat4} {J : Vec4} {act : ι ⊕ κ → Prop}
    {f : ι ⊕ κ → Vec4} {c : ι ⊕ κ → ℝ} (H : AdmN M g J b act f c) (h0 : ∀ l, c (Sum.inl l) = 0) :
    AdmN M g J b (fun i => act (Sum.inr i)) (fun i => f (Sum.inr i)) (fun i => c (Sum.inr i)) := by
  refine ⟨H.lor, H.g_le, H.inv_le, H.J_le, fun i hi => H.f_le _ hi, fun i hi => H.f_sp _ hi, H.b_ge, H.b_le,
    fun i => H.c_nonneg _, fun i hi => H.c_zero _ hi, ?_⟩
  have h1 := H.room
  rw [Fintype.sum_sum_type] at h1
  simp only [h0, zero_mul, Finset.sum_const_zero, zero_add] at h1
  exact h1

/-- **P4. All terms**, from one term with transversality and one far term. -/
theorem termsExactB_of (hT : TermExactT) (hF : TermFarB) : TermsExactB := by
  classical
  obtain ⟨Kf, hF⟩ := hF
  obtain ⟨H, hH, hnear⟩ := near_terms hT (Finset.univ : Finset Idx12)
  refine ⟨H, fun _ M' N => farBd Kf (gam (M' + 2)) N, hH, ?_⟩
  intro M M' ψ b N Ω S g J β f C h D hM hM' hψ hψ1 hΩ hFw hS hSΩ hSb hg hJ hβ hfC hD hl hA' hA e he
  have hdat : TData b Ω g J β := ⟨hΩ, hFw, hg, hJ, hβ, hl⟩
  set A := gam (M' + 2) with hAdef
  have hA1 : 1 ≤ A := one_le_gam _
  have hA0 : 0 < A := by linarith
  have hMA : M' + 2 ≤ A := le_gam _
  set e' := min e 1 with he'
  have he'0 : 0 < e' := lt_min he one_pos
  have he'e : e' ≤ e := min_le_left _ _
  have he'1 : e' ≤ 1 := min_le_right _ _
  set W := 2 * (1 + 256 * M' ^ 6 + A) with hW
  have hW0 : 0 < W := by positivity
  set e₁ := e' / W with he₁
  have he₁0 : 0 < e₁ := div_pos he'0 hW0
  have hWe : W * e₁ = e' := by rw [he₁]; field_simp
  have hsplit : W * e₁ = 2 * e₁ + 2 * (256 * M' ^ 6 * e₁) + 2 * (A * e₁) := by rw [hW]; ring
  have p1 : 0 ≤ 256 * M' ^ 6 * e₁ := by positivity
  have p2 : 0 ≤ A * e₁ := by positivity
  have hsm : e₁ ≤ A⁻¹ := by rw [← one_div, le_div_iff₀ hA0]; linarith
  obtain ⟨g₁, J₁, hm₁, hst₁⟩ := hnear M M' ψ b Ω S g J β f C hM hM' hψ hψ1 hdat hS hSΩ hSb hfC
    (fun x hx => (hA' x hx).J_le) hA e₁ he₁0
  -- admissible values of the far terms after the near terms
  have hA₁ : ∀ x ∈ S, AdmN A (g₁ x) (J₁ x) (β x) (fun i => x ∈ tsupport (D i)) h (fun i => D i x) := fun x hx => by
    obtain ⟨s1, s2⟩ := hst₁ x hx
    have h0 := hA' x hx
    set t : Finset (Idx12 ⊕ Fin N) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ with ht
    have ht1 : ∀ i : Fin N, Sum.inr i ∉ t := fun i => by simp [ht]
    have ht2 : ∀ l : Idx12, Sum.inl l ∈ t := fun l => by simp [ht]
    have h1 := admN_after t (by linarith : 1 ≤ M' + 2) (h0.mono hM' (by linarith)) (hm₁.lorentz x (hSΩ hx)).1
      ((hm₁.close x (hSΩ hx) (hSb x hx)).1.mono hsm) (J' := J₁ x) (fun a => by
        have h2 : J₁ x a = J x a + (J₁ x - J x) a := by simp
        rw [h2]
        have h3 := s2.cur a
        have h4 := h0.J_le a
        exact (abs_add_le _ _).trans (by linarith)) (by
        have h2 := s1.norm
        rw [gtr_sum_dyad] at h2
        rw [ht, Finset.sum_map]
        exact h2.trans hsm)
    have h2 := admN_right h1 (fun l => by simp only [ite_eq_left (ht2 l)])
    simpa only [ht1, ↓reduceIte, not_false_eq_true, and_true, Sum.elim_inr] using h2
  obtain ⟨g₂, J₂, hm₂, hcur, hst₂⟩ := far_terms hF hA1 (hdat.move hm₁) hS hSΩ hSb hD hA₁ Finset.univ (e' / 2)
    (by positivity)
  rw [Finset.card_univ, Fintype.card_fin] at hcur
  refine ⟨g₂, J₂, (hm₁.trans hm₂).mono (Set.union_subset subset_rfl subset_rfl) (by linarith), hcur, fun x hx => ?_⟩
  obtain ⟨s1, s2⟩ := hst₁ x hx
  obtain ⟨t1, t2⟩ := hst₂ x hx
  refine ⟨?_, fun hno => p4_size_mono (s2.trans std (t2 hno)) (by linarith)⟩
  have hfar : AdmN M' (g x) (J x) (β x) (fun i => x ∈ tsupport (D i)) h (fun i => D i x) := by
    have h0 := hA' x hx
    refine ⟨h0.lor, h0.g_le, h0.inv_le, h0.J_le, fun i hi => h0.f_le (Sum.inr i) hi, fun i hi => h0.f_sp (Sum.inr i) hi,
      h0.b_ge, h0.b_le, fun i => h0.c_nonneg (Sum.inr i), fun i hi => h0.c_zero (Sum.inr i) hi, ?_⟩
    have h1 := h0.room
    rw [Fintype.sum_sum_type] at h1
    have h2 : 0 ≤ ∑ l : Idx12, C l x * ip (g x) (f l x) (f l x) := Finset.sum_nonneg fun l _ => by
      have h3 := D5_term h0 (Sum.inl l)
      exact le_trans (mul_nonneg (h0.c_nonneg (Sum.inl l)) (inv_nonneg.2 (by linarith))) h3
    simp only [Sum.elim_inl, Sum.elim_inr] at h1
    linarith
  exact p4_err_mono (s1.trans std t1 (sum_trace hM' hfar he₁0.le (hm₁.close x (hSΩ hx) (hSb x hx)).1) p1) (by linarith)

/-- **Package 4**, in the form that package 6 uses. -/
theorem termsExactB (hP : PatchExact) : TermsExactB :=
  termsExactB_of (termExactT hP) (termFarB (termExactT hP))

/-- **Package 4** as stated in `ExactStatement.lean`. -/
theorem termsExact (hP : PatchExact) : TermsExact := (termsExactB hP).toTermsExact

end Exact
end Flexibility
