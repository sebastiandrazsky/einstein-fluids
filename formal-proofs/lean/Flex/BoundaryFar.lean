import Flex.BoundaryDecomp

/-!
# Boundary step, part 1c (continued): the terms on a compact set, in units
-/

open Matrix MeasureTheory Filter
open scoped ContDiff Matrix.Norms.Elementwise Topology
noncomputable section
namespace Flexibility

variable {m : ℕ} (P : Fin 4 → Pt m)

/-- The tensor `A` of the state `(g,J)` at `x`. -/
def stA (L : Law) (g : Pt m → Mat4) (J : Pt m → Vec4) (x : Pt m) : Mat4 := L.A (g x) (energy P g x) (J x)
/-- The particle density and the enthalpy density of the state `(g,J)` at `x`. -/
def stn (L : Law) (g : Pt m → Mat4) (x : Pt m) : ℝ := L.n (trT P g x)
def stw (L : Law) (g : Pt m → Mat4) (x : Pt m) : ℝ := L.w (trT P g x)

lemma entry_near {F : Pt m → Mat4} {x₀ : Pt m} (h : ∀ a b, ContinuousAt (fun x => F x a b) x₀) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in 𝓝 x₀, MLe (F x - F x₀) r := by
  simp only [MLe, Filter.eventually_all]
  intro a b
  filter_upwards [Metric.tendsto_nhds.1 (h a b).tendsto r hr] with x hx
  rw [Real.dist_eq] at hx; exact hx.le

lemma factor_two {F : Pt m → ℝ} {x₀ : Pt m} (h : ContinuousAt F x₀) (h0 : 0 < F x₀) :
    ∀ᶠ x in 𝓝 x₀, F x ≤ 2 * F x₀ ∧ F x₀ ≤ 2 * F x := by
  filter_upwards [h.tendsto.eventually (gt_mem_nhds (show F x₀ < 2 * F x₀ by linarith)),
    h.tendsto.eventually (lt_mem_nhds (show F x₀ / 2 < F x₀ by linarith))] with x h1 h2
  exact ⟨h1.le, by linarith⟩

/-- The decomposition near one point. -/
theorem local_scaled {L : Law} {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J : Pt m → Vec4}
    (h : StrictSub P L Ω g J) {x₀ : Pt m} (hx₀ : x₀ ∈ Ω) :
    ∃ (f : Fin 44 → Vec4) (c : Fin 44 → Mat4 → ℝ) (r : ℝ) (U : Set (Pt m)), 0 < r ∧ (∀ l, ContDiff ℝ ∞ (c l)) ∧
      (∀ l, VLe (f l) 1) ∧ IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U,
        (stn P L g x ≤ 2 * stn P L g x₀ ∧ stn P L g x₀ ≤ 2 * stn P L g x ∧ stw P L g x ≤ 2 * stw P L g x₀ ∧
          stw P L g x₀ ≤ 2 * stw P L g x) ∧
        (∀ l, ∀ M : ℝ, 1 ≤ M → MLe (stA P L g J x) (M * gtr (g x) (stA P L g J x)) →
          (200 * M)⁻¹ ≤ ip (g x) (f l) (f l)) ∧
        ∀ B : Mat4, B.IsSymm → MLe (B - stA P L g J x) r → B = ∑ l, c l B • dyad (f l) ∧ ∀ l, 0 ≤ c l B := by
  have hst := h.strict x₀ hx₀
  have htr : 0 < gtr (g x₀) (stA P L g J x₀) :=
    (trace_stress_pos_iff L (h.lorentz x₀ hx₀) hst.timelike hst.mem).2 hst.flow
  obtain ⟨f, c, r, hr, hc, hf, h1, h2⟩ := local_decomp_unit hst.posDef htr
  obtain ⟨sA, -, sn, sw, -⟩ := G4c_smooth P hΩ h
  have hn := hΩ.mem_nhds hx₀
  have e1 := entry_near (F := g) (fun a b => (contDiffOn_entry h.smooth_g a b).continuousOn.continuousAt hn) hr
  have e2 := entry_near (F := stA P L g J) (fun a b => (contDiffOn_entry sA a b).continuousOn.continuousAt hn)
    (half_pos hr)
  have e3 := factor_two (F := stn P L g) (sn.continuousOn.continuousAt hn) (L.n_pos _ hst.mem)
  have e4 := factor_two (F := stw P L g) (sw.continuousOn.continuousAt hn) (L.w_pos hst.mem)
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 ((e1.and e2).and (e3.and e4))
  refine ⟨f, c, r / 2, U, half_pos hr, hc, hf, hUo, hxU, fun x hx => ?_⟩
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := hU x hx
  refine ⟨⟨u3.1, u3.2, u4.1, u4.2⟩, fun l M hM hcone => h2 (g x) (stA P L g J x) u1 (u2.mono (by linarith)) l M hM hcone,
    fun B hB hBr => h1 B hB fun a b => ?_⟩
  have h3 := u2 a b
  have h4 := hBr a b
  rw [Matrix.sub_apply] at h3 h4 ⊢
  calc |B a b - L.A (g x₀) (energy P g x₀) (J x₀) a b|
      = |(B a b - stA P L g J x a b) + (stA P L g J x a b - stA P L g J x₀ a b)| := by
        congr 1; simp only [stA]; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ r := by linarith

/-- **The terms on a compact set**: a fine partition of unity with overlap `≤ 3^m`, and in every piece the
decomposition for the centre of the piece. -/
theorem far_scaled {L : Law} {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J : Pt m → Vec4}
    (h : StrictSub P L Ω g J) {S : Set (Pt m)} (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    ∃ (N : ℕ) (χ : Fin N → Pt m → ℝ) (f : Fin N → Fin 44 → Vec4) (c : Fin N → Fin 44 → Mat4 → ℝ) (νl σl : Fin N → ℝ)
      (τ₀ : ℝ), 0 < τ₀ ∧ (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i x, 0 ≤ χ i x) ∧ (∀ x ∈ S, ∑ i, χ i x = 1) ∧
      (∀ (x : Pt m) (s : Finset (Fin N)), (∀ i ∈ s, x ∈ tsupport (χ i)) → s.card ≤ 3 ^ m) ∧
      (∀ i l, ContDiff ℝ ∞ (c i l)) ∧ (∀ i, 0 < νl i ∧ 0 < σl i) ∧ (∀ i l, VLe (f i l) 1) ∧
      ∀ i, ∀ x ∈ S, x ∈ tsupport (χ i) →
        (stn P L g x ≤ 2 * νl i ∧ νl i ≤ 2 * stn P L g x ∧ stw P L g x ≤ 2 * σl i ∧ σl i ≤ 2 * stw P L g x) ∧
        (∀ l, ∀ M : ℝ, 1 ≤ M → MLe (stA P L g J x) (M * gtr (g x) (stA P L g J x)) →
          (200 * M)⁻¹ ≤ ip (g x) (f i l) (f i l)) ∧
        ∀ τ', 0 < τ' → τ' < τ₀ → L.resid τ' (g x) (energy P g x) (J x)
            = ∑ l, c i l (L.resid τ' (g x) (energy P g x) (J x)) • dyad (f i l) ∧
          ∀ l, 0 ≤ c i l (L.resid τ' (g x) (energy P g x) (J x)) := by
  classical
  choose! f c r U hr hc hf hUo hxU hU using fun x₀ (hx₀ : x₀ ∈ Ω) => local_scaled P hΩ h hx₀
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := S) (c := fun x : S => U x) hS
    (fun x => hUo x (hSΩ x.2)) (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxU x (hSΩ hx)⟩)
  obtain ⟨N, χ, c1, c2, c3, -, c5, c6⟩ := exists_grid m (half_pos hδ) hS
  have hpick : ∀ i, (∃ y ∈ S, y ∈ tsupport (χ i)) → ∃ x₀ ∈ S, tsupport (χ i) ⊆ U x₀ := by
    rintro i ⟨y, hyS, hy⟩
    obtain ⟨x₀, hx₀⟩ := hleb y hyS
    refine ⟨x₀, x₀.2, fun z hz => hx₀ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    exact (c3 i z hz y hy).trans_lt (by linarith)
  have hsel : ∀ i, ∃ (f' : Fin 44 → Vec4) (c' : Fin 44 → Mat4 → ℝ) (r' ν' σ' : ℝ), 0 < r' ∧ 0 < ν' ∧ 0 < σ' ∧
      (∀ l, ContDiff ℝ ∞ (c' l)) ∧ (∀ l, VLe (f' l) 1) ∧ ∀ x ∈ S, x ∈ tsupport (χ i) →
        (stn P L g x ≤ 2 * ν' ∧ ν' ≤ 2 * stn P L g x ∧ stw P L g x ≤ 2 * σ' ∧ σ' ≤ 2 * stw P L g x) ∧
        (∀ l, ∀ M : ℝ, 1 ≤ M → MLe (stA P L g J x) (M * gtr (g x) (stA P L g J x)) →
          (200 * M)⁻¹ ≤ ip (g x) (f' l) (f' l)) ∧
        ∀ B : Mat4, B.IsSymm → MLe (B - stA P L g J x) r' → B = ∑ l, c' l B • dyad (f' l) ∧ ∀ l, 0 ≤ c' l B := by
    intro i
    by_cases hi : ∃ y ∈ S, y ∈ tsupport (χ i)
    · obtain ⟨x₀, hx₀, hsub⟩ := hpick i hi
      have hx₀Ω := hSΩ hx₀
      exact ⟨f x₀, c x₀, r x₀, stn P L g x₀, stw P L g x₀, hr x₀ hx₀Ω, L.n_pos _ (h.strict x₀ hx₀Ω).mem,
        L.w_pos (h.strict x₀ hx₀Ω).mem, hc x₀ hx₀Ω, hf x₀ hx₀Ω, fun x _ hx => hU x₀ hx₀Ω x (hsub hx)⟩
    · exact ⟨fun _ => 0, fun _ _ => 0, 1, 1, 1, one_pos, one_pos, one_pos, fun _ => contDiff_const,
        fun _ a => by simp, fun x hxS hx => absurd ⟨x, hxS, hx⟩ hi⟩
  choose f' c' r' ν' σ' s1 s2 s3 s4 s5 s6 using hsel
  obtain ⟨-, sD, -, -, -⟩ := G4c_smooth P hΩ h
  obtain ⟨B, hB1, hB⟩ := G4b_bound hS
    (F := fun (i : Fin 4 × Fin 4) x => ((g x)⁻¹ + ((L.n (trT P g x)) ^ 2)⁻¹ • dyad (J x)) i.1 i.2)
    fun i => (contDiffOn_entry sD i.1 i.2).continuousOn.mono hSΩ
  have hB0 : 0 < B := by linarith
  obtain ⟨r₀, hr₀, hr₀'⟩ := G4b_min r' s1
  refine ⟨N, χ, f', c', ν', σ', r₀ / B, by positivity, c1, c2, c5, c6, s4, fun i => ⟨s2 i, s3 i⟩, s5,
    fun i x hxS hx => ?_⟩
  obtain ⟨u1, u2, u3⟩ := s6 i x hxS hx
  refine ⟨u1, u2, fun τ' h1 h2 => u3 _ (G4b_symm P h τ' (hSΩ hxS)) fun a b => ?_⟩
  have h3 := hB x hxS (a, b)
  have h4 : (L.resid τ' (g x) (energy P g x) (J x) - stA P L g J x) a b
      = -(τ' * ((g x)⁻¹ + ((L.n (trT P g x)) ^ 2)⁻¹ • dyad (J x)) a b) := by
    simp only [Law.resid, stA, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [sub_sub_cancel_left]; rfl
  rw [h4, abs_neg, abs_mul, abs_of_pos h1]
  calc τ' * _ ≤ r₀ / B * B := by gcongr
    _ = r₀ := by field_simp
    _ ≤ r' i := hr₀' i

/-! ### The terms near a fluid, in units -/

/-- The frame does not change if the current is measured in another unit. -/
lemma G3_F_scale {z ν : ℝ} (hν : 0 < ν) (g : Mat4) (J : Vec4) (e : Fin 3 → Vec4) :
    G3_F z g (ν⁻¹ • J) e = G3_F z g J e := by
  funext A
  refine Fin.cases ?_ (fun i => ?_) A
  · simp only [G3_F, Fin.cons_zero, smul_smul]
    congr 1
    have h1 : -ip g (ν⁻¹ • J) (ν⁻¹ • J) = ν⁻¹ ^ 2 * -ip g J J := by rw [ip_smul_left, ip_smul_right]; ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.2 hν).le]
    field_simp
  · simp only [G3_F, Fin.cons_succ]

/-- **`near_decomp` with bounds in units.** The vectors are bounded by the values of the metric and of `J/n` at the
point, and `g(f,f) ≥ ½`. The proof is that of `near_decomp`, with the additional estimates. -/
theorem near_scaled : ∃ (om : ℝ → ℝ → ℝ) (K : ℝ → ℝ), IsConst K ∧ (∀ M τ, 1 ≤ M → 0 < τ → 0 < om M τ) ∧
    ∀ (L : Law) (m : ℕ) (U : Set (Pt m)) (g T : Pt m → Mat4) (J : Pt m → Vec4) (M τ τ' : ℝ), IsOpen U →
    ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ T U → ContDiffOn ℝ ∞ J U →
    (∀ x ∈ U, IsLorentzian (g x) ∧ ip (g x) (J x) (J x) < 0 ∧ (T x).IsSymm) → 1 ≤ M → 0 < τ → K M * √τ ≤ 1 →
    (∀ x ∈ U, L.Val M (g x) (J x) (gtr (g x) (T x)) ∧ MLe (L.resid τ (g x) (T x) (J x)) (om M τ)) →
    0 < τ' → τ' ≤ τ / 2 →
    ∃ (f : Idx12 → Pt m → Vec4) (C : Idx12 → Pt m → ℝ), (∀ l, ContDiffOn ℝ ∞ (f l) U ∧ ContDiffOn ℝ ∞ (C l) U) ∧
      ∀ x ∈ U, L.resid τ' (g x) (T x) (J x)
          = L.bfun τ' (gtr (g x) (T x)) • ∑ l, C l x • dyad (f l x) ∧
        ∀ l, 0 ≤ C l x ∧ |ip (g x) (J x) (f l x)| + √(C l x) ≤ K M * √τ ∧ 1 / 2 ≤ ip (g x) (f l x) (f l x) ∧
          ∀ M₁, 1 ≤ M₁ → MLe (g x)⁻¹ M₁ → VLe (J x) (M₁ * L.n (gtr (g x) (T x))) → VLe (f l x) (4 * M₁ ^ 2) := by
  obtain ⟨e, he⟩ := exists_frame
  refine ⟨fun M τ => τ ^ 3 / (16384 * M ^ 8), fun M => 8 * (max M 1) ^ 2, ⟨fun M M' h => ?_, fun M => ?_⟩,
    fun M τ hM hτ => ?_, ?_⟩
  · have h1 := max_le_max_right (1:ℝ) h
    show 8 * (max M 1) ^ 2 ≤ 8 * (max M' 1) ^ 2
    gcongr
  · have h1 : (1:ℝ) ≤ (max M 1) ^ 2 := one_le_pow₀ (le_max_right _ _)
    show 1 ≤ 8 * (max M 1) ^ 2
    linarith
  · have : 0 < M := by linarith
    show 0 < τ ^ 3 / (16384 * M ^ 8)
    positivity
  intro L m U g T J M τ τ' _ hg hT hJ hx hM hτ hsm hv hτ' hττ
  simp only [max_eq_left hM] at hsm hv ⊢
  have hfr := fun x hxU => he (g x) (J x) (hx x hxU).1 (hx x hxU).2.1
  have hpt := fun x hxU => G3_point L (hx x hxU).1 (hx x hxU).2.1 (hx x hxU).2.2 (hfr x hxU).2.1 (hfr x hxU).2.2
    hM hτ hsm (hv x hxU).1 (hv x hxU).2 hτ' hττ
  have hes : ∀ i, ContDiffOn ℝ ∞ (fun x => e i (g x, J x)) U := fun i x hxU =>
    ((hfr x hxU).1 i).comp_contDiffWithinAt x ((hg x hxU).prodMk (hJ x hxU))
  have hτs : 64 * M ^ 4 * τ ≤ 1 := by
    have h2 : (8 * M ^ 2 * √τ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hsm
    have h3 : (8 * M ^ 2 * √τ) ^ 2 = 64 * M ^ 4 * τ := by rw [mul_pow, Real.sq_sqrt hτ.le]; ring
    linarith
  have hM4 : M ≤ M ^ 4 := by simpa using pow_le_pow_right₀ hM (show 1 ≤ 4 by norm_num)
  have hMτ : 8 * M * τ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hM4 hτ.le]
  have hτ1 : τ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hM hτ.le]
  refine ⟨fun l x => G3_f L (g x) (T x) (J x) (fun i => e i (g x, J x)) l,
    fun l x => G3_C L τ τ' (g x) (T x) (J x) (fun i => e i (g x, J x)) l,
    fun l => G3_smooth L hg hT hJ hes (fun x hxU => (hx x hxU).1) (fun x hxU => (hx x hxU).2.1)
      (fun x hxU => (hv x hxU).1.mem) (fun x hxU => (hpt x hxU).1) hτ' l,
    fun x hxU => ⟨(hpt x hxU).2.1, fun l => ?_⟩⟩
  obtain ⟨a1, -, -, a4⟩ := (hpt x hxU).2.2 l
  have hval := (hv x hxU).1
  have hlor := (hx x hxU).1
  have hjj := (hx x hxU).2.1
  have hz0 := (hpt x hxU).1
  have hn := L.n_pos _ hval.mem
  -- `z ≤ ½`
  have htr : |gtr (g x) (L.resid τ (g x) (T x) (J x))| ≤ τ := by
    refine (hval.g_le.gtr (hv x hxU).2).trans ?_
    have h2 : 16 * (M * (τ ^ 3 / (16384 * M ^ 8))) = τ * (τ ^ 2 / (1024 * M ^ 7)) := by field_simp; ring
    rw [h2]
    have h3 : τ ^ 2 / (1024 * M ^ 7) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h4 : (1:ℝ) ≤ M ^ 7 := one_le_pow₀ hM
      have h5 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le hτ1
      linarith
    nlinarith
  have z2 : G3_z L (g x) (T x) (J x) ≤ 4 * M * τ := (G3_z_bounds L hlor hM hτ hτ1 hval htr).2
  set z := G3_z L (g x) (T x) (J x) with hzdef
  have hz2 : z ≤ 1 / 2 := by linarith
  set n := L.n (gtr (g x) (T x)) with hndef
  have hzd : -ip (g x) (J x) (J x) = n ^ 2 * (1 + z) := by
    rw [hzdef, G3_z, ← hndef]; field_simp; ring
  have hf : G3_f L (g x) (T x) (J x) (fun i => e i (g x, J x)) l
      = G3_F z (g x) (J x) (fun i => e i (g x, J x)) l.1.1.1
        + (if l.2 then (1:ℝ) else -1) • G3_F z (g x) (J x) (fun i => e i (g x, J x)) l.1.1.2 := G3_col_vec _ l
  have hc : (if l.2 then (1:ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  have hc' : |(if l.2 then (1:ℝ) else -1)| = 1 := by split_ifs <;> norm_num
  have p1 := (G3_ip hlor hjj hz0 (hfr x hxU).2.1 (hfr x hxU).2.2 l.1.2 hc).1
  refine ⟨a1, a4, ?_, fun M₁ hM₁ hgi hJ₁ => ?_⟩
  · beta_reduce; rw [hf]; linarith
  · have hJu : VLe (n⁻¹ • J x) M₁ := fun a => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hn), inv_mul_le_iff₀ hn, mul_comm]
      exact hJ₁ a
    have hju : -ip (g x) (n⁻¹ • J x) (n⁻¹ • J x) = 1 + z := by
      rw [ip_smul_left, ip_smul_right]
      have : -(n⁻¹ * (n⁻¹ * ip (g x) (J x) (J x))) = n⁻¹ ^ 2 * -ip (g x) (J x) (J x) := by ring
      rw [this, hzd]; field_simp
    have hF := G3_frame_bound (z := z) hlor hM₁ hgi hJu
      (by rw [hju]; exact (inv_le_one_of_one_le₀ (one_le_pow₀ hM₁)).trans (by linarith)) hz0 (by linarith)
      (fun i => by rw [ip_smul_left, (hfr x hxU).2.1 i, mul_zero]) (hfr x hxU).2.2
    rw [G3_F_scale hn] at hF
    beta_reduce; rw [hf]
    refine ((hF _).add ((hF _).smul _)).mono ?_
    rw [hc']; linarith

end Flexibility
