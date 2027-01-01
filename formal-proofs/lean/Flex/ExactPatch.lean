import Flex.ExactJet

/-!
# Package 3 of Theorem B, part 2: the exact patch

`patchExact : NullGeometry → OscOde → PatchExact`: the patch step with exactly unchanged trace.

* `exact_metric`: the corrected metric `g_s + (F/√|g_s|) dx¹dx¹` with its estimates.
* `osc_patch`: the step before the correction, with gauge-fixed profiles.
* `patchExact`: the step.
-/

open Matrix MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Exact

/-! ## 1. The corrected metric -/

/-- **The exact correction of an oscillating metric** `g_s = g + lam⁻² H(x, lam ℓ(x))` in null coordinates: for large
`lam` there is a metric `g'` in null coordinates with the same determinant as `g_s` and exactly the trace of `g` for
`x⁰ < b`. The second derivatives change by at most `32 |t[g_s] - t[g]|/k_0²`, up to `η`. -/
theorem exact_metric (h1 : NullGeometry) (h2 : OscOde) {Ω S : Set (Pt 4)} {b : ℝ} (hΩ : IsOpen Ω) (hF : Fwd Ω b)
    (hS : IsCompact S) (hSΩ : S ⊆ Ω) {g : Pt 4 → Mat4} (hg : ContDiffOn ℝ ∞ g Ω)
    (hlor : ∀ x ∈ Ω, IsLorentzian (g x) ∧ NullG (g x)) (ℓ : Pt 4 →L[ℝ] ℝ) (hk1 : ‖kvec std ℓ‖ = 1)
    (hk0 : kvec std ℓ 0 ≠ 0) {H H₁ H₂ : Fin 4 → Fin 4 → Pt 4 × ℝ → ℝ} (hH : ∀ a b, Profile S (H a b))
    (hsymm : ∀ a b, H a b = H b a) (hnull : ∀ a z, H 0 a z = 0)
    (h₁ : ∀ a b x θ, HasDerivAt (fun s => H a b (x, s)) (H₁ a b (x, θ)) θ)
    (h₂ : ∀ a b x θ, HasDerivAt (fun s => H₁ a b (x, s)) (H₂ a b (x, θ)) θ) {η : ℝ} (hη : 0 < η) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ lam, Λ ≤ lam → ∀ gs : Pt 4 → Mat4,
      (gs = fun x => g x + Matrix.of fun a b => (lam ^ 2)⁻¹ * H a b (x, lam * ℓ x)) → ∃ g' : Pt 4 → Mat4,
      ContDiffOn ℝ ∞ g' Ω ∧ (∀ x ∈ Ω, IsLorentzian (g' x) ∧ NullG (g' x) ∧ (g' x).det = (gs x).det) ∧
      (∀ x ∈ Ω, x 0 < b → x ∉ tube S b → g' x = g x ∧ energy std g' x = energy std g x) ∧ ∀ x ∈ Ω, x 0 < b →
        trT std g' x = trT std g x ∧ C1Le std gs g' x η ∧
        D2Le std gs g' x (η + 32 * |trT std gs x - trT std g x| / kvec std ℓ 0 ^ 2) ∧
        ∀ M, 1 ≤ M → MLe (g x) M → MLe (g x)⁻¹ M → MLe (energy std g' x - energy std gs x)
          (η + Kl M * (η + 32 * |trT std gs x - trT std g x| / kvec std ℓ 0 ^ 2)) := by
  have hSc := hS.isClosed
  have hlor1 : ∀ x ∈ Ω, IsLorentzian (g x) := fun x hx => (hlor x hx).1
  have hdet : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (hlor1 x hx).isUnit_det.ne_zero
  have hH₁ : ∀ a b, Profile S (H₁ a b) := fun a b => E2a_profile_deriv (hH a b) (h₁ a b)
  have hH₂ : ∀ a b, Profile S (H₂ a b) := fun a b => E2a_profile_deriv (hH₁ a b) (h₂ a b)
  have hs₁ : ∀ a b, H₁ a b = H₁ b a := fun a b => funext fun z => by
    have h := h₁ a b z.1 z.2
    rw [hsymm a b] at h
    exact h.unique (h₁ b a z.1 z.2)
  have hs₂ : ∀ a b, H₂ a b = H₂ b a := fun a b => funext fun z => by
    have h := h₂ a b z.1 z.2
    rw [hs₁ a b] at h
    exact h.unique (h₂ b a z.1 z.2)
  set k := kvec std ℓ with hkdef
  have hka : ∀ a, |k a| ≤ 1 := (vLe_iff zero_le_one).2 hk1.le
  have hk2 : 0 < k 0 ^ 2 := by positivity
  -- the compact tube
  set L := tube S b with hLd
  have hL : IsCompact L := tube_compact hS b
  have hLΩ : L ⊆ Ω := tube_subset hF hSΩ
  have hSL : ∀ x, x 0 < b → x ∉ L → x ∉ S := fun x hb hx h => hx (subset_tube h hb.le)
  obtain ⟨s₀, ρ, σ, hs₀, hρ, hσ, hper, hoff, hmean, hval, hjets⟩ :=
    osc_source hΩ hS hSΩ hg hlor1 ℓ hH hH₁ hH₂ hsymm hs₂ h₁ h₂
  obtain ⟨Z, hZ, hZd, hZm⟩ := hjets L hL hLΩ
  obtain ⟨R, hR1, hR⟩ := volume_jet_bound std hZ hZd
  -- bounds of the trace and of the second derivatives
  obtain ⟨B₁, hB₁, hb₁⟩ := exists_bound hZ (js_tr.continuousOn.mono hZd)
  obtain ⟨B₂, hB₂, hb₂⟩ := exists_bound hL ((contDiffOn_energy std hΩ hg hdet).2.continuousOn.mono hLΩ)
  obtain ⟨B₃, hb₃⟩ := hZ.exists_bound_of_continuousOn (f := fun z : Mat4 × Jet1 × Jet2 => z.2.2)
    (continuous_snd.comp continuous_snd).continuousOn
  set B := B₃ + 1 + 32 * (B₁ + B₂) / k 0 ^ 2 with hB
  -- uniform continuity of the energy tensor
  have hZ₂ : IsCompact ((fun w : Pt 4 × Jet2 => ((g w.1, j1 std g w.1, w.2) : Mat4 × Jet1 × Jet2)) ''
      (L ×ˢ Metric.closedBall (0 : Jet2) B)) := by
    refine (hL.prod (isCompact_closedBall _ _)).image_of_continuousOn ?_
    have hfst : ContinuousOn (fun w : Pt 4 × Jet2 => w.1) (L ×ˢ Metric.closedBall (0 : Jet2) B) := continuousOn_fst
    have hm : Set.MapsTo (fun w : Pt 4 × Jet2 => w.1) (L ×ˢ Metric.closedBall (0 : Jet2) B) Ω := fun w hw => hLΩ hw.1
    refine (hg.continuousOn.comp hfst hm).prodMk (ContinuousOn.prodMk ?_ continuousOn_snd)
    exact continuousOn_pi.2 fun d => continuousOn_pi.2 fun a => continuousOn_pi.2 fun b =>
      (contDiffOn_pd std hΩ (contDiffOn_entry hg a b) d).continuousOn.comp hfst hm
  obtain ⟨δ, hδ, hunif⟩ := jetT_uniform hZ₂ (by
    rintro _ ⟨w, hw, rfl⟩
    exact hdet w.1 (hLΩ hw.1)) (half_pos hη)
  -- the accuracy
  obtain ⟨ζ, hζ0, hζη, hζ1, hζδ⟩ : ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ η ∧ ζ ≤ 1 ∧ ζ ≤ δ / 2 :=
    ⟨min η (min 1 (δ / 2)), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hR0 : 0 < R := by linarith
  have hRe : 4 * (R * (ζ / (4 * R))) = ζ := by field_simp
  obtain ⟨s₁, hs₁0, -, hode⟩ := h2 Ω S b s₀ ℓ ρ σ hΩ hF hS hSΩ hk0 hs₀ hρ hσ hper hoff hmean (ζ / (4 * R)) (by positivity)
  obtain ⟨Λ₁, hΛ₁, hmet⟩ := metric_osc std hΩ hS hSΩ hg hlor1 ℓ hH hsymm h₁ h₂ hζ0
  refine ⟨max Λ₁ (max (2 / s₀) (2 / s₁)), hΛ₁.trans (le_max_left _ _), fun lam hlam gs hgs => ?_⟩
  have hl0 : 0 < lam := by linarith [(le_max_left Λ₁ (max (2 / s₀) (2 / s₁))).trans hlam]
  obtain ⟨m1, m2, m3, m4⟩ := hmet lam ((le_max_left _ _).trans hlam) gs hgs
  obtain ⟨s, rfl⟩ : ∃ s, lam = s⁻¹ := ⟨lam⁻¹, (inv_inv _).symm⟩
  have hs : 0 < s := inv_pos.1 hl0
  have hinv : ∀ t : ℝ, 0 < t → 2 / t ≤ s⁻¹ → s ≤ t / 2 := fun t ht h => by
    rw [div_le_iff₀ ht] at h
    have h3 := mul_le_mul_of_nonneg_left h hs.le
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne'] at h3
    linarith
  have hss₀ : s ≤ s₀ / 2 := hinv s₀ hs₀ (((le_max_left _ _).trans (le_max_right _ _)).trans hlam)
  have hss₁ : s ≤ s₁ / 2 := hinv s₁ hs₁0 (((le_max_right _ _).trans (le_max_right _ _)).trans hlam)
  obtain ⟨F, hFs, hF0, hFe⟩ := hode s hs (by linarith)
  have hgsd : ∀ x ∈ Ω, (gs x).det ≠ 0 := fun x hx => (m2 x hx).isUnit_det.ne_zero
  have hgsn : ∀ x ∈ Ω, NullG (gs x) := fun x hx a => by
    have h3 : gs x 0 a = g x 0 a + ((s⁻¹) ^ 2)⁻¹ * H 0 a (x, s⁻¹ * ℓ x) := by rw [hgs]; rfl
    rw [h3, hnull, mul_zero, add_zero]; exact (hlor x hx).2 a
  have hu : ContDiffOn ℝ ∞ (fun y => vol (gs y) * F y) Ω :=
    (vol_smooth.comp m1 fun y hy => hgsd y hy).mul hFs.contDiffOn
  have halg := fun x (hx : x ∈ Ω) => h1.algebra (gs x) (vol (gs x) * F x) (m2 x hx).symm (hgsn x hx)
  set g' : Pt 4 → Mat4 := fun y => addE (vol (gs y) * F y) (gs y) with hg'
  have hsm : ContDiffOn ℝ ∞ g' Ω := contDiffOn_mat.2 fun a b =>
    (contDiffOn_entry m1 a b).add (hu.mul contDiffOn_const)
  have hoffg : ∀ x ∈ Ω, x 0 < b → x ∉ L → g' x = gs x := fun x hx hb hxL => by
    ext a c
    show gs x a c + vol (gs x) * F x * _ = gs x a c
    rw [hF0 x hx hb hxL]; ring
  refine ⟨g', hsm, fun x hx => ⟨((halg x hx).2.2.2 (m2 x hx)).1, (halg x hx).1, (halg x hx).2.2.1⟩,
    fun x hx hb hxL => ⟨(hoffg x hx hb hxL).trans (m3 x (hSL x hb hxL)), ?_⟩, fun x hx hb => ?_⟩
  · refine (energy_congr std (g' := g) ?_).1
    filter_upwards [hΩ.mem_nhds hx, (isOpen_level b).mem_nhds hb, hL.isClosed.isOpen_compl.mem_nhds hxL] with y y1 y2 y3
    exact (hoffg y y1 y2 y3).trans (m3 y (hSL y y2 y3))
  obtain ⟨o1, o2, o3, o4⟩ := hFe x hx hb
  obtain ⟨v1, v2⟩ := hval s hs (by linarith) gs hgs m1 x hx
  set D := |trT std gs x - trT std g x| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  have hQ0 : 0 ≤ 32 * D / k 0 ^ 2 := by positivity
  have hsq : 0 < √|(gs x).det| := Real.sqrt_pos.2 (abs_pos.2 (hgsd x hx))
  have hvs : vol (gs x) * √|(gs x).det| = 1 := inv_mul_cancel₀ hsq.ne'
  have htrace : trT std g' x = trT std g x := by
    have h3 := h1.kerrSchild Ω gs F hΩ m1 hFs.contDiffOn (fun y hy => ⟨m2 y hy, hgsn y hy⟩) x hx
    have h4 : trT std g' x = _ := h3
    rw [h4, o1, v1, v2]
    have hpi := Real.pi_ne_zero
    have := hsq.ne'
    field_simp
    ring
  by_cases hxL : x ∈ L
  · -- a point of the tube
    have hzm := hZm s hs hss₀ gs hgs x hxL
    obtain ⟨r0, r1, r2⟩ := hR gs x (m1.contDiffAt (hΩ.mem_nhds hx)) hzm
    have he0 : 0 ≤ ζ / (4 * R) := by positivity
    have f2 : ∀ c d, |vol (gs x) * pd std c (pd std d F) x| ≤ R * (ζ / (4 * R)) + 32 * D / k 0 ^ 2 := fun c d => by
      have hv0 : 0 ≤ vol (gs x) := inv_nonneg.2 hsq.le
      rw [abs_mul, abs_of_nonneg hv0]
      refine (mul_le_mul_of_nonneg_left (o4 c d) hv0).trans ?_
      rw [mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_right (by rwa [abs_of_nonneg hv0] at r0) he0) ?_
      rw [v2, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hk2.le
      have h5 : |k c * k d * (8 * Real.pi * √|(gs x).det| * (trT std gs x - trT std g x))|
          = |k c| * |k d| * (8 * Real.pi) * √|(gs x).det| * D := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 8 * Real.pi), abs_of_pos hsq]; ring
      rw [h5]
      have h6 : |k c| * |k d| ≤ 1 := (mul_le_mul (hka c) (hka d) (abs_nonneg _) zero_le_one).trans (by norm_num)
      have h7 : |k c| * |k d| * (8 * Real.pi) ≤ 32 := by
        have : |k c| * |k d| * (8 * Real.pi) ≤ 1 * (8 * Real.pi) := mul_le_mul_of_nonneg_right h6 (by positivity)
        linarith [Real.pi_le_four]
      calc vol (gs x) * (|k c| * |k d| * (8 * Real.pi) * √|(gs x).det| * D)
          = (vol (gs x) * √|(gs x).det|) * (|k c| * |k d| * (8 * Real.pi) * D) := by ring
        _ = |k c| * |k d| * (8 * Real.pi) * D := by rw [hvs, one_mul]
        _ ≤ 32 * D := mul_le_mul_of_nonneg_right h7 hD0
    obtain ⟨c1, c2⟩ := correction_size hΩ m1 hgsd hFs.contDiffOn hx hR1 r0 r1 r2 o2 o3 f2
    rw [hRe] at c1 c2
    refine ⟨htrace, ⟨c1.1.mono hζη, fun c a b => (c1.2 c a b).trans hζη⟩, fun c d a b => (c2 c d a b).trans (by linarith),
      fun M hM hgM hiM => ?_⟩
    have hg'd : (g' x).det ≠ 0 := by
      have h3 : (g' x).det = (gs x).det := (halg x hx).2.2.1
      rw [h3]; exact hgsd x hx
    have hE' := energy_eq_jet std ((hsm.contDiffAt (hΩ.mem_nhds hx)).of_le two_le_top) hg'd
    have hEs := energy_eq_jet std ((m1.contDiffAt (hΩ.mem_nhds hx)).of_le two_le_top) (hgsd x hx)
    -- the size of the second derivatives
    have hDB : D ≤ B₁ + B₂ := by
      have h3 := hb₁ _ hzm
      simp only [trT_eq_jet hΩ m1 hx (hgsd x hx)] at h3
      exact (abs_sub _ _).trans (add_le_add h3 (hb₂ x hxL))
    have hQB : 32 * D / k 0 ^ 2 ≤ 32 * (B₁ + B₂) / k 0 ^ 2 := by gcongr
    have hB0 : 0 ≤ B := by
      have h3 : 0 ≤ B₃ := (norm_nonneg _).trans (hb₃ _ hzm)
      have : 0 ≤ 32 * (B₁ + B₂) / k 0 ^ 2 := by positivity
      linarith
    have hsB : ∀ c d a b, |j2 std gs x c d a b| ≤ B₃ := fun c d a b => by
      have h3 := hb₃ _ hzm
      have h4 := (norm_le_pi_norm (((j2 std gs x) c d) a) b).trans ((norm_le_pi_norm ((j2 std gs x) c d) a).trans
        ((norm_le_pi_norm ((j2 std gs x) c) d).trans (norm_le_pi_norm (j2 std gs x) c)))
      rw [Real.norm_eq_abs] at h4
      exact h4.trans h3
    have hs'B : ∀ c d a b, |j2 std g' x c d a b| ≤ B := fun c d a b => by
      have h3 := c2 c d a b
      have h4 := hsB c d a b
      have h5 : j2 std g' x c d a b = (pd std c (pd std d fun y => g' y a b) x - pd std c (pd std d fun y => gs y a b) x)
          + j2 std gs x c d a b := by simp only [j2]; ring
      rw [h5]
      refine (abs_add_le _ _).trans ((add_le_add h3 h4).trans ?_)
      linarith
    have hball : ∀ q : Jet2, (∀ c d a b, |q c d a b| ≤ B) → (g x, j1 std g x, q) ∈
        ((fun w : Pt 4 × Jet2 => ((g w.1, j1 std g w.1, w.2) : Mat4 × Jet1 × Jet2)) ''
          (L ×ˢ Metric.closedBall (0 : Jet2) B)) := fun q hq => by
      refine ⟨(x, q), ⟨hxL, ?_⟩, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact (pi_norm_le_iff_of_nonneg hB0).2 fun c => (pi_norm_le_iff_of_nonneg hB0).2 fun d =>
        (pi_norm_le_iff_of_nonneg hB0).2 fun a => (pi_norm_le_iff_of_nonneg hB0).2 fun b => hq c d a b
    have hCs := (m4 x hx).1
    have u1 := hunif _ (hball (j2 std gs x) fun c d a b => (hsB c d a b).trans (by
        have : 0 ≤ 32 * (B₁ + B₂) / k 0 ^ 2 := by positivity
        linarith)) (gs x) (j1 std gs x) (j2 std gs x)
      (hCs.1.mono (by linarith)) (fun d a b => (hCs.2 d a b).trans (by linarith)) (fun c d a b => by simpa using hδ.le)
    have u2 := hunif _ (hball (j2 std g' x) hs'B) (g' x) (j1 std g' x) (j2 std g' x)
      (fun a b => by
        have h3 := (abs_add_le ((g' x - gs x) a b) ((gs x - g x) a b)).trans (add_le_add (c1.1 a b) (hCs.1 a b))
        have h4 : (g' x - gs x) a b + (gs x - g x) a b = (g' x - g x) a b := by
          simp only [Matrix.sub_apply]; ring
        rw [h4] at h3; exact h3.trans (by linarith))
      (fun d a b => (abs_sub_le _ (pd std d (fun y => gs y a b) x) _).trans
        ((add_le_add (c1.2 d a b) (hCs.2 d a b)).trans (by linarith)))
      (fun c d a b => by simpa using hδ.le)
    have u3 := jetT_lip (p := j1 std g x) (s := j2 std gs x) (s' := j2 std g' x) hM hgM hiM fun c d a b =>
      (c2 c d a b).trans (add_le_add_left hζη _)
    rw [hE', hEs]
    intro a b
    have w1 := abs_le.1 (u1 a b)
    have w2 := abs_le.1 (u2 a b)
    have w3 := abs_le.1 (u3 a b)
    simp only [Matrix.sub_apply] at w1 w2 w3 ⊢
    rw [abs_le]
    constructor <;> linarith [w1.1, w1.2, w2.1, w2.2, w3.1, w3.2]
  · -- outside the tube nothing changes
    have hev : g' =ᶠ[nhds x] gs := by
      filter_upwards [hΩ.mem_nhds hx, (isOpen_level b).mem_nhds hb, hL.isClosed.isOpen_compl.mem_nhds hxL] with y y1 y2 y3
      exact hoffg y y1 y2 y3
    have e1 : ∀ a b, (fun y => g' y a b) =ᶠ[nhds x] fun y => gs y a b := fun a b => hev.mono fun y hy => by
      simp only [hy]
    have hKM : ∀ M, 0 ≤ Kl M := fun M => by have := Kl_const.2 M; linarith
    refine ⟨htrace, ⟨fun a b => ?_, fun c a b => ?_⟩, fun c d a b => ?_, fun M _ _ _ => ?_⟩
    · rw [hev.self_of_nhds]; simpa using hη.le
    · rw [pd_congr std (e1 a b)]; simpa using hη.le
    · rw [pd_congr std ((e1 a b).eventuallyEq_nhds.mono fun y hy => pd_congr std hy), sub_self, abs_zero]
      positivity
    · rw [(energy_congr std hev).1, sub_self]
      intro a b
      have h3 := mul_nonneg (hKM M) (add_nonneg hη.le hQ0)
      simpa using add_nonneg hη.le h3

/-! ## 2. The gauge-fixed profiles and the current -/

lemma gauge_deriv {h h' : Fin 4 → Fin 4 → ℝ → ℝ} {θ : ℝ} (hd : ∀ a b, HasDerivAt (h a b) (h' a b θ) θ) (k : Vec4)
    (a b : Fin 4) : HasDerivAt (fun s => gaugeFix k (Matrix.of fun i j => h i j s) a b)
      (gaugeFix k (Matrix.of fun i j => h' i j θ) a b) θ :=
  ((hd a b).sub ((((hd 0 b).const_mul (k a)).add ((hd 0 a).mul_const (k b))).div_const (k 0))).add
    (((hd 0 0).mul_const (k a * k b)).div_const (k 0 ^ 2))

lemma gauge_profile {S : Set (Pt 4)} {H : Fin 4 → Fin 4 → Pt 4 × ℝ → ℝ} (hH : ∀ a b, Profile S (H a b)) (k : Vec4)
    (a b : Fin 4) : Profile S (fun z => gaugeFix k (Matrix.of fun i j => H i j z) a b) where
  smooth := ((hH a b).smooth.sub (((contDiff_const.mul (hH 0 b).smooth).add ((hH 0 a).smooth.mul contDiff_const)).div_const
    (k 0))).add (((hH 0 0).smooth.mul contDiff_const).div_const (k 0 ^ 2))
  periodic x θ := by simp only [(hH _ _).periodic]
  off x hx θ := by simp only [gaugeFix, Matrix.of_apply, (hH _ _).off x hx]; simp

lemma isConst_mul {K K' : ℝ → ℝ} (h : IsConst K) (h' : IsConst K') : IsConst fun M => K M * K' M :=
  ⟨fun M M' hM => mul_le_mul (h.1 hM) (h'.1 hM) (by have := h'.2 M; linarith) (by have := h.2 M'; linarith),
    fun M => one_le_mul_of_one_le_of_one_le (h.2 M) (h'.2 M)⟩

lemma isConst_add {K K' : ℝ → ℝ} (h : IsConst K) (h' : IsConst K') : IsConst fun M => K M + K' M :=
  ⟨h.1.add h'.1, fun M => by have := h.2 M; have := h'.2 M; linarith⟩

/-- **The patch step before the correction**, with the gauge-fixed profiles: the metric `g_s = g + lam⁻² H(x, lam ℓ)`
with `H_{0a} = 0`, the current `J'`, and the estimates of `patch_step`. The estimates that contain a new metric hold for
every metric `G` near `g`; the correction of the metric is small, so they are used for the corrected metric. -/
theorem osc_patch (hG : GaugeFix) : ∃ K : ℝ → ℝ, IsConst K ∧ ∀ (M : ℝ) (Ω : Set (Pt 4)) (g : Pt 4 → Mat4)
    (J f : Pt 4 → Vec4) (b C : Pt 4 → ℝ) (ℓ : Pt 4 →L[ℝ] ℝ), 1 ≤ M → IsOpen Ω → ContDiffOn ℝ ∞ g Ω →
    ContDiffOn ℝ ∞ J Ω → ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ b Ω → ContDiffOn ℝ ∞ C Ω → (∀ x ∈ Ω, IsLorentzian (g x)) →
    IsCompact (tsupport C) → tsupport C ⊆ Ω → (∀ x ∈ tsupport C, Adm M (g x) (J x) (f x) (b x) (C x)) →
    ‖kvec std ℓ‖ = 1 → kvec std ℓ 0 ≠ 0 →
    (∀ x ∈ tsupport C, K M * (|kvec std ℓ ⬝ᵥ J x| + |kvec std ℓ ⬝ᵥ f x|) ≤ 1) →
    ∀ e : ℝ, 0 < e → e ≤ 1 → ∃ (H H₁ H₂ : Fin 4 → Fin 4 → Pt 4 × ℝ → ℝ) (Λ δ : ℝ),
      (∀ a a', Profile (tsupport C) (H a a')) ∧ (∀ a a', H a a' = H a' a) ∧ (∀ a z, H 0 a z = 0) ∧
      (∀ a a' x θ, HasDerivAt (fun s => H a a' (x, s)) (H₁ a a' (x, θ)) θ) ∧
      (∀ a a' x θ, HasDerivAt (fun s => H₁ a a' (x, s)) (H₂ a a' (x, θ)) θ) ∧ 1 ≤ Λ ∧ 0 < δ ∧ δ ≤ e ∧
      ∀ lam, Λ ≤ lam → ∀ gs : Pt 4 → Mat4,
        (gs = fun x => g x + Matrix.of fun a a' => (lam ^ 2)⁻¹ * H a a' (x, lam * ℓ x)) →
        ∃ (J' : Pt 4 → Vec4) (B : Pt 4 → Mat4), ContDiffOn ℝ ∞ J' Ω ∧ (∀ x, x ∉ tsupport C → J' x = J x ∧ gs x = g x) ∧
          ContDiff ℝ ∞ B ∧ (∀ x a a', B x a a' = -B x a' a) ∧ (∀ x, x ∉ tsupport C → B x = 0) ∧ (∀ x, MLe (B x) e) ∧
          (∀ x ∈ Ω, ∀ a, dens gs J' x a = dens g J x a + ∑ c, pd std c (fun y => B y a c) x) ∧
          (∀ x ∈ Ω, C1Le std g gs x (δ / 2)) ∧ ∀ x ∈ tsupport C,
            D2Le std g gs x (4 * (K M * (|ip (g x) (J x) (f x)| + √(C x))) / kvec std ℓ 0 ^ 2 + e) ∧
            |trT std gs x - trT std g x| ≤ 33 * M * (Kl M * K M) * (|ip (g x) (J x) (f x)| + √(C x) + e) ∧
            ∀ G : Mat4, MLe (G - g x) δ →
              MLe (energy std gs x - b x • dyad (J' x) - (energy std g x - b x • dyad (J x) - b x • (C x • dyad (f x))))
                (K M * (|kvec std ℓ ⬝ᵥ J x| + |kvec std ℓ ⬝ᵥ f x| + e)) ∧
              |ip G (J' x) (J' x) - (ip (g x) (J x) (J x) + gtr (g x) (C x • dyad (f x)))|
                ≤ K M * (|kvec std ℓ ⬝ᵥ J x| + |kvec std ℓ ⬝ᵥ f x| + e) ∧
              |gtr G (energy std gs x) - trT std g x| ≤ K M * (|kvec std ℓ ⬝ᵥ J x| + |kvec std ℓ ⬝ᵥ f x| + e) ∧
              VLe (J' x - J x) (K M * (|ip (g x) (J x) (f x)| + √(C x) + e)) ∧
              ∀ v, VLe v 1 → |v ⬝ᵥ J' x|
                ≤ K M * (|v ⬝ᵥ J x| + |v ⬝ᵥ f x| + (|kvec std ℓ ⬝ᵥ J x| + |kvec std ℓ ⬝ᵥ f x|) + e) := by
  obtain ⟨Kf, hKf1, hKf2, hLoop⟩ := exists_loopCoeffs
  obtain ⟨Kc, hKc, hcov⟩ := cov_lower
  let A : ℝ → ℝ := fun M => Kf (16 * (max M 1) ^ 3)
  have hA1 : ∀ M, 1 ≤ A M := fun M => hKf2 _
  have hAm : Monotone A := fun M M' h => hKf1 (by have := max_le_max_right 1 h; gcongr)
  let K₁ : ℝ → ℝ := fun M => A M * (A M * (20 * (max M 1) ^ 3) + 2)
  have hK₁A : ∀ M, A M ≤ K₁ M := fun M => by
    have h1 := hA1 M
    have h2 : 0 ≤ A M * (20 * (max M 1) ^ 3) := by positivity
    calc A M = A M * 1 := (mul_one _).symm
      _ ≤ K₁ M := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hK₁ : IsConst K₁ := by
    refine ⟨fun M M' h => ?_, fun M => (hA1 M).trans (hK₁A M)⟩
    have h1 := hAm h
    have h2 := max_le_max_right (1:ℝ) h
    have h3 := hA1 M
    have h4 := hA1 M'
    have h5 : (0:ℝ) ≤ max M 1 := by positivity
    show A M * (A M * (20 * (max M 1) ^ 3) + 2) ≤ A M' * (A M' * (20 * (max M' 1) ^ 3) + 2)
    gcongr
  obtain ⟨Kp, hKp, hpt⟩ := patch_pointwise hK₁
  refine ⟨fun M => Kp M + Kc M, isConst_add hKp hKc, ?_⟩
  intro M Ω g J f b C ℓ hM hΩ hg hJ hf hb hC hlor hS hSΩ hadm hk1 hk0 hkap e he0 he1
  set k := kvec std ℓ with hkdef
  set S := tsupport C with hSdef
  obtain ⟨l, hl1, hl⟩ := exists_dual hk1
  have hKp0 : 0 < Kp M := by have := hKp.2 M; linarith
  have hKc0 : 0 < Kc M := by have := hKc.2 M; linarith
  have hka : ∀ a, |k a| ≤ 1 := (vLe_iff zero_le_one).2 hk1.le
  have hdet : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (hlor x hx).isUnit_det.ne_zero
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn ((contDiffOn_energy std hΩ hg hdet).1.continuousOn.mono hSΩ)
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hT : ∀ x ∈ S, MLe (energy std g x) (max B 0) := fun x hx =>
    (mLe_iff hB0).2 ((hB x hx).trans (le_max_left _ _))
  have hM3 : (1:ℝ) ≤ 16 * M ^ 3 := by nlinarith [one_le_pow₀ hM (n := 3)]
  obtain ⟨α, γ, c₁, hL⟩ := hLoop (16 * M ^ 3) e hM3 he0
  have hdom : ∀ x ∈ S, LoopDom (16 * M ^ 3) (lpar g J f C x) := fun x hx => (hadm x hx).loopDom hM
  have hκ0 : ∀ x, 0 ≤ |k ⬝ᵥ J x| + |k ⬝ᵥ f x| := fun x => by positivity
  have hk2 : ∀ x ∈ S, 0 < ip (g x)⁻¹ k k := fun x hx => by
    have h := hadm x hx
    have h1 : M⁻¹ ≤ -ip (g x) (J x) (J x) := by
      have h2 := h.room
      have h3 : 0 ≤ C x * ip (g x) (f x) (f x) :=
        mul_nonneg h.c_nonneg ((inv_pos.2 (by linarith : (0:ℝ) < M)).le.trans h.f_sp)
      linarith
    have h4 : Kc M * |k ⬝ᵥ J x| ≤ 1 := by
      refine le_trans ?_ (hkap x hx)
      have h5 := abs_nonneg (k ⬝ᵥ J x)
      have h6 := abs_nonneg (k ⬝ᵥ f x)
      nlinarith [mul_nonneg hKp0.le h5, mul_nonneg hKp0.le h6, mul_nonneg hKc0.le h6]
    exact (inv_pos.2 hKc0).trans_le (hcov M (g x) (J x) k hM h.lor h.g_le h.J_le h1 hk1 h4)
  obtain ⟨Y, H, H₁, hY, hH, hHs, hY1, hH1, hH2⟩ := exists_profiles hΩ hg hJ hf hb hC hS hSΩ hlor hM3 hL hdom hk2
  obtain ⟨Λ₂, δ₀, hΛ₂, hδ₀, hcur⟩ := current_osc std hΩ hS hSΩ hg hJ hlor ℓ hl hY
    (Y₁ := fun a z => √|(g z.1).det| * (loopVec α γ g J f C z.1 z.2 a - J z.1 a)) hY1 he0
  -- the gauge-fixed profiles
  let G : Fin 4 → Fin 4 → Pt 4 × ℝ → ℝ := fun a a' z => gaugeFix k (Matrix.of fun i j => H i j z) a a'
  let G₁ : Fin 4 → Fin 4 → Pt 4 × ℝ → ℝ := fun a a' z => gaugeFix k (Matrix.of fun i j => H₁ i j z) a a'
  let G₂ : Fin 4 → Fin 4 → Pt 4 × ℝ → ℝ := fun a a' z =>
    gaugeFix k (Matrix.of fun i j => ampH (g z.1) k (loopX α γ g J f b C z.1 z.2) i j) a a'
  have hGp : ∀ a a', Profile S (G a a') := gauge_profile hH k
  have hHsy : ∀ z, (Matrix.of fun i j => H i j z : Mat4).IsSymm := fun z => Matrix.IsSymm.ext fun a a' => by
    show H a' a z = H a a' z; rw [hHs]
  have hGs : ∀ a a', G a a' = G a' a := fun a a' => funext fun z => (hG k _ hk0 (hHsy z)).1.apply a' a
  have hG0 : ∀ a z, G 0 a z = 0 := fun a z => (hG k _ hk0 (hHsy z)).2.1 a
  have hG1 : ∀ a a' x θ, HasDerivAt (fun s => G a a' (x, s)) (G₁ a a' (x, θ)) θ := fun a a' x θ =>
    gauge_deriv (h := fun i j s => H i j (x, s)) (h' := fun i j s => H₁ i j (x, s)) (fun i j => hH1 i j x θ) k a a'
  have hG2 : ∀ a a' x θ, HasDerivAt (fun s => G₁ a a' (x, s)) (G₂ a a' (x, θ)) θ := fun a a' x θ =>
    gauge_deriv (h := fun i j s => H₁ i j (x, s)) (h' := fun i j s => ampH (g x) k (loopX α γ g J f b C x s) i j)
      (fun i j => hH2 i j x θ) k a a'
  set δ := min e (min δ₀ (e / (16 * (max B 0 + 1)))) with hδ
  have δ1 : δ ≤ e := min_le_left _ _
  have δ2 : δ ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have δ3 : δ ≤ e / (16 * (max B 0 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hδ0 : 0 < δ := by positivity
  obtain ⟨Λ₁, hΛ₁, hmet⟩ := metric_osc std hΩ hS hSΩ hg hlor ℓ hGp hGs hG1 hG2 (half_pos hδ0)
  refine ⟨G, G₁, G₂, max Λ₁ Λ₂, δ, hGp, hGs, hG0, hG1, hG2, hΛ₁.trans (le_max_left _ _), hδ0, δ1, ?_⟩
  intro lam hlam gs hgs
  obtain ⟨m1, m2, m3, m4⟩ := hmet lam ((le_max_left _ _).trans hlam) gs hgs
  obtain ⟨J', β, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hcur lam ((le_max_right _ _).trans hlam) gs m1 m2 m3
    (fun x hx => (m4 x hx).1.1.mono (by linarith))
  refine ⟨J', β, c1, fun x hx => ⟨c2 x hx, m3 x hx⟩, c3, c4, c5, c6, c7, fun x hx => (m4 x hx).1, fun x hx => ?_⟩
  have hxΩ := hSΩ hx
  have hN' := hadm x hx
  set θ := lam * ℓ x
  set X := loopX α γ g J f b C x θ with hX
  have hXs : (ampH (g x) k X).IsSymm := Matrix.IsSymm.ext fun a a' =>
    E1_ampH_symm (hlor x hxΩ).symm k (E1_loopX_symm θ) a' a
  obtain ⟨-, -, gsym, gle⟩ := hG k (ampH (g x) k X) hk0 hXs
  have hE : MLe (energy std gs x - (energy std g x + einOfRic (g x) (ricSymbol (g x) k (ampH (g x) k X)))) (δ / 2) := by
    have h1 := (m4 x hxΩ).2.2
    have h2 : (Matrix.of fun a a' => G₂ a a' (x, lam * ℓ x) : Mat4) = gaugeFix k (ampH (g x) k X) := rfl
    rw [h2, gsym (g x) (hlor x hxΩ).symm] at h1
    exact h1
  have hcon : ∀ F : LPar × ℝ → ℝ, ContDiffOn ℝ ∞ F (LoopOpen ×ˢ Set.univ) →
      Continuous fun s => F (lpar g J f C x, s) := fun F hF =>
    hF.continuousOn.comp_continuous (by fun_prop) fun s => ⟨(hdom x hx).mem_open hM3, Set.mem_univ _⟩
  have hα := hcon α hL.smooth.1
  have hγ := hcon γ hL.smooth.2
  have hmax : max M 1 = M := max_eq_left hM
  set ψ := |ip (g x) (J x) (f x)| + √(C x) with hψ
  have hψ0 : 0 ≤ ψ := by positivity
  have hsize : ∀ s, |α (lpar g J f C x, s) - 1| ≤ A M * ψ ∧ |γ (lpar g J f C x, s)| ≤ A M * ψ := fun s => by
    have := hL.size (16 * M ^ 3) (lpar g J f C x) hM3 (hdom x hx) (hdom x hx) s
    simpa only [A, hmax, lpar] using this
  have hψN : ψ ≤ 20 * M ^ 3 := E3_psi_le hN' hM
  have hA0 : 0 ≤ A M := by have := hA1 M; linarith
  have hK₁N : A M * ψ * (A M * ψ + 2) ≤ K₁ M * ψ := by
    have h1 : A M * ψ ≤ A M * (20 * M ^ 3) := mul_le_mul_of_nonneg_left hψN hA0
    calc A M * ψ * (A M * ψ + 2) ≤ A M * ψ * (A M * (20 * M ^ 3) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA0 hψ0)
      _ = K₁ M * ψ := by simp only [K₁, hmax]; ring
  have hAK : A M * ψ ≤ K₁ M * ψ := mul_le_mul_of_nonneg_right (hK₁A M) hψ0
  obtain ⟨q1, q2, q3⟩ := moments_le hα hγ (fun s => (hsize s).1) (fun s => (hsize s).2)
  obtain ⟨r1, r2, r3⟩ := hL.moments _ (hdom x hx)
  have hκN : Kp M * (|k ⬝ᵥ J x| + |k ⬝ᵥ f x|) ≤ 1 := by
    refine le_trans ?_ (hkap x hx)
    exact mul_le_mul_of_nonneg_right (by linarith) (hκ0 x)
  have hsec := loopSec_eq (g := g) (J := J) (f := f) (C := C) (x := x) hα hγ
  have hnorm : ip (g x) (α (lpar g J f C x, θ) • J x + γ (lpar g J f C x, θ) • f x)
      (α (lpar g J f C x, θ) • J x + γ (lpar g J f C x, θ) • f x) = gtr (g x) (loopSec α γ g J f C x) := by
    have h1 := hL.norm _ (hdom x hx) θ
    have h2 := ip_comm (hlor x hxΩ).symm (f x) (J x)
    have h3 : gtr (g x) (Matrix.of fun a b' => J x a * f x b' + f x a * J x b') = 2 * ip (g x) (J x) (f x) := by
      have h4 : (Matrix.of fun a b' => J x a * f x b' + f x a * J x b')
          = dyad (J x + f x) - dyad (J x) - dyad (f x) := by ext a b'; simp; ring
      rw [h4, gtr_sub, gtr_sub, gtr_dyad, gtr_dyad, gtr_dyad]
      simp only [ip_add_left, ip_add_right, h2]; ring
    rw [hsec, gtr_add, gtr_add, gtr_smul, gtr_smul, gtr_smul, gtr_dyad, gtr_dyad, h3]
    simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, h2]
    simp only [lpar] at h1 ⊢
    linear_combination h1
  have hgT : ∀ D : Mat4, MLe (D - g x) δ → |gtr (D - g x) (energy std g x)| ≤ e := fun D hD => by
    refine (hD.gtr (hT x hx)).trans ?_
    have h1 : δ * (16 * (max B 0 + 1)) ≤ e := (le_div_iff₀ (by positivity)).1 δ3
    nlinarith [mul_nonneg hδ0.le hB0]
  have hJ'x : VLe (J' x - (loopVec α γ g J f C x θ - (k ⬝ᵥ (loopVec α γ g J f C x θ - J x)) • l)) e := fun a => by
    have h1 := c8 x hxΩ a
    have h2 : √|(g x).det| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 (hdet x hxΩ))).ne'
    have h3 : ∑ c, k c * (√|(g x).det| * (loopVec α γ g J f C x θ c - J x c))
        = √|(g x).det| * (k ⬝ᵥ (loopVec α γ g J f C x θ - J x)) := by
      simp only [dotProduct, Finset.mul_sum, Pi.sub_apply]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [h3] at h1
    convert h1 using 2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have main := fun (D : Mat4) (hD : MLe (D - g x) δ) =>
    hpt M (g x) (J x) (f x) (b x) (C x) k l (energy std g x) D (energy std gs x) (J' x)
      (α (lpar g J f C x, θ)) (γ (lpar g J f C x, θ)) _ _ _ e hM hN' hk1 hl1 hκN he0.le he1
      ((hsize θ).1.trans hAK) ((hsize θ).2.trans hAK) (q1.trans hK₁N) (q2.trans hK₁N) (q3.trans hK₁N) r1 r2 r3
      (by rw [← hsec]; exact hnorm) (hD.mono δ1) (hgT D hD) hJ'x
      (by rw [← hsec]; exact hE.mono (by linarith))
  have hup : ∀ y, 0 ≤ y → Kp M * y ≤ (Kp M + Kc M) * y := fun y hy => mul_le_mul_of_nonneg_right (by linarith) hy
  have hgsC : MLe (gs x - g x) δ := (m4 x hxΩ).1.1.mono (by linarith)
  have hamp : MLe (ampH (g x) k X) ((Kp M + Kc M) * ψ) := by
    have h1 := (main (gs x) hgsC).2.2.2.2.1
    rw [← hsec] at h1
    exact h1.mono (hup ψ hψ0)
  refine ⟨fun c d a a' => ?_, ?_, fun D hD => ?_⟩
  · -- the second derivatives of `g_s`
    have h1 := (m4 x hxΩ).2.1 c d a a'
    have h2 : |k c * k d * G₂ a a' (x, θ)| ≤ 4 * ((Kp M + Kc M) * ψ) / k 0 ^ 2 := by
      have h3 := D1_mul (D1_mul (hka c) (hka d)) (gle _ hamp hk1.le a a')
      rw [one_mul, one_mul] at h3; exact h3
    simp only [j2] at h1
    calc |pd std c (pd std d fun y => gs y a a') x - pd std c (pd std d fun y => g y a a') x|
        = |(pd std c (pd std d fun y => gs y a a') x - (pd std c (pd std d fun y => g y a a') x
            + k c * k d * G₂ a a' (x, θ))) + k c * k d * G₂ a a' (x, θ)| := by ring_nf
      _ ≤ δ / 2 + 4 * ((Kp M + Kc M) * ψ) / k 0 ^ 2 := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ _ := by linarith
  · -- the change of the trace, in terms of the size of the step
    have h1 := symbol_le hM (hlor x hxΩ).symm hN'.g_le hN'.inv_le hk1.le hXs hamp
    have h2 : MLe (energy std gs x - energy std g x) (e + Kl M * ((Kp M + Kc M) * ψ)) := fun a a' => by
      have h3 := (abs_add_le _ _).trans (add_le_add (hE a a') (h1 a a'))
      have h4 : (energy std gs x - (energy std g x + einOfRic (g x) (ricSymbol (g x) k (ampH (g x) k X)))) a a'
          + einOfRic (g x) (ricSymbol (g x) k (ampH (g x) k X)) a a' = (energy std gs x - energy std g x) a a' := by
        simp only [Matrix.sub_apply, Matrix.add_apply]; ring
      rw [h4] at h3; exact h3.trans (by linarith)
    have h5 : MLe (gs x) (2 * M) := fun a a' => by
      have h6 := (abs_add_le _ _).trans (add_le_add (hgsC a a') (hN'.g_le a a'))
      have h7 : (gs x - g x) a a' + g x a a' = gs x a a' := by simp only [Matrix.sub_apply]; ring
      rw [h7] at h6; exact h6.trans (by linarith)
    have h8 : trT std gs x - trT std g x = gtr (gs x - g x) (energy std g x)
        + gtr (gs x) (energy std gs x - energy std g x) := by
      unfold trT; rw [gtr_sub, E3_gtr_sub_left]; ring
    rw [h8]
    refine (abs_add_le _ _).trans ((add_le_add (hgT _ hgsC) (h5.gtr h2)).trans ?_)
    have h9 : 1 ≤ Kl M * (Kp M + Kc M) := one_le_mul_of_one_le_of_one_le (Kl_const.2 M) (by have := hKp.2 M; linarith)
    have h10 : 1 ≤ M * (Kl M * (Kp M + Kc M)) := one_le_mul_of_one_le_of_one_le hM h9
    have h11 : M * e ≤ M * (Kl M * (Kp M + Kc M)) * e := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left he0.le h9) (by linarith)
    have h12 : e ≤ M * (Kl M * (Kp M + Kc M)) * e := le_mul_of_one_le_left he0.le h10
    have h13 : 0 ≤ M * (Kl M * (Kp M + Kc M)) * ψ := by positivity
    have e1 : 16 * (2 * M * (e + Kl M * ((Kp M + Kc M) * ψ)))
        = 32 * (M * e) + 32 * (M * (Kl M * (Kp M + Kc M)) * ψ) := by ring
    have e2 : 33 * M * (Kl M * (Kp M + Kc M)) * (ψ + e) = 33 * (M * (Kl M * (Kp M + Kc M)) * ψ)
        + 33 * (M * (Kl M * (Kp M + Kc M)) * e) := by ring
    rw [e1, e2]; linarith
  · obtain ⟨p1, p2, p3, p4, -, p6⟩ := main D hD
    have hκe : 0 ≤ |k ⬝ᵥ J x| + |k ⬝ᵥ f x| + e := add_nonneg (hκ0 x) he0.le
    exact ⟨p1.mono (hup _ hκe), p2.trans (hup _ hκe), p3.trans (hup _ hκe), p4.mono (hup _ (by positivity)),
      fun v hv => (p6 v hv).trans (hup _ (by positivity))⟩

/-! ## 3. The exact patch step -/

/-- **P3b. The exact patch step.** The step of `patch_step` with gauge-fixed profiles, corrected along the null lines so
that the trace does not change at all. -/
theorem patchExact (h1 : NullGeometry) (h2 : OscOde) : PatchExact := by
  obtain ⟨Kp, hKp, hosc⟩ := osc_patch h1.gauge
  obtain ⟨K₂, hK₂d⟩ : ∃ K₂ : ℝ → ℝ, K₂ = fun M => 33 * max M 1 ^ 1 * (Kl M * Kp M) := ⟨_, rfl⟩
  have hK₂ : IsConst K₂ := by rw [hK₂d]; exact isConst_mul (E3a_const 1 (by norm_num)) (isConst_mul Kl_const hKp)
  refine ⟨fun M => 36 * max M 1 ^ 1 * (Kl M * K₂ M),
    isConst_mul (E3a_const 1 (by norm_num)) (isConst_mul Kl_const hK₂), ?_⟩
  intro M b Ω g J f β C ℓ hM hΩ hF hg hJ hf hβ hC hlor hS hSΩ hSb hadm hk1 hk0 hkap e he
  set k := kvec std ℓ with hkdef
  set S := tsupport C with hSdef
  -- the constants
  have hKl1 := Kl_const.2 M
  have hKp1 := hKp.2 M
  have hK₂1 := hK₂.2 M
  have hK₂M : K₂ M = 33 * M * (Kl M * Kp M) := by rw [hK₂d]; simp only [max_eq_left hM, pow_one]
  obtain ⟨E, hE⟩ : ∃ E, E = Kl M * K₂ M := ⟨_, rfl⟩
  have hK₂E : K₂ M ≤ E := by rw [hE]; exact le_mul_of_one_le_left (by linarith) hKl1
  have hKpK₂ : Kp M ≤ K₂ M := by
    rw [hK₂M]
    have h3 : Kp M ≤ Kl M * Kp M := le_mul_of_one_le_left (by linarith) hKl1
    have h4 : Kl M * Kp M ≤ M * (Kl M * Kp M) := le_mul_of_one_le_left (by positivity) hM
    have h5 : 0 ≤ Kl M * Kp M := by positivity
    nlinarith
  have hE1 : 1 ≤ E := hK₂1.trans hK₂E
  obtain ⟨K, hK⟩ : ∃ K, K = 36 * max M 1 ^ 1 * (Kl M * K₂ M) := ⟨_, rfl⟩
  have hKE : 36 * E ≤ K := by
    rw [hK, hE, max_eq_left hM, pow_one]
    have h5 : 0 ≤ Kl M * K₂ M := by positivity
    nlinarith
  simp only [← hK] at hkap ⊢
  have hka : ∀ a, |k a| ≤ 1 := (vLe_iff zero_le_one).2 hk1.le
  obtain ⟨q, hq⟩ : ∃ q, q = k 0 ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := by rw [hq, ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hka 0)
  simp only [← hq]
  -- bounds of the metric on the tube
  have hL : IsCompact (tube S b) := tube_compact hS b
  have hLΩ : tube S b ⊆ Ω := tube_subset hF hSΩ
  have hlor1 : ∀ x ∈ Ω, IsLorentzian (g x) := fun x hx => (hlor x hx).1
  obtain ⟨N, hN1, hN⟩ : ∃ N, 1 ≤ N ∧ ∀ x ∈ tube S b, MLe (g x) N ∧ MLe (g x)⁻¹ N := by
    obtain ⟨N₁, n1, hN₁⟩ := exists_bound hL ((hg.continuousOn.mono hLΩ).norm)
    obtain ⟨N₂, n2, hN₂⟩ := exists_bound hL
      (((contDiffOn_inv hg fun x hx => (hlor1 x hx).isUnit_det.ne_zero).continuousOn.mono hLΩ).norm)
    refine ⟨N₁ + N₂, by linarith, fun x hx => ⟨?_, ?_⟩⟩
    · exact (mLe_iff (by linarith)).2 ((le_abs_self _).trans ((hN₁ x hx).trans (by linarith)))
    · exact (mLe_iff (by linarith)).2 ((le_abs_self _).trans ((hN₂ x hx).trans (by linarith)))
  have hKlN := Kl_const.2 N
  -- the accuracies
  obtain ⟨e₁, he₁0, he₁1, he₁2⟩ : ∃ e₁, 0 < e₁ ∧ e₁ ≤ 1 ∧ 144 * (E * e₁ / q) ≤ e := by
    refine ⟨min 1 (e * q / (144 * E)), by positivity, min_le_left _ _, ?_⟩
    have h3 : min 1 (e * q / (144 * E)) ≤ e * q / (144 * E) := min_le_right _ _
    calc 144 * (E * min 1 (e * q / (144 * E)) / q) ≤ 144 * (E * (e * q / (144 * E)) / q) := by gcongr
      _ = e := by field_simp
  have hEe : E * e₁ ≤ E * e₁ / q := le_div_self (by positivity) hq0 hq1
  have he₁e : e₁ ≤ E * e₁ := le_mul_of_one_le_left he₁0.le hE1
  have hkap' : ∀ x ∈ S, Kp M * (|k ⬝ᵥ J x| + |k ⬝ᵥ f x|) ≤ 1 := fun x hx =>
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans (hkap x hx)
  obtain ⟨H, H₁, H₂, Λ₁, δ, hHp, hHs, hH0, hH1, hH2, hΛ₁, hδ0, hδe, hstep⟩ :=
    hosc M Ω g J f β C ℓ hM hΩ hg hJ hf hβ hC hlor1 hS hSΩ hadm hk1 hk0 hkap' e₁ he₁0 he₁1
  obtain ⟨η, hη0, hη1, hη2, hη3⟩ : ∃ η, 0 < η ∧ η ≤ δ / 2 ∧ η + Kl M * η ≤ e / 4 ∧ η + Kl N * η ≤ e / 4 := by
    refine ⟨min (δ / 2) (e / (4 * (1 + Kl M + Kl N))), by positivity, min_le_left _ _, ?_, ?_⟩ <;>
    · have h3 : min (δ / 2) (e / (4 * (1 + Kl M + Kl N))) ≤ e / (4 * (1 + Kl M + Kl N)) := min_le_right _ _
      have h4 : 0 < min (δ / 2) (e / (4 * (1 + Kl M + Kl N))) := by positivity
      have h5 := (le_div_iff₀ (by positivity)).1 h3
      nlinarith [mul_nonneg h4.le (by linarith : 0 ≤ Kl M), mul_nonneg h4.le (by linarith : 0 ≤ Kl N)]
  obtain ⟨Λ₂, hΛ₂, hex⟩ := exact_metric h1 h2 hΩ hF hS hSΩ hg hlor ℓ hk1 hk0 hHp hHs hH0 hH1 hH2 hη0
  obtain ⟨gs, hgs⟩ : ∃ gs : Pt 4 → Mat4, gs = fun x => g x + Matrix.of fun a a' =>
    ((max Λ₁ Λ₂) ^ 2)⁻¹ * H a a' (x, max Λ₁ Λ₂ * ℓ x) := ⟨_, rfl⟩
  obtain ⟨J', B, j1', j2', j3, j4, j5, j6, j7, j8, j9⟩ := hstep _ (le_max_left _ _) gs hgs
  obtain ⟨g', g1, g2, g3, g4⟩ := hex _ (le_max_right _ _) gs hgs
  simp only [← hkdef, ← hq] at g4 j9
  have hηe : η ≤ e / 4 := by nlinarith [mul_nonneg (by linarith : 0 ≤ Kl M) hη0.le]
  have hC1 : ∀ x ∈ Ω, x 0 < b → C1Le std g g' x δ := fun x hx hb => by
    obtain ⟨-, c1, -, -⟩ := g4 x hx hb
    have c2 := j8 x hx
    refine ⟨fun a a' => ?_, fun d a a' => ?_⟩
    · have h3 := (abs_add_le _ _).trans (add_le_add (c1.1 a a') (c2.1 a a'))
      have h4 : (g' x - gs x) a a' + (gs x - g x) a a' = (g' x - g x) a a' := by
        simp only [Matrix.sub_apply]; ring
      rw [h4] at h3; exact h3.trans (by linarith)
    · refine (abs_sub_le _ (pd std d (fun y => gs y a a') x) _).trans ?_
      linarith [c1.2 d a a', c2.2 d a a']
  have hδe' : δ ≤ e := by linarith
  refine ⟨g', J', ⟨g1, j1', fun x hx => ⟨(g2 x hx).1, (g2 x hx).2.1⟩, fun x hx => (j2' x hx).1,
    fun x hx hb hxL => (g3 x hx hb hxL).1, fun x hx hb => (g4 x hx hb).1, fun x hx hb =>
      ⟨(hC1 x hx hb).1.mono hδe', fun d a a' => ((hC1 x hx hb).2 d a a').trans hδe'⟩, fun x hx hb hxS => ?_,
    B, j3, j4, j5, fun x => (j6 x).mono (by linarith), fun x hx a => ?_⟩, fun x hx => ?_⟩
  · -- outside the patch
    obtain ⟨-, -, d2, d3⟩ := g4 x hx hb
    have hev : gs =ᶠ[nhds x] g := by
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hxS] with y hy
      exact (j2' y hy).2
    have e1 : ∀ a a', (fun y => gs y a a') =ᶠ[nhds x] fun y => g y a a' := fun a a' => hev.mono fun y hy => by
      simp only [hy]
    obtain ⟨t1, t2⟩ := energy_congr std hev
    have hz : 32 * |trT std gs x - trT std g x| / q = 0 := by rw [t2, sub_self, abs_zero, mul_zero, zero_div]
    rw [hz, add_zero] at d2 d3
    refine ⟨fun c d a a' => ?_, ?_⟩
    · have h3 := d2 c d a a'
      rw [pd_congr std ((e1 a a').eventuallyEq_nhds.mono fun y hy => pd_congr std hy)] at h3
      exact h3.trans (by linarith)
    · by_cases hxL : x ∈ tube S b
      · have h3 := d3 N hN1 (hN x hxL).1 (hN x hxL).2
        rw [t1] at h3
        exact h3.mono (by linarith)
      · rw [(g3 x hx hb hxL).2, sub_self]
        intro a a'; simpa using he.le
  · -- the current: the determinant does not change
    rw [← j7 x hx a]
    unfold dens
    rw [(g2 x hx).2.2]
  · -- a point of the patch
    have hxΩ := hSΩ hx
    have hb := hSb x hx
    have hAd := hadm x hx
    obtain ⟨tr, c1, d2, d3⟩ := g4 x hxΩ hb
    obtain ⟨s1, s2, s3⟩ := j9 x hx
    obtain ⟨p1, p2, -, p4, p5⟩ := s3 (g' x) (hC1 x hxΩ hb).1
    obtain ⟨-, -, p3, -, -⟩ := s3 (gs x) ((j8 x hxΩ).1.mono (by linarith))
    have d4 := d3 M hM hAd.g_le hAd.inv_le
    set κ := |k ⬝ᵥ J x| + |k ⬝ᵥ f x| with hκ
    set ψ := |ip (g x) (J x) (f x)| + √(C x) with hψ
    have hκ0 : 0 ≤ κ := by positivity
    have hψ0 : 0 ≤ ψ := by positivity
    have p3' : |trT std gs x - trT std g x| ≤ K₂ M * (κ + e₁) :=
      p3.trans (mul_le_mul_of_nonneg_right hKpK₂ (by linarith))
    have s2' : |trT std gs x - trT std g x| ≤ K₂ M * (ψ + e₁) := by rw [hK₂M]; exact s2
    set D := |trT std gs x - trT std g x| with hD
    -- the comparison of all errors with `E (y + e₁)/q`
    have a1 : ∀ y, 0 ≤ y → 36 * (E * (y + e₁) / q) ≤ K * y / q + e / 4 := fun y hy => by
      have h3 : 36 * (E * (y + e₁) / q) = 36 * E * y / q + 36 * (E * e₁ / q) := by ring
      have h4 : 36 * E * y / q ≤ K * y / q := by gcongr
      rw [h3]; linarith
    have a2 : ∀ y, 0 ≤ y → Kp M * (y + e₁) ≤ E * (y + e₁) / q := fun y hy => by
      have h3 : Kp M * (y + e₁) ≤ E * (y + e₁) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      exact h3.trans (le_div_self (by positivity) hq0 hq1)
    have a3 : ∀ y, 0 ≤ y → D ≤ K₂ M * (y + e₁) → 32 * D / q ≤ 32 * (E * (y + e₁) / q) := fun y hy h => by
      have h3 : D ≤ E * (y + e₁) := h.trans (mul_le_mul_of_nonneg_right hK₂E (by linarith))
      rw [← mul_div_assoc]; gcongr
    have a4 : Kl M * (32 * D / q) ≤ 32 * (E * (κ + e₁) / q) := by
      have h3 : Kl M * D ≤ E * (κ + e₁) := by
        rw [hE, mul_assoc]; exact mul_le_mul_of_nonneg_left p3' (by linarith)
      calc Kl M * (32 * D / q) = 32 * (Kl M * D) / q := by ring
        _ ≤ 32 * (E * (κ + e₁)) / q := by gcongr
        _ = _ := by ring
    have a5 : ∀ y, 0 ≤ y → 0 ≤ E * (y + e₁) / q := fun y hy => by positivity
    have hKκ : 0 ≤ K * κ / q := by have : 0 ≤ K := by linarith
                                   positivity
    refine ⟨⟨fun a a' => ?_, ?_, ?_⟩, ⟨?_, fun c d a a' => ?_⟩, fun v hv => ?_⟩
    · have h3 := (abs_add_le _ _).trans (add_le_add (d4 a a') (p1 a a'))
      have h4 : (energy std g' x - energy std gs x) a a' + (energy std gs x - β x • dyad (J' x)
          - (energy std g x - β x • dyad (J x) - β x • (C x • dyad (f x)))) a a'
          = (energy std g' x - β x • dyad (J' x)
            - (energy std g x - β x • dyad (J x) - β x • (C x • dyad (f x)))) a a' := by
        simp only [Matrix.sub_apply]; ring
      rw [h4] at h3
      refine h3.trans ?_
      rw [mul_add]
      linarith [a1 κ hκ0, a2 κ hκ0, a5 κ hκ0]
    · refine p2.trans ?_
      linarith [a1 κ hκ0, a2 κ hκ0, a5 κ hκ0]
    · rw [tr, sub_self, abs_zero]; linarith
    · refine p4.mono ?_
      linarith [a1 ψ hψ0, a2 ψ hψ0, a5 ψ hψ0]
    · refine (abs_sub_le _ (pd std c (pd std d fun y => gs y a a') x) _).trans ?_
      have h3 := s1 c d a a'
      have h4 := d2 c d a a'
      have h5 : 4 * (Kp M * ψ) / q ≤ 4 * (E * (ψ + e₁) / q) := by
        have h6 : Kp M * ψ ≤ E * (ψ + e₁) := mul_le_mul (by linarith) (by linarith) hψ0 (by linarith)
        rw [← mul_div_assoc]; gcongr
      linarith [a1 ψ hψ0, a3 ψ hψ0 s2']
    · refine (p5 v hv).trans ?_
      have h3 : Kp M * (|v ⬝ᵥ J x| + |v ⬝ᵥ f x| + κ + e₁)
          = Kp M * (|v ⬝ᵥ J x| + |v ⬝ᵥ f x| + |k ⬝ᵥ J x| + |k ⬝ᵥ f x|) + Kp M * e₁ := by rw [hκ]; ring
      have h4 : Kp M * (|v ⬝ᵥ J x| + |v ⬝ᵥ f x| + |k ⬝ᵥ J x| + |k ⬝ᵥ f x|)
          ≤ K * (|v ⬝ᵥ J x| + |v ⬝ᵥ f x| + |k ⬝ᵥ J x| + |k ⬝ᵥ f x|) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h5 : Kp M * e₁ ≤ E * e₁ := mul_le_mul_of_nonneg_right (by linarith) he₁0.le
      rw [h3]; linarith

end Exact
end Flexibility
