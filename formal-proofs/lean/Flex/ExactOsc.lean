import Flex.ExactOde

/-!
# Package 2b: the oscillating source (`OscOde`)

`∂_0² F = ρ(x,ℓ/s,s) F + σ(x,ℓ/s,s)`. If the mean of `σ(x,·,0)` vanishes, then `σ(x,ℓ/s,s) = ∂_0 P + r` with
`P, r → 0` (`Osc.split`), and Gronwall's lemma on each line of `∂_0`, for the pair `(F, ∂_0F - P)`, gives `F, ∂_0F → 0`.
The derivatives in the directions `D` with `ℓ(D) = 0` do not see the fast phase, so `D F` and `D D' F` solve equations of
the same kind.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Exact

/-! ## 1. Gronwall on a line -/

/-- The constant of the estimate on a line of length `L`. -/
def oC (R L : ℝ) : ℝ := Real.exp ((R + 1) * L) / (R + 1) + 1

lemma oC_one_le {R : ℝ} (hR : 0 ≤ R) (L : ℝ) : 1 ≤ oC R L := by
  have : 0 ≤ Real.exp ((R + 1) * L) / (R + 1) := by positivity
  unfold oC; linarith

/-- `f'' = ρ f + P' + r` with zero data at `t = 0` and `|P|, |r| ≤ ε`: then `|f|, |f'| ≤ C ε`. -/
theorem line_gronwall {f f1 P P1 ρ r : ℝ → ℝ} {L R ε : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t ∈ Set.Icc 0 L, HasDerivAt f1 (ρ t * f t + P1 t + r t) t)
    (hP : ∀ t, HasDerivAt P (P1 t) t) (h0 : f 0 = 0) (h1 : f1 0 = 0) (h2 : P 0 = 0)
    (hρ : ∀ t ∈ Set.Icc 0 L, |ρ t| ≤ R) (hPb : ∀ t ∈ Set.Icc 0 L, |P t| ≤ ε)
    (hr : ∀ t ∈ Set.Icc 0 L, |r t| ≤ ε) : |f L| ≤ oC R L * ε ∧ |f1 L| ≤ oC R L * ε := by
  have hK : 0 < R + 1 := by linarith
  have hg : ∀ t ∈ Set.Icc 0 L, HasDerivAt (fun t => (f t, f1 t - P t)) (f1 t, ρ t * f t + r t) t := fun t ht => by
    refine ((hf t).prodMk ((hf1 t ht).sub (hP t))).congr_deriv ?_
    ext
    · rfl
    · show ρ t * f t + P1 t + r t - P1 t = ρ t * f t + r t
      ring
  have hLL : L ∈ Set.Icc 0 L := ⟨hL, le_rfl⟩
  have h3 := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => (f t, f1 t - P t))
    (f' := fun t => (f1 t, ρ t * f t + r t)) (δ := 0) (K := R + 1) (ε := ε) (a := 0) (b := L)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [h0, h1, h2]) (fun t ht => by
      have ht' : t ∈ Set.Icc 0 L := ⟨ht.1, ht.2.le⟩
      have a1 : |f t| ≤ ‖(f t, f1 t - P t)‖ := norm_fst_le (f t, f1 t - P t)
      have a2 : |f1 t - P t| ≤ ‖(f t, f1 t - P t)‖ := norm_snd_le (f t, f1 t - P t)
      generalize ‖(f t, f1 t - P t)‖ = N at *
      have hN : 0 ≤ N := (abs_nonneg _).trans a1
      have hRN : 0 ≤ R * N := mul_nonneg hR hN
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · show |f1 t| ≤ _
        have a3 : |f1 t| ≤ |f1 t - P t| + |P t| := by simpa using abs_add_le (f1 t - P t) (P t)
        linarith [hPb t ht']
      · show |ρ t * f t + r t| ≤ _
        have a3 : |ρ t * f t| ≤ R * N := by
          rw [abs_mul]; exact mul_le_mul (hρ t ht') a1 (abs_nonneg _) hR
        linarith [abs_add_le (ρ t * f t) (r t), hr t ht']) L hLL
  rw [gronwallBound_of_K_ne_0 hK.ne'] at h3
  have h4 : ‖(f L, f1 L - P L)‖ ≤ Real.exp ((R + 1) * L) / (R + 1) * ε := by
    refine h3.trans ?_
    simp only [zero_mul, zero_add, sub_zero]
    have : 0 ≤ ε / (R + 1) := by positivity
    calc ε / (R + 1) * (Real.exp ((R + 1) * L) - 1) ≤ ε / (R + 1) * Real.exp ((R + 1) * L) :=
          mul_le_mul_of_nonneg_left (by linarith) this
      _ = _ := by ring
  have a1 : |f L| ≤ ‖(f L, f1 L - P L)‖ := norm_fst_le (f L, f1 L - P L)
  have a2 : |f1 L - P L| ≤ ‖(f L, f1 L - P L)‖ := norm_snd_le (f L, f1 L - P L)
  have a3 : |f1 L| ≤ |f1 L - P L| + |P L| := by simpa using abs_add_le (f1 L - P L) (P L)
  have a4 := hPb L hLL
  unfold oC
  constructor <;> rw [add_mul, one_mul] <;> linarith

/-! ## 2. Derivatives in a fixed direction -/

/-- `∂_d φ`. -/
def dd (d : Pt 4) (φ : Pt 4 → ℝ) (x : Pt 4) : ℝ := fderiv ℝ φ x d

lemma pd_eq_dd (a : Fin 4) (φ : Pt 4 → ℝ) : pd std a φ = dd (std a) φ := rfl

/-- Second derivatives commute. -/
lemma fd_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (u v x : E) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) x u = fderiv ℝ (fun y => fderiv ℝ φ y u) x v := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
  have h2 : ∀ u v, fderiv ℝ (fun y => fderiv ℝ φ y v) x u = fderiv ℝ (fderiv ℝ φ) x u v := fun u v => by
    have h3 : HasFDerivAt (fun y => fderiv ℝ φ y v) ((fderiv ℝ (fderiv ℝ φ) x).flip v) x := by
      simpa using h1.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    rw [h3.fderiv]; rfl
  rw [h2, h2]
  exact ((hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)) u v

lemma dd_comm {φ : Pt 4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (u v : Pt 4) : dd u (dd v φ) = dd v (dd u φ) :=
  funext fun x => fd_comm hφ u v x

lemma dd_smooth {φ : Pt 4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (d : Pt 4) : ContDiff ℝ ∞ (dd d φ) :=
  (hφ.fderiv_right (m := ∞) (by exact le_rfl)).clm_apply contDiff_const

lemma dd_add {φ ψ : Pt 4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (d : Pt 4) :
    dd d (fun y => φ y + ψ y) = fun y => dd d φ y + dd d ψ y := funext fun x => by
  unfold dd
  rw [fderiv_fun_add (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]; rfl

lemma dd_mul {φ ψ : Pt 4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (d : Pt 4) :
    dd d (fun y => φ y * ψ y) = fun y => dd d φ y * ψ y + φ y * dd d ψ y := funext fun x => by
  unfold dd
  rw [fderiv_fun_mul (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring

lemma dd_const_mul {φ : Pt 4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (d : Pt 4) :
    dd d (fun y => c * φ y) = fun y => c * dd d φ y := funext fun x => by
  unfold dd
  rw [fderiv_const_mul (hφ.differentiable (by simp) x)]; rfl

/-- A function that vanishes in the past has derivative zero there. -/
lemma dd_past {φ : Pt 4 → ℝ} {B : ℝ} (h : ∀ y, y 0 < -B → φ y = 0) (d : Pt 4) :
    ∀ y, y 0 < -B → dd d φ y = 0 := fun y hy => by
  have h1 : φ =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_level (-B)).mem_nhds hy] with z hz using h z hz
  unfold dd; rw [h1.fderiv_eq]; simp

/-- **Gronwall along the flow of `∂_0`.** -/
theorem flow_gronwall {V P ρ r : Pt 4 → ℝ} {b B L R ε : ℝ} (hL : 0 ≤ L) (hLb : b + B ≤ L) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hV : ContDiff ℝ ∞ V) (hP : ContDiff ℝ ∞ P) (hV0 : ∀ y, y 0 < -B → V y = 0) (hP0 : ∀ y, y 0 < -B → P y = 0)
    (hE : ∀ y, y 0 < b → dd (std 0) (dd (std 0) V) y = ρ y * V y + dd (std 0) P y + r y)
    (hρ : ∀ y, y 0 < b → |ρ y| ≤ R) (hPb : ∀ y, |P y| ≤ ε) (hr : ∀ y, y 0 < b → |r y| ≤ ε) {x : Pt 4}
    (hx : x 0 < b) : |V x| ≤ oC R L * ε ∧ |dd (std 0) V x| ≤ oC R L * ε := by
  have hl : ∀ φ : Pt 4 → ℝ, ContDiff ℝ ∞ φ → ∀ t : ℝ,
      HasDerivAt (fun t : ℝ => φ (x + (t - L) • std 0)) (dd (std 0) φ (x + (t - L) • std 0)) t := fun φ hφ t => by
    have h1 : HasDerivAt (fun t : ℝ => x + (t - L) • (std 0 : Pt 4)) (std 0 : Pt 4) t := by
      simpa using (((hasDerivAt_id t).sub_const L).smul_const (std 0 : Pt 4)).const_add x
    exact ((hφ.differentiable (by simp) (x + (t - L) • std 0)).hasFDerivAt).comp_hasDerivAt t h1
  have hb : ∀ t ∈ Set.Icc 0 L, (x + (t - L) • std 0) 0 < b := fun t ht => by
    rw [flow_zero]; linarith [ht.2]
  have h0 : (x + ((0:ℝ) - L) • std 0) 0 < -B := by rw [flow_zero]; linarith
  have h := line_gronwall (f := fun t => V (x + (t - L) • std 0)) (f1 := fun t => dd (std 0) V (x + (t - L) • std 0))
    (P := fun t => P (x + (t - L) • std 0)) (P1 := fun t => dd (std 0) P (x + (t - L) • std 0))
    (ρ := fun t => ρ (x + (t - L) • std 0)) (r := fun t => r (x + (t - L) • std 0)) hL hR hε (hl V hV)
    (fun t ht => (hl _ (dd_smooth hV _) t).congr_deriv (hE _ (hb t ht))) (hl P hP) (hV0 _ h0)
    (dd_past hV0 _ _ h0) (hP0 _ h0) (fun t ht => hρ _ (hb t ht)) (fun t _ => hPb _) (fun t ht => hr _ (hb t ht))
  simpa using h

/-! ## 3. Functions of `(x, θ, s)` -/

/-- Smooth for `|s| < s₀`, periodic in `θ`, zero for `x ∉ K`. -/
structure Slow (K : Set (Pt 4)) (s₀ : ℝ) (Φ : (Pt 4 × ℝ) × ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ Φ ((Set.univ ×ˢ Set.univ) ×ˢ Set.Ioo (-s₀) s₀)
  per : ∀ x θ s, Φ ((x, θ + 1), s) = Φ ((x, θ), s)
  off : ∀ x, x ∉ K → ∀ θ s, Φ ((x, θ), s) = 0

/-- The derivative in `x` only. -/
def sl (d : Pt 4) (Φ : (Pt 4 × ℝ) × ℝ → ℝ) (z : (Pt 4 × ℝ) × ℝ) : ℝ := fderiv ℝ Φ z ((d, 0), 0)

/-- `x ↦ Φ(x, ℓ(x)/s, s)`. -/
def atS (ℓ : Pt 4 →L[ℝ] ℝ) (Φ : (Pt 4 × ℝ) × ℝ → ℝ) (s : ℝ) (y : Pt 4) : ℝ := Φ ((y, s⁻¹ * ℓ y), s)

section slow
variable {K : Set (Pt 4)} {s₀ : ℝ} {Φ : (Pt 4 × ℝ) × ℝ → ℝ} {ℓ : Pt 4 →L[ℝ] ℝ}

lemma isOpen_dom (s₀ : ℝ) :
    IsOpen (((Set.univ : Set (Pt 4)) ×ˢ (Set.univ : Set ℝ)) ×ˢ Set.Ioo (-s₀) s₀) :=
  (isOpen_univ.prod isOpen_univ).prod isOpen_Ioo

lemma Slow.contDiffAt (h : Slow K s₀ Φ) {s : ℝ} (hs : |s| < s₀) (z : Pt 4 × ℝ) : ContDiffAt ℝ ∞ Φ (z, s) :=
  h.smooth.contDiffAt ((isOpen_dom s₀).mem_nhds ⟨⟨Set.mem_univ _, Set.mem_univ _⟩, abs_lt.1 hs⟩)

lemma Slow.deriv (hK : IsClosed K) (h : Slow K s₀ Φ) (d : Pt 4) : Slow K s₀ (sl d Φ) := by
  refine ⟨?_, fun x θ s => ?_, fun x hx θ s => ?_⟩
  · exact (h.smooth.fderiv_of_isOpen (isOpen_dom s₀) (by exact le_rfl)).clm_apply contDiffOn_const
  · have h1 : (fun z : (Pt 4 × ℝ) × ℝ => Φ (z + ((0, 1), 0))) = Φ := by
      funext z
      have h3 : z + ((0, 1), 0) = ((z.1.1, z.1.2 + 1), z.2) := by ext <;> simp
      rw [h3, h.per]
    have h4 := fderiv_comp_add_right (𝕜 := ℝ) (f := Φ) (x := ((x, θ), s)) (((0 : Pt 4), (1 : ℝ)), (0 : ℝ))
    rw [h1] at h4
    have h5 : (((x, θ), s) : (Pt 4 × ℝ) × ℝ) + ((0, 1), 0) = ((x, θ + 1), s) := by ext <;> simp
    rw [h5] at h4
    show fderiv ℝ Φ ((x, θ + 1), s) _ = fderiv ℝ Φ ((x, θ), s) _
    rw [h4]
  · have h1 : Φ =ᶠ[𝓝 ((x, θ), s)] fun _ => 0 := by
      have h2 : ∀ᶠ z : (Pt 4 × ℝ) × ℝ in 𝓝 ((x, θ), s), z.1.1 ∈ Kᶜ :=
        (continuous_fst.comp continuous_fst).continuousAt.eventually (hK.isOpen_compl.mem_nhds hx)
      filter_upwards [h2] with z hz using h.off z.1.1 hz z.1.2 z.2
    show fderiv ℝ Φ ((x, θ), s) _ = 0
    rw [h1.fderiv_eq]; simp

lemma Slow.smooth_atS (h : Slow K s₀ Φ) {s : ℝ} (hs : |s| < s₀) : ContDiff ℝ ∞ (atS ℓ Φ s) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  have h1 : ContDiffAt ℝ ∞ (fun y : Pt 4 => (((y, s⁻¹ * ℓ y), s) : (Pt 4 × ℝ) × ℝ)) x :=
    ((contDiff_id.prodMk (contDiff_const.mul ℓ.contDiff)).prodMk contDiff_const).contDiffAt
  exact (h.contDiffAt hs (x, s⁻¹ * ℓ x)).comp x h1

/-- A derivative in a direction with `ℓ(d) = 0` does not see the phase. -/
lemma Slow.dd_atS (h : Slow K s₀ Φ) {s : ℝ} (hs : |s| < s₀) {d : Pt 4} (hd : ℓ d = 0) :
    dd d (atS ℓ Φ s) = atS ℓ (sl d Φ) s := funext fun x => by
  have h1 : HasFDerivAt Φ (fderiv ℝ Φ ((x, s⁻¹ * ℓ x), s)) ((x, s⁻¹ * ℓ x), s) :=
    ((h.contDiffAt hs (x, s⁻¹ * ℓ x)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Pt 4 => (((y, s⁻¹ * ℓ y), s) : (Pt 4 × ℝ) × ℝ))
      (((ContinuousLinearMap.id ℝ (Pt 4)).prod (s⁻¹ • ℓ)).prod 0) x :=
    ((hasFDerivAt_id x).prodMk (ℓ.hasFDerivAt.const_mul s⁻¹)).prodMk (hasFDerivAt_const s x)
  have h3 : HasFDerivAt (atS ℓ Φ s) _ x := h1.comp x h2
  unfold dd
  rw [h3.fderiv]
  simp [atS, sl, hd]

/-- A point with `θ` in the period. -/
lemma Slow.reduce (h : Slow K s₀ Φ) (x : Pt 4) (θ : ℝ) :
    ∃ y ∈ Set.Icc (0:ℝ) 1, ∀ s, Φ ((x, θ), s) = Φ ((x, y), s) := by
  have hP : Function.Periodic (fun θ : ℝ => fun s : ℝ => Φ ((x, θ), s)) 1 := fun θ => funext fun s => h.per x θ s
  obtain ⟨y, hy, he⟩ := hP.exists_mem_Ico₀ one_pos θ
  exact ⟨y, ⟨hy.1, hy.2.le⟩, fun s => congrFun he s⟩

lemma Slow.bounded (hK : IsCompact K) (h : Slow K s₀ Φ) (hs₀ : 0 < s₀) :
    ∃ B, 0 ≤ B ∧ ∀ s, |s| ≤ s₀ / 2 → ∀ z : Pt 4 × ℝ, |Φ (z, s)| ≤ B := by
  obtain ⟨C, hC⟩ := ((hK.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).prod
    (isCompact_Icc (a := -(s₀ / 2)) (b := s₀ / 2))).exists_bound_of_continuousOn (f := Φ)
      (h.smooth.continuousOn.mono fun z hz => ⟨⟨Set.mem_univ _, Set.mem_univ _⟩, by
        have := hz.2; exact ⟨by linarith [this.1], by linarith [this.2]⟩⟩)
  refine ⟨max C 0, le_max_right _ _, fun s hs z => ?_⟩
  obtain ⟨x, θ⟩ := z
  by_cases hx : x ∈ K
  · obtain ⟨y, hy, he⟩ := h.reduce x θ
    rw [he]
    exact (hC ((x, y), s) ⟨⟨hx, hy⟩, abs_le.1 hs⟩).trans (le_max_left _ _)
  · rw [h.off x hx, abs_zero]; exact le_max_right _ _

/-- Uniform continuity in `s` at `s = 0`. -/
lemma Slow.near (hK : IsCompact K) (h : Slow K s₀ Φ) (hs₀ : 0 < s₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ z : Pt 4 × ℝ, |Φ (z, s) - Φ (z, 0)| ≤ ε := by
  have h1 := (hK.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).eventually_forall_of_forall_eventually (x₀ := (0:ℝ))
    (P := fun s z => |Φ (z, s) - Φ (z, 0)| < ε) (fun z _ => by
      have hc : ContinuousAt Φ (z, 0) := (h.contDiffAt (by simpa using hs₀) z).continuousAt
      have c1 : ContinuousAt (fun p : ℝ × (Pt 4 × ℝ) => Φ (p.2, p.1)) (0, z) :=
        ContinuousAt.comp (g := Φ) (f := fun p : ℝ × (Pt 4 × ℝ) => (p.2, p.1)) hc (by fun_prop)
      have c2 : ContinuousAt (fun p : ℝ × (Pt 4 × ℝ) => Φ (p.2, 0)) (0, z) :=
        ContinuousAt.comp (g := Φ) (f := fun p : ℝ × (Pt 4 × ℝ) => (p.2, (0:ℝ))) hc (by fun_prop)
      exact (c1.sub c2).abs.eventually_lt continuousAt_const (by simpa using hε))
  filter_upwards [h1] with s hs z
  obtain ⟨x, θ⟩ := z
  by_cases hx : x ∈ K
  · obtain ⟨y, hy, he⟩ := h.reduce x θ
    rw [he, he]
    exact (hs (x, y) ⟨hx, hy⟩).le
  · rw [h.off x hx, h.off x hx]; simpa using hε.le

/-- An oscillating source: at `s = 0` it is the derivative in `θ` of a periodic function. -/
structure Osc (K : Set (Pt 4)) (s₀ : ℝ) (Φ : (Pt 4 × ℝ) × ℝ → ℝ) : Prop where
  slow : Slow K s₀ Φ
  prim : ∃ V : Pt 4 × ℝ → ℝ, Profile K V ∧ ∀ x θ, HasDerivAt (fun t => V (x, t)) (Φ ((x, θ), 0)) θ

lemma Osc.deriv (hK : IsClosed K) (hs₀ : 0 < s₀) (h : Osc K s₀ Φ) (d : Pt 4) : Osc K s₀ (sl d Φ) := by
  refine ⟨h.slow.deriv hK d, ?_⟩
  obtain ⟨V, hV, hV1⟩ := h.prim
  have hV' := A5_profile_fderiv hK hV (d, 0)
  refine ⟨_, hV', fun x θ => ?_⟩
  have e1 : (fun z => fderiv ℝ V z (0, 1)) = fun z => Φ (z, 0) :=
    funext (A5_fderiv_snd hV.smooth (W₁ := fun z => Φ (z, 0)) hV1)
  have h1 : HasFDerivAt (fun z => fderiv ℝ V z (d, 0)) (fderiv ℝ (fun z => fderiv ℝ V z (d, 0)) (x, θ)) (x, θ) :=
    (hV'.smooth.differentiable (by simp) (x, θ)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => ((x, s) : Pt 4 × ℝ)) (0, 1) θ := (hasDerivAt_const θ x).prodMk (hasDerivAt_id θ)
  refine (h1.comp_hasDerivAt θ h2).congr_deriv ?_
  rw [fd_comm hV.smooth, e1]
  have h3 : HasFDerivAt Φ (fderiv ℝ Φ ((x, θ), 0)) ((x, θ), 0) :=
    ((h.slow.contDiffAt (by simpa using hs₀) (x, θ)).differentiableAt (by simp)).hasFDerivAt
  have h4 : HasFDerivAt (fun z : Pt 4 × ℝ => ((z, 0) : (Pt 4 × ℝ) × ℝ))
      ((ContinuousLinearMap.id ℝ (Pt 4 × ℝ)).prod 0) (x, θ) := (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have h5 : HasFDerivAt (fun z : Pt 4 × ℝ => Φ (z, 0)) _ (x, θ) := h3.comp (x, θ) h4
  rw [h5.fderiv]
  simp [sl]

/-- **Integration by parts.** The source is `∂_0 P + r` with small `P, r`. -/
theorem Osc.split (hK : IsCompact K) (hs₀ : 0 < s₀) (h : Osc K s₀ Φ) (hk : ℓ (std 0) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ P r : Pt 4 → ℝ, ContDiff ℝ ∞ P ∧ (∀ y, y ∉ K → P y = 0) ∧ (∀ y, |P y| ≤ ε) ∧
      (∀ y, |r y| ≤ ε) ∧ ∀ y, atS ℓ Φ s y = dd (std 0) P y + r y := by
  obtain ⟨V, hV, hV1⟩ := h.prim
  have hV0 := A5_profile_fderiv hK.isClosed hV (std 0, 0)
  obtain ⟨B, hB0, hB⟩ := Profile.bounded hK hV
  obtain ⟨B', hB0', hB'⟩ := Profile.bounded hK hV0
  have hk' : 0 < |ℓ (std 0)| := abs_pos.2 hk
  have e1 : ∀ z, fderiv ℝ V z (0, 1) = Φ (z, 0) := A5_fderiv_snd hV.smooth (W₁ := fun z => Φ (z, 0)) hV1
  have hM : ∀ᶠ s in 𝓝[>] (0:ℝ), |s / ℓ (std 0)| * (B + B') < ε / 2 := by
    have h1 : ContinuousAt (fun s : ℝ => |s / ℓ (std 0)| * (B + B')) 0 := by fun_prop
    exact (h1.eventually_lt continuousAt_const (by simpa using hε)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hM, (h.slow.near hK hs₀ (half_pos hε)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with s hs1 hs2 hs3
  have hs : s ≠ 0 := ne_of_gt hs3
  have hq := abs_nonneg (s / ℓ (std 0))
  have hq1 : |s / ℓ (std 0)| * B ≤ ε / 2 := by nlinarith [mul_nonneg hq hB0']
  have hq2 : |s / ℓ (std 0)| * B' ≤ ε / 2 := by nlinarith [mul_nonneg hq hB0]
  have hVs := A5_smooth hV.smooth ℓ s⁻¹
  refine ⟨fun y => s / ℓ (std 0) * V (y, s⁻¹ * ℓ y), fun y => atS ℓ Φ s y - Φ ((y, s⁻¹ * ℓ y), 0)
    - s / ℓ (std 0) * fderiv ℝ V (y, s⁻¹ * ℓ y) (std 0, 0), contDiff_const.mul hVs, fun y hy => ?_, fun y => ?_,
    fun y => ?_, fun y => ?_⟩
  · simp only [hV.off y hy, mul_zero]
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hB _) hq).trans (by linarith)
  · refine (abs_sub _ _).trans ?_
    have a1 := hs2 (y, s⁻¹ * ℓ y)
    have a2 : |s / ℓ (std 0) * fderiv ℝ V (y, s⁻¹ * ℓ y) (std 0, 0)| ≤ ε / 2 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hB' (y, s⁻¹ * ℓ y)) hq).trans hq2
    unfold atS
    linarith
  · rw [dd_const_mul hVs]
    have a1 : dd (std 0) (fun y => V (y, s⁻¹ * ℓ y)) y = _ := A5_chain_rule std hV.smooth ℓ s⁻¹ 0 y
    simp only
    rw [a1, e1, kvec]
    field_simp
    ring

end slow

/-! ## 4. Families that tend to zero uniformly on `{x⁰ < b}` -/

/-- `G_s → 0` for `s → 0+`, uniformly on `{x⁰ < b}`. -/
def Small (b : ℝ) (G : ℝ → Pt 4 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x : Pt 4, x 0 < b → |G s x| ≤ ε

lemma Small.zero (b : ℝ) : Small b fun _ _ => 0 := fun ε hε => Eventually.of_forall fun s x _ => by simpa using hε.le

lemma Small.add {b : ℝ} {G H : ℝ → Pt 4 → ℝ} (hG : Small b G) (hH : Small b H) :
    Small b fun s x => G s x + H s x := fun ε hε => by
  filter_upwards [hG _ (half_pos hε), hH _ (half_pos hε)] with s h1 h2 x hx
  linarith [abs_add_le (G s x) (H s x), h1 x hx, h2 x hx]

lemma Small.bdd_mul {b B : ℝ} {A G : ℝ → Pt 4 → ℝ} (hA : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, |A s x| ≤ B) (hB : 0 ≤ B)
    (hG : Small b G) : Small b fun s x => A s x * G s x := fun ε hε => by
  filter_upwards [hA, hG (ε / (B + 1)) (by positivity)] with s h1 h2 x hx
  rw [abs_mul]
  refine (mul_le_mul (h1 x) (h2 x hx) (abs_nonneg _) hB).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- **The estimate.** `∂_0² V_s = ρ_s V_s + Φ(x,ℓ/s,s) + r_s` with an oscillating source and small `r_s`, `V_s = 0` in the
past: then `V_s` and `∂_0 V_s` are small. -/
theorem osc_small {K : Set (Pt 4)} {s₀ b B R : ℝ} {Φ : (Pt 4 × ℝ) × ℝ → ℝ} {ℓ : Pt 4 →L[ℝ] ℝ} (hK : IsCompact K)
    (hs₀ : 0 < s₀) (hO : Osc K s₀ Φ) (hk : ℓ (std 0) ≠ 0) (hB : ∀ x ∈ K, -B ≤ x 0) (hR : 0 ≤ R)
    {ρ V r : ℝ → Pt 4 → ℝ} (hρ : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, |ρ s x| ≤ R)
    (hV : ∀ᶠ s in 𝓝[>] (0:ℝ), ContDiff ℝ ∞ (V s) ∧ (∀ y, y 0 < -B → V s y = 0) ∧
      ∀ y, dd (std 0) (dd (std 0) (V s)) y = ρ s y * V s y + atS ℓ Φ s y + r s y)
    (hr : Small b r) : Small b V ∧ Small b fun s => dd (std 0) (V s) := by
  set L : ℝ := |b + B| with hL
  set C := oC R L with hC
  have hC1 : 1 ≤ C := oC_one_le hR L
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x : Pt 4, x 0 < b →
      |V s x| ≤ ε ∧ |dd (std 0) (V s) x| ≤ ε := fun ε hε => by
    have hδ : 0 < ε / (2 * C) := by positivity
    filter_upwards [hρ, hV, hr _ hδ, hO.split hK hs₀ hk hδ] with s h1 h2 h3 h4 x hx
    obtain ⟨P, r', p1, p2, p3, p4, p5⟩ := h4
    have h5 := flow_gronwall (V := V s) (P := P) (ρ := ρ s) (r := fun y => r' y + r s y) (b := b) (B := B) (L := L)
      (R := R) (ε := 2 * (ε / (2 * C))) (abs_nonneg _) (le_abs_self _) hR (by positivity) h2.1 p1 h2.2.1
      (fun y hy => p2 y fun hyK => absurd (hB y hyK) (not_le.2 hy))
      (fun y _ => by rw [h2.2.2 y, p5 y]; ring) (fun y _ => h1 y) (fun y => (p3 y).trans (by linarith))
      (fun y hy => (abs_add_le _ _).trans (by linarith [p4 y, h3 y hy])) hx
    have h6 : oC R L * (2 * (ε / (2 * C))) = ε := by
      rw [← hC]; field_simp
    rwa [h6] at h5
  exact ⟨fun ε hε => (key ε hε).mono fun s hs x hx => (hs x hx).1, fun ε hε => (key ε hε).mono fun s hs x hx => (hs x hx).2⟩

/-- The estimate for the slow derivatives up to order two. -/
theorem slow_small {K K' : Set (Pt 4)} {s₀ b B : ℝ} {ρ σ : (Pt 4 × ℝ) × ℝ → ℝ} {ℓ : Pt 4 →L[ℝ] ℝ} (hK : IsCompact K)
    (hK' : IsCompact K') (hs₀ : 0 < s₀) (hO : Osc K s₀ σ) (hρ : Slow K' s₀ ρ) (hk : ℓ (std 0) ≠ 0)
    (hB : ∀ x ∈ K, -B ≤ x 0) {F : ℝ → Pt 4 → ℝ}
    (hF : ∀ᶠ s in 𝓝[>] (0:ℝ), ContDiff ℝ ∞ (F s) ∧ (∀ y, y 0 < -B → F s y = 0) ∧
      ∀ y, dd (std 0) (dd (std 0) (F s)) y = atS ℓ ρ s y * F s y + atS ℓ σ s y)
    {d d' : Pt 4} (hd : ℓ d = 0) (hd' : ℓ d' = 0) :
    Small b F ∧ (Small b fun s => dd (std 0) (F s)) ∧ (Small b fun s => dd d (F s)) ∧
      (Small b fun s => dd (std 0) (dd d (F s))) ∧ Small b fun s => dd d (dd d' (F s)) := by
  have hsmall : ∀ᶠ s in 𝓝[>] (0:ℝ), |s| < s₀ := by
    have h1 : ∀ᶠ s in 𝓝 (0:ℝ), |s| < s₀ :=
      continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using hs₀)
    exact h1.filter_mono nhdsWithin_le_nhds
  have hbd : ∀ Ψ : (Pt 4 × ℝ) × ℝ → ℝ, Slow K' s₀ Ψ → ∃ R, 0 ≤ R ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, |atS ℓ Ψ s x| ≤ R :=
    fun Ψ hΨ => by
      obtain ⟨R, hR0, hR⟩ := hΨ.bounded hK' hs₀
      have h1 : ∀ᶠ s in 𝓝 (0:ℝ), |s| < s₀ / 2 :=
        continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using hs₀)
      exact ⟨R, hR0, (h1.filter_mono nhdsWithin_le_nhds).mono fun s hs x => hR s hs.le _⟩
  have hKc := hK.isClosed
  have hKc' := hK'.isClosed
  obtain ⟨R, hR0, hR⟩ := hbd ρ hρ
  -- order zero
  have s0 := osc_small (b := b) (r := fun _ _ => 0) hK hs₀ hO hk hB hR0 hR
    (hF.mono fun s hs => ⟨hs.1, hs.2.1, fun y => by rw [hs.2.2 y, add_zero]⟩) (Small.zero b)
  -- order one
  have s1 : ∀ d : Pt 4, ℓ d = 0 → Small b (fun s => dd d (F s)) ∧ Small b fun s => dd (std 0) (dd d (F s)) := by
    intro d hd
    obtain ⟨R1, hR10, hR1⟩ := hbd _ (hρ.deriv hKc' d)
    refine osc_small (V := fun s => dd d (F s)) (r := fun s y => atS ℓ (sl d ρ) s y * F s y) hK hs₀
      (hO.deriv hKc hs₀ d) hk hB hR0 hR ?_ (Small.bdd_mul hR1 hR10 s0.1)
    filter_upwards [hF, hsmall] with s hs hss
    obtain ⟨f1, f2, f3⟩ := hs
    refine ⟨dd_smooth f1 d, dd_past f2 d, fun y => ?_⟩
    have g1 : ContDiff ℝ ∞ (atS ℓ ρ s) := hρ.smooth_atS hss
    have g2 : ContDiff ℝ ∞ (atS ℓ σ s) := hO.slow.smooth_atS hss
    rw [dd_comm f1 (std 0) d, dd_comm (dd_smooth f1 _) (std 0) d, funext f3, dd_add (g1.mul f1) g2,
      dd_mul g1 f1, hρ.dd_atS hss hd, hO.slow.dd_atS hss hd]
    ring
  -- order two
  have s2 : Small b fun s => dd d (dd d' (F s)) := by
    obtain ⟨R1, hR10, hR1⟩ := hbd _ (hρ.deriv hKc' d)
    obtain ⟨R1', hR10', hR1'⟩ := hbd _ (hρ.deriv hKc' d')
    obtain ⟨R2, hR20, hR2⟩ := hbd _ ((hρ.deriv hKc' d').deriv hKc' d)
    refine (osc_small (V := fun s => dd d (dd d' (F s))) (r := fun s y => atS ℓ (sl d (sl d' ρ)) s y * F s y
      + atS ℓ (sl d' ρ) s y * dd d (F s) y + atS ℓ (sl d ρ) s y * dd d' (F s) y) hK hs₀
      ((hO.deriv hKc hs₀ d').deriv hKc hs₀ d) hk hB hR0 hR ?_ (((Small.bdd_mul hR2 hR20 s0.1).add
        (Small.bdd_mul hR1' hR10' (s1 d hd).1)).add (Small.bdd_mul hR1 hR10 (s1 d' hd').1))).1
    filter_upwards [hF, hsmall] with s hs hss
    obtain ⟨f1, f2, f3⟩ := hs
    refine ⟨dd_smooth (dd_smooth f1 d') d, dd_past (dd_past f2 d') d, fun y => ?_⟩
    have g1 : ContDiff ℝ ∞ (atS ℓ ρ s) := hρ.smooth_atS hss
    have g2 : ContDiff ℝ ∞ (atS ℓ σ s) := hO.slow.smooth_atS hss
    have g3 : ContDiff ℝ ∞ (atS ℓ (sl d' ρ) s) := (hρ.deriv hKc' d').smooth_atS hss
    have g4 : ContDiff ℝ ∞ (atS ℓ (sl d' σ) s) := (hO.slow.deriv hKc d').smooth_atS hss
    have f4 := dd_smooth f1 d'
    rw [dd_comm f4 (std 0) d, dd_comm (dd_smooth f4 _) (std 0) d, dd_comm f1 (std 0) d',
      dd_comm (dd_smooth f1 _) (std 0) d', funext f3, dd_add (g1.mul f1) g2, dd_mul g1 f1, hρ.dd_atS hss hd',
      hO.slow.dd_atS hss hd', dd_add ((g3.mul f1).add (g1.mul f4)) g4, dd_add (g3.mul f1) (g1.mul f4), dd_mul g3 f1,
      dd_mul g1 f4, (hρ.deriv hKc' d').dd_atS hss hd, (hO.slow.deriv hKc d').dd_atS hss hd, hρ.dd_atS hss hd]
    ring
  exact ⟨s0.1, s0.2, (s1 d hd).1, (s1 d hd).2, s2⟩

/-! ## 5. The theorem -/

/-- Extension by zero. -/
lemma slow_of_off {Ω K : Set (Pt 4)} {s₀ : ℝ} {Φ : (Pt 4 × ℝ) × ℝ → ℝ} (hΩ : IsOpen Ω) (hK : IsClosed K) (hKΩ : K ⊆ Ω)
    (h : ContDiffOn ℝ ∞ Φ ((Ω ×ˢ Set.univ) ×ˢ Set.Ioo (-s₀) s₀)) (h0 : ∀ x, x ∉ K → ∀ θ s, Φ ((x, θ), s) = 0)
    (hper : ∀ x ∈ Ω, ∀ θ s, Φ ((x, θ + 1), s) = Φ ((x, θ), s)) : Slow K s₀ Φ := by
  refine ⟨?_, fun x θ s => ?_, h0⟩
  · rintro ⟨⟨x, θ⟩, s⟩ ⟨-, hs⟩
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hx : x ∈ K
    · exact h.contDiffAt (((hΩ.prod isOpen_univ).prod isOpen_Ioo).mem_nhds ⟨⟨hKΩ hx, Set.mem_univ _⟩, hs⟩)
    · have h1 : Φ =ᶠ[𝓝 ((x, θ), s)] fun _ => 0 := by
        have h2 : ∀ᶠ z : (Pt 4 × ℝ) × ℝ in 𝓝 ((x, θ), s), z.1.1 ∈ Kᶜ :=
          (continuous_fst.comp continuous_fst).continuousAt.eventually (hK.isOpen_compl.mem_nhds hx)
        filter_upwards [h2] with z hz using h0 z.1.1 hz z.1.2 z.2
      exact contDiffAt_const.congr_of_eventuallyEq h1
  · by_cases hx : x ∈ K
    · exact hper x (hKΩ hx) θ s
    · rw [h0 x hx, h0 x hx]

/-- **P2b.** -/
theorem oscOde : OscOde := by
  intro Ω S b s₀ ℓ ρ σ hΩ hFwd hS hSΩ hk hs₀ hρ hσ hper hoff hmean e he
  have hk0 : ℓ (std 0) ≠ 0 := hk
  obtain ⟨χ, hχ, hχ01, hχc, hχΩ, U, hU, hKU, hχ1⟩ := exists_cutoff (tube_compact hS b) hΩ (tube_subset hFwd hSΩ)
  -- the coefficient, cut off
  have hρ' : Slow (tsupport χ) s₀ (fun z => χ z.1.1 * ρ z) := by
    refine slow_of_off hΩ (isClosed_tsupport χ) hχΩ ?_ (fun x hx θ s => ?_) fun x hx θ s => ?_
    · exact (hχ.comp (contDiff_fst.comp contDiff_fst)).contDiffOn.mul hρ
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    · simp only [(hper x hx θ s).1]
  have hσs : Slow S s₀ σ := slow_of_off hΩ hS.isClosed hSΩ hσ hoff fun x hx θ s => (hper x hx θ s).2
  have hσO : Osc S s₀ σ := by
    refine ⟨hσs, ?_⟩
    have hw : Profile S (fun z : Pt 4 × ℝ => σ (z, 0)) := by
      refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, fun x θ => hσs.per x θ 0, fun x hx θ => hoff x hx θ 0⟩
      exact (hσs.contDiffAt (by simpa using hs₀) z).comp z (contDiff_id.prodMk contDiff_const).contDiffAt
    obtain ⟨W, hW, -, hW1⟩ := hw.exists_primitive fun x => by
      by_cases hx : x ∈ S
      · exact hmean x hx
      · simp only [hoff x hx, intervalIntegral.integral_zero]
    exact ⟨W, hW, hW1⟩
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (f := fun x : Pt 4 => x 0) (continuous_apply 0).continuousOn
  have hB' : ∀ x ∈ S, -B ≤ x 0 := fun x hx => (abs_le.1 (hB x hx)).1
  -- the solutions
  have hex : ∀ s : ℝ, ∃ F : Pt 4 → ℝ, |s| < s₀ → ContDiff ℝ ∞ F ∧
      (∀ x, dd (std 0) (dd (std 0) F) x = atS ℓ (fun z => χ z.1.1 * ρ z) s x * F x + atS ℓ σ s x) ∧
      ∀ x, (∀ t : ℝ, 0 ≤ t → x - t • std 0 ∉ S) → F x = 0 := fun s => by
    by_cases hs : |s| < s₀
    · have c1 : HasCompactSupport (atS ℓ (fun z => χ z.1.1 * ρ z) s) :=
        HasCompactSupport.intro hχc fun x hx => hρ'.off x hx _ _
      have c2 : HasCompactSupport (atS ℓ σ s) := HasCompactSupport.intro hS fun x hx => hoff x hx _ _
      obtain ⟨F, f1, f2, f3⟩ := linOde_plain (hρ'.smooth_atS (ℓ := ℓ) hs) c1 (hσs.smooth_atS (ℓ := ℓ) hs) c2
      exact ⟨F, fun _ => ⟨f1, f2, fun x hx => f3 x fun t ht => hoff _ (hx t ht) _ _⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose F hF using hex
  have hsmall : ∀ᶠ s in 𝓝[>] (0:ℝ), |s| < s₀ := by
    have h1 : ∀ᶠ s in 𝓝 (0:ℝ), |s| < s₀ :=
      continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using hs₀)
    exact h1.filter_mono nhdsWithin_le_nhds
  have hFam : ∀ᶠ s in 𝓝[>] (0:ℝ), ContDiff ℝ ∞ (F s) ∧ (∀ y, y 0 < -B → F s y = 0) ∧
      ∀ y, dd (std 0) (dd (std 0) (F s)) y = atS ℓ (fun z => χ z.1.1 * ρ z) s y * F s y + atS ℓ σ s y := by
    filter_upwards [hsmall] with s hs
    obtain ⟨f1, f2, f3⟩ := hF s hs
    refine ⟨f1, fun y hy => f3 y fun t ht hmem => ?_, f2⟩
    have h1 := hB' _ hmem
    have h2 : (y - t • std 0) 0 = y 0 - t := by simp
    rw [h2] at h1; linarith
  -- the slow directions
  set κ : Fin 4 → ℝ := fun a => ℓ (std a) / ℓ (std 0) with hκ
  set D : Fin 4 → Pt 4 := fun a => std a - κ a • std 0 with hD
  have hℓD : ∀ a, ℓ (D a) = 0 := fun a => by
    simp only [hD, hκ, map_sub, map_smul, smul_eq_mul]
    rw [div_mul_cancel₀ _ hk0, sub_self]
  have hE := fun a c => slow_small (b := b) hS hχc hs₀ hσO hρ' hk0 hB' hFam (hℓD a) (hℓD c)
  obtain ⟨R, hR0, hR⟩ := hρ'.bounded hχc hs₀
  obtain ⟨κm, hκ0, hκm⟩ : ∃ m, 0 ≤ m ∧ ∀ a, |κ a| ≤ m := ⟨∑ a, |κ a|, Finset.sum_nonneg fun a _ => abs_nonneg _,
    fun a => Finset.single_le_sum (f := fun a => |κ a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)⟩
  set M : ℝ := 1 + 2 * κm + κm ^ 2 * R with hM
  have hM1 : 1 ≤ M := by have : 0 ≤ κm ^ 2 * R := by positivity
                         linarith
  have hδ : 0 < e / M := by positivity
  have hδe : M * (e / M) = e := by field_simp
  have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), |s| ≤ s₀ / 2 ∧ ∀ a c, (∀ x : Pt 4, x 0 < b → |F s x| ≤ e / M) ∧
      (∀ x : Pt 4, x 0 < b → |dd (std 0) (F s) x| ≤ e / M) ∧ (∀ x : Pt 4, x 0 < b → |dd (D a) (F s) x| ≤ e / M) ∧
      (∀ x : Pt 4, x 0 < b → |dd (std 0) (dd (D a) (F s)) x| ≤ e / M) ∧
      ∀ x : Pt 4, x 0 < b → |dd (D a) (dd (D c) (F s)) x| ≤ e / M := by
    refine Eventually.and ?_ (eventually_all.2 fun a => eventually_all.2 fun c => ?_)
    · have h1 : ∀ᶠ s in 𝓝 (0:ℝ), |s| < s₀ / 2 :=
        continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using hs₀)
      exact (h1.filter_mono nhdsWithin_le_nhds).mono fun s hs => hs.le
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hE a c
      exact (h1 _ hδ).and ((h2 _ hδ).and ((h3 _ hδ).and ((h4 _ hδ).and (h5 _ hδ))))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨min u s₀, lt_min hu hs₀, min_le_right _ _, fun s hs hs' => ?_⟩
  obtain ⟨hs2, hbds⟩ := hsub ⟨hs, hs'.trans_le (min_le_left _ _)⟩
  have hss : |s| < s₀ := by rw [abs_of_pos hs]; exact hs'.trans_le (min_le_right _ _)
  obtain ⟨f1, f2, f3⟩ := hF s hss
  have hzero : ∀ x : Pt 4, x 0 < b → x ∉ tube S b → F s x = 0 := fun x hx hxt =>
    f3 x fun t ht hmem => hxt ⟨x - t • std 0, hmem, t, ht, by simp, hx.le⟩
  refine ⟨F s, f1, fun x _ hx hxt => hzero x hx hxt, fun x _ hx => ?_⟩
  -- the equation at `x`
  have heq : dd (std 0) (dd (std 0) (F s)) x = ρ ((x, s⁻¹ * ℓ x), s) * F s x + σ ((x, s⁻¹ * ℓ x), s) := by
    rw [f2 x]
    by_cases hxt : x ∈ tube S b
    · simp only [atS, hχ1 x (hKU hxt), one_mul]
    · rw [hzero x hx hxt]; simp [atS]
  -- all derivatives through the slow ones
  have hstd : ∀ a, std a = D a + κ a • std 0 := fun a => by simp [hD]
  have hdir : ∀ (φ : Pt 4 → ℝ) a, pd std a φ = fun y => dd (D a) φ y + κ a * dd (std 0) φ y := fun φ a => by
    funext y
    show fderiv ℝ φ y (std a) = fderiv ℝ φ y (D a) + κ a * fderiv ℝ φ y (std 0)
    conv_lhs => rw [hstd a]
    rw [map_add, map_smul, smul_eq_mul]
  have hδ0 := hδ.le
  have b0 := (hbds 0 0).1 x hx
  have b1 := (hbds 0 0).2.1 x hx
  refine ⟨heq, b0.trans (div_le_self he.le hM1), fun a => ?_, fun a c => ?_⟩
  · rw [hdir]
    have b2 := (hbds a 0).2.2.1 x hx
    have b3 : |κ a * dd (std 0) (F s) x| ≤ κm * (e / M) := by
      rw [abs_mul]; exact mul_le_mul (hκm a) b1 (abs_nonneg _) hκ0
    refine (abs_add_le _ _).trans ?_
    have b4 : (1 + κm) * (e / M) ≤ M * (e / M) := by
      refine mul_le_mul_of_nonneg_right ?_ hδ0
      have : 0 ≤ κm ^ 2 * R := by positivity
      linarith
    linarith
  · have g1 := dd_smooth f1 (D c)
    have g2 := dd_smooth f1 (std 0)
    have hexpand : pd std a (pd std c (F s)) x = dd (D a) (dd (D c) (F s)) x + κ c * dd (std 0) (dd (D a) (F s)) x
        + κ a * dd (std 0) (dd (D c) (F s)) x + κ a * κ c * dd (std 0) (dd (std 0) (F s)) x := by
      rw [hdir (pd std c (F s)) a, hdir (F s) c]
      simp only
      rw [dd_add g1 (contDiff_const.mul g2), dd_const_mul g2, dd_add g1 (contDiff_const.mul g2), dd_const_mul g2,
        dd_comm f1 (D a) (std 0)]
      ring
    have hq : κ a * κ c * dd (std 0) (dd (std 0) (F s)) x
        = κ a * κ c * (atS ℓ (fun z => χ z.1.1 * ρ z) s x * F s x) + κ a * κ c * σ ((x, s⁻¹ * ℓ x), s) := by
      rw [f2 x]; simp only [atS]; ring
    have hlast : |κ a * κ c * σ ((x, s⁻¹ * ℓ x), s)|
        = |kvec std ℓ a * kvec std ℓ c * σ ((x, s⁻¹ * ℓ x), s)| / kvec std ℓ 0 ^ 2 := by
      rw [← abs_of_nonneg (sq_nonneg (kvec std ℓ 0)), ← abs_div]
      congr 1
      simp only [hκ, kvec]
      field_simp
    rw [hexpand, hq, ← hlast]
    have c1 := (hbds a c).2.2.2.2 x hx
    have c2 : |κ c * dd (std 0) (dd (D a) (F s)) x| ≤ κm * (e / M) := by
      rw [abs_mul]; exact mul_le_mul (hκm c) ((hbds a 0).2.2.2.1 x hx) (abs_nonneg _) hκ0
    have c3 : |κ a * dd (std 0) (dd (D c) (F s)) x| ≤ κm * (e / M) := by
      rw [abs_mul]; exact mul_le_mul (hκm a) ((hbds c 0).2.2.2.1 x hx) (abs_nonneg _) hκ0
    have c4 : |κ a * κ c * (atS ℓ (fun z => χ z.1.1 * ρ z) s x * F s x)| ≤ κm ^ 2 * (R * (e / M)) := by
      rw [abs_mul, abs_mul, abs_mul, sq]
      exact mul_le_mul (mul_le_mul (hκm a) (hκm c) (abs_nonneg _) hκ0)
        (mul_le_mul (hR s hs2 _) b0 (abs_nonneg _) hR0) (by positivity) (by positivity)
    have c5 : e = e / M + κm * (e / M) + κm * (e / M) + κm ^ 2 * (R * (e / M)) := by
      conv_lhs => rw [← hδe, hM]
      ring
    generalize dd (D a) (dd (D c) (F s)) x = X1 at *
    generalize κ c * dd (std 0) (dd (D a) (F s)) x = X2 at *
    generalize κ a * dd (std 0) (dd (D c) (F s)) x = X3 at *
    generalize κ a * κ c * (atS ℓ (fun z => χ z.1.1 * ρ z) s x * F s x) = X4 at *
    generalize κ a * κ c * σ ((x, s⁻¹ * ℓ x), s) = X5 at *
    have t1 := abs_add_le (X1 + X2 + X3) (X4 + X5)
    have t2 := abs_add_three X1 X2 X3
    have t3 := abs_add_le X4 X5
    linarith

end Exact
end Flexibility
