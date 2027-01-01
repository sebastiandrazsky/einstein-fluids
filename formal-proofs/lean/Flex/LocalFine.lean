import Flex.Main
import Flex.LocalMaster
import Flex.LocalPerturb

/-!
# Theorem E: a small change between two stages

`perturb_fine`: the change `g_ε = (1 + ε φ) g`, `J_ε = (1 + ε φ)⁻² J` of a strict subsolution also moves the second
derivatives of the metric, the current, the deviation `resid τ` and the bounds `Val` by at most a given `θ > 0` if `ε`
is small. `StageEst.perturb`: so the state of the next stage may be changed in this way.
-/

open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Loc

variable {m : ℕ} (P : Fin 4 → Pt m)

lemma close_of_tendsto {X : Type*} {l : Filter X} {F G : X → ℝ} {c θ : ℝ} (hF : Tendsto F l (𝓝 c))
    (hG : Tendsto G l (𝓝 c)) (hθ : 0 < θ) : ∀ᶠ z in l, |F z - G z| ≤ θ := by
  have h := (hF.sub hG).abs
  rw [sub_self, abs_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hθ)] with z hz using hz.le

lemma closeM_of_tendsto {X : Type*} {l : Filter X} {A B : X → Mat4} {C : Mat4} {θ : ℝ} (hA : Tendsto A l (𝓝 C))
    (hB : Tendsto B l (𝓝 C)) (hθ : 0 < θ) : ∀ᶠ z in l, MLe (A z - B z) θ :=
  Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b =>
    close_of_tendsto (tendsto_mat.1 hA a b) (tendsto_mat.1 hB a b) hθ

/-- `resid τ` is continuous where `t ∈ I`, `det g ≠ 0`. -/
lemma tendsto_resid {X : Type*} {l : Filter X} (L : Law) (τ : ℝ) {g₀ T₀ : Mat4} {J₀ : Vec4}
    (hmem : gtr g₀ T₀ ∈ L.I) (hd : g₀.det ≠ 0) {g T : X → Mat4} {J : X → Vec4} (hg : Tendsto g l (𝓝 g₀))
    (hT : Tendsto T l (𝓝 T₀)) (hJ : Tendsto J l (𝓝 J₀)) :
    Tendsto (fun z => L.resid τ (g z) (T z) (J z)) l (𝓝 (L.resid τ g₀ T₀ J₀)) := by
  have ht := tendsto_gtr hg hT
  have hI := L.isOpen_I.mem_nhds hmem
  have hp := (L.smooth_p.continuousOn.continuousAt hI).tendsto.comp ht
  have hε := (L.smooth_ε.continuousOn.continuousAt hI).tendsto.comp ht
  have hn := (L.smooth_n.continuousOn.continuousAt hI).tendsto.comp ht
  have hn0 : L.n (gtr g₀ T₀) ^ 2 ≠ 0 := (pow_pos (L.n_pos _ hmem) 2).ne'
  have hκ : Tendsto (fun z => L.κ (gtr (g z) (T z))) l (𝓝 (L.κ (gtr g₀ T₀))) :=
    (hε.add hp).div (hn.pow 2) hn0
  have hinv := tendsto_matInv hg hd
  have hA : Tendsto (fun z => L.A (g z) (T z) (J z)) l (𝓝 (L.A g₀ T₀ J₀)) :=
    (hT.sub (hp.smul hinv)).sub (hκ.smul (tendsto_dyad hJ))
  exact hA.sub ((hinv.add (((hn.pow 2).inv₀ hn0).smul (tendsto_dyad hJ))).const_smul τ)

/-- **The small change, fine version.** For given `τ` and `θ > 0` and all small `ε ≥ 0` the current, the second
derivatives, the inverse metric, the deviation from the near-fluid tensor and `n(t)`, `w(t)` move by at most `θ`. -/
theorem perturb_fine {L : Law} {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J : Pt m → Vec4}
    (h : StrictSub P L Ω g J) {φ : Pt m → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ x, 0 ≤ φ x) (hc : IsCompact (tsupport φ))
    (hs : tsupport φ ⊆ Ω) (τ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ ε₀ > 0, ∀ ε, 0 ≤ ε → ε ≤ ε₀ → StrictSub P L Ω (gPert φ g ε) (JPert φ J ε) ∧
      (∀ x ∈ Ω, C1Le P g (gPert φ g ε) x θ ∧ |trT P (gPert φ g ε) x - trT P g x| ≤ θ) ∧
      (∀ x a, dens (gPert φ g ε) (JPert φ J ε) x a = dens g J x a) ∧
      (∀ x, x ∉ tsupport φ → trT P (gPert φ g ε) x = trT P g x) ∧
      ∀ x ∈ Ω, VLe (JPert φ J ε x - J x) θ ∧ D2Le P g (gPert φ g ε) x θ ∧
        MLe ((gPert φ g ε x)⁻¹ - (g x)⁻¹) θ ∧
        MLe (L.resid τ (gPert φ g ε x) (energy P (gPert φ g ε) x) (JPert φ J ε x)
          - L.resid τ (g x) (energy P g x) (J x)) θ ∧
        |L.n (trT P (gPert φ g ε) x) - L.n (trT P g x)| ≤ θ ∧ |L.w (trT P (gPert φ g ε) x) - L.w (trT P g x)| ≤ θ := by
  have hdet : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (h.lorentz x hx).isUnit_det.ne_zero
  obtain ⟨ε₁, hε₁, h1⟩ := perturb P hΩ h hφ h0 hc hs (η := fun _ => θ) continuousOn_const fun _ _ => hθ
  set k : Pt m → Mat4 := fun x => φ x • g x with hk
  have hks : ContDiffOn ℝ ∞ k Ω := hφ.contDiffOn.smul h.smooth_g
  have hgp : ∀ ε, gPert φ g ε = fun y => g y + ε • k y := fun ε => by
    funext y; simp only [gPert, hk, add_smul, one_smul, mul_smul]
  have hoff : ∀ ε, ∀ x ∉ tsupport φ, gPert φ g ε =ᶠ[𝓝 x] g := fun ε x hx => by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    simp only [gPert, hy, Pi.zero_apply, mul_zero, add_zero, one_smul]
  have key : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ x ∈ tsupport φ, VLe (JPert φ J ε x - J x) θ ∧ D2Le P g (gPert φ g ε) x θ ∧
        MLe ((gPert φ g ε x)⁻¹ - (g x)⁻¹) θ ∧
        MLe (L.resid τ (gPert φ g ε x) (energy P (gPert φ g ε) x) (JPert φ J ε x)
          - L.resid τ (g x) (energy P g x) (J x)) θ ∧
        |L.n (trT P (gPert φ g ε) x) - L.n (trT P g x)| ≤ θ ∧
        |L.w (trT P (gPert φ g ε) x) - L.w (trT P g x)| ≤ θ := by
    refine hc.eventually_forall_of_forall_eventually fun x₀ hx₀ => ?_
    have hxΩ := hs hx₀
    have hN := hΩ.mem_nhds hxΩ
    have hmem := (h.strict x₀ hxΩ).mem
    obtain ⟨t1, t2⟩ := tendsto_perturb P hΩ h.smooth_g hks hxΩ (hdet x₀ hxΩ)
    have p1 : Tendsto (fun z : ℝ × Pt m => z.1) (𝓝 (0, x₀)) (𝓝 0) := continuous_fst.tendsto (0, x₀)
    have p2 : Tendsto (fun z : ℝ × Pt m => z.2) (𝓝 (0, x₀)) (𝓝 x₀) := continuous_snd.tendsto (0, x₀)
    have hφt : Tendsto (fun z : ℝ × Pt m => ((1 + z.1 * φ z.2) ^ 2)⁻¹) (𝓝 (0, x₀)) (𝓝 1) := by
      have h1 := ((tendsto_const_nhds (x := (1:ℝ))).add (p1.mul ((hφ.continuous.tendsto x₀).comp p2))).pow 2
      simpa using h1.inv₀ (by simp)
    have s3 : Tendsto (fun z : ℝ × Pt m => J z.2) (𝓝 (0, x₀)) (𝓝 (J x₀)) :=
      ((h.smooth_J.continuousOn.continuousAt hN).tendsto).comp p2
    have t3 : Tendsto (fun z : ℝ × Pt m => JPert φ J z.1 z.2) (𝓝 (0, x₀)) (𝓝 (J x₀)) := by
      simpa [JPert] using hφt.smul s3
    have s1 : Tendsto (fun z : ℝ × Pt m => g z.2) (𝓝 (0, x₀)) (𝓝 (g x₀)) :=
      ((h.smooth_g.continuousOn.continuousAt hN).tendsto).comp p2
    have hE := contDiffOn_energy P hΩ h.smooth_g hdet
    have s2 : Tendsto (fun z : ℝ × Pt m => energy P g z.2) (𝓝 (0, x₀)) (𝓝 (energy P g x₀)) :=
      ((hE.1.continuousOn.continuousAt hN).tendsto).comp p2
    have hI := L.isOpen_I.mem_nhds hmem
    have hw : Tendsto L.w (𝓝 (trT P g x₀)) (𝓝 (L.w (trT P g x₀))) :=
      ((L.smooth_ε.add L.smooth_p).continuousOn.continuousAt hI).tendsto
    have hn : Tendsto L.n (𝓝 (trT P g x₀)) (𝓝 (L.n (trT P g x₀))) :=
      (L.smooth_n.continuousOn.continuousAt hI).tendsto
    have c1 : Tendsto (fun z : ℝ × Pt m => trT P (fun y => g y + z.1 • k y) z.2) (𝓝 (0, x₀)) (𝓝 (trT P g x₀)) :=
      tendsto_gtr t1 t2
    have c2 : Tendsto (fun z : ℝ × Pt m => trT P g z.2) (𝓝 (0, x₀)) (𝓝 (trT P g x₀)) := tendsto_gtr s1 s2
    have e1 : ∀ᶠ z : ℝ × Pt m in 𝓝 (0, x₀), ∀ a, |JPert φ J z.1 z.2 a - J z.2 a| ≤ θ :=
      Filter.eventually_all.2 fun a => close_of_tendsto (tendsto_pi_nhds.1 t3 a) (tendsto_pi_nhds.1 s3 a) hθ
    have e2 : ∀ᶠ z : ℝ × Pt m in 𝓝 (0, x₀), ∀ c d a b, |z.1 * pd P c (pd P d fun y => k y a b) z.2| ≤ θ :=
      Filter.eventually_all.2 fun c => Filter.eventually_all.2 fun d => Filter.eventually_all.2 fun a =>
        Filter.eventually_all.2 fun b => by
          have hF := contDiffOn_pd P hΩ (contDiffOn_pd P hΩ (contDiffOn_entry hks a b) d) c
          have := (p1.mul (((hF.continuousOn.continuousAt hN).tendsto).comp p2)).abs
          rw [zero_mul, abs_zero] at this
          filter_upwards [this.eventually (gt_mem_nhds hθ)] with z hz using hz.le
    have e3 := closeM_of_tendsto (tendsto_matInv t1 (hdet x₀ hxΩ)) (tendsto_matInv s1 (hdet x₀ hxΩ)) hθ
    have e4 := closeM_of_tendsto (tendsto_resid L τ hmem (hdet x₀ hxΩ) t1 t2 t3)
      (tendsto_resid L τ hmem (hdet x₀ hxΩ) s1 s2 s3) hθ
    have e5 := close_of_tendsto (hn.comp c1) (hn.comp c2) hθ
    have e6 := close_of_tendsto (hw.comp c1) (hw.comp c2) hθ
    filter_upwards [p2.eventually hN, e1, e2, e3, e4, e5, e6] with z z0 z1 z2 z3 z4 z5 z6
    rw [hgp]
    refine ⟨z1, fun c d a b => ?_, z3, z4, z5, z6⟩
    have := (jets_perturb P hΩ h.smooth_g hks z.1 z0).2 c d a b
    simp only [j2] at this
    rw [this, add_sub_cancel_left]
    exact z2 c d a b
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 key
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hεε => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h1 ε hε (hεε.trans (min_le_left _ _))
  have hin : ε ∈ Metric.closedBall (0:ℝ) ε₂ := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hε]; exact hεε.trans (min_le_right _ _)
  refine ⟨a1, a2, a3, fun x hx => (energy_congr P (hoff ε x hx)).2, fun x hx => ?_⟩
  by_cases hxS : x ∈ tsupport φ
  · exact hball hin x hxS
  · have b1 := hoff ε x hxS
    have b2 : JPert φ J ε x = J x := by simp [JPert, image_eq_zero_of_notMem_tsupport hxS]
    obtain ⟨b3, b4⟩ := energy_congr P b1
    have z0 : ∀ a b, |(0 : Mat4) a b| ≤ θ := fun a b => by simpa using hθ.le
    refine ⟨fun a => ?_, fun c d a b => ?_, ?_, ?_, ?_, ?_⟩
    · rw [b2, sub_self]; simpa using hθ.le
    · have h2 : pd P c (pd P d fun y => gPert φ g ε y a b) x = pd P c (pd P d fun y => g y a b) x :=
        pd_congr P (b1.eventuallyEq_nhds.mono fun y hy => pd_congr P (hy.mono fun z hz => by
          show gPert φ g ε z a b = g z a b
          rw [hz]))
      rw [h2, sub_self, abs_zero]; exact hθ.le
    · rw [b1.eq_of_nhds, sub_self]; exact z0
    · rw [b1.eq_of_nhds, b2, b3, sub_self]; exact z0
    · rw [b4, sub_self, abs_zero]; exact hθ.le
    · rw [b4, sub_self, abs_zero]; exact hθ.le

/-- The bounds `Val` after a small change, with `M + 1` instead of `M`. -/
lemma val_perturb {L : Law} {M θ t t' : ℝ} (h1 : θ ≤ 1) (h2 : θ ≤ M⁻¹ - (M + 1)⁻¹) {g g' : Mat4} {J J' : Vec4}
    (h : L.Val M g J t) (ht' : t' ∈ L.I) (a1 : MLe (g' - g) θ) (a2 : MLe (g'⁻¹ - g⁻¹) θ) (a3 : VLe (J' - J) θ)
    (a4 : |L.n t' - L.n t| ≤ θ) (a5 : |L.w t' - L.w t| ≤ θ) : L.Val (M + 1) g' J' t' := by
  have key : ∀ {u v : ℝ}, |v - u| ≤ θ → |u| ≤ M → |v| ≤ M + 1 := fun {u v} k1 k2 => by
    have := abs_sub_abs_le_abs_sub v u; linarith
  have n1 := abs_le.1 a4
  have n2 := abs_le.1 a5
  exact ⟨fun a b => key (a1 a b) (h.g_le a b), fun a b => key (a2 a b) (h.inv_le a b), fun a => key (a3 a) (h.J_le a), ht',
    by linarith [h.n_ge], by linarith [h.n_le], by linarith [h.w_ge], by linarith [h.w_le]⟩

/-- **The state of the next stage may be changed.** The data `StageEst` of a stage hold for the changed state with
`M' + 1`, twice the accuracy, and the additional compact set `tsupport φ`. -/
theorem StageEst.perturb {L : Law} {Ω L₀ S₁ S₂ : Set (Pt m)} {M' τ' e s : ℝ} {g g' : Pt m → Mat4}
    {J J' : Pt m → Vec4} (h : StageEst P L Ω L₀ S₁ S₂ M' τ' e s g J g' J') (hL₀ : L₀ ⊆ Ω) (hS₁ : S₁ ⊆ Ω)
    {φ : Pt m → ℝ} {ε θ : ℝ} (hθe : θ ≤ e)
    (h1 : θ ≤ 1) (h2 : θ ≤ M'⁻¹ - (M' + 1)⁻¹) (a1 : StrictSub P L Ω (gPert φ g' ε) (JPert φ J' ε))
    (a2 : ∀ x ∈ Ω, C1Le P g' (gPert φ g' ε) x θ ∧ |trT P (gPert φ g' ε) x - trT P g' x| ≤ θ)
    (a3 : ∀ x a, dens (gPert φ g' ε) (JPert φ J' ε) x a = dens g' J' x a)
    (a4 : ∀ x, x ∉ tsupport φ → trT P (gPert φ g' ε) x = trT P g' x)
    (a5 : ∀ x ∈ Ω, VLe (JPert φ J' ε x - J' x) θ ∧ D2Le P g' (gPert φ g' ε) x θ ∧
        MLe ((gPert φ g' ε x)⁻¹ - (g' x)⁻¹) θ ∧
        MLe (L.resid τ' (gPert φ g' ε x) (energy P (gPert φ g' ε) x) (JPert φ J' ε x)
          - L.resid τ' (g' x) (energy P g' x) (J' x)) θ ∧
        |L.n (trT P (gPert φ g' ε) x) - L.n (trT P g' x)| ≤ θ ∧
        |L.w (trT P (gPert φ g' ε) x) - L.w (trT P g' x)| ≤ θ) :
    StageEst P L Ω L₀ S₁ (S₂ ∪ tsupport φ) (M' + 1) τ' (2 * e) s g J (gPert φ g' ε) (JPert φ J' ε) := by
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h
  have tri : ∀ {u v w a b : ℝ}, |w - v| ≤ b → |v - u| ≤ a → |w - u| ≤ a + b := fun {u v w a b} p q => by
    have := abs_sub_le w v u; linarith
  have tri2 : ∀ {u v w : ℝ}, |w - v| ≤ θ → |v - u| ≤ e → |w - u| ≤ 2 * e := fun {u v w} p q =>
    (tri p q).trans (by linarith)
  have tri3 : ∀ {u v w : ℝ}, |w - v| ≤ θ → |v - u| ≤ s + e → |w - u| ≤ s + 2 * e := fun {u v w} p q =>
    (tri p q).trans (by linarith)
  have hoff : ∀ x, x ∉ tsupport φ → gPert φ g' ε x = g' x ∧ JPert φ J' ε x = J' x := fun x hx => by
    simp [gPert, JPert, image_eq_zero_of_notMem_tsupport hx]
  refine ⟨a1, ⟨a1.smooth_g, a1.smooth_J, a1.lorentz, fun x hx => ?_, fun x hx => ⟨fun a b => ?_, fun c a b => ?_⟩, ?_⟩,
    fun x hx => tri2 (a2 x hx).2 (k3 x hx), fun x hx => ?_, fun x hx => ⟨?_, fun a b => ?_⟩, fun x hx => ⟨fun a => ?_,
    fun c d a b => ?_⟩⟩
  · obtain ⟨o1, o2⟩ := hoff x fun h' => hx (Or.inr h')
    obtain ⟨o3, o4⟩ := k2.off x fun h' => hx (Or.inl h')
    exact ⟨o1.trans o3, o2.trans o4⟩
  · exact tri2 ((a2 x hx).1.1 a b) ((k2.close x hx).1 a b)
  · exact tri2 ((a2 x hx).1.2 c a b) ((k2.close x hx).2 c a b)
  · obtain ⟨β, b1, b2, b3, b4, b5⟩ := k2.current
    refine ⟨β, b1, b2, fun x hx => b3 x fun h' => hx (Or.inl h'), fun x a b => ?_, fun x hx a => by
      rw [a3]; exact b5 x hx a⟩
    have := b4 x a b
    have := (abs_nonneg _).trans this
    linarith
  · exact (a4 x fun h' => hx (Or.inr h')).trans (k4 x fun h' => hx (Or.inl h'))
  · have hxΩ := hS₁ hx
    obtain ⟨c1, -, c3, -, c5, c6⟩ := a5 x hxΩ
    exact val_perturb h1 h2 (k5 x hx).1 (a1.strict x hxΩ).mem (a2 x hxΩ).1.1 c3 c1 c5 c6
  · have h3 := (a5 x (hS₁ hx)).2.2.2.1 a b
    have h4 := (k5 x hx).2 a b
    rw [Matrix.sub_apply] at h3
    have := abs_sub_abs_le_abs_sub (L.resid τ' (gPert φ g' ε x) (energy P (gPert φ g' ε) x) (JPert φ J' ε x) a b)
      (L.resid τ' (g' x) (energy P g' x) (J' x) a b)
    linarith
  · exact tri3 ((a5 x (hL₀ hx)).1 a) ((k6 x hx).1 a)
  · exact tri3 ((a5 x (hL₀ hx)).2.1 c d a b) ((k6 x hx).2 c d a b)

end Loc
end Flexibility
