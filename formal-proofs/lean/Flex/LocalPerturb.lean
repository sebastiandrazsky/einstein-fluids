import Flex.Point
import Flex.Jet

/-!
# Theorem E: a strict subsolution can be changed inside a ball

For a strict subsolution `(g, J)` and a smooth function `φ` with compact support in `Ω`,
`g_ε = (1 + ε φ) g`, `J_ε = (1 + ε φ)⁻² J` is a strict subsolution for small `|ε|` (`perturb`). The density
`√|g| J^a` does not change, so `∇_a J^a = 0` is preserved; the conditions (2.3) are open; the change is small in `C¹`
and in the trace `t`, and there is none outside the support of `φ`.
-/

open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Loc

variable {m : ℕ} (P : Fin 4 → Pt m)

/-! ## The energy tensor of `g + ε h` -/

lemma pd_perturb {F G : Pt m → ℝ} {x : Pt m} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (ε : ℝ)
    (a : Fin 4) : pd P a (fun y => F y + ε * G y) x = pd P a F x + ε * pd P a G x := by
  rw [pd_add P hF (hG.const_mul ε), pd_const_mul P ε hG]

/-- The jets of `g + ε h` are affine in `ε`. -/
lemma jets_perturb {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g h : Pt m → Mat4} (hg : ContDiffOn ℝ ∞ g Ω)
    (hh : ContDiffOn ℝ ∞ h Ω) (ε : ℝ) {x : Pt m} (hx : x ∈ Ω) :
    (∀ d a b, j1 P (fun y => g y + ε • h y) x d a b = j1 P g x d a b + ε * j1 P h x d a b) ∧
    ∀ c d a b, j2 P (fun y => g y + ε • h y) x c d a b = j2 P g x c d a b + ε * j2 P h x c d a b := by
  have hd : ∀ {F : Pt m → ℝ}, ContDiffOn ℝ ∞ F Ω → ∀ y ∈ Ω, DifferentiableAt ℝ F y := fun {F} hF y hy =>
    (hF.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have h1 : ∀ y ∈ Ω, ∀ d a b, pd P d (fun y => (g y + ε • h y) a b) y
      = pd P d (fun y => g y a b) y + ε * pd P d (fun y => h y a b) y := fun y hy d a b =>
    pd_perturb P (hd (contDiffOn_entry hg a b) y hy) (hd (contDiffOn_entry hh a b) y hy) ε d
  refine ⟨h1 x hx, fun c d a b => ?_⟩
  have h2 : pd P c (pd P d fun y => (g y + ε • h y) a b) x
      = pd P c (fun y => pd P d (fun y => g y a b) y + ε * pd P d (fun y => h y a b) y) x :=
    pd_congr P (by filter_upwards [hΩ.mem_nhds hx] with y hy using h1 y hy d a b)
  exact h2.trans (pd_perturb P (hd (contDiffOn_pd P hΩ (contDiffOn_entry hg a b) d) x hx)
    (hd (contDiffOn_pd P hΩ (contDiffOn_entry hh a b) d) x hx) ε c)

/-- Metric, first derivatives and energy tensor of `g + ε h` at `x` are continuous in `(ε, x)` at `(0, x₀)`. -/
theorem tendsto_perturb {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g h : Pt m → Mat4} (hg : ContDiffOn ℝ ∞ g Ω)
    (hh : ContDiffOn ℝ ∞ h Ω) {x₀ : Pt m} (hx₀ : x₀ ∈ Ω) (hd : (g x₀).det ≠ 0) :
    Tendsto (fun z : ℝ × Pt m => g z.2 + z.1 • h z.2) (𝓝 (0, x₀)) (𝓝 (g x₀)) ∧
    Tendsto (fun z : ℝ × Pt m => energy P (fun y => g y + z.1 • h y) z.2) (𝓝 (0, x₀)) (𝓝 (energy P g x₀)) := by
  have hN := hΩ.mem_nhds hx₀
  have t1 : Tendsto (fun z : ℝ × Pt m => z.1) (𝓝 (0, x₀)) (𝓝 0) := (continuous_fst.tendsto (0, x₀))
  have t2 : Tendsto (fun z : ℝ × Pt m => z.2) (𝓝 (0, x₀)) (𝓝 x₀) := (continuous_snd.tendsto (0, x₀))
  have hlin : ∀ {F G : Pt m → ℝ}, ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ G Ω →
      Tendsto (fun z : ℝ × Pt m => F z.2 + z.1 * G z.2) (𝓝 (0, x₀)) (𝓝 (F x₀)) := fun {F G} hF hG => by
    have k1 := ((hF.continuousOn.continuousAt hN).tendsto).comp t2
    have k2 := ((hG.continuousOn.continuousAt hN).tendsto).comp t2
    simpa using k1.add (t1.mul k2)
  have s0 : Tendsto (fun z : ℝ × Pt m => g z.2 + z.1 • h z.2) (𝓝 (0, x₀)) (𝓝 (g x₀)) :=
    tendsto_mat.2 fun a b => hlin (contDiffOn_entry hg a b) (contDiffOn_entry hh a b)
  have hΩ' : ∀ᶠ z : ℝ × Pt m in 𝓝 (0, x₀), z.2 ∈ Ω := t2.eventually hN
  have s1 : Tendsto (fun z : ℝ × Pt m => j1 P (fun y => g y + z.1 • h y) z.2) (𝓝 (0, x₀)) (𝓝 (j1 P g x₀)) := by
    refine tendsto_pi_nhds.2 fun d => tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    refine (hlin (contDiffOn_pd P hΩ (contDiffOn_entry hg a b) d)
      (contDiffOn_pd P hΩ (contDiffOn_entry hh a b) d)).congr' ?_
    filter_upwards [hΩ'] with z hz using ((jets_perturb P hΩ hg hh z.1 hz).1 d a b).symm
  have s2 : Tendsto (fun z : ℝ × Pt m => j2 P (fun y => g y + z.1 • h y) z.2) (𝓝 (0, x₀)) (𝓝 (j2 P g x₀)) := by
    refine tendsto_pi_nhds.2 fun c => tendsto_pi_nhds.2 fun d => tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    refine (hlin (contDiffOn_pd P hΩ (contDiffOn_pd P hΩ (contDiffOn_entry hg a b) d) c)
      (contDiffOn_pd P hΩ (contDiffOn_pd P hΩ (contDiffOn_entry hh a b) d) c)).congr' ?_
    filter_upwards [hΩ'] with z hz using ((jets_perturb P hΩ hg hh z.1 hz).2 c d a b).symm
  refine ⟨s0, ?_⟩
  rw [energy_eq_jet P ((hg.contDiffAt hN).of_le (WithTop.coe_le_coe.2 le_top)) hd]
  have s3 := (jetT_continuousAt (z := (g x₀, j1 P g x₀, j2 P g x₀)) hd).tendsto.comp
    (s0.prodMk_nhds (s1.prodMk_nhds s2))
  refine s3.congr' ?_
  have hdet : ∀ᶠ z : ℝ × Pt m in 𝓝 (0, x₀), (g z.2 + z.1 • h z.2).det ≠ 0 :=
    (tendsto_det s0).eventually (isOpen_ne.mem_nhds hd)
  filter_upwards [hΩ', hdet] with z hz hz'
  refine (energy_eq_jet P (g := fun y => g y + z.1 • h y) ?_ hz').symm
  exact ((hg.add (hh.const_smul z.1)).contDiffAt (hΩ.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)

/-! ## The conditions (2.3) are open -/

/-- Positive definiteness is an open condition on symmetric matrices. -/
lemma posDef_eventually {A₀ : Mat4} (h : A₀.PosDef) : ∀ᶠ A in 𝓝 A₀, A.IsSymm → A.PosDef := by
  have hK : IsCompact (Metric.sphere (0 : Vec4) 1) := isCompact_sphere _ _
  have hcont : Continuous fun z : Mat4 × Vec4 => z.2 ⬝ᵥ z.1 *ᵥ z.2 := by
    simp only [dotProduct, mulVec]; fun_prop
  have h1 : ∀ᶠ A in 𝓝 A₀, ∀ x ∈ Metric.sphere (0 : Vec4) 1, 0 < x ⬝ᵥ A *ᵥ x := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    refine hcont.continuousAt.eventually (lt_mem_nhds ?_)
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    simpa using h.dotProduct_mulVec_pos hx0
  filter_upwards [h1] with A hA hsymm
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsymm, ?_⟩
  intro x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 := hA (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h2
  rw [star_trivial]
  have h3 := inv_pos.2 hn
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h2 h3.le) h3.le

/-- The conditions of a strict subsolution at one point are open, for symmetric values. -/
theorem strictAt_eventually {X : Type*} {l : Filter X} (L : Law) {g₀ T₀ : Mat4} {J₀ : Vec4} (h : L.StrictAt g₀ T₀ J₀)
    (hd : g₀.det ≠ 0) {g T : X → Mat4} {J : X → Vec4} (hg : Tendsto g l (𝓝 g₀)) (hT : Tendsto T l (𝓝 T₀))
    (hJ : Tendsto J l (𝓝 J₀)) : ∀ᶠ z in l, (g z).IsSymm → (T z).IsSymm → L.StrictAt (g z) (T z) (J z) := by
  have ht := tendsto_gtr hg hT
  have hI := L.isOpen_I.mem_nhds h.mem
  have hp := (L.smooth_p.continuousOn.continuousAt hI).tendsto.comp ht
  have hε := (L.smooth_ε.continuousOn.continuousAt hI).tendsto.comp ht
  have hn := (L.smooth_n.continuousOn.continuousAt hI).tendsto.comp ht
  have hn0 : L.n (gtr g₀ T₀) ^ 2 ≠ 0 := (pow_pos (L.n_pos _ h.mem) 2).ne'
  have hκ : Tendsto (fun z => L.κ (gtr (g z) (T z))) l (𝓝 (L.κ (gtr g₀ T₀))) :=
    (hε.add hp).div (hn.pow 2) hn0
  have hip := tendsto_ip hg hJ hJ
  have hA : Tendsto (fun z => L.A (g z) (T z) (J z)) l (𝓝 (L.A g₀ T₀ J₀)) :=
    (hT.sub (hp.smul (tendsto_matInv hg hd))).sub (hκ.smul (tendsto_dyad hJ))
  have hlen : Tendsto (fun z => tlen (g z) (J z)) l (𝓝 (tlen g₀ J₀)) :=
    (Real.continuous_sqrt.tendsto _).comp hip.neg
  filter_upwards [hip.eventually (gt_mem_nhds h.timelike), ht.eventually hI, hA.eventually (posDef_eventually h.posDef),
    hn.eventually_lt hlen h.flow] with z h1 h2 h3 h4 s1 s2
  exact ⟨h1, h2, h3 ((s2.sub ((inv_isSymm s1).smul _)).sub ((dyad_isSymm _).smul _)), h4⟩

/-! ## The conformal change -/

/-- A positive multiple of a Lorentzian form is Lorentzian. -/
lemma lorentzian_smul {g : Mat4} (hg : IsLorentzian g) {c : ℝ} (hc : 0 < c) : IsLorentzian (c • g) := by
  have h : ∀ u v, ip (c • g) u v = c * ip g u v := fun u v => by
    simp only [ip_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  obtain ⟨u, h1, h2⟩ := hg.exists_timelike
  refine ⟨hg.symm.smul c, u, ?_, fun v hv hv0 => ?_⟩
  · rw [h]; exact mul_neg_of_pos_of_neg hc h1
  · rw [h] at hv ⊢
    exact mul_pos hc (h2 v ((mul_eq_zero.1 hv).resolve_left hc.ne') hv0)

/-- The volume density of `c g`. -/
lemma sqrt_det_smul {c : ℝ} (hc : 0 < c) (g : Mat4) : √|(c • g).det| = c ^ 2 * √|g.det| := by
  rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_pos (pow_pos hc 4), show c ^ 4 = (c ^ 2) ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- The changed metric. -/
def gPert (φ : Pt m → ℝ) (g : Pt m → Mat4) (ε : ℝ) (x : Pt m) : Mat4 := (1 + ε * φ x) • g x
/-- The changed current. -/
def JPert (φ : Pt m → ℝ) (J : Pt m → Vec4) (ε : ℝ) (x : Pt m) : Vec4 := ((1 + ε * φ x) ^ 2)⁻¹ • J x

/-- **The change of a strict subsolution inside the support of `φ`.** For `0 ≤ ε ≤ ε₀` the pair `(g_ε, J_ε)` is a
strict subsolution, `|g_ε - g|, |∂g_ε - ∂g|, |t_ε - t| ≤ η` for a given positive continuous `η`, and the density of the
current is the old one. -/
theorem perturb {L : Law} {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J : Pt m → Vec4}
    (h : StrictSub P L Ω g J) {φ : Pt m → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ x, 0 ≤ φ x) (hc : IsCompact (tsupport φ))
    (hs : tsupport φ ⊆ Ω) {η : Pt m → ℝ} (hη : ContinuousOn η Ω) (hη0 : ∀ x ∈ Ω, 0 < η x) :
    ∃ ε₀ > 0, ∀ ε, 0 ≤ ε → ε ≤ ε₀ → StrictSub P L Ω (gPert φ g ε) (JPert φ J ε) ∧
      (∀ x ∈ Ω, C1Le P g (gPert φ g ε) x (η x) ∧ |trT P (gPert φ g ε) x - trT P g x| ≤ η x) ∧
      ∀ x a, dens (gPert φ g ε) (JPert φ J ε) x a = dens g J x a := by
  have hdet : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (h.lorentz x hx).isUnit_det.ne_zero
  obtain ⟨c, hc0, hcη⟩ := exists_pos_lower hc (hη.mono hs) fun x hx => hη0 x (hs hx)
  set k : Pt m → Mat4 := fun x => φ x • g x with hk
  have hks : ContDiffOn ℝ ∞ k Ω := hφ.contDiffOn.smul h.smooth_g
  have hgp : ∀ ε, gPert φ g ε = fun y => g y + ε • k y := fun ε => by
    funext y; simp only [gPert, hk, add_smul, one_smul, mul_smul]
  -- the open conditions near the support
  have key : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ x ∈ tsupport φ, 0 ≤ ε →
      L.StrictAt (gPert φ g ε x) (energy P (gPert φ g ε) x) (JPert φ J ε x) ∧ C1Le P g (gPert φ g ε) x c ∧
      |trT P (gPert φ g ε) x - trT P g x| ≤ c := by
    refine hc.eventually_forall_of_forall_eventually fun x₀ hx₀ => ?_
    have hxΩ := hs hx₀
    have hN := hΩ.mem_nhds hxΩ
    obtain ⟨t1, t2⟩ := tendsto_perturb P hΩ h.smooth_g hks hxΩ (hdet x₀ hxΩ)
    have p1 : Tendsto (fun z : ℝ × Pt m => z.1) (𝓝 (0, x₀)) (𝓝 0) := continuous_fst.tendsto (0, x₀)
    have p2 : Tendsto (fun z : ℝ × Pt m => z.2) (𝓝 (0, x₀)) (𝓝 x₀) := continuous_snd.tendsto (0, x₀)
    have hφt : Tendsto (fun z : ℝ × Pt m => ((1 + z.1 * φ z.2) ^ 2)⁻¹) (𝓝 (0, x₀)) (𝓝 1) := by
      have h1 := ((tendsto_const_nhds (x := (1:ℝ))).add (p1.mul ((hφ.continuous.tendsto x₀).comp p2))).pow 2
      simpa using h1.inv₀ (by simp)
    have t3 : Tendsto (fun z : ℝ × Pt m => JPert φ J z.1 z.2) (𝓝 (0, x₀)) (𝓝 (J x₀)) := by
      simpa [JPert] using hφt.smul (((h.smooth_J.continuousOn.continuousAt hN).tendsto).comp p2)
    have hE := contDiffOn_energy P hΩ h.smooth_g hdet
    have c2 : Tendsto (fun z : ℝ × Pt m => trT P g z.2) (𝓝 (0, x₀)) (𝓝 (trT P g x₀)) :=
      ((hE.2.continuousOn.continuousAt hN).tendsto).comp p2
    have c1 : Tendsto (fun z : ℝ × Pt m => trT P (fun y => g y + z.1 • k y) z.2) (𝓝 (0, x₀)) (𝓝 (trT P g x₀)) :=
      tendsto_gtr t1 t2
    have e1 : ∀ᶠ z : ℝ × Pt m in 𝓝 (0, x₀), |trT P (fun y => g y + z.1 • k y) z.2 - trT P g z.2| ≤ c := by
      have := (c1.sub c2).abs
      rw [sub_self, abs_zero] at this
      filter_upwards [this.eventually (gt_mem_nhds hc0)] with z hz using hz.le
    have small : ∀ {F : Pt m → ℝ}, ContDiffOn ℝ ∞ F Ω → ∀ᶠ z : ℝ × Pt m in 𝓝 (0, x₀), |z.1 * F z.2| ≤ c :=
      fun {F} hF => by
        have := (p1.mul (((hF.continuousOn.continuousAt hN).tendsto).comp p2)).abs
        rw [zero_mul, abs_zero] at this
        filter_upwards [this.eventually (gt_mem_nhds hc0)] with z hz using hz.le
    have e2 : ∀ᶠ z : ℝ × Pt m in 𝓝 (0, x₀), ∀ a b, |z.1 * k z.2 a b| ≤ c :=
      Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => small (contDiffOn_entry hks a b)
    have e3 : ∀ᶠ z : ℝ × Pt m in 𝓝 (0, x₀), ∀ d a b, |z.1 * pd P d (fun y => k y a b) z.2| ≤ c :=
      Filter.eventually_all.2 fun d => Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b =>
        small (contDiffOn_pd P hΩ (contDiffOn_entry hks a b) d)
    filter_upwards [strictAt_eventually L (h.strict x₀ hxΩ) (hdet x₀ hxΩ) t1 t2 t3, p2.eventually hN, e1, e2, e3]
      with z z1 z2 z3 z4 z5 hz
    have hpos : ∀ y, 0 < 1 + z.1 * φ y := fun y => by have := mul_nonneg hz (h0 y); linarith
    have hlz : ∀ y ∈ Ω, IsLorentzian (g y + z.1 • k y) := fun y hy => by
      have := lorentzian_smul (h.lorentz y hy) (hpos y)
      rwa [show (1 + z.1 * φ y) • g y = g y + z.1 • k y from congrFun (hgp z.1) y] at this
    rw [hgp]
    refine ⟨z1 (hlz _ z2).symm (energy_isSymm P ?_ ?_ (hlz _ z2).isUnit_det.ne_zero), ⟨fun a b => ?_, fun d a b => ?_⟩,
      z3⟩
    · exact ((h.smooth_g.add (hks.const_smul z.1)).contDiffAt (hΩ.mem_nhds z2)).of_le (WithTop.coe_le_coe.2 le_top)
    · filter_upwards [hΩ.mem_nhds z2] with y hy using (hlz y hy).symm
    · simpa using z4 a b
    · have := (jets_perturb P hΩ h.smooth_g hks z.1 z2).1 d a b
      simp only [j1] at this
      rw [this, add_sub_cancel_left]
      exact z5 d a b
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 key
  refine ⟨ε₀, hε₀, fun ε hε hεε => ?_⟩
  have hin : ε ∈ Metric.closedBall (0:ℝ) ε₀ := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hε]; exact hεε
  have K := hball hin
  have hpos : ∀ y, 0 < 1 + ε * φ y := fun y => by have := mul_nonneg hε (h0 y); linarith
  have hdens : ∀ x a, dens (gPert φ g ε) (JPert φ J ε) x a = dens g J x a := fun x a => by
    have := (hpos x).ne'
    simp only [dens, gPert, JPert, sqrt_det_smul (hpos x), Pi.smul_apply, smul_eq_mul]
    field_simp
  have hoff : ∀ x ∉ tsupport φ, gPert φ g ε =ᶠ[𝓝 x] g := fun x hx => by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    simp only [gPert, hy, Pi.zero_apply, mul_zero, add_zero, one_smul]
  refine ⟨⟨?_, ?_, fun x hx => lorentzian_smul (h.lorentz x hx) (hpos x), fun x hx => ?_, fun x hx => ?_⟩,
    fun x hx => ?_, hdens⟩
  · exact (contDiffOn_const.add (contDiffOn_const.mul hφ.contDiffOn)).smul h.smooth_g
  · exact (((contDiffOn_const.add (contDiffOn_const.mul hφ.contDiffOn)).pow 2).inv
      fun x _ => (pow_pos (hpos x) 2).ne').smul h.smooth_J
  · rw [← h.conserved x hx]
    simp only [divDens, hdens]
  · by_cases hxS : x ∈ tsupport φ
    · exact (K x hxS hε).1
    · have h1 := hoff x hxS
      have h2 : JPert φ J ε x = J x := by simp [JPert, image_eq_zero_of_notMem_tsupport hxS]
      rw [h1.eq_of_nhds, (energy_congr P h1).1, h2]
      exact h.strict x hx
  · by_cases hxS : x ∈ tsupport φ
    · obtain ⟨-, ⟨k1, k2⟩, k3⟩ := K x hxS hε
      have := hcη x hxS
      exact ⟨⟨k1.mono this, fun d a b => (k2 d a b).trans this⟩, k3.trans this⟩
    · have h1 := hoff x hxS
      refine ⟨⟨fun a b => ?_, fun d a b => ?_⟩, ?_⟩
      · rw [h1.eq_of_nhds]; simpa using (hη0 x hx).le
      · have h2 : pd P d (fun y => gPert φ g ε y a b) x = pd P d (fun y => g y a b) x :=
          pd_congr P (by filter_upwards [h1] with y hy; rw [hy])
        rw [h2]; simpa using (hη0 x hx).le
      · rw [(energy_congr P h1).2]; simpa using (hη0 x hx).le

end Loc
end Flexibility
