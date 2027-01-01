import Flex.LocalMain
import Flex.LocalFine
import Flex.Oriented

/-!
# Theorem E: a tree of solutions

`tree_solutions`: a strict subsolution on `Ω` and a smooth `φ ≥ 0`, `φ ≠ 0` with compact support in `Ω` have a family
of exact solutions as in Theorem A, indexed by all sequences `σ : ℕ → Bool`, that coincide outside the support of `φ`
and have pairwise different volumes `∫_{supp φ} √|det g|`.

Proof. The state number `n` depends on the first `n` terms of `σ`. In every stage each of the `2^n` states has two
successors. All new states are changed by `g ↦ (1 + ε φ) g` with small `ε`, such that their volumes become different;
the accuracy of all later stages is chosen so high that the volumes stay different (`stage_tree`).
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Loc

variable {m : ℕ} (P : Fin 4 → Pt m)

/-! ## The volume density -/

/-- The volume density `√|det A|`. -/
def dV (A : Mat4) : ℝ := √|A.det|

lemma dV_nonneg (A : Mat4) : 0 ≤ dV A := Real.sqrt_nonneg _

lemma dV_pos {A : Mat4} (h : IsLorentzian A) : 0 < dV A := Real.sqrt_pos.2 (abs_pos.2 h.isUnit_det.ne_zero)

lemma dV_cont : Continuous dV :=
  Real.continuous_sqrt.comp (continuous_iff_continuousAt.2 fun A => (tendsto_det (tendsto_id (x := 𝓝 A)))).abs

/-- Metrics that are close to `g` have a volume density that is close to that of `g`. -/
lemma exists_dV_radius {Ω : Set (Pt m)} {g : Pt m → Mat4} (hg : ContinuousOn g Ω) {δ : Pt m → ℝ}
    (hδ : ContinuousOn δ Ω) (hδ0 : ∀ x ∈ Ω, 0 < δ x) :
    ∃ r : Pt m → ℝ, ContinuousOn r Ω ∧ ∀ x ∈ Ω, 0 < r x ∧ ∀ A : Mat4, MLe (A - g x) (r x) → |dV A - dV (g x)| ≤ δ x := by
  refine exists_continuous_radius (p := fun x r => ∀ A : Mat4, MLe (A - g x) r → |dV A - dV (g x)| ≤ δ x)
    (fun x _ r s hrs h A hA => h A (hA.mono hrs)) fun x₀ hx₀ => ?_
  refine near_metric (Z := ℝ × ℝ) (ζ := fun y => (dV (g y), δ y)) (q := fun z => |dV z.1 - z.2.1| ≤ z.2.2) ?_ (hg x₀ hx₀)
    ((dV_cont.continuousAt.comp_continuousWithinAt (hg x₀ hx₀)).prodMk (hδ x₀ hx₀))
  have h1 : Continuous fun z : Mat4 × ℝ × ℝ => |dV z.1 - z.2.1| :=
    ((dV_cont.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).abs
  have h2 : Continuous fun z : Mat4 × ℝ × ℝ => z.2.2 := continuous_snd.comp continuous_snd
  filter_upwards [(h1.tendsto _).eventually_lt (h2.tendsto (g x₀, dV (g x₀), δ x₀)) (by simpa using hδ0 x₀ hx₀)] with z hz
    using hz.le

/-- The volume of the support of `φ` in the metric `(1 + ε φ) g` increases strictly with `ε`. -/
lemma vol_gPert_lt {φ : Pt m → ℝ} (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x) (hne : ∃ x, φ x ≠ 0)
    (hc : IsCompact (tsupport φ)) {g : Pt m → Mat4} (hg : ContinuousOn g (tsupport φ))
    (hL : ∀ x ∈ tsupport φ, IsLorentzian (g x)) {ε ε' : ℝ} (hε : 0 ≤ ε) (hεε : ε < ε') :
    ∫ x in tsupport φ, dV (gPert φ g ε x) < ∫ x in tsupport φ, dV (gPert φ g ε' x) := by
  have hpos : ∀ e, 0 ≤ e → ∀ x, 0 < 1 + e * φ x := fun e he x => by have := mul_nonneg he (h0 x); linarith
  have hε' : 0 ≤ ε' := hε.trans hεε.le
  have hint : ∀ e, IntegrableOn (fun x => dV (gPert φ g e x)) (tsupport φ) := fun e =>
    (dV_cont.comp_continuousOn (((continuous_const.add (continuous_const.mul hφ)).continuousOn).smul hg)).integrableOn_compact hc
  have h2 : ∀ x, dV (gPert φ g ε' x) - dV (gPert φ g ε x) = (ε' - ε) * φ x * (2 + ε * φ x + ε' * φ x) * dV (g x) :=
    fun x => by
      rw [show dV (gPert φ g ε' x) = (1 + ε' * φ x) ^ 2 * dV (g x) from sqrt_det_smul (hpos ε' hε' x) (g x),
        show dV (gPert φ g ε x) = (1 + ε * φ x) ^ 2 * dV (g x) from sqrt_det_smul (hpos ε hε x) (g x)]
      ring
  have h3 : 0 < ε' - ε := sub_pos.2 hεε
  have h4 : ∀ x, 0 < 2 + ε * φ x + ε' * φ x := fun x => by have := hpos ε hε x; have := hpos ε' hε' x; linarith
  have h1 : 0 < ∫ x in tsupport φ, (dV (gPert φ g ε' x) - dV (gPert φ g ε x)) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (f := fun x => dV (gPert φ g ε' x) - dV (gPert φ g ε x))
      ?_ ((hint ε').sub (hint ε))).2 ?_
    · refine Eventually.of_forall fun x => ?_
      show 0 ≤ dV (gPert φ g ε' x) - dV (gPert φ g ε x)
      rw [h2]
      have := h4 x; have := h0 x; have := dV_nonneg (g x)
      positivity
    · have h5 : Function.support φ ⊆ Function.support (fun x => dV (gPert φ g ε' x) - dV (gPert φ g ε x)) ∩ tsupport φ :=
        fun x hx => by
          have h7 : x ∈ tsupport φ := subset_tsupport φ hx
          refine ⟨?_, h7⟩
          rw [Function.mem_support, h2]
          have h6 : 0 < φ x := lt_of_le_of_ne (h0 x) (Ne.symm hx)
          have := h4 x
          have := dV_pos (hL x h7)
          positivity
      obtain ⟨x, hx⟩ := hne
      exact (hφ.isOpen_support.measure_pos volume ⟨x, hx⟩).trans_le (measure_mono h5)
  rw [integral_sub (hint ε') (hint ε)] at h1
  linarith

/-- Finitely many injective functions on `(0, ε₀]` take different values at suitable points. -/
lemma exists_distinct {o : Type} [Fintype o] {ε₀ : ℝ} (hε₀ : 0 < ε₀) {v : o → ℝ → ℝ}
    (hv : ∀ i, Set.InjOn (v i) (Set.Ioc 0 ε₀)) :
    ∃ e : o → ℝ, (∀ i, 0 < e i ∧ e i ≤ ε₀) ∧ Function.Injective fun i => v i (e i) := by
  classical
  have key : ∀ s : Finset o, ∃ e : o → ℝ, (∀ i, 0 < e i ∧ e i ≤ ε₀) ∧ Set.InjOn (fun i => v i (e i)) (s : Set o) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ε₀, fun _ => ⟨hε₀, le_rfl⟩, by simp⟩
    | insert a s ha ih =>
      obtain ⟨e, h1, h2⟩ := ih
      have hinf : (v a '' Set.Ioc 0 ε₀).Infinite := (Set.Ioc_infinite hε₀).image (hv a)
      obtain ⟨_, ⟨t, ht, rfl⟩, h4⟩ := hinf.exists_notMem_finset (s.image fun i => v i (e i))
      have h5 : ∀ i ∈ s, Function.update e a t i = e i := fun i hi =>
        Function.update_of_ne (fun h' : i = a => ha (by rwa [h'] at hi)) _ _
      refine ⟨Function.update e a t, fun i => ?_, ?_⟩
      · by_cases hi : i = a
        · subst hi; rw [Function.update_self]; exact ht
        · rw [Function.update_of_ne hi]; exact h1 i
      · rw [Finset.coe_insert]
        refine (Set.injOn_insert (by simpa using ha)).2 ⟨fun i hi j hj hij => ?_, ?_⟩
        · simp only [h5 i hi, h5 j hj] at hij
          exact h2 hi hj hij
        · rintro ⟨i, hi, hij⟩
          simp only [h5 i hi, Function.update_self] at hij
          exact h4 (Finset.mem_image.2 ⟨i, hi, hij⟩)
  obtain ⟨e, h1, h2⟩ := key Finset.univ
  exact ⟨e, h1, fun i j hij => h2 (by simp) (by simp) hij⟩

/-! ## One stage of the tree -/

variable {o : Type}

/-- **One stage of the tree.** As `stage_family`, with two additions: the volume densities on the support of `φ` change
by at most `θ`, and the new states have pairwise different volumes of the support of `φ`. -/
theorem stage_tree (hP : Dirs P) (L : Law) : ∃ (om : ℝ → ℝ → ℝ) (K : ℝ → ℝ), IsConst K ∧
    ∀ (Ω : Set (Pt m)) (Ks : ℕ → Set (Pt m)) (ρ φ : Pt m → ℝ), IsOpen Ω → Ks 0 = ∅ →
    (∀ q, IsCompact (Ks q)) → (∀ q, Ks q ⊆ interior (Ks (q + 1))) → (∀ q, Ks q ⊆ Ω) → ContinuousOn ρ Ω →
    (∀ x ∈ Ω, 0 < ρ x) → ContDiff ℝ ∞ φ → (∀ x, 0 ≤ φ x) → (∃ x, φ x ≠ 0) → IsCompact (tsupport φ) → tsupport φ ⊆ Ω →
    ∀ {o : Type} [Fintype o] [Nonempty o] (q : ℕ) (s : FamState o m) (θ : ℝ), 0 < θ →
    GoodF P L Ω (Ω \ tsupport φ) om K Ks q s →
    ∃ s' : FamState o m, GoodF P L Ω (Ω \ tsupport φ) om K Ks (q + 1) s' ∧
      (∀ i, Next P Ω ρ Ks q (s.at i) (s'.at i)) ∧
      (∀ i, ∀ x ∈ tsupport φ, |dV (s'.1 i x) - dV (s.1 i x)| ≤ θ) ∧
      Function.Injective fun i => ∫ x in tsupport φ, dV (s'.1 i x) := by
  obtain ⟨om, K, hK, hom, step⟩ := master_step_family P hP L
  refine ⟨om, K, hK, ?_⟩
  intro Ω Ks ρ φ hΩ h0 hKc hKi hKΩ hρ hρ0 hφ hφ0 hφne hφc hφΩ o _ _ q s θ hθ hs
  obtain ⟨hg, hsame⟩ := hs
  have hV : IsOpen (Ω \ tsupport φ) := hΩ.sdiff (isClosed_tsupport φ)
  have hp : ∀ n : ℕ, (0:ℝ) < (1 / 2) ^ n := fun n => by positivity
  have hp1 : ∀ n : ℕ, ((1:ℝ) / 2) ^ n ≤ 1 := fun n => pow_le_one₀ (by norm_num) (by norm_num)
  have hsub : Ks (q - 1) ⊆ interior (Ks q) := by
    cases q with
    | zero => simp [h0]
    | succ q => exact hKi q
  have i₀ : o := Classical.arbitrary o
  have g1 : 1 ≤ s.2.2.1 := (hg i₀).one_le
  have g2 : 0 < s.2.2.2 := (hg i₀).pos
  have g3 : K s.2.2.1 * √s.2.2.2 ≤ (1 / 2) ^ q := (hg i₀).small
  obtain ⟨S₂, M', τ₀, hS₂, hS₂Ω, hM', hτ₀, H⟩ := step (o := o) Ω (Ω \ tsupport φ) s.1 s.2.1 (Ks (q - 1)) (Ks q)
    (Ks (q + 1)) s.2.2.1 s.2.2.2 hΩ hV Set.sdiff_subset (fun i => (hg i).sub) hsame (hKc _) (hKc _) (hKc _) hsub
    ((hKi q).trans interior_subset) (hKΩ _) g1 g2 (g3.trans (hp1 q)) (fun i x hx => ⟨(hg i).val x hx, (hg i).near x hx⟩)
  have hM'0 : 0 < M' := by linarith
  have hM1 : 1 ≤ M' + 1 := by linarith
  obtain ⟨τ', hτ'0, hτ'1, hτ'2, hτ'3⟩ := exists_small_tau (hK.2 (M' + 1)) (hp (q + 1)) hτ₀
  have hS' : IsCompact (S₂ ∪ tsupport φ) := hS₂.union hφc
  have hS'Ω : S₂ ∪ tsupport φ ⊆ Ω := Set.union_subset hS₂Ω hφΩ
  obtain ⟨c, hc, hcρ⟩ := hS'.exists_forall_le' (hρ.mono hS'Ω) (a := 0) (fun x hx => hρ0 x (hS'Ω hx))
  -- closeness that keeps the volume density
  choose r hrc hr using fun i => exists_dV_radius (δ := fun _ => θ) (hg i).sub.smooth_g.continuousOn continuousOn_const
    fun _ _ => hθ
  obtain ⟨r₁, hr₁c, hr₁0, hr₁⟩ := exists_common_radius hrc fun i x hx => (hr i x hx).1
  obtain ⟨c', hc', hcr⟩ := exists_pos_lower hφc (hr₁c.mono hφΩ) fun x hx => hr₁0 x (hφΩ hx)
  have hom' := hom (M' + 1) τ' hM1 hτ'0
  set e : ℝ := min (om (M' + 1) τ') (min ((1 / 2) ^ (q + 2) * c) (min ((1 / 2) ^ (q + 1)) c')) with he
  have he0 : 0 < e := lt_min hom' (lt_min (mul_pos (hp _) hc) (lt_min (hp _) hc'))
  have e1 : e ≤ om (M' + 1) τ' := min_le_left _ _
  have e2 : e ≤ (1 / 2) ^ (q + 2) * c := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : e ≤ (1 / 2) ^ (q + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : e ≤ c' := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨g', J', h1, h2⟩ := H τ' (e / 2) hτ'0 hτ'1 (half_pos he0)
  -- the change
  have hMi : 0 < M'⁻¹ - (M' + 1)⁻¹ := sub_pos.2 (inv_strictAnti₀ hM'0 (by linarith))
  set t : ℝ := min (e / 2) (min 1 (M'⁻¹ - (M' + 1)⁻¹)) with ht
  have ht0 : 0 < t := lt_min (half_pos he0) (lt_min one_pos hMi)
  choose ε₁ hε₁ hpert using fun i => perturb_fine P hΩ (h1 i).1 hφ hφ0 hφc hφΩ τ' ht0
  obtain ⟨ε₀, hε₀, hε₀1⟩ := exists_lower ε₁ hε₁
  obtain ⟨ε, hε, hinj⟩ := exists_distinct hε₀ (v := fun i ε => ∫ x in tsupport φ, dV (gPert φ (g' i) ε x)) fun i => by
    have hmono : StrictMonoOn (fun ε => ∫ x in tsupport φ, dV (gPert φ (g' i) ε x)) (Set.Ioc 0 ε₀) :=
      fun a ha b _ hab => vol_gPert_lt hφ.continuous hφ0 hφne hφc ((h1 i).1.smooth_g.continuousOn.mono hφΩ)
        (fun x hx => (h1 i).1.lorentz x (hφΩ hx)) ha.1.le hab
    exact hmono.injOn
  have hst : ∀ i, StageEst P L Ω (Ks (q - 1)) (Ks (q + 1)) (S₂ ∪ tsupport φ) (M' + 1) τ' e (K s.2.2.1 * √s.2.2.2)
      (s.1 i) (s.2.1 i) (gPert φ (g' i) (ε i)) (JPert φ (J' i) (ε i)) := fun i => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := hpert i (ε i) (hε i).1.le ((hε i).2.trans (hε₀1 i))
    have := StageEst.perturb P (h1 i) (hKΩ _) (hKΩ _) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) a1 a2 a3 a4 a5
    rwa [mul_div_cancel₀ e two_ne_zero] at this
  have key := fun i => stage_core P hρ0 (hg i) hS' hM1 hτ'0 hτ'2 hτ'3 hcρ e1 e2 e3 (hst i)
  refine ⟨(fun i => gPert φ (g' i) (ε i), fun i => JPert φ (J' i) (ε i), M' + 1, τ'),
    ⟨fun i => (key i).1, fun i j x hx => ?_⟩, fun i => (key i).2, fun i x hx => ?_, hinj⟩
  · have h3 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx.2
    obtain ⟨h4, h5⟩ := h2 i j x hx
    exact ⟨by simp only [gPert, h3, h4, mul_zero], by simp only [JPert, h3, h5, mul_zero]⟩
  · have hxΩ := hφΩ hx
    exact (hr i x hxΩ).2 _ (((hst i).2.1.close x hxΩ).1.mono (e4.trans ((hcr x hx).trans (hr₁ i x hxΩ))))

/-! ## The tree -/

/-- Dependent choice. -/
lemma exists_dep_seq {X : ℕ → Type} (x₀ : X 0) {R : ∀ n, X n → X (n + 1) → Prop} (h : ∀ n x, ∃ y, R n x y) :
    ∃ x : ∀ n, X n, x 0 = x₀ ∧ ∀ n, R n (x n) (x (n + 1)) := by
  choose F hF using h
  exact ⟨fun n => Nat.rec x₀ (fun n x => F n x) n, rfl, fun n => hF n _⟩

/-- The first `n` terms of a sequence. -/
def pre (σ : ℕ → Bool) (n : ℕ) : Fin n → Bool := fun k => σ k

/-- The first `n` of `n + 1` terms. -/
def cut {n : ℕ} (i : Fin (n + 1) → Bool) : Fin n → Bool := fun k => i k.castSucc

lemma cut_pre (σ : ℕ → Bool) (n : ℕ) : cut (pre σ (n + 1)) = pre σ n := rfl

lemma exists_pre_ne {σ σ' : ℕ → Bool} (h : σ ≠ σ') : ∃ n, pre σ n ≠ pre σ' n := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  exact ⟨k + 1, fun h' => hk (congrFun h' ⟨k, k.lt_succ_self⟩)⟩

/-- **A tree of solutions.** `(g₀, J₀)` is a strict subsolution on `Ω`, `η` a positive continuous function on `Ω`,
`φ ≥ 0` a smooth function with compact support in `Ω` that is not zero. There are exact solutions `(g σ, u σ)`, one for
each sequence `σ : ℕ → Bool`, all as in Theorem A for `(g₀, J₀)` and `η`, that coincide outside the support of `φ`,
metric and velocity, such that the volumes `∫_{supp φ} √|det (g σ)|` are pairwise different. -/
theorem tree_solutions (hP : Dirs P) (L : Law) {Ω : Set (Pt m)} {g₀ : Pt m → Mat4} {J₀ : Pt m → Vec4} {η : Pt m → ℝ}
    (hΩ : IsOpen Ω) (h : StrictSub P L Ω g₀ J₀) (hη : ContinuousOn η Ω) (hη0 : ∀ x ∈ Ω, 0 < η x) {φ : Pt m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφne : ∃ x, φ x ≠ 0) (hφc : IsCompact (tsupport φ))
    (hφΩ : tsupport φ ⊆ Ω) :
    ∃ (g : (ℕ → Bool) → Pt m → Mat4) (u : (ℕ → Bool) → Pt m → Vec4) (B : (ℕ → Bool) → Pt m → Mat4),
      (∀ σ, Conclusion P L Ω g₀ J₀ η (g σ) (u σ) (B σ)) ∧
      (∀ σ σ', ∀ x ∈ Ω \ tsupport φ, g σ x = g σ' x ∧ u σ x = u σ' x) ∧
      Function.Injective fun σ => ∫ x in tsupport φ, dV (g σ x) := by
  obtain ⟨om, K, hK, step⟩ := stage_tree P hP L
  obtain ⟨Ks, hK0, hKc, hKi, hKΩ, hex⟩ := exists_exhaustion hΩ
  obtain ⟨r, hrc, hr, hsafe⟩ := safe_radius L h.smooth_g.continuousOn
    (contDiffOn_energy P hΩ h.smooth_g fun x hx => (h.lorentz x hx).isUnit_det.ne_zero).2.continuousOn
    h.lorentz (fun x hx => (h.strict x hx).mem)
  set ρ : Pt m → ℝ := fun x => min (r x) (η x) with hρ
  have hρc : ContinuousOn ρ Ω := hrc.inf hη
  have hρ0 : ∀ x ∈ Ω, 0 < ρ x := fun x hx => lt_min (hr x hx).1 (hη0 x hx)
  obtain ⟨τ₁, t1, -, t2, t3⟩ := exists_small_tau (hK.2 1) one_pos one_pos
  set V := Ω \ tsupport φ with hV
  set μ : ℝ := volume.real (tsupport φ) with hμ
  have hμ0 : 0 ≤ μ := measureReal_nonneg
  -- the states with their accuracies
  let X : ℕ → Type := fun n =>
    {s : FamState (Fin n → Bool) m × ℝ // GoodF P L Ω V om K Ks n s.1 ∧ 0 < s.2}
  have hg0 : GoodF P L Ω V om K Ks 0 ((fun _ => g₀, fun _ => J₀, 1, τ₁) : FamState (Fin 0 → Bool) m) :=
    ⟨fun i => ⟨h, le_rfl, t1, by simpa [FamState.at] using t2, by simpa [FamState.at] using t3, by simp [hK0], by simp [hK0],
      by simp [hK0]⟩, fun i j x _ => ⟨rfl, rfl⟩⟩
  let x₀ : X 0 := ⟨((fun _ => g₀, fun _ => J₀, 1, τ₁), 1), hg0, one_pos⟩
  let R : ∀ n, X n → X (n + 1) → Prop := fun n x y =>
    (∀ i, Next P Ω ρ Ks n (x.1.1.at (cut i)) (y.1.1.at i)) ∧
    (∀ i, ∀ z ∈ tsupport φ, |dV (y.1.1.1 i z) - dV (x.1.1.1 (cut i) z)| ≤ x.1.2) ∧ y.1.2 ≤ x.1.2 / 2 ∧
    ∀ i j, i ≠ j → 8 * y.1.2 * (μ + 1) ≤ |(∫ z in tsupport φ, dV (y.1.1.1 i z)) - ∫ z in tsupport φ, dV (y.1.1.1 j z)|
  have hR : ∀ n x, ∃ y, R n x y := by
    rintro n ⟨⟨s, θ⟩, hs, hθ⟩
    obtain ⟨s', k1, k2, k3, k4⟩ := step Ω Ks ρ φ hΩ hK0 hKc hKi hKΩ hρc hρ0 hφ hφ0 hφne hφc hφΩ (o := Fin (n + 1) → Bool) n
      (fun i => s.1 (cut i), fun i => s.2.1 (cut i), s.2.2.1, s.2.2.2) θ hθ
      ⟨fun i => hs.1 (cut i), fun i j => hs.2 (cut i) (cut j)⟩
    obtain ⟨δ, hδ, hδ'⟩ := exists_lower (fun q : {q : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) // q.1 ≠ q.2} =>
      |(∫ z in tsupport φ, dV (s'.1 q.1.1 z)) - ∫ z in tsupport φ, dV (s'.1 q.1.2 z)|) fun q =>
        abs_pos.2 (sub_ne_zero.2 (k4.ne q.2))
    have hθ' : 0 < min (θ / 2) (δ / (8 * (μ + 1))) := lt_min (half_pos hθ) (by positivity)
    refine ⟨⟨(s', min (θ / 2) (δ / (8 * (μ + 1)))), k1, hθ'⟩, k2, k3, min_le_left _ _, fun i j hij => ?_⟩
    refine le_trans ?_ (hδ' ⟨(i, j), hij⟩)
    have h1 : min (θ / 2) (δ / (8 * (μ + 1))) ≤ δ / (8 * (μ + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    show 8 * min (θ / 2) (δ / (8 * (μ + 1))) * (μ + 1) ≤ δ
    linarith
  obtain ⟨x, hx0, hx⟩ := exists_dep_seq x₀ hR
  have hhalf : ∀ n : ℕ, 2 * ((1:ℝ) / 2) ^ (n + 1) = (1 / 2) ^ n := fun n => by rw [pow_succ]; ring
  -- the branch of `σ`
  let G : (ℕ → Bool) → ℕ → Pt m → Mat4 := fun σ n => (x n).1.1.1 (pre σ n)
  let J : (ℕ → Bool) → ℕ → Pt m → Vec4 := fun σ n => (x n).1.1.2.1 (pre σ n)
  have hG0 : ∀ σ, G σ 0 = g₀ := fun σ => by
    show (x 0).1.1.1 (pre σ 0) = g₀
    rw [hx0]
  have hJ0 : ∀ σ, J σ 0 = J₀ := fun σ => by
    show (x 0).1.1.2.1 (pre σ 0) = J₀
    rw [hx0]
  have hgood : ∀ σ n, Good P L Ω om K Ks n ((x n).1.1.at (pre σ n)) := fun σ n => (x n).2.1.1 (pre σ n)
  have hnext : ∀ σ n, Next P Ω ρ Ks n ((x n).1.1.at (pre σ n)) ((x (n + 1)).1.1.at (pre σ (n + 1))) := fun σ n =>
    (hx n).1 (pre σ (n + 1))
  have key : ∀ σ, ∃ g' u B, Conclusion P L Ω g₀ J₀ η g' u B ∧
      (∀ z ∈ Ω, Tendsto (fun n => G σ n z) atTop (𝓝 (g' z))) ∧
      ∀ z ∈ Ω, Tendsto (fun n => J σ n z) atTop (𝓝 (current P L g' u z)) := fun σ => by
    choose β b1 b2 b3 b4 using fun n => (hnext σ n).pot
    have k := limit_solution_tendsto P hP L hΩ hKi hKΩ hex (ρ := ρ) (η := η)
      (g := G σ) (J := J σ) (τ := fun n => (x n).1.1.2.2.2) hρ0
      (fun x hx => (min_le_left _ _).trans (hr x hx).2)
      (fun x hx => min_le_right _ _) (fun n => (hgood σ n).sub)
      (fun x hx g' t h1 h2 h3 => by
        rw [hG0] at h2 h3
        exact hsafe x hx g' t h1 (h2.mono (min_le_left _ _)) (h3.trans (min_le_left _ _)))
      (fun n => (hgood σ n).pos) (fun n => (hgood σ n).le) (fun n => (hgood σ n).err)
      (fun n => (hnext σ n).close) (fun n => (hnext σ n).trace)
      (fun n x hx => ((hnext σ (n + 1)).cur x hx).mono (hhalf n).le)
      (fun n x hx c d a b => ((hnext σ (n + 1)).d2 x hx c d a b).trans (hhalf n).le) b1 b2 b3 b4
    rwa [hG0, hJ0] at k
  choose g u B hC hg hJ using key
  refine ⟨g, u, B, hC, fun σ σ' => ?_, fun σ σ' hσ => ?_⟩
  · have hVo : IsOpen V := hΩ.sdiff (isClosed_tsupport φ)
    have hsame : ∀ n, ∀ z ∈ V, G σ n z = G σ' n z ∧ J σ n z = J σ' n z := fun n z hz =>
      (x n).2.1.2 (pre σ n) (pre σ' n) z hz
    have e1 : ∀ z ∈ V, g σ z = g σ' z := fun z hz =>
      tendsto_nhds_unique (hg σ z hz.1) ((hg σ' z hz.1).congr fun n => (hsame n z hz).1.symm)
    intro z hz
    refine ⟨e1 z hz, ?_⟩
    have e2 : current P L (g σ) (u σ) z = current P L (g σ') (u σ') z :=
      tendsto_nhds_unique (hJ σ z hz.1) ((hJ σ' z hz.1).congr fun n => (hsame n z hz).2.symm)
    have e3 : trT P (g σ) z = trT P (g σ') z :=
      (energy_congr P (by filter_upwards [hVo.mem_nhds hz] with y hy using e1 y hy)).2
    have hn := L.n_pos _ ((hC σ').trace_mem z hz.1)
    simp only [current, e3] at e2
    exact smul_right_injective _ hn.ne' e2
  · -- the volumes
    by_contra hne
    obtain ⟨n, hn⟩ := exists_pre_ne hne
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := by
      cases n with
      | zero => exact absurd (funext fun k => k.elim0) hn
      | succ k => exact ⟨k, rfl⟩
    have hθ0 : ∀ k, 0 < (x k).1.2 := fun k => (x k).2.2
    have hθk : ∀ k, (x (n + 1 + k)).1.2 ≤ (1 / 2) ^ (k + 2) * (4 * (x (n + 1)).1.2) := fun k => by
      induction k with
      | zero => norm_num; linarith
      | succ k ih =>
        have h1 := (hx (n + 1 + k)).2.2.1
        calc (x (n + 1 + (k + 1))).1.2 ≤ (x (n + 1 + k)).1.2 / 2 := h1
          _ ≤ (1 / 2) ^ (k + 2) * (4 * (x (n + 1)).1.2) / 2 := by linarith
          _ = _ := by ring
    have hbd : ∀ σ : ℕ → Bool, ∀ z ∈ tsupport φ, |dV (g σ z) - dV (G σ (n + 1) z)| ≤ 4 * (x (n + 1)).1.2 := fun σ z hz => by
      have hθ := hθ0 (n + 1)
      refine limit_bound (u := fun k => dV (G σ (n + 1 + k) z)) (by linarith) (fun k => ?_) ?_
      · exact ((hx (n + 1 + k)).2.1 (pre σ (n + 1 + k + 1)) z hz).trans (hθk k)
      · refine (dV_cont.tendsto _).comp ((hg σ z (hφΩ hz)).comp ?_)
        exact tendsto_atTop_mono (fun k => Nat.le_add_left k (n + 1)) tendsto_id
    have hcK : ∀ {F : Pt m → Mat4}, ContinuousOn F Ω → IntegrableOn (fun z => dV (F z)) (tsupport φ) := fun hF =>
      (dV_cont.comp_continuousOn (hF.mono hφΩ)).integrableOn_compact hφc
    have hvol : ∀ σ : ℕ → Bool, |(∫ z in tsupport φ, dV (g σ z)) - ∫ z in tsupport φ, dV (G σ (n + 1) z)|
        ≤ 4 * (x (n + 1)).1.2 * μ := fun σ => by
      rw [← integral_sub (hcK (hC σ).metric_C2.continuousOn) (hcK (F := G σ (n + 1)) (hgood σ (n + 1)).sub.smooth_g.continuousOn)]
      exact norm_setIntegral_le_of_norm_le_const (μ := volume) (s := tsupport φ)
        (f := fun z => dV (g σ z) - dV (G σ (n + 1) z)) hφc.measure_lt_top (hbd σ)
    have h1 := hvol σ
    have h2 := hvol σ'
    have h3 := (hx n).2.2.2 (pre σ (n + 1)) (pre σ' (n + 1)) hn
    have hσ' : (∫ z in tsupport φ, dV (g σ z)) = ∫ z in tsupport φ, dV (g σ' z) := hσ
    rw [hσ', abs_sub_comm] at h1
    have h4 := abs_sub_le (∫ z in tsupport φ, dV (G σ (n + 1) z)) (∫ z in tsupport φ, dV (g σ' z))
      (∫ z in tsupport φ, dV (G σ' (n + 1) z))
    have h5 := hθ0 (n + 1)
    have h6 : 8 * (x (n + 1)).1.2 * (μ + 1) ≤ 8 * (x (n + 1)).1.2 * μ := by
      refine h3.trans (h4.trans ?_)
      linarith
    nlinarith

end Loc
end Flexibility
