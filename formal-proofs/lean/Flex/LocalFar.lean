import Flex.Decomp
import Flex.LocalPatch

/-!
# Locality of one stage, part 2: the decomposition far from a fluid (G4b) for a finite family of states

The local decomposition near a point `x₀` is chosen as a function of the values `(g(x₀), A(x₀))`. So states that
coincide on `V` get the same vectors near every point of the closure of `V`; near the other points the balls do not
meet `V`.
-/

open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Loc

variable {m : ℕ} (P : Fin 4 → Pt m)

/-- Smoothness of the pointwise expressions of a strict subsolution. -/
theorem sub_smooth {L : Law} {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J : Pt m → Vec4}
    (h : StrictSub P L Ω g J) :
    ContDiffOn ℝ ∞ (fun x => L.A (g x) (energy P g x) (J x)) Ω ∧
    ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ + ((L.n (trT P g x)) ^ 2)⁻¹ • dyad (J x)) Ω ∧
    ∀ τ', ContDiffOn ℝ ∞ (fun x => L.resid τ' (g x) (energy P g x) (J x)) Ω ∧
      ContDiffOn ℝ ∞ (fun x => L.bfun τ' (trT P g x)) Ω := by
  have hd : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (h.lorentz x hx).isUnit_det.ne_zero
  obtain ⟨hE, ht⟩ := contDiffOn_energy P hΩ h.smooth_g hd
  have hI : Set.MapsTo (trT P g) Ω L.I := fun x hx => (h.strict x hx).mem
  have hn : ContDiffOn ℝ ∞ (fun x => L.n (trT P g x)) Ω := L.smooth_n.comp ht hI
  have hp : ContDiffOn ℝ ∞ (fun x => L.p (trT P g x)) Ω := L.smooth_p.comp ht hI
  have hε : ContDiffOn ℝ ∞ (fun x => L.ε (trT P g x)) Ω := L.smooth_ε.comp ht hI
  have hw : ContDiffOn ℝ ∞ (fun x => L.w (trT P g x)) Ω := hε.add hp
  have hn0 : ∀ x ∈ Ω, L.n (trT P g x) ^ 2 ≠ 0 := fun x hx => (pow_pos (L.n_pos _ (hI hx)) 2).ne'
  have hi := contDiffOn_inv h.smooth_g hd
  have hJ := contDiffOn_dyad h.smooth_J
  have hκ : ContDiffOn ℝ ∞ (fun x => L.κ (trT P g x)) Ω := hw.div (hn.pow 2) hn0
  have hA : ContDiffOn ℝ ∞ (fun x => L.A (g x) (energy P g x) (J x)) Ω := (hE.sub (hp.smul hi)).sub (hκ.smul hJ)
  have hD : ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ + ((L.n (trT P g x)) ^ 2)⁻¹ • dyad (J x)) Ω :=
    hi.add (((hn.pow 2).inv hn0).smul hJ)
  have hD' : ∀ τ' : ℝ, ContDiffOn ℝ ∞
      (fun x => τ' • ((g x)⁻¹ + ((L.n (trT P g x)) ^ 2)⁻¹ • dyad (J x))) Ω := fun τ' => hD.const_smul τ'
  exact ⟨hA, hD, fun τ' => ⟨hA.sub (hD' τ'), (hw.add contDiffOn_const).div (hn.pow 2) hn0⟩⟩

/-- Symmetry of `resid τ'`. -/
theorem resid_symm {L : Law} {Ω : Set (Pt m)} {g : Pt m → Mat4} {J : Pt m → Vec4}
    (h : StrictSub P L Ω g J) (τ' : ℝ) {x : Pt m} (hx : x ∈ Ω) :
    (L.resid τ' (g x) (energy P g x) (J x)).IsSymm := by
  have s1 : (L.A (g x) (energy P g x) (J x)).IsSymm := by
    have := (h.strict x hx).posDef.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  exact s1.sub (((inv_isSymm (h.lorentz x hx).symm).add ((dyad_isSymm _).smul _)).smul _)

/-- G4a (`local_decomp`) as a function of the values. -/
theorem local_decomp_fun : ∃ (f : Mat4 → Mat4 → Fin 44 → Vec4) (c : Mat4 → Mat4 → Fin 44 → Mat4 → ℝ)
    (M r : Mat4 → Mat4 → ℝ), ∀ g₀ A₀ : Mat4, A₀.PosDef → 0 < gtr g₀ A₀ → 1 ≤ M g₀ A₀ ∧ 0 < r g₀ A₀ ∧
      (∀ l, ContDiff ℝ ∞ (c g₀ A₀ l)) ∧
      ∀ g A : Mat4, A.IsSymm → MLe (g - g₀) (r g₀ A₀) → MLe (A - A₀) (r g₀ A₀) →
        A = ∑ l, c g₀ A₀ l A • dyad (f g₀ A₀ l) ∧
        ∀ l, 0 ≤ c g₀ A₀ l A ∧ c g₀ A₀ l A ≤ M g₀ A₀ ∧ VLe (f g₀ A₀ l) (M g₀ A₀) ∧
          (M g₀ A₀)⁻¹ ≤ ip g (f g₀ A₀ l) (f g₀ A₀ l) := by
  have h : ∀ g₀ A₀ : Mat4, ∃ (f : Fin 44 → Vec4) (c : Fin 44 → Mat4 → ℝ) (M r : ℝ), A₀.PosDef → 0 < gtr g₀ A₀ →
      1 ≤ M ∧ 0 < r ∧ (∀ l, ContDiff ℝ ∞ (c l)) ∧
      ∀ g A : Mat4, A.IsSymm → MLe (g - g₀) r → MLe (A - A₀) r →
        A = ∑ l, c l A • dyad (f l) ∧
        ∀ l, 0 ≤ c l A ∧ c l A ≤ M ∧ VLe (f l) M ∧ M⁻¹ ≤ ip g (f l) (f l) := by
    intro g₀ A₀
    by_cases h1 : A₀.PosDef ∧ 0 < gtr g₀ A₀
    · obtain ⟨f, c, M, r, h2⟩ := local_decomp h1.1 h1.2
      exact ⟨f, c, M, r, fun _ _ => h2⟩
    · exact ⟨0, 0, 0, 0, fun a b => absurd ⟨a, b⟩ h1⟩
  choose f c M r h2 using h
  exact ⟨f, c, M, r, h2⟩

/-- A finite smooth partition of unity on a compact set. -/
lemma partition {ι : Type} [Fintype ι] {S : Set (Pt m)} (hS : IsCompact S) (U : ι → Set (Pt m))
    (hU : ∀ i, IsOpen (U i)) (hSU : S ⊆ ⋃ i, U i) :
    ∃ χ : ι → Pt m → ℝ, (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i x, 0 ≤ χ i x) ∧ (∀ i, tsupport (χ i) ⊆ U i) ∧
      ∀ x ∈ S, ∑ i, χ i x = 1 := by
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ (Pt m)) hS.isClosed U hU hSU
  refine ⟨fun i x => f i x, fun i => (f i).contMDiff.contDiff, fun i x => f.nonneg i x, fun i => hf i,
    fun x hx => ?_⟩
  rw [← finsum_eq_sum_of_fintype]; exact f.sum_eq_one hx

/-- Finitely many positive numbers have a common positive lower bound. -/
lemma exists_lower' {ι : Type*} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i) : ∃ r₀ > 0, ∀ i, r₀ ≤ r i := by
  have h0 : 0 ≤ ∑ i, (r i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hr i)).le
  refine ⟨(1 + ∑ i, (r i)⁻¹)⁻¹, by positivity, fun i => inv_le_of_inv_le₀ (hr i) ?_⟩
  have := Finset.single_le_sum (f := fun i => (r i)⁻¹) (fun i _ => (inv_pos.2 (hr i)).le) (Finset.mem_univ i)
  linarith

/-- Finitely many numbers have a common upper bound `≥ 1`. -/
lemma exists_upper {ι : Type*} [Fintype ι] (M : ι → ℝ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ i, M i ≤ B :=
  ⟨1 + ∑ i, |M i|, by have := Finset.sum_nonneg fun (i : ι) (_ : i ∈ Finset.univ) => abs_nonneg (M i); linarith,
    fun i => by
      have := Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
      have := le_abs_self (M i)
      linarith⟩

/-- The bounds `Val` are monotone in the constant. -/
lemma val_mono {L : Law} {M M' : ℝ} {g : Mat4} {J : Vec4} {t : ℝ} (h : L.Val M g J t) (hM : 1 ≤ M) (hMM : M ≤ M') :
    L.Val M' g J t := by
  have h1 : M'⁻¹ ≤ M⁻¹ := inv_anti₀ (by linarith) hMM
  exact ⟨h.g_le.mono hMM, h.inv_le.mono hMM, h.J_le.mono hMM, h.mem, h1.trans h.n_ge, h.n_le.trans hMM,
    h1.trans h.w_ge, h.w_le.trans hMM⟩

variable {o : Type} [Fintype o]

/-- The values that coincide on `V`: the energy tensor included. -/
lemma Same.energy {V : Set (Pt m)} (hV : IsOpen V) {g g₂ : Pt m → Mat4} {J J₂ : Pt m → Vec4} (h : Same V g g₂ J J₂)
    {x : Pt m} (hx : x ∈ V) : energy P g x = energy P g₂ x ∧ trT P g x = trT P g₂ x :=
  energy_congr P (by filter_upwards [hV.mem_nhds hx] with y hy using (h y hy).1)

/-- **G4b for a finite family of states.** The number of terms, the supports and the bounds are common. The terms of
two states coincide on `V` if the states do. -/
theorem far_decomp_family {L : Law} {Ω V : Set (Pt m)} (hΩ : IsOpen Ω) (hV : IsOpen V)
    {g : o → Pt m → Mat4} {J : o → Pt m → Vec4} (h : ∀ i, StrictSub P L Ω (g i) (J i))
    (hs : ∀ i j, Same V (g i) (g j) (J i) (J j)) {S₁ : Set (Pt m)} (hS₁ : IsCompact S₁) (hS₁Ω : S₁ ⊆ Ω) :
    ∃ (N : ℕ) (S₂ : Set (Pt m)) (f : o → Fin N → Vec4) (M τ₀ : ℝ), IsCompact S₂ ∧ S₂ ⊆ Ω ∧ 1 ≤ M ∧ 0 < τ₀ ∧
      ∀ τ', 0 < τ' → τ' < τ₀ → ∃ C : o → Fin N → Pt m → ℝ, (∀ i, (∀ l, ContDiffOn ℝ ∞ (C i l) Ω) ∧
        (∀ l, tsupport (C i l) ⊆ S₂) ∧ (∀ x l, 0 ≤ C i l x) ∧
        (∀ x ∈ S₂, ∀ l, x ∈ tsupport (C i l) → VLe (f i l) M ∧ M⁻¹ ≤ ip (g i x) (f i l) (f i l)) ∧
        ∀ x ∈ S₁, L.resid τ' (g i x) (energy P (g i) x) (J i x)
          = L.bfun τ' (trT P (g i) x) • ∑ l, C i l x • dyad (f i l)) ∧
        ∀ i j l, SameTerm V (fun _ => f i l) (fun _ => f j l) (C i l) (C j l) := by
  classical
  obtain ⟨F, c, M, r, hF⟩ := local_decomp_fun
  let A : o → Pt m → Mat4 := fun i x => L.A (g i x) (energy P (g i) x) (J i x)
  have sA := fun i => (sub_smooth P hΩ (h i)).1
  have sD := fun i => (sub_smooth P hΩ (h i)).2.1
  have sR := fun i => (sub_smooth P hΩ (h i)).2.2
  have hF' := fun i x (hx : x ∈ Ω) => hF (g i x) (A i x) ((h i).strict x hx).posDef
    ((trace_stress_pos_iff L ((h i).lorentz x hx) ((h i).strict x hx).timelike ((h i).strict x hx).mem).2
      ((h i).strict x hx).flow)
  -- values at points of the closure of `V`
  have hcl : ∀ i j, ∀ x ∈ Ω, x ∈ closure V → g i x = g j x ∧ A i x = A j x := fun i j x hx hxV => by
    have hN := hΩ.mem_nhds hx
    have hf : (𝓝[V] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxV
    have t1 : ∀ i, Tendsto (g i) (𝓝[V] x) (𝓝 (g i x)) := fun i =>
      (((h i).smooth_g.continuousOn.continuousAt hN).tendsto).mono_left nhdsWithin_le_nhds
    have t2 : ∀ i, Tendsto (A i) (𝓝[V] x) (𝓝 (A i x)) := fun i =>
      (((sA i).continuousOn.continuousAt hN).tendsto).mono_left nhdsWithin_le_nhds
    constructor
    · refine tendsto_nhds_unique ((t1 i).congr' ?_) (t1 j)
      filter_upwards [self_mem_nhdsWithin] with y hy using (hs i j y hy).1
    · refine tendsto_nhds_unique ((t2 i).congr' ?_) (t2 j)
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [A, (hs i j y hy).1, (hs i j y hy).2, ((hs i j).energy P hV hy).1]
  -- the radius of the ball at `x₀`
  have hrad : ∀ x₀ ∈ Ω, ∃ ε > 0, Metric.closedBall x₀ ε ⊆ Ω ∧
      (x₀ ∉ closure V → ∀ x ∈ Metric.closedBall x₀ ε, x ∉ V) ∧
      ∀ i, ∀ x ∈ Metric.closedBall x₀ ε, MLe (g i x - g i x₀) (r (g i x₀) (A i x₀)) ∧
        MLe (A i x - A i x₀) (r (g i x₀) (A i x₀) / 2) := by
    intro x₀ hx₀
    have hN := hΩ.mem_nhds hx₀
    have e1 : ∀ᶠ x in 𝓝 x₀, ∀ i, MLe (g i x - g i x₀) (r (g i x₀) (A i x₀)) ∧
        MLe (A i x - A i x₀) (r (g i x₀) (A i x₀) / 2) := by
      refine Filter.eventually_all.2 fun i => ?_
      have hr := (hF' i x₀ hx₀).2.1
      simp only [MLe]
      refine Filter.Eventually.and ?_ ?_
      · refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
        have h1 := (contDiffOn_entry (h i).smooth_g a b).continuousOn.continuousAt hN
        filter_upwards [Metric.tendsto_nhds.1 h1.tendsto _ hr] with x hx
        rw [Real.dist_eq] at hx; exact hx.le
      · refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
        have h1 := (contDiffOn_entry (sA i) a b).continuousOn.continuousAt hN
        filter_upwards [Metric.tendsto_nhds.1 h1.tendsto _ (half_pos hr)] with x hx
        rw [Real.dist_eq] at hx; exact hx.le
    have e2 : ∀ᶠ x in 𝓝 x₀, x₀ ∉ closure V → x ∉ V := by
      by_cases hx : x₀ ∈ closure V
      · exact Filter.Eventually.of_forall fun x h => absurd hx h
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with x hx' _ hxV using hx' (subset_closure hxV)
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((e1.and e2).and hN)
    exact ⟨ε, hε, fun x hx => (hball hx).2, fun h x hx => (hball hx).1.2 h, fun i x hx => (hball hx).1.1 i⟩
  choose! ε hε hεΩ hεV hεA using hrad
  have hdec : ∀ i, ∀ x₀ ∈ Ω, ∀ x ∈ Metric.closedBall x₀ (ε x₀), ∀ B : Mat4, B.IsSymm →
      MLe (B - A i x) (r (g i x₀) (A i x₀) / 2) →
      B = ∑ l, c (g i x₀) (A i x₀) l B • dyad (F (g i x₀) (A i x₀) l) ∧
        ∀ l, 0 ≤ c (g i x₀) (A i x₀) l B ∧ c (g i x₀) (A i x₀) l B ≤ M (g i x₀) (A i x₀) ∧
          VLe (F (g i x₀) (A i x₀) l) (M (g i x₀) (A i x₀)) ∧
          (M (g i x₀) (A i x₀))⁻¹ ≤ ip (g i x) (F (g i x₀) (A i x₀) l) (F (g i x₀) (A i x₀) l) := by
    intro i x₀ hx₀ x hx B hB hBr
    refine (hF' i x₀ hx₀).2.2.2 (g i x) B hB (hεA x₀ hx₀ i x hx).1 fun a b => ?_
    have h2 := (hεA x₀ hx₀ i x hx).2 a b
    have h3 := hBr a b
    rw [Matrix.sub_apply] at h2 h3 ⊢
    have := abs_sub_le (B a b) (A i x a b) (A i x₀ a b)
    linarith
  obtain ⟨t, htS, htc⟩ := hS₁.elim_nhds_subcover (fun x => Metric.ball x (ε x)) fun x hx =>
    Metric.ball_mem_nhds x (hε x (hS₁Ω hx))
  have htΩ : ∀ k : t, (k : Pt m) ∈ Ω := fun k => hS₁Ω (htS k k.2)
  obtain ⟨χ, χ1, χ2, χ3, χ4⟩ := partition (ι := t) hS₁ (fun k => Metric.ball (k : Pt m) (ε k))
    (fun k => Metric.isOpen_ball) (by
      intro x hx
      obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 (htc hx)
      exact Set.mem_iUnion.2 ⟨⟨k, hk⟩, hxk⟩)
  have χ3' : ∀ k : t, tsupport (χ k) ⊆ Metric.closedBall (k : Pt m) (ε k) := fun k =>
    (χ3 k).trans Metric.ball_subset_closedBall
  set S₂ : Set (Pt m) := ⋃ k : t, Metric.closedBall (k : Pt m) (ε k) with hS₂
  have hS₂c : IsCompact S₂ := isCompact_iUnion fun k => isCompact_closedBall _ _
  have hS₂Ω : S₂ ⊆ Ω := Set.iUnion_subset fun k => hεΩ k (htΩ k)
  -- constants
  have hBex : ∀ i, ∃ B, 1 ≤ B ∧ ∀ x ∈ S₂, MLe ((g i x)⁻¹ + ((L.n (trT P (g i) x)) ^ 2)⁻¹ • dyad (J i x)) B := fun i => by
    have h1 : ∀ q : Fin 4 × Fin 4, ∃ B, 1 ≤ B ∧ ∀ x ∈ S₂,
        |((g i x)⁻¹ + ((L.n (trT P (g i) x)) ^ 2)⁻¹ • dyad (J i x)) q.1 q.2| ≤ B := fun q =>
      exists_bound hS₂c ((contDiffOn_entry (sD i) q.1 q.2).continuousOn.mono hS₂Ω)
    choose B hB1 hB using h1
    obtain ⟨B', h2, h3⟩ := exists_upper B
    exact ⟨B', h2, fun x hx a b => (hB (a, b) x hx).trans (h3 (a, b))⟩
  choose B₀ _ hB₀ using hBex
  obtain ⟨B, hB1, hBle⟩ := exists_upper B₀
  have hB : ∀ i, ∀ x ∈ S₂, MLe ((g i x)⁻¹ + ((L.n (trT P (g i) x)) ^ 2)⁻¹ • dyad (J i x)) B := fun i x hx =>
    (hB₀ i x hx).mono (hBle i)
  have hB0 : 0 < B := by linarith
  obtain ⟨r₀, hr₀, hr₀'⟩ := exists_lower' (fun q : o × t => r (g q.1 q.2) (A q.1 q.2) / 2) fun q =>
    half_pos (hF' q.1 q.2 (htΩ q.2)).2.1
  obtain ⟨M', hM'1, hM'⟩ := exists_upper fun q : o × t => M (g q.1 q.2) (A q.1 q.2)
  -- the residual tensor is close to `A` on `S₂`
  have hclose : ∀ τ', 0 < τ' → τ' < r₀ / B → ∀ i, ∀ k : t, ∀ x ∈ Metric.closedBall (k : Pt m) (ε k),
      MLe (L.resid τ' (g i x) (energy P (g i) x) (J i x) - A i x) (r (g i k) (A i k) / 2) := by
    intro τ' h1 h2 i k x hx a b
    have h3 := hB i x (Set.mem_iUnion.2 ⟨k, hx⟩) a b
    have h4 : (L.resid τ' (g i x) (energy P (g i) x) (J i x) - A i x) a b
        = -(τ' * ((g i x)⁻¹ + ((L.n (trT P (g i) x)) ^ 2)⁻¹ • dyad (J i x)) a b) := by
      simp only [A, Law.resid, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [sub_sub_cancel_left]; rfl
    rw [h4, abs_neg, abs_mul, abs_of_pos h1]
    calc τ' * _ ≤ r₀ / B * B := by gcongr
      _ = r₀ := by field_simp
      _ ≤ _ := hr₀' (i, k)
  let φ : Fin (Fintype.card (t × Fin 44)) ≃ t × Fin 44 := (Fintype.equivFin _).symm
  refine ⟨Fintype.card (t × Fin 44), S₂, fun i l => F (g i (φ l).1) (A i (φ l).1) (φ l).2, M', r₀ / B, hS₂c, hS₂Ω, hM'1,
    by positivity, fun τ' h1 h2 => ?_⟩
  have hb0 : ∀ i, ∀ x ∈ Ω, 0 < L.bfun τ' (trT P (g i) x) := fun i x hx => by
    have h3 := L.w_pos ((h i).strict x hx).mem
    have h4 := L.n_pos _ ((h i).strict x hx).mem
    exact div_pos (add_pos h3 h1) (pow_pos h4 2)
  have hdec' := fun i (k : t) x (hx : x ∈ Metric.closedBall (k : Pt m) (ε k)) => hdec i k (htΩ k) x hx
    (L.resid τ' (g i x) (energy P (g i) x) (J i x)) (resid_symm P (h i) τ' (hεΩ k (htΩ k) hx)) (hclose τ' h1 h2 i k x hx)
  let C₀ : o → t × Fin 44 → Pt m → ℝ := fun i l x => χ l.1 x * (c (g i l.1) (A i l.1) l.2
    (L.resid τ' (g i x) (energy P (g i) x) (J i x)) / L.bfun τ' (trT P (g i) x))
  have hsuppχ : ∀ i l, tsupport (C₀ i l) ⊆ tsupport (χ l.1) := fun i l =>
    closure_mono fun y hy => left_ne_zero_of_mul hy
  have hsupp : ∀ i l, tsupport (C₀ i l) ⊆ Metric.closedBall (l.1 : Pt m) (ε l.1) := fun i l =>
    (hsuppχ i l).trans (χ3' l.1)
  refine ⟨fun i l => C₀ i (φ l), fun i => ⟨fun l => ?_, fun l => (hsupp i (φ l)).trans
    (Set.subset_iUnion (fun k : t => Metric.closedBall (k : Pt m) (ε k)) (φ l).1), fun x l => ?_, fun x _ l hl => ?_,
    fun x hx => ?_⟩, fun i j l x hx => ?_⟩
  · exact (χ1 _).contDiffOn.mul ((((hF' i _ (htΩ (φ l).1)).2.2.1 _).comp_contDiffOn (sR i τ').1).div (sR i τ').2
      fun x hx => (hb0 i x hx).ne')
  · by_cases hx : x ∈ tsupport (χ (φ l).1)
    · have hxK := χ3' _ hx
      exact mul_nonneg (χ2 _ x) (div_nonneg ((hdec' i _ x hxK).2 (φ l).2).1 (hb0 i x (hεΩ _ (htΩ _) hxK)).le)
    · show 0 ≤ C₀ i (φ l) x
      simp only [C₀, image_eq_zero_of_notMem_tsupport hx, zero_mul, le_refl]
  · have h3 := (hdec' i _ x (hsupp i _ hl)).2 (φ l).2
    have h4 := hM' (i, (φ l).1)
    have h5 := (hF' i _ (htΩ (φ l).1)).1
    exact ⟨h3.2.2.1.mono h4, le_trans (inv_anti₀ (by linarith) h4) h3.2.2.2⟩
  · have hxΩ := hS₁Ω hx
    have hb := (hb0 i x hxΩ).ne'
    have h3 : ∑ l, C₀ i (φ l) x • dyad (F (g i (φ l).1) (A i (φ l).1) (φ l).2)
        = ∑ l : t × Fin 44, C₀ i l x • dyad (F (g i l.1) (A i l.1) l.2) :=
      Equiv.sum_comp φ fun l : t × Fin 44 => C₀ i l x • dyad (F (g i l.1) (A i l.1) l.2)
    rw [h3, Fintype.sum_prod_type]
    have h4 : ∀ k : t, ∑ l, C₀ i (k, l) x • dyad (F (g i k) (A i k) l)
        = (χ k x * (L.bfun τ' (trT P (g i) x))⁻¹) • L.resid τ' (g i x) (energy P (g i) x) (J i x) := by
      intro k
      by_cases hxk : x ∈ tsupport (χ k)
      · conv_rhs => rw [(hdec' i k x (χ3' k hxk)).1]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [smul_smul]; congr 1
        simp only [C₀]; ring
      · simp [C₀, image_eq_zero_of_notMem_tsupport hxk]
    rw [Finset.sum_congr rfl fun k _ => h4 k, ← Finset.sum_smul, ← Finset.sum_mul, χ4 x hx, one_mul, smul_smul,
      mul_inv_cancel₀ hb, one_smul]
  · -- the terms coincide on `V`
    by_cases hxχ : x ∈ tsupport (χ (φ l).1)
    · have h3 : ((φ l).1 : Pt m) ∈ closure V := by
        by_contra hcon
        exact hεV _ (htΩ _) hcon x (χ3' _ hxχ) hx
      obtain ⟨e1, e2⟩ := hcl i j _ (htΩ (φ l).1) h3
      obtain ⟨e3, e4⟩ := (hs i j).energy P hV hx
      refine ⟨?_, fun _ => by simp only [e1, e2]⟩
      simp only [C₀, e1, e2, e3, e4, (hs i j x hx).1, (hs i j x hx).2]
    · refine ⟨?_, fun h' => absurd (hsuppχ i (φ l) h') hxχ⟩
      simp only [C₀, image_eq_zero_of_notMem_tsupport hxχ, zero_mul]

end Loc
end Flexibility
