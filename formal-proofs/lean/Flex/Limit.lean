import Flex.Patch

/-!
# Group I: the limit
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

variable {m : ℕ} (P : Fin 4 → Pt m)

/-- **I1. Exhaustion** of an open set by compact sets, beginning with the empty set. -/
theorem exists_exhaustion {Ω : Set (Pt m)} (hΩ : IsOpen Ω) :
    ∃ Ks : ℕ → Set (Pt m), Ks 0 = ∅ ∧ (∀ q, IsCompact (Ks q)) ∧ (∀ q, Ks q ⊆ interior (Ks (q + 1))) ∧
      (∀ q, Ks q ⊆ Ω) ∧ ∀ x ∈ Ω, ∃ q, x ∈ interior (Ks q) := by
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let K : CompactExhaustion Ω := (CompactExhaustion.choice Ω).shiftr
  have hK0 : K 0 = ∅ := rfl
  have hstep : ∀ q, (Subtype.val '' K q : Set (Pt m)) ⊆ interior (Subtype.val '' K (q + 1)) := fun q =>
    (Set.image_mono (K.subset_interior_succ q)).trans
      (interior_maximal (Set.image_mono interior_subset) (hΩ.isOpenMap_subtype_val _ isOpen_interior))
  refine ⟨fun q => Subtype.val '' K q, by simp [hK0], fun q => (K.isCompact q).image continuous_subtype_val,
    hstep, fun q => ?_, fun x hx => ?_⟩
  · rintro _ ⟨y, _, rfl⟩; exact y.2
  · obtain ⟨q, hq⟩ := K.exists_mem ⟨x, hx⟩
    exact ⟨q + 1, hstep q ⟨_, hq, rfl⟩⟩

/-! Helper lemmas for I2. -/

/-- A symmetric matrix is its symmetric part. -/
lemma I2_symm_part {g : Mat4} (hg : g.IsSymm) : (2:ℝ)⁻¹ • (g + gᵀ) = g := by
  rw [hg.eq]; ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring

/-- The good pairs (metric, trace). -/
def I2_good (L : Law) : Set (Mat4 × ℝ) := {g : Mat4 | IsLorentzian ((2:ℝ)⁻¹ • (g + gᵀ))} ×ˢ L.I

lemma I2_isOpen (L : Law) : IsOpen (I2_good L) := IsLorentzian.isOpen_symm.prod L.isOpen_I

lemma I2_compl_nonempty (L : Law) : ((I2_good L)ᶜ).Nonempty := by
  refine ⟨((0 : Mat4), (0 : ℝ)), fun h => ?_⟩
  have h1 : IsLorentzian ((2:ℝ)⁻¹ • ((0 : Mat4) + (0 : Mat4)ᵀ)) := h.1
  obtain ⟨u, hu, _⟩ := h1.exists_timelike
  simp [ip] at hu

/-- **I2. Room around the initial values.** A positive continuous function `r ≤ 1` on `Ω` such that symmetric
matrices within `r` of `g₀` are Lorentzian and numbers within `r` of `t₀` are in `I`. Proof: distance of
`(g₀(x), t₀(x))` to the complement of an open set (`IsLorentzian.isOpen_symm`; the complement contains `(0, t)`). -/
theorem safe_radius (L : Law) {Ω : Set (Pt m)} {g₀ : Pt m → Mat4} {t₀ : Pt m → ℝ} (hg : ContinuousOn g₀ Ω)
    (ht : ContinuousOn t₀ Ω) (hl : ∀ x ∈ Ω, IsLorentzian (g₀ x)) (hI : ∀ x ∈ Ω, t₀ x ∈ L.I) :
    ∃ r : Pt m → ℝ, ContinuousOn r Ω ∧ (∀ x ∈ Ω, 0 < r x ∧ r x ≤ 1) ∧ ∀ x ∈ Ω, ∀ (g : Mat4) (t : ℝ), g.IsSymm →
      MLe (g - g₀ x) (r x) → |t - t₀ x| ≤ r x → IsLorentzian g ∧ t ∈ L.I := by
  have hmem : ∀ x ∈ Ω, (g₀ x, t₀ x) ∈ I2_good L := fun x hx =>
    ⟨by show IsLorentzian _; rw [I2_symm_part (hl x hx).symm]; exact hl x hx, hI x hx⟩
  have hpos : ∀ x ∈ Ω, 0 < Metric.infDist (g₀ x, t₀ x) (I2_good L)ᶜ := fun x hx =>
    ((I2_isOpen L).isClosed_compl.notMem_iff_infDist_pos (I2_compl_nonempty L)).1 fun h => h (hmem x hx)
  refine ⟨fun x => min 1 (Metric.infDist (g₀ x, t₀ x) (I2_good L)ᶜ / 2), ?_, fun x hx => ⟨?_, min_le_left _ _⟩,
    fun x hx g t hs h1 h2 => ?_⟩
  · exact continuousOn_const.inf
      (((Metric.continuous_infDist_pt _).comp_continuousOn (hg.prodMk ht)).div_const 2)
  · exact lt_min one_pos (half_pos (hpos x hx))
  · have hr0 : 0 ≤ min 1 (Metric.infDist (g₀ x, t₀ x) (I2_good L)ᶜ / 2) :=
      (lt_min one_pos (half_pos (hpos x hx))).le
    have hd : dist (g₀ x, t₀ x) (g, t) < Metric.infDist (g₀ x, t₀ x) (I2_good L)ᶜ := by
      refine lt_of_le_of_lt ?_ (half_lt_self (hpos x hx))
      refine le_trans ?_ (min_le_right 1 _)
      rw [dist_comm, Prod.dist_eq]
      refine max_le ?_ (by rw [Real.dist_eq]; exact h2)
      rw [dist_eq_norm]
      exact (Matrix.norm_le_iff hr0).2 fun a b => by rw [Real.norm_eq_abs]; exact h1 a b
    have hin : (g, t) ∈ I2_good L := by
      by_contra hc
      exact Metric.notMem_of_dist_lt_infDist hd hc
    refine ⟨?_, hin.2⟩
    have h3 : IsLorentzian ((2:ℝ)⁻¹ • (g + gᵀ)) := hin.1
    rwa [I2_symm_part hs] at h3

/-! Helper lemmas for I3a. -/

/-- Since the `P a` span, the derivative is a fixed linear combination of the `∂_a`. -/
lemma I3a_expand (hP : Dirs P) : ∃ A : Fin 4 → (Pt m →L[ℝ] ℝ), ∀ D : Pt m →L[ℝ] ℝ, D = ∑ a, D (P a) • A a := by
  have h : ∀ i : Fin m, ∃ c : Fin 4 → ℝ, ∑ a, c a • P a = Pi.single i 1 := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (by rw [hP.span]; trivial)
  choose c hc using h
  refine ⟨fun a => ∑ i, c i a • (ContinuousLinearMap.proj i : Pt m →L[ℝ] ℝ), fun D => ?_⟩
  ext v
  have h1 : v = ∑ i, v i • ∑ a, c i a • P a := by
    simp only [hc]
    conv_lhs => rw [← Finset.univ_sum_single v]
    exact Finset.sum_congr rfl fun i _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [h1]
  simp only [map_sum, map_smul, smul_eq_mul, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

/-- Finite linear combinations of locally uniform limits. -/
lemma I3a_sum {Ω : Set (Pt m)} (A : Fin 4 → (Pt m →L[ℝ] ℝ)) {F : Fin 4 → ℕ → Pt m → ℝ} {G : Fin 4 → Pt m → ℝ}
    (h : ∀ a, TendstoLocallyUniformlyOn (F a) (G a) atTop Ω) (s : Finset (Fin 4)) :
    TendstoLocallyUniformlyOn (fun n x => ∑ a ∈ s, F a n x • A a) (fun x => ∑ a ∈ s, G a x • A a) atTop Ω := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro u hu y _
    exact ⟨Set.univ, univ_mem, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have huc : UniformContinuous fun c : ℝ => c • A a :=
      (ContinuousLinearMap.toSpanSingleton ℝ (A a)).uniformContinuous
    exact (huc.comp_tendstoLocallyUniformlyOn (h a)).fun_add ih

/-- **I3a. Limit of first derivatives.** If `F_n → F'` pointwise and `∂_a F_n → G_a` locally uniformly for every `a`,
then `F' ∈ C¹` and `∂_a F' = G_a`. Proof: since the `P a` span, `fderiv F_n` is a fixed linear combination of the
`∂_a F_n`, so it converges locally uniformly; `hasFDerivAt_of_tendstoUniformlyOn` or its local version. -/
theorem limit_pd (hP : Dirs P) {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F : ℕ → Pt m → ℝ} (hF : ∀ n, ContDiffOn ℝ 1 (F n) Ω)
    {F' : Pt m → ℝ} {G : Fin 4 → Pt m → ℝ} (h0 : ∀ x ∈ Ω, Tendsto (fun n => F n x) atTop (𝓝 (F' x)))
    (h1 : ∀ a, TendstoLocallyUniformlyOn (fun n => pd P a (F n)) (G a) atTop Ω) :
    ContDiffOn ℝ 1 F' Ω ∧ ∀ a, ∀ x ∈ Ω, pd P a F' x = G a x := by
  obtain ⟨A, hA⟩ := I3a_expand P hP
  have hs := I3a_sum A h1 Finset.univ
  have hd : ∀ x ∈ Ω, HasFDerivAt F' (∑ a, G a x • A a) x := fun x hx => by
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn (f := F) hΩ hs (fun n y hy => ?_) h0 hx
    have h2 := (((hF n).differentiableOn one_ne_zero y hy).differentiableAt (hΩ.mem_nhds hy)).hasFDerivAt
    rw [hA (fderiv ℝ (F n) y)] at h2
    exact h2
  have hGc : ∀ a, ContinuousOn (G a) Ω := fun a =>
    (h1 a).continuousOn (Eventually.of_forall fun n =>
      ((contDiffOn_pd_nat P hΩ 0 (by simpa using hF n) a).continuousOn)).frequently
  constructor
  · have h3 : ContDiffOn ℝ (0 + 1) F' Ω := by
      rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
      refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact (ContDiffOn.sum fun a _ => (contDiffOn_zero.2 (hGc a)).smul contDiffOn_const).congr
        fun x hx => (hd x hx).fderiv
    simpa using h3
  · intro a x hx
    have h4 : Tendsto (fun n => (∑ b, pd P b (F n) x • A b) (P a)) atTop (𝓝 ((∑ b, G b x • A b) (P a))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (P a)).continuous.tendsto _).comp (hs.tendsto_at hx)
    have h5 : ∀ n, (∑ b, pd P b (F n) x • A b) (P a) = pd P a (F n) x := fun n =>
      (congrArg (fun D : Pt m →L[ℝ] ℝ => D (P a)) (hA (fderiv ℝ (F n) x))).symm
    simp only [h5] at h4
    unfold pd
    rw [(hd x hx).fderiv]
    exact tendsto_nhds_unique h4 ((h1 a).tendsto_at hx)

/-! Helper lemmas for I3b. -/

/-- Since the `P a` span, the derivative is a fixed linear combination of the `∂_a`. -/
lemma I3b_expand (hP : Dirs P) : ∃ A : Fin 4 → (Pt m →L[ℝ] ℝ), ∀ D : Pt m →L[ℝ] ℝ, D = ∑ a, D (P a) • A a := by
  have h : ∀ i : Fin m, ∃ c : Fin 4 → ℝ, ∑ a, c a • P a = Pi.single i 1 := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (by rw [hP.span]; trivial)
  choose c hc using h
  refine ⟨fun a => ∑ i, c i a • (ContinuousLinearMap.proj i : Pt m →L[ℝ] ℝ), fun D => ?_⟩
  ext v
  have h1 : v = ∑ i, v i • ∑ a, c i a • P a := by
    simp only [hc]
    conv_lhs => rw [← Finset.univ_sum_single v]
    exact Finset.sum_congr rfl fun i _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [h1]
  simp only [map_sum, map_smul, smul_eq_mul, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

/-- **I3b.** `F ∈ C²` if `F ∈ C¹` and all `∂_a F ∈ C¹`. -/
theorem contDiffOn_two_of_pd (hP : Dirs P) {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F : Pt m → ℝ} (hF : ContDiffOn ℝ 1 F Ω)
    (h : ∀ a, ContDiffOn ℝ 1 (pd P a F) Ω) : ContDiffOn ℝ 2 F Ω := by
  obtain ⟨A, hA⟩ := I3b_expand P hP
  have h3 : ContDiffOn ℝ (1 + 1) F Ω := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨hF.differentiableOn one_ne_zero, by simp, ?_⟩
    exact (ContDiffOn.sum (s := Finset.univ) fun a _ => (h a).smul (contDiffOn_const (c := A a))).congr
      fun x _ => hA (fderiv ℝ F x)
  simpa [one_add_one_eq_two] using h3

/-! Helper lemmas for I3. -/

/-- A compact subset of `Ω` lies in one of the sets of the exhaustion, and in all later ones. -/
lemma I3_subset {Ω : Set (Pt m)} {Ks : ℕ → Set (Pt m)} (hK : ∀ q, Ks q ⊆ interior (Ks (q + 1)))
    (hex : ∀ x ∈ Ω, ∃ q, x ∈ interior (Ks q)) {S : Set (Pt m)} (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    ∃ N, ∀ n, N ≤ n → S ⊆ Ks n := by
  have hmono : Monotone Ks := monotone_nat_of_le_succ fun q => (hK q).trans interior_subset
  obtain ⟨N, hN⟩ := hS.elim_directed_cover (fun q => interior (Ks q)) (fun _ => isOpen_interior)
    (fun x hx => Set.mem_iUnion.2 (hex x (hSΩ hx)))
    (Monotone.directed_le fun _ _ h => interior_mono (hmono h))
  exact ⟨N, fun n hn => (hN.trans interior_subset).trans (hmono hn)⟩

/-- A sequence of functions whose steps `n+1 → n+2` are at most `a n` on `Ks n`, `∑ a n < ∞`, converges uniformly on
compact subsets of `Ω`. -/
lemma I3_exists_limit {Ω : Set (Pt m)} {Ks : ℕ → Set (Pt m)} (hK : ∀ q, Ks q ⊆ interior (Ks (q + 1)))
    (hex : ∀ x ∈ Ω, ∃ q, x ∈ interior (Ks q)) {F : ℕ → Pt m → ℝ} {a : ℕ → ℝ} (ha : Summable a)
    (h : ∀ n, ∀ x ∈ Ks n, |F (n + 2) x - F (n + 1) x| ≤ a n) :
    ∃ F' : Pt m → ℝ, ∀ S, IsCompact S → S ⊆ Ω → TendstoUniformlyOn F F' atTop S := by
  -- the steps from the index `N` on
  have hd : ∀ (S : Set (Pt m)) (N : ℕ), (∀ n, N ≤ n → S ⊆ Ks n) → ∀ x ∈ S, ∀ n,
      dist (F (n + (N + 1)) x) (F (n.succ + (N + 1)) x) ≤ a (n + N) := fun S N hN x hx n => by
    have h1 := h (n + N) x (hN _ (Nat.le_add_left _ _) hx)
    rw [dist_comm, Real.dist_eq]
    have e1 : n.succ + (N + 1) = n + N + 2 := by omega
    have e2 : n + (N + 1) = n + N + 1 := by omega
    rw [e1, e2]; exact h1
  have hsum : ∀ N, Summable fun n => a (n + N) := fun N => (summable_nat_add_iff N).2 ha
  have hlim : ∀ x, ∃ l, x ∈ Ω → Tendsto (fun n => F n x) atTop (𝓝 l) := fun x => by
    by_cases hx : x ∈ Ω
    · obtain ⟨N, hN⟩ := I3_subset hK hex (isCompact_singleton (x := x)) (Set.singleton_subset_iff.2 hx)
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_of_dist_le_of_summable _ (hd _ N hN x rfl) (hsum N))
      exact ⟨l, fun _ => (tendsto_add_atTop_iff_nat (N + 1)).1 hl⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose F' hF' using hlim
  refine ⟨F', fun S hS hSΩ => ?_⟩
  obtain ⟨N, hN⟩ := I3_subset hK hex hS hSΩ
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htail : Tendsto (fun n => ∑' k, a (k + n + N)) atTop (𝓝 0) :=
    _root_.tendsto_sum_nat_add fun n => a (n + N)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (htail.eventually (gt_mem_nhds hε))
  refine eventually_atTop.2 ⟨n₀ + (N + 1), fun n hn x hx => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + (N + 1) := ⟨n - (N + 1), by omega⟩
  have h1 := dist_le_tsum_of_dist_le_of_tendsto _ (hd S N hN x hx) (hsum N)
    ((tendsto_add_atTop_iff_nat (N + 1)).2 (hF' x (hSΩ hx))) j
  rw [dist_comm]
  refine h1.trans_lt ?_
  have h2 : ∑' k, a (j + k + N) = ∑' k, a (k + j + N) := by congr 1; ext k; rw [add_comm j k]
  rw [h2]
  exact hn₀ j (by omega)

/-- **I3. Limit of the metrics** in `C²`, locally uniformly. On `Ks n` the steps `n+1 → n+2` and later are small.
Proof: the sequences `g_n`, `∂g_n`, `∂∂g_n` are uniformly Cauchy on compact sets (comparison with `∑ a_n`); I3a for
`∂_d g_ab` and for `g_ab`; I3b. -/
theorem limit_metric (hP : Dirs P) {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {Ks : ℕ → Set (Pt m)}
    (hK : ∀ q, Ks q ⊆ interior (Ks (q + 1))) (hKΩ : ∀ q, Ks q ⊆ Ω) (hex : ∀ x ∈ Ω, ∃ q, x ∈ interior (Ks q))
    {g : ℕ → Pt m → Mat4} (hg : ∀ n, ContDiffOn ℝ ∞ (g n) Ω) {a : ℕ → ℝ} (ha : Summable a)
    (h : ∀ n, ∀ x ∈ Ks n, C1Le P (g (n + 1)) (g (n + 2)) x (a n) ∧ D2Le P (g (n + 1)) (g (n + 2)) x (a n)) :
    ∃ g' : Pt m → Mat4, ContDiffOn ℝ 2 g' Ω ∧ (∀ S, IsCompact S → S ⊆ Ω → TendstoUniformlyOn g g' atTop S) ∧
      ∀ x ∈ Ω, Tendsto (fun n => g n x) atTop (𝓝 (g' x)) ∧ Tendsto (fun n => j1 P (g n) x) atTop (𝓝 (j1 P g' x)) ∧
        Tendsto (fun n => j2 P (g n) x) atTop (𝓝 (j2 P g' x)) := by
  choose G hG using fun b c => I3_exists_limit (F := fun n x => g n x b c) hK hex ha
    (fun n x hx => (h n x hx).1.1 b c)
  choose G₁ hG₁ using fun d b c => I3_exists_limit (F := fun n x => pd P d (fun y => g n y b c) x) hK hex ha
    (fun n x hx => (h n x hx).1.2 d b c)
  choose G₂ hG₂ using fun e d b c => I3_exists_limit
    (F := fun n x => pd P e (pd P d fun y => g n y b c) x) hK hex ha (fun n x hx => (h n x hx).2 e d b c)
  have hloc : ∀ {F : ℕ → Pt m → ℝ} {F' : Pt m → ℝ}, (∀ S, IsCompact S → S ⊆ Ω → TendstoUniformlyOn F F' atTop S) →
      TendstoLocallyUniformlyOn F F' atTop Ω := fun hF =>
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).2 fun S h1 h2 => hF S h2 h1
  have hs : ∀ n b c, ContDiffOn ℝ ∞ (fun y => g n y b c) Ω := fun n b c => contDiffOn_entry (hg n) b c
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have r0 := fun b c => limit_pd P hP hΩ (F := fun n y => g n y b c) (F' := G b c) (G := fun d => G₁ d b c)
    (fun n => (hs n b c).of_le h1le) (fun x hx => (hloc (hG b c)).tendsto_at hx) (fun d => hloc (hG₁ d b c))
  have r1 := fun d b c => limit_pd P hP hΩ (F := fun n => pd P d fun y => g n y b c) (F' := G₁ d b c)
    (G := fun e => G₂ e d b c) (fun n => (contDiffOn_pd P hΩ (hs n b c) d).of_le h1le)
    (fun x hx => (hloc (hG₁ d b c)).tendsto_at hx) (fun e => hloc (hG₂ e d b c))
  refine ⟨fun x => Matrix.of fun b c => G b c x, ?_, fun S hS hSΩ => ?_, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · refine contDiffOn_mat.2 fun b c => ?_
    exact contDiffOn_two_of_pd P hP hΩ (F := G b c) (r0 b c).1 fun d => (r1 d b c).1.congr ((r0 b c).2 d)
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    have h2 : ∀ᶠ n in atTop, ∀ b c, ∀ x ∈ S, dist (G b c x) (g n x b c) < ε :=
      eventually_all.2 fun b => eventually_all.2 fun c => Metric.tendstoUniformlyOn_iff.1 (hG b c S hS hSΩ) ε hε
    filter_upwards [h2] with n hn x hx
    exact (dist_pi_lt_iff hε).2 fun b => (dist_pi_lt_iff hε).2 fun c => hn b c x hx
  · exact tendsto_mat.2 fun b c => (hloc (hG b c)).tendsto_at hx
  · refine tendsto_pi_nhds.2 fun d => tendsto_pi_nhds.2 fun b => tendsto_pi_nhds.2 fun c => ?_
    have e : j1 P (fun x => Matrix.of fun b c => G b c x) x d b c = G₁ d b c x := (r0 b c).2 d x hx
    rw [e]
    exact (hloc (hG₁ d b c)).tendsto_at hx
  · refine tendsto_pi_nhds.2 fun e => tendsto_pi_nhds.2 fun d => tendsto_pi_nhds.2 fun b =>
      tendsto_pi_nhds.2 fun c => ?_
    have e1 : j2 P (fun x => Matrix.of fun b c => G b c x) x e d b c = G₂ e d b c x := by
      have e2 : pd P e (pd P d (G b c)) x = pd P e (G₁ d b c) x :=
        pd_congr P (by filter_upwards [hΩ.mem_nhds hx] with y hy using (r0 b c).2 d y hy)
      exact e2.trans ((r1 d b c).2 e x hx)
    rw [e1]
    exact (hloc (hG₂ e d b c)).tendsto_at hx

/-! Helper lemmas for I4. -/

/-- The exhausting sets increase. -/
theorem I4_mono {Ks : ℕ → Set (Pt m)} (hK : ∀ q, Ks q ⊆ interior (Ks (q + 1))) : Monotone Ks :=
  monotone_nat_of_le_succ fun q => (hK q).trans interior_subset

/-- A compact subset of `Ω` is contained in one of the exhausting sets. -/
theorem I4_compact_sub {Ω : Set (Pt m)} {Ks : ℕ → Set (Pt m)}
    (hK : ∀ q, Ks q ⊆ interior (Ks (q + 1))) (hex : ∀ x ∈ Ω, ∃ q, x ∈ interior (Ks q))
    {S : Set (Pt m)} (hS : IsCompact S) (hSΩ : S ⊆ Ω) : ∃ q, S ⊆ interior (Ks q) := by
  refine hS.elim_directed_cover (fun q => interior (Ks q)) (fun q => isOpen_interior)
    (fun x hx => Set.mem_iUnion.2 (hex x (hSΩ hx))) ?_
  exact Monotone.directed_le fun a b hab => interior_mono (I4_mono hK hab)

/-- **I4. Limit of the currents**, locally uniformly. -/
theorem limit_current {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {Ks : ℕ → Set (Pt m)}
    (hK : ∀ q, Ks q ⊆ interior (Ks (q + 1))) (hKΩ : ∀ q, Ks q ⊆ Ω) (hex : ∀ x ∈ Ω, ∃ q, x ∈ interior (Ks q))
    {J : ℕ → Pt m → Vec4} (hJ : ∀ n, ContinuousOn (J n) Ω) {a : ℕ → ℝ} (ha : Summable a)
    (h : ∀ n, ∀ x ∈ Ks n, VLe (J (n + 2) x - J (n + 1) x) (a n)) :
    ∃ J' : Pt m → Vec4, ContinuousOn J' Ω ∧ (∀ S, IsCompact S → S ⊆ Ω → TendstoUniformlyOn J J' atTop S) ∧
      ∀ x ∈ Ω, Tendsto (fun n => J n x) atTop (𝓝 (J' x)) := by
  have hmono := I4_mono hK
  have hd : ∀ q, ∀ x ∈ Ks q, ∀ n, dist (J (n + q + 1) x) (J (n + 1 + q + 1) x) ≤ a (n + q) := by
    intro q x hx n
    have h1 := h (n + q) x (hmono (Nat.le_add_left q n) hx)
    rw [dist_comm, dist_eq_norm]
    have h0 : 0 ≤ a (n + q) := (abs_nonneg _).trans (h1 0)
    refine (pi_norm_le_iff_of_nonneg h0).2 fun i => ?_
    have h2 := h1 i
    rw [show n + 1 + q + 1 = n + q + 2 by omega]
    simpa [Real.norm_eq_abs] using h2
  have hsum : ∀ q, Summable fun n => a (n + q) := fun q => (summable_nat_add_iff q).2 ha
  have hlim : ∀ x, ∃ y, x ∈ Ω → Tendsto (fun n => J n x) atTop (𝓝 y) := by
    intro x
    by_cases hx : x ∈ Ω
    · obtain ⟨q, hq⟩ := hex x hx
      have hc : CauchySeq fun n => J (n + q + 1) x :=
        cauchySeq_of_dist_le_of_summable _ (hd q x (interior_subset hq)) (hsum q)
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨y, fun _ => (tendsto_add_atTop_iff_nat (f := fun n => J n x) (q + 1)).1 hy⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose J' hJ' using hlim
  have hunif : ∀ q, TendstoUniformlyOn J J' atTop (Ks q) := by
    intro q
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h0 : Tendsto (fun i => ∑' k, a (k + i)) atTop (𝓝 0) := tendsto_sum_nat_add a
    have h1 := (h0.comp (tendsto_add_atTop_nat q)).eventually (gt_mem_nhds hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    refine eventually_atTop.2 ⟨N + q + 1, fun n hn x hx => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + q + 1 := ⟨n - q - 1, by omega⟩
    have h2 : Tendsto (fun n => J (n + q + 1) x) atTop (𝓝 (J' x)) :=
      (tendsto_add_atTop_iff_nat (f := fun n => J n x) (q + 1)).2 (hJ' x (hKΩ q hx))
    have h3 := dist_le_tsum_of_dist_le_of_tendsto _ (hd q x hx) (hsum q) h2 k
    have h4 := hN k (by omega)
    rw [dist_comm]
    refine h3.trans_lt ?_
    have h5 : ∑' m, a (k + m + q) = ∑' m, a (m + (k + q)) :=
      tsum_congr fun m => by rw [show k + m + q = m + (k + q) by omega]
    rw [h5]; exact h4
  have hS : ∀ S, IsCompact S → S ⊆ Ω → TendstoUniformlyOn J J' atTop S := by
    intro S hS hSΩ
    obtain ⟨q, hq⟩ := I4_compact_sub hK hex hS hSΩ
    exact (hunif q).mono (hq.trans interior_subset)
  refine ⟨J', ?_, hS, fun x hx => hJ' x hx⟩
  intro x hx
  obtain ⟨q, hq⟩ := hex x hx
  have h1 : ContinuousOn J' (Ks q) :=
    (hunif q).continuousOn (Frequently.of_forall fun n => (hJ n).mono (hKΩ q))
  exact (h1.continuousAt (mem_interior_iff_mem_nhds.1 hq)).continuousWithinAt

/-- **I5. The equation in the limit** (one point). -/
theorem limit_fluid (L : Law) {g : ℕ → Mat4} {T : ℕ → Mat4} {J : ℕ → Vec4} {τ e : ℕ → ℝ} {g' T' : Mat4}
    {J' : Vec4} (hg : Tendsto g atTop (𝓝 g')) (hT : Tendsto T atTop (𝓝 T')) (hJ : Tendsto J atTop (𝓝 J'))
    (hτ : Tendsto τ atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0)) (hl : IsLorentzian g') (ht : gtr g' T' ∈ L.I)
    (h : ∀ᶠ n in atTop, MLe (L.resid (τ n) (g n) (T n) (J n)) (e n)) :
    ip g' ((L.n (gtr g' T'))⁻¹ • J') ((L.n (gtr g' T'))⁻¹ • J') = -1 ∧
    T' = (L.ε (gtr g' T') + L.p (gtr g' T')) • dyad ((L.n (gtr g' T'))⁻¹ • J') + L.p (gtr g' T') • g'⁻¹ := by
  have htr := tendsto_gtr hg hT
  have hI := L.isOpen_I.mem_nhds ht
  have hn0 := L.n_pos _ ht
  have hp : Tendsto (fun k => L.p (gtr (g k) (T k))) atTop (𝓝 (L.p (gtr g' T'))) :=
    (L.smooth_p.continuousOn.continuousAt hI).tendsto.comp htr
  have hn : Tendsto (fun k => L.n (gtr (g k) (T k))) atTop (𝓝 (L.n (gtr g' T'))) :=
    (L.smooth_n.continuousOn.continuousAt hI).tendsto.comp htr
  have hε : Tendsto (fun k => L.ε (gtr (g k) (T k))) atTop (𝓝 (L.ε (gtr g' T'))) :=
    (L.smooth_ε.continuousOn.continuousAt hI).tendsto.comp htr
  have hκ : Tendsto (fun k => L.κ (gtr (g k) (T k))) atTop (𝓝 (L.κ (gtr g' T'))) :=
    (hε.add hp).div (hn.pow 2) (pow_pos hn0 2).ne'
  have hni : Tendsto (fun k => ((L.n (gtr (g k) (T k))) ^ 2)⁻¹) atTop (𝓝 ((L.n (gtr g' T')) ^ 2)⁻¹) :=
    (hn.pow 2).inv₀ (pow_pos hn0 2).ne'
  have hinv := tendsto_matInv hg hl.isUnit_det.ne_zero
  have hdy := tendsto_dyad hJ
  have hA : L.A g' T' J' = 0 := by
    ext a b
    have h1 : Tendsto (fun k => L.resid (τ k) (g k) (T k) (J k) a b) atTop (𝓝 (L.A g' T' J' a b)) := by
      have h2 := ((((tendsto_entry hT a b).sub (hp.mul (tendsto_entry hinv a b))).sub
        (hκ.mul (tendsto_entry hdy a b))).sub
        (hτ.mul ((tendsto_entry hinv a b).add (hni.mul (tendsto_entry hdy a b)))))
      rw [zero_mul, sub_zero] at h2
      exact h2
    have h3 : |L.A g' T' J' a b| ≤ 0 := le_of_tendsto_of_tendsto h1.abs he (h.mono fun k hk => hk a b)
    simpa using abs_nonpos_iff.1 h3
  have hJJ : ip g' J' J' < 0 := by
    have h1 : gtr g' (L.A g' T' J') = gtr g' T' - 4 * L.p (gtr g' T') - L.κ (gtr g' T') * ip g' J' J' := by
      rw [Law.A, gtr_sub, gtr_sub, gtr_smul, gtr_smul, gtr_dyad, gtr_inv hl]
      simp; ring
    rw [hA, show gtr g' (0 : Mat4) = 0 by simp [gtr]] at h1
    have h2 := L.w_eq ht
    have h3 := L.w_pos ht
    have h4 := L.κ_pos ht
    by_contra hcon
    have := mul_nonneg h4.le (not_lt.1 hcon)
    linarith
  exact (fluid_of_stress_zero L hl hJJ ht hA).2

/-! Helper lemmas for I5d. -/

/-- Uniform convergence on a set where the limit has values in a compact set, composed with a continuous function. -/
theorem I5d_comp {X E F : Type*} [UniformSpace E] [UniformSpace F] {S : Set X} {f : ℕ → X → E} {f' : X → E}
    {K : Set E} (hK : IsCompact K) (hf' : ∀ x ∈ S, f' x ∈ K) (hf : TendstoUniformlyOn f f' atTop S)
    {Φ : E → F} (hΦ : Continuous Φ) :
    TendstoUniformlyOn (fun n x => Φ (f n x)) (fun x => Φ (f' x)) atTop S := by
  intro V hV
  have h1 := hK.uniformContinuousAt_of_continuousAt Φ (fun y _ => hΦ.continuousAt) hV
  filter_upwards [hf _ h1] with n hn x hx
  exact hn x hx (hf' x hx)

/-- The density as a function of the values of `g` and `J` is continuous. -/
theorem I5d_cont (a : Fin 4) : Continuous fun z : Mat4 × Vec4 => √|z.1.det| * z.2 a :=
  ((Real.continuous_sqrt.comp (continuous_abs.comp continuous_fst.matrix_det))).mul
    ((continuous_apply a).comp continuous_snd)

/-- The densities converge uniformly on compact sets. -/
theorem limit_dens {Ω S : Set (Pt m)} (hS : IsCompact S) (hSΩ : S ⊆ Ω) {g : ℕ → Pt m → Mat4} {J : ℕ → Pt m → Vec4}
    {g' : Pt m → Mat4} {J' : Pt m → Vec4} (hg' : ContinuousOn g' Ω) (hJ' : ContinuousOn J' Ω)
    (hg : TendstoUniformlyOn g g' atTop S) (hJ : TendstoUniformlyOn J J' atTop S) (a : Fin 4) :
    TendstoUniformlyOn (fun n x => dens (g n) (J n) x a) (fun x => dens g' J' x a) atTop S := by
  have h1 : IsCompact ((fun x => (g' x, J' x)) '' S) :=
    hS.image_of_continuousOn ((hg'.mono hSΩ).prodMk (hJ'.mono hSΩ))
  have h2 : TendstoUniformlyOn (fun n x => (g n x, J n x)) (fun x => (g' x, J' x)) atTop S :=
    fun V hV => (tendsto_diag (f := (atTop : Filter ℕ))).eventually ((hg.prodMk hJ) V hV)
  exact I5d_comp h1 (fun x hx => Set.mem_image_of_mem _ hx) h2 (I5d_cont a)

/-! Helper lemmas for I6a. -/

/-- A function that is continuous on `Ω`, times a continuous function with compact support in `Ω`, is continuous. -/
theorem I6a_cont {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F ψ : Pt m → ℝ} (hF : ContinuousOn F Ω) (hψ : Continuous ψ)
    (hs : tsupport ψ ⊆ Ω) : Continuous fun x => F x * ψ x := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport ψ
  · exact (hF.continuousAt (hΩ.mem_nhds (hs hx))).mul hψ.continuousAt
  · have h : (fun y => F y * ψ y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      rw [hy]; simp
    exact continuousAt_const.congr h.symm

/-- Such a product is integrable. -/
theorem I6a_int {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F ψ : Pt m → ℝ} (hF : ContinuousOn F Ω) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) : Integrable fun x => F x * ψ x :=
  (I6a_cont hΩ hF hψ hs).integrable_of_hasCompactSupport hc.mul_left

/-- The derivatives of a test function are continuous with compact support in `Ω`. -/
theorem I6a_test {Ω : Set (Pt m)} {φ : Pt m → ℝ} (hφ : IsTest Ω φ) (a : Fin 4) :
    Continuous (pd P a φ) ∧ HasCompactSupport (pd P a φ) ∧ tsupport (pd P a φ) ⊆ Ω := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have hsub : tsupport (pd P a φ) ⊆ tsupport φ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
    by_contra hn
    refine hx ?_
    have h4 : φ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hn
    rw [pd_congr P h4, pd_const]
  refine ⟨?_, ?_, hsub.trans h3⟩
  · have h4 := contDiffOn_pd P isOpen_univ h1.contDiffOn a
    exact continuousOn_univ.1 h4.continuousOn
  · exact h2.of_isClosed_subset (isClosed_tsupport _) hsub

/-- **I6a. Integration by parts** against a test function. (`F φ`, extended by zero, is smooth with compact
support, so `∫ ∂_a(F φ) = 0`: `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`.) -/
theorem integral_pd_mul_test {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F φ : Pt m → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    (hφ : IsTest Ω φ) (a : Fin 4) : ∫ x, pd P a F x * φ x = -∫ x, F x * pd P a φ x := by
  obtain ⟨h1, h2, h3⟩ := I6a_test P hφ a
  have h4 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Pt m))) (𝕜 := ℝ)
    (f := F) (g := φ) (v := P a)
    (I6a_int hΩ (contDiffOn_pd P hΩ hF a).continuousOn hφ.1.continuous hφ.2.1 hφ.2.2)
    (I6a_int hΩ hF.continuousOn h1 h2 h3)
    (I6a_int hΩ hF.continuousOn hφ.1.continuous hφ.2.1 hφ.2.2)
    (fun x hx => (hF.contDiffAt (hΩ.mem_nhds (hφ.2.2 hx))).differentiableAt (by simp))
    (fun x _ => hφ.1.contDiffAt.differentiableAt (by simp))
  show ∫ x, fderiv ℝ F x (P a) * φ x = -∫ x, F x * fderiv ℝ φ x (P a)
  rw [h4, neg_neg]

/-! Helper lemmas for I6b. -/

/-- A function that is continuous on `Ω`, times a continuous function with compact support in `Ω`, is continuous. -/
theorem I6b_cont {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F ψ : Pt m → ℝ} (hF : ContinuousOn F Ω) (hψ : Continuous ψ)
    (hs : tsupport ψ ⊆ Ω) : Continuous fun x => F x * ψ x := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport ψ
  · exact (hF.continuousAt (hΩ.mem_nhds (hs hx))).mul hψ.continuousAt
  · have h : (fun y => F y * ψ y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      rw [hy]; simp
    exact continuousAt_const.congr h.symm

/-- Such a product is integrable. -/
theorem I6b_int {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F ψ : Pt m → ℝ} (hF : ContinuousOn F Ω) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) : Integrable fun x => F x * ψ x :=
  (I6b_cont hΩ hF hψ hs).integrable_of_hasCompactSupport hc.mul_left

/-- **I6b.** Integrals against a fixed continuous function with compact support in `Ω` converge if the functions
converge uniformly on compact sets. -/
theorem tendsto_integral_test {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F : ℕ → Pt m → ℝ} {F' ψ : Pt m → ℝ}
    (hF : ∀ n, ContinuousOn (F n) Ω) (hF' : ContinuousOn F' Ω) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ω) (h : ∀ S, IsCompact S → S ⊆ Ω → TendstoUniformlyOn F F' atTop S) :
    Tendsto (fun n => ∫ x, F n x * ψ x) atTop (𝓝 (∫ x, F' x * ψ x)) := by
  have hu := h _ hc hs
  have hbd : ContinuousOn (fun x => |F' x| + 1) Ω := hF'.abs.add continuousOn_const
  have hsa : tsupport (fun x => |ψ x|) ⊆ Ω := by
    refine (closure_mono fun x hx => ?_ : tsupport (fun x => |ψ x|) ⊆ tsupport ψ).trans hs
    intro h0; exact hx (by simp [h0])
  have hca : HasCompactSupport fun x => |ψ x| := hc.comp_left (g := fun t : ℝ => |t|) abs_zero
  refine tendsto_integral_filter_of_dominated_convergence (fun x => (|F' x| + 1) * |ψ x|) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n => (I6b_cont hΩ (hF n) hψ hs).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos] with n hn
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ tsupport ψ
    · have h1 := hn x hx
      rw [dist_comm, Real.dist_eq] at h1
      have h2 : |F n x| ≤ |F' x| + 1 := by
        have := abs_sub_abs_le_abs_sub (F n x) (F' x); linarith
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hx]; simp
  · exact I6b_int hΩ hbd hψ.abs hca hsa
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ tsupport ψ
    · exact (hu.tendsto_at hx).mul_const _
    · rw [image_eq_zero_of_notMem_tsupport hx]; simp

/-! Helper lemmas for I6. -/

/-- A function that is continuous on `Ω`, times a continuous function with compact support in `Ω`, is continuous. -/
theorem I6_cont {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F ψ : Pt m → ℝ} (hF : ContinuousOn F Ω) (hψ : Continuous ψ)
    (hs : tsupport ψ ⊆ Ω) : Continuous fun x => F x * ψ x := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport ψ
  · exact (hF.continuousAt (hΩ.mem_nhds (hs hx))).mul hψ.continuousAt
  · have h : (fun y => F y * ψ y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      rw [hy]; simp
    exact continuousAt_const.congr h.symm

/-- Such a product is integrable. -/
theorem I6_int {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F ψ : Pt m → ℝ} (hF : ContinuousOn F Ω) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) : Integrable fun x => F x * ψ x :=
  (I6_cont hΩ hF hψ hs).integrable_of_hasCompactSupport hc.mul_left

/-- The derivatives of a test function are continuous with compact support in `Ω`. -/
theorem I6_test {Ω : Set (Pt m)} {φ : Pt m → ℝ} (hφ : IsTest Ω φ) (a : Fin 4) :
    Continuous (pd P a φ) ∧ HasCompactSupport (pd P a φ) ∧ tsupport (pd P a φ) ⊆ Ω := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have hsub : tsupport (pd P a φ) ⊆ tsupport φ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
    by_contra hn
    refine hx ?_
    have h4 : φ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hn
    rw [pd_congr P h4, pd_const]
  refine ⟨?_, ?_, hsub.trans h3⟩
  · have h4 := contDiffOn_pd P isOpen_univ h1.contDiffOn a
    exact continuousOn_univ.1 h4.continuousOn
  · exact h2.of_isClosed_subset (isClosed_tsupport _) hsub

/-- The limit density is continuous. -/
theorem I6_dens {Ω : Set (Pt m)} {g' : Pt m → Mat4} {J' : Pt m → Vec4} (hg' : ContinuousOn g' Ω)
    (hJ' : ContinuousOn J' Ω) (a : Fin 4) : ContinuousOn (fun x => dens g' J' x a) Ω := by
  have h1 : ContinuousOn (fun x => (g' x).det) Ω := (contDiffOn_det (contDiffOn_zero.2 hg')).continuousOn
  exact (Real.continuous_sqrt.comp_continuousOn h1.abs).mul (continuousOn_pi.1 hJ' a)

/-- `∑ 2^{-n-2} = 1/2`. -/
theorem I6_geom : HasSum (fun n : ℕ => ((1:ℝ) / 2) ^ (n + 2)) (1 / 2) := by
  have h := (hasSum_geometric_of_lt_one (r := (1:ℝ) / 2) (by norm_num) (by norm_num)).mul_right (((1:ℝ) / 2) ^ 2)
  simp only [← pow_add] at h
  convert h using 1; norm_num

/-- The partial sums of the potentials. -/
theorem I6_partial {Ω : Set (Pt m)} {D : ℕ → Pt m → Fin 4 → ℝ} {β : ℕ → Pt m → Mat4}
    (h₁ : ∀ n, ContDiff ℝ ∞ (β n))
    (h₄ : ∀ n, ∀ x ∈ Ω, ∀ a, D (n + 1) x a = D n x a + ∑ b, pd P b (fun y => β n y a b) x) (N : ℕ) :
    ∀ x ∈ Ω, ∀ a, D N x a - D 0 x a = ∑ b, pd P b (fun y => ∑ n ∈ Finset.range N, β n y a b) x := by
  have hdiff : ∀ n a b x, DifferentiableAt ℝ (fun y => β n y a b) x := fun n a b x =>
    ((contDiffOn_entry (h₁ n).contDiffOn a b).contDiffAt (Filter.univ_mem)).differentiableAt (by simp)
  intro x hx a
  have h1 : ∀ b, pd P b (fun y => ∑ n ∈ Finset.range N, β n y a b) x
      = ∑ n ∈ Finset.range N, pd P b (fun y => β n y a b) x := fun b =>
    pd_sum P _ fun n _ => hdiff n a b x
  simp only [h1]
  rw [Finset.sum_comm]
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ← ih (fun b => pd_sum P _ fun n _ => hdiff n a b x), h₄ N x hx a]; ring

/-- **I6. The potential of the change of the current.** Steps `√|g_{n+1}|J_{n+1} = √|g_n|J_n + ∂_b β_n^{ab}` with
`|β_n| ≤ 2^{-n-2} r`: the sum `B` is continuous, antisymmetric, `|B| ≤ r`, and
`√|g'|J'^a - √|g₀|J₀^a = ∂_b B^{ab}` in the sense of distributions. Proof: I6a for the partial sums, I6b. -/
theorem limit_potential {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : ℕ → Pt m → Mat4} {J : ℕ → Pt m → Vec4}
    (hg : ∀ n, ContDiffOn ℝ ∞ (g n) Ω) (hJ : ∀ n, ContDiffOn ℝ ∞ (J n) Ω)
    (hl : ∀ n, ∀ x ∈ Ω, IsLorentzian (g n x)) {β : ℕ → Pt m → Mat4} {r : Pt m → ℝ} (hr : ∀ x ∈ Ω, 0 ≤ r x ∧ r x ≤ 1)
    (h₁ : ∀ n, ContDiff ℝ ∞ (β n)) (h₂ : ∀ n x a b, β n x a b = -β n x b a)
    (h₃ : ∀ n, ∀ x ∈ Ω, MLe (β n x) ((1 / 2) ^ (n + 2) * r x))
    (h₄ : ∀ n, ∀ x ∈ Ω, ∀ a, dens (g (n + 1)) (J (n + 1)) x a
      = dens (g n) (J n) x a + ∑ b, pd P b (fun y => β n y a b) x)
    {g' : Pt m → Mat4} {J' : Pt m → Vec4} (hg' : ContinuousOn g' Ω) (hJ' : ContinuousOn J' Ω)
    (hlim : ∀ S, IsCompact S → S ⊆ Ω → ∀ a,
      TendstoUniformlyOn (fun n x => dens (g n) (J n) x a) (fun x => dens g' J' x a) atTop S)
    (hd' : ∀ x ∈ Ω, (g' x).det ≠ 0) :
    ∃ B : Pt m → Mat4, ContinuousOn B Ω ∧ (∀ x a b, B x a b = -B x b a) ∧ (∀ x ∈ Ω, MLe (B x) (r x)) ∧
      ∀ φ, IsTest Ω φ → ∀ a, ∫ x, (dens g' J' x a - dens (g 0) (J 0) x a) * φ x
        = -∫ x, ∑ b, B x a b * pd P b φ x := by
  have hβs : ∀ n a b, ContDiff ℝ ∞ fun x => β n x a b := fun n a b =>
    contDiffOn_univ.1 (contDiffOn_entry (h₁ n).contDiffOn a b)
  have hbd : ∀ a b n x, x ∈ Ω → ‖β n x a b‖ ≤ ((1:ℝ) / 2) ^ (n + 2) := fun a b n x hx => by
    refine (h₃ n x hx a b).trans ?_
    exact mul_le_of_le_one_right (by positivity) (hr x hx).2
  let B : Pt m → Mat4 := fun x => Matrix.of fun a b => ∑' n, β n x a b
  have hB : ∀ x a b, B x a b = ∑' n, β n x a b := fun _ _ _ => rfl
  have hBc : ∀ a b, ContinuousOn (fun x => B x a b) Ω := fun a b =>
    continuousOn_tsum (fun n => (hβs n a b).continuous.continuousOn) I6_geom.summable (hbd a b)
  have hBu : ∀ a b, TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, β n x a b) (fun x => B x a b) atTop Ω :=
    fun a b => tendstoUniformlyOn_tsum_nat I6_geom.summable (hbd a b)
  have hs : ∀ n a, ContDiffOn ℝ ∞ (fun x => dens (g n) (J n) x a) Ω := fun n a =>
    contDiffOn_dens (hg n) (hJ n) (fun x hx => (hl n x hx).isUnit_det.ne_zero) a
  have hdc := I6_dens hg' hJ'
  refine ⟨B, contDiffOn_zero.1 (contDiffOn_mat.2 fun a b => contDiffOn_zero.2 (hBc a b)), ?_, ?_, ?_⟩
  · intro x a b
    rw [hB, hB, ← tsum_neg]
    exact tsum_congr fun n => h₂ n x a b
  · intro x hx a b
    rw [hB, ← Real.norm_eq_abs]
    refine (tsum_of_norm_bounded (I6_geom.mul_right (r x)) fun n => h₃ n x hx a b).trans ?_
    have := (hr x hx).1; linarith
  · intro φ hφ a
    have ht := fun b => I6_test P hφ b
    have hSs : ∀ N b, ContDiff ℝ ∞ fun x => ∑ n ∈ Finset.range N, β n x a b := fun N b =>
      ContDiff.sum fun n _ => hβs n a b
    have h1 : ∀ N, ∫ x, (dens (g N) (J N) x a - dens (g 0) (J 0) x a) * φ x
        = -∑ b, ∫ x, (∑ n ∈ Finset.range N, β n x a b) * pd P b φ x := by
      intro N
      have h2 : ∀ b, ∫ x, (∑ n ∈ Finset.range N, β n x a b) * pd P b φ x
          = -∫ x, pd P b (fun y => ∑ n ∈ Finset.range N, β n y a b) x * φ x := fun b => by
        rw [integral_pd_mul_test P hΩ (hSs N b).contDiffOn hφ b, neg_neg]
      simp only [h2]
      rw [Finset.sum_neg_distrib, neg_neg, ← integral_finsetSum _ fun b _ =>
        I6_int hΩ (contDiffOn_pd P hΩ (hSs N b).contDiffOn b).continuousOn hφ.1.continuous hφ.2.1 hφ.2.2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show (dens (g N) (J N) x a - dens (g 0) (J 0) x a) * φ x
        = ∑ b, pd P b (fun y => ∑ n ∈ Finset.range N, β n y a b) x * φ x
      rw [← Finset.sum_mul]
      by_cases hx : x ∈ Ω
      · rw [I6_partial P (D := fun n => dens (g n) (J n)) h₁ h₄ N x hx a]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h), mul_zero, mul_zero]
    have h3 : Tendsto (fun N => ∫ x, (dens (g N) (J N) x a - dens (g 0) (J 0) x a) * φ x) atTop
        (𝓝 (∫ x, (dens g' J' x a - dens (g 0) (J 0) x a) * φ x)) := by
      refine tendsto_integral_test (F := fun N x => dens (g N) (J N) x a - dens (g 0) (J 0) x a)
        (F' := fun x => dens g' J' x a - dens (g 0) (J 0) x a) hΩ
        (fun n => (hs n a).continuousOn.sub (hs 0 a).continuousOn)
        ((hdc a).sub (hs 0 a).continuousOn) hφ.1.continuous hφ.2.1 hφ.2.2 fun S hS hSΩ => ?_
      have h5 := hlim S hS hSΩ a
      rw [Metric.tendstoUniformlyOn_iff] at h5 ⊢
      intro ε hε
      filter_upwards [h5 ε hε] with n hn x hx
      rw [dist_sub_right]; exact hn x hx
    have h4 : Tendsto (fun N => -∑ b, ∫ x, (∑ n ∈ Finset.range N, β n x a b) * pd P b φ x) atTop
        (𝓝 (-∑ b, ∫ x, B x a b * pd P b φ x)) :=
      (tendsto_finsetSum _ fun b _ => tendsto_integral_test
        (F := fun N x => ∑ n ∈ Finset.range N, β n x a b) (F' := fun x => B x a b) hΩ
        (fun N => (hSs N b).continuous.continuousOn) (hBc a b) (ht b).1
        (ht b).2.1 (ht b).2.2 fun S _ hSΩ => (hBu a b).mono hSΩ).neg
    rw [integral_finsetSum _ fun b _ => I6_int hΩ (hBc a b) (ht b).1 (ht b).2.1 (ht b).2.2]
    simp only [h1] at h3
    exact tendsto_nhds_unique h3 h4

/-! Helper lemmas for I7. -/

/-- A function that is continuous on `Ω`, times a continuous function with compact support in `Ω`, is continuous. -/
theorem I7_cont {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F ψ : Pt m → ℝ} (hF : ContinuousOn F Ω) (hψ : Continuous ψ)
    (hs : tsupport ψ ⊆ Ω) : Continuous fun x => F x * ψ x := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport ψ
  · exact (hF.continuousAt (hΩ.mem_nhds (hs hx))).mul hψ.continuousAt
  · have h : (fun y => F y * ψ y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      rw [hy]; simp
    exact continuousAt_const.congr h.symm

/-- Such a product is integrable. -/
theorem I7_int {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {F ψ : Pt m → ℝ} (hF : ContinuousOn F Ω) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) : Integrable fun x => F x * ψ x :=
  (I7_cont hΩ hF hψ hs).integrable_of_hasCompactSupport hc.mul_left

/-- The derivatives of a test function are continuous with compact support in `Ω`. -/
theorem I7_test {Ω : Set (Pt m)} {φ : Pt m → ℝ} (hφ : IsTest Ω φ) (a : Fin 4) :
    Continuous (pd P a φ) ∧ HasCompactSupport (pd P a φ) ∧ tsupport (pd P a φ) ⊆ Ω := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have hsub : tsupport (pd P a φ) ⊆ tsupport φ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
    by_contra hn
    refine hx ?_
    have h4 : φ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hn
    rw [pd_congr P h4, pd_const]
  refine ⟨?_, ?_, hsub.trans h3⟩
  · have h4 := contDiffOn_pd P isOpen_univ h1.contDiffOn a
    exact continuousOn_univ.1 h4.continuousOn
  · exact h2.of_isClosed_subset (isClosed_tsupport _) hsub

/-- The limit density is continuous. -/
theorem I7_dens {Ω : Set (Pt m)} {g' : Pt m → Mat4} {J' : Pt m → Vec4} (hg' : ContinuousOn g' Ω)
    (hJ' : ContinuousOn J' Ω) (a : Fin 4) : ContinuousOn (fun x => dens g' J' x a) Ω := by
  have h1 : ContinuousOn (fun x => (g' x).det) Ω := (contDiffOn_det (contDiffOn_zero.2 hg')).continuousOn
  exact (Real.continuous_sqrt.comp_continuousOn h1.abs).mul (continuousOn_pi.1 hJ' a)

/-- **I7. Conservation in the limit**, in the sense of distributions: I6a and I6b. -/
theorem limit_conserved {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : ℕ → Pt m → Mat4} {J : ℕ → Pt m → Vec4}
    (hg : ∀ n, ContDiffOn ℝ ∞ (g n) Ω) (hJ : ∀ n, ContDiffOn ℝ ∞ (J n) Ω)
    (hl : ∀ n, ∀ x ∈ Ω, IsLorentzian (g n x)) (hc : ∀ n, ∀ x ∈ Ω, divDens P (g n) (J n) x = 0)
    {g' : Pt m → Mat4} {J' : Pt m → Vec4} (hg' : ContinuousOn g' Ω) (hJ' : ContinuousOn J' Ω)
    (hlim : ∀ S, IsCompact S → S ⊆ Ω → ∀ a,
      TendstoUniformlyOn (fun n x => dens (g n) (J n) x a) (fun x => dens g' J' x a) atTop S)
    (φ : Pt m → ℝ) (hφ : IsTest Ω φ) : ∫ x, ∑ a, dens g' J' x a * pd P a φ x = 0 := by
  have hs : ∀ n a, ContDiffOn ℝ ∞ (fun x => dens (g n) (J n) x a) Ω := fun n a =>
    contDiffOn_dens (hg n) (hJ n) (fun x hx => (hl n x hx).isUnit_det.ne_zero) a
  have ht := fun a => I7_test P hφ a
  have hd' := I7_dens hg' hJ'
  have h1 : ∀ n, ∑ a, ∫ x, dens (g n) (J n) x a * pd P a φ x = 0 := by
    intro n
    have h2 : ∀ a, ∫ x, dens (g n) (J n) x a * pd P a φ x
        = -∫ x, pd P a (fun y => dens (g n) (J n) y a) x * φ x := fun a => by
      rw [integral_pd_mul_test P hΩ (hs n a) hφ a, neg_neg]
    simp only [h2]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun a _ =>
      I7_int hΩ (contDiffOn_pd P hΩ (hs n a) a).continuousOn hφ.1.continuous hφ.2.1 hφ.2.2, neg_eq_zero]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    show ∑ a, pd P a (fun y => dens (g n) (J n) y a) x * φ x = 0
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ Ω
    · have h3 := hc n x hx
      unfold divDens at h3
      rw [h3, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h), mul_zero]
  have h2 : Tendsto (fun n => ∑ a, ∫ x, dens (g n) (J n) x a * pd P a φ x) atTop
      (𝓝 (∑ a, ∫ x, dens g' J' x a * pd P a φ x)) :=
    tendsto_finsetSum _ fun a _ => tendsto_integral_test hΩ (fun n => (hs n a).continuousOn) (hd' a) (ht a).1
      (ht a).2.1 (ht a).2.2 fun S hS hSΩ => hlim S hS hSΩ a
  rw [integral_finsetSum _ fun a _ => I7_int hΩ (hd' a) (ht a).1 (ht a).2.1 (ht a).2.2]
  simp only [h1] at h2
  exact (tendsto_nhds_unique h2 tendsto_const_nhds)

end Flexibility
