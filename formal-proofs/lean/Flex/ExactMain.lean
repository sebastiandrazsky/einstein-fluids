import Flex.ExactMaster
import Flex.ExactNull
import Flex.ExactRadiation
import Flex.ExactOsc
import Flex.ExactPatch
import Flex.ExactTerms
import Flex.ExactDecomp

/-!
# Package 6, part 2: the iteration on shrinking domains and the limit (`TheoremExact`)

`theoremExact : MasterExact → TheoremExact`. Levels `T' < … < b_1 < b_0 < T`, `Ω_q = Ω ∩ {x⁰ < b_q}`. Stage `q` goes from a
strict subsolution on `Ω_q` to one on `Ω_{q+1}`. All estimates are on `Ω' = Ω ∩ {x⁰ < T'}`, which is contained in every
`Ω_q`. The scheme is that of `Main.lean`; the functions `p, w, n` do not change, so no estimate of the trace is needed.

Section 4 puts the packages together. `exactSolutions : TheoremExact` and `radiationSolutions : RadiationUniverse` have no
hypotheses.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Exact

/-! ## 1. The limit -/

/-- **The equation in the limit** (one point). -/
theorem limit_presid {p w n : ℝ} (hw : 0 < w) (hn : 0 < n) {g : ℕ → Mat4} {T : ℕ → Mat4} {J : ℕ → Vec4} {τ e : ℕ → ℝ}
    {g' T' : Mat4} {J' : Vec4} (hg : Tendsto g atTop (𝓝 g')) (hT : Tendsto T atTop (𝓝 T'))
    (hJ : Tendsto J atTop (𝓝 J')) (hτ : Tendsto τ atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0)) (hl : IsLorentzian g')
    (ht : ∀ k, gtr (g k) (T k) = 4 * p - w)
    (h : ∀ᶠ k in atTop, MLe (presid p w n (τ k) (g k) (T k) (J k)) (e k)) :
    ip g' (n⁻¹ • J') (n⁻¹ • J') = -1 ∧ T' = w • dyad (n⁻¹ • J') + p • g'⁻¹ := by
  have hinv := tendsto_matInv hg hl.isUnit_det.ne_zero
  have hdy := tendsto_dyad hJ
  have hA : presid p w n 0 g' T' J' = 0 := by
    ext a b
    have h1 : Tendsto (fun k => presid p w n (τ k) (g k) (T k) (J k) a b) atTop (𝓝 (presid p w n 0 g' T' J' a b)) :=
      ((tendsto_entry hT a b).sub ((tendsto_const_nhds.add hτ).mul (tendsto_entry hinv a b))).sub
        (((tendsto_const_nhds.add hτ).div_const _).mul (tendsto_entry hdy a b))
    have h3 : |presid p w n 0 g' T' J' a b| ≤ 0 := le_of_tendsto_of_tendsto h1.abs he (h.mono fun k hk => hk a b)
    simpa using abs_nonpos_iff.1 h3
  have htr : gtr g' T' = 4 * p - w := tendsto_nhds_unique (tendsto_gtr hg hT) (by simp only [ht]; exact tendsto_const_nhds)
  have hT' : T' = p • g'⁻¹ + (w / n ^ 2) • dyad J' := by
    rw [presid, add_zero, add_zero, sub_sub, sub_eq_zero] at hA
    exact hA
  have hJJ : ip g' J' J' = -n ^ 2 := by
    have h1 := congrArg (gtr g') hT'
    rw [htr, gtr_add, gtr_smul, gtr_smul, gtr_dyad, gtr_inv hl] at h1
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h1
    have h2 : w / n ^ 2 * ip g' J' J' = -w := by linarith
    have h3 : w * (ip g' J' J' + n ^ 2) = 0 := by
      have h4 : w * ip g' J' J' = w / n ^ 2 * ip g' J' J' * n ^ 2 := by field_simp
      rw [mul_add, h4, h2]; ring
    have := (mul_eq_zero.1 h3).resolve_left hw.ne'
    linarith
  refine ⟨?_, ?_⟩
  · rw [ip_smul_left, ip_smul_right, hJJ]; field_simp
  · rw [dyad_smul, smul_smul, add_comm]
    conv_lhs => rw [hT']
    congr 2
    field_simp

/-- **The limit of a sequence of strict subsolutions with the same functions `p, w, n` is an exact solution.** -/
theorem limit_exact {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) {Ks : ℕ → Set (Pt 4)} (hKi : ∀ q, Ks q ⊆ interior (Ks (q + 1)))
    (hKΩ : ∀ q, Ks q ⊆ Ω) (hex : ∀ x ∈ Ω, ∃ q, x ∈ interior (Ks q)) {p w n : Pt 4 → ℝ} {ρ η : Pt 4 → ℝ}
    (hρ0 : ∀ x ∈ Ω, 0 < ρ x) (hρ1 : ∀ x ∈ Ω, ρ x ≤ 1) (hρη : ∀ x ∈ Ω, ρ x ≤ η x) {g : ℕ → Pt 4 → Mat4}
    {J : ℕ → Pt 4 → Vec4} {τ : ℕ → ℝ} (hsub : ∀ k, ExactSub Ω p w n (g k) (J k))
    (hsafe : ∀ x ∈ Ω, ∀ g' : Mat4, g'.IsSymm → MLe (g' - g 0 x) (ρ x) → IsLorentzian g')
    (hτ0 : ∀ k, 0 < τ k) (hτ1 : ∀ k, τ k ≤ (1 / 2) ^ k)
    (herr : ∀ k, ∀ x ∈ Ks k, MLe (presid (p x) (w x) (n x) (τ k) (g k x) (energy std (g k) x) (J k x)) ((1 / 2) ^ k))
    (hclose : ∀ k, ∀ x ∈ Ω, C1Le std (g k) (g (k + 1)) x ((1 / 2) ^ (k + 2) * ρ x))
    (hcur : ∀ k, ∀ x ∈ Ks k, VLe (J (k + 2) x - J (k + 1) x) ((1 / 2) ^ k))
    (hd2 : ∀ k, ∀ x ∈ Ks k, D2Le std (g (k + 1)) (g (k + 2)) x ((1 / 2) ^ k))
    {β : ℕ → Pt 4 → Mat4} (b1 : ∀ k, ContDiff ℝ ∞ (β k)) (b2 : ∀ k x a b, β k x a b = -β k x b a)
    (b3 : ∀ k, ∀ x ∈ Ω, MLe (β k x) ((1 / 2) ^ (k + 2) * ρ x))
    (b4 : ∀ k, ∀ x ∈ Ω, ∀ a, dens (g (k + 1)) (J (k + 1)) x a
      = dens (g k) (J k) x a + ∑ b, pd std b (fun y => β k y a b) x) :
    ∃ g' u B, ExactConclusion Ω p w n (g 0) (J 0) η g' u B := by
  have hl : ∀ k, ∀ x ∈ Ω, IsLorentzian (g k x) := fun k x hx => ((hsub k).strict x hx).lor
  have hd : ∀ k, ∀ x ∈ Ω, (g k x).det ≠ 0 := fun k x hx => (hl k x hx).isUnit_det.ne_zero
  have hw : ∀ x ∈ Ω, 0 < w x := fun x hx => ((hsub 0).strict x hx).w_pos
  have hn : ∀ x ∈ Ω, 0 < n x := fun x hx => ((hsub 0).strict x hx).n_pos
  have ha : Summable fun k : ℕ => ((1:ℝ) / 2) ^ k := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsm : ∀ k : ℕ, ∀ x ∈ Ω, (1 / 2 : ℝ) ^ (k + 1 + 2) * ρ x ≤ (1 / 2) ^ k := fun k x hx => by
    have h1 : (0:ℝ) < (1 / 2) ^ k := by positivity
    have h2 := hρ1 x hx
    have h3 := hρ0 x hx
    calc (1 / 2 : ℝ) ^ (k + 1 + 2) * ρ x = (1 / 2) ^ k * (ρ x / 8) := by ring
      _ ≤ (1 / 2) ^ k * 1 := mul_le_mul_of_nonneg_left (by linarith) h1.le
      _ = _ := mul_one _
  obtain ⟨g', hg'2, hg'u, hg'p⟩ := limit_metric std dirs_std hΩ hKi hKΩ hex (g := g) (fun k => (hsub k).smooth_g) ha
    (fun k x hx => by
      have hxΩ := hKΩ k hx
      exact ⟨⟨(hclose (k + 1) x hxΩ).1.mono (hsm k x hxΩ),
        fun c a b => ((hclose (k + 1) x hxΩ).2 c a b).trans (hsm k x hxΩ)⟩, hd2 k x hx⟩)
  obtain ⟨J', hJ'c, hJ'u, hJ'p⟩ := limit_current hΩ hKi hKΩ hex (J := J) (fun k => (hsub k).smooth_J.continuousOn) ha
    hcur
  have hcg : ∀ x ∈ Ω, ∀ a b, |g' x a b - g 0 x a b| ≤ ρ x := fun x hx a b =>
    limit_bound (hρ0 x hx).le (u := fun k => g k x a b) (fun k => (hclose k x hx).1 a b)
      (tendsto_entry (hg'p x hx).1 a b)
  have hcd : ∀ x ∈ Ω, ∀ c a b, |j1 std g' x c a b - j1 std (g 0) x c a b| ≤ ρ x := fun x hx c a b =>
    limit_bound (hρ0 x hx).le (u := fun k => j1 std (g k) x c a b) (fun k => (hclose k x hx).2 c a b)
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hg'p x hx).2.1 c) a) b)
  have hsymm : ∀ x ∈ Ω, (g' x).IsSymm := fun x hx => by
    refine Matrix.IsSymm.ext fun a b => ?_
    have h1 := tendsto_entry (hg'p x hx).1 a b
    have h2 := tendsto_entry (hg'p x hx).1 b a
    have h3 : (fun k => g k x b a) = fun k => g k x a b := by
      funext k; exact (hl k x hx).symm.apply a b
    rw [h3] at h2
    exact tendsto_nhds_unique h2 h1
  have hlor : ∀ x ∈ Ω, IsLorentzian (g' x) := fun x hx => hsafe x hx (g' x) (hsymm x hx) (hcg x hx)
  have hnull : ∀ x ∈ Ω, NullG (g' x) := fun x hx a => by
    have h1 := tendsto_entry (hg'p x hx).1 0 a
    have h2 : (fun k => g k x 0 a) = fun _ => if a = 1 then -1 else 0 := by
      funext k; exact ((hsub k).strict x hx).null a
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hd' : ∀ x ∈ Ω, (g' x).det ≠ 0 := fun x hx => (hlor x hx).isUnit_det.ne_zero
  have hTt : ∀ x ∈ Ω, Tendsto (fun k => energy std (g k) x) atTop (𝓝 (energy std g' x)) := fun x hx =>
    tendsto_energy std hΩ (fun k => (hsub k).smooth_g) hg'2 hx (fun k => hd k x hx) (hd' x hx) (hg'p x hx).1
      (hg'p x hx).2.1 (hg'p x hx).2.2
  -- the equation
  have hpow : Tendsto (fun k : ℕ => ((1:ℝ) / 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hτ : Tendsto τ atTop (𝓝 0) := squeeze_zero (fun k => (hτ0 k).le) hτ1 hpow
  have hmono : Monotone Ks := monotone_nat_of_le_succ fun q => (hKi q).trans interior_subset
  have hfl := fun x (hx : x ∈ Ω) => limit_presid (hw x hx) (hn x hx) (hg'p x hx).1 (hTt x hx) (hJ'p x hx) hτ hpow
    (hlor x hx) (fun k => ((hsub k).strict x hx).trace) (by
      obtain ⟨q, hq⟩ := hex x hx
      filter_upwards [eventually_ge_atTop q] with k hk
      exact herr k x (hmono hk (interior_subset hq)))
  have hcur' : ∀ x ∈ Ω, n x • ((n x)⁻¹ • J' x) = J' x := fun x hx => by
    rw [smul_smul, mul_inv_cancel₀ (hn x hx).ne', one_smul]
  have huc : ContinuousOn (fun x => (n x)⁻¹ • J' x) Ω :=
    ((hsub 0).smooth_n.continuousOn.inv₀ fun x hx => (hn x hx).ne').smul hJ'c
  -- the current
  have hlim : ∀ S, IsCompact S → S ⊆ Ω → ∀ a, TendstoUniformlyOn (fun k x => dens (g k) (J k) x a)
      (fun x => dens g' J' x a) atTop S := fun S hS hSΩ a =>
    limit_dens hS hSΩ hg'2.continuousOn hJ'c (hg'u S hS hSΩ) (hJ'u S hS hSΩ) a
  obtain ⟨B, B1, B2, B3, B4⟩ := limit_potential std hΩ (fun k => (hsub k).smooth_g) (fun k => (hsub k).smooth_J)
    hl (r := ρ) (fun x hx => ⟨(hρ0 x hx).le, hρ1 x hx⟩) b1 b2 b3 b4
    hg'2.continuousOn hJ'c hlim hd'
  have hcons := limit_conserved std hΩ (fun k => (hsub k).smooth_g) (fun k => (hsub k).smooth_J)
    hl (fun k => (hsub k).conserved) hg'2.continuousOn hJ'c hlim
  have hdc : ∀ x ∈ Ω, ∀ a, dens g' (fun y => n y • ((n y)⁻¹ • J' y)) x a = dens g' J' x a :=
    fun x hx a => by simp only [dens, hcur' x hx]
  refine ⟨g', fun x => (n x)⁻¹ • J' x, B, hg'2, huc, hlor, hnull, fun x hx => (hfl x hx).1,
    fun x hx a b => ?_, fun φ hφ => ?_, fun x hx a b => (hcg x hx a b).trans (hρη x hx),
    fun x hx c a b => (hcd x hx c a b).trans (hρη x hx), B1, B2,
    fun x hx a b => (B3 x hx a b).trans (hρη x hx), fun φ hφ a => ?_⟩
  · have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
    have e1 : einstein std g' x = (8 * Real.pi) • energy std g' x := by
      rw [energy, smul_smul, mul_inv_cancel₀ h8, one_smul]
    have e2 := congrFun (congrFun (hfl x hx).2 a) b
    rw [e1, Matrix.smul_apply, e2]
    simp only [Matrix.smul_apply, Matrix.add_apply, dyad_apply, smul_eq_mul]
  · rw [← hcons φ hφ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · simp only [hdc x (hφ.2.2 hx)]
    · simp only [pd_eq_zero_of_notMem std hx, mul_zero]
  · rw [← B4 φ hφ a]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · simp only [hdc x (hφ.2.2 hx)]
    · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-! ## 2. The sequence of states -/

/-- The domain of stage `q`. -/
def dom (Ω : Set (Pt 4)) (b : ℕ → ℝ) (q : ℕ) : Set (Pt 4) := Ω ∩ {x | x 0 < b q}

lemma dom_inter {Ω : Set (Pt 4)} {b : ℕ → ℝ} (hb : StrictAnti b) (q : ℕ) :
    dom Ω b q ∩ {x | x 0 < b (q + 1)} = dom Ω b (q + 1) := by
  ext x
  simp only [dom, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans (hb (Nat.lt_succ_self q))⟩, h2⟩

/-- What is known at stage `q`: a strict subsolution on `Ω_q` with the functions `p, w, n`, on `Ks q` bounded by `M` and
near a fluid with parameter `τ`. -/
structure XGood (p w n : Pt 4 → ℝ) (Ωs : ℕ → Set (Pt 4)) (om : ℝ → ℝ → ℝ) (K : ℝ → ℝ) (Ks : ℕ → Set (Pt 4)) (q : ℕ)
    (s : IterState 4) : Prop where
  sub : ExactSub (Ωs q) p w n s.1 s.2.1
  one_le : 1 ≤ s.2.2.1
  pos : 0 < s.2.2.2
  small : K s.2.2.1 * √s.2.2.2 ≤ (1 / 2) ^ q
  le : s.2.2.2 ≤ (1 / 2) ^ q
  val : ∀ x ∈ Ks q, PVal s.2.2.1 (p x) (w x) (n x) (s.1 x) (s.2.1 x)
  near : ∀ x ∈ Ks q, MLe (presid (p x) (w x) (n x) s.2.2.2 (s.1 x) (energy std s.1 x) (s.2.1 x)) (om s.2.2.1 s.2.2.2)
  err : ∀ x ∈ Ks q, MLe (presid (p x) (w x) (n x) s.2.2.2 (s.1 x) (energy std s.1 x) (s.2.1 x)) ((1 / 2) ^ q)

/-- The change from stage `q` to stage `q + 1`, on the final domain `Ω'`. -/
structure XNext (Ω' : Set (Pt 4)) (ρ : Pt 4 → ℝ) (Ks : ℕ → Set (Pt 4)) (q : ℕ) (s s' : IterState 4) : Prop where
  pot : ∃ β : Pt 4 → Mat4, ContDiff ℝ ∞ β ∧ (∀ x a b, β x a b = -β x b a) ∧
    (∀ x ∈ Ω', MLe (β x) ((1 / 2) ^ (q + 2) * ρ x)) ∧
    ∀ x ∈ Ω', ∀ a, dens s'.1 s'.2.1 x a = dens s.1 s.2.1 x a + ∑ b, pd std b (fun y => β y a b) x
  close : ∀ x ∈ Ω', C1Le std s.1 s'.1 x ((1 / 2) ^ (q + 2) * ρ x)
  cur : ∀ x ∈ Ks (q - 1), VLe (s'.2.1 x - s.2.1 x) (2 * (1 / 2) ^ q)
  d2 : ∀ x ∈ Ks (q - 1), D2Le std s.1 s'.1 x (2 * (1 / 2) ^ q)

/-- The conclusion of `MasterExact` for given constants. -/
def StepX (om : ℝ → ℝ → ℝ) (K : ℝ → ℝ) : Prop :=
  ∀ (Ω : Set (Pt 4)) (b : ℝ) (p w n : Pt 4 → ℝ) (g : Pt 4 → Mat4) (J : Pt 4 → Vec4) (L₀ S₀ S₁ : Set (Pt 4)) (M τ : ℝ),
    IsOpen Ω → Fwd Ω b → ExactSub Ω p w n g J → IsCompact L₀ → IsCompact S₀ → IsCompact S₁ → L₀ ⊆ interior S₀ →
    S₀ ⊆ S₁ → S₁ ⊆ Ω ∩ {x | x 0 < b} → 1 ≤ M → 0 < τ → K M * √τ ≤ 1 →
    (∀ x ∈ S₀, PVal M (p x) (w x) (n x) (g x) (J x) ∧
      MLe (presid (p x) (w x) (n x) τ (g x) (energy std g x) (J x)) (om M τ)) →
    ∃ (S₂ : Set (Pt 4)) (M' τ₀ : ℝ), IsCompact S₂ ∧ S₂ ⊆ Ω ∩ {x | x 0 < b} ∧ 1 ≤ M' ∧ 0 < τ₀ ∧
      ∀ τ' e : ℝ, 0 < τ' → τ' < τ₀ → 0 < e → ∃ (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4),
        ExactSub (Ω ∩ {x | x 0 < b}) p w n g' J' ∧ XMove Ω S₂ b e g J g' J' ∧
        (∀ x ∈ S₁, PVal M' (p x) (w x) (n x) (g' x) (J' x) ∧
          MLe (presid (p x) (w x) (n x) τ' (g' x) (energy std g' x) (J' x)) e) ∧
        ∀ x ∈ L₀, VLe (J' x - J x) (K M * √τ + e) ∧ D2Le std g g' x (K M * √τ + e)

/-- One stage: from `XGood q` to `XGood (q+1)`. The error is chosen small against `ρ` on the tube, which is compact. -/
theorem xstage {Ω : Set (Pt 4)} {T T' : ℝ} {b : ℕ → ℝ} {p w n : Pt 4 → ℝ} {om : ℝ → ℝ → ℝ} {K : ℝ → ℝ}
    {Ks : ℕ → Set (Pt 4)} {ρ : Pt 4 → ℝ} (hΩ : IsOpen Ω)
    (hfl : ∀ x ∈ Ω, ∀ s : ℝ, 0 ≤ s → x 0 + s < T → x + s • std 0 ∈ Ω) (hb : StrictAnti b) (hbT : ∀ q, b q ≤ T)
    (hbT' : ∀ q, T' < b q) (hK : IsConst K) (hom : ∀ M τ, 1 ≤ M → 0 < τ → 0 < om M τ) (step : StepX om K)
    (h0 : Ks 0 = ∅) (hKc : ∀ q, IsCompact (Ks q)) (hKi : ∀ q, Ks q ⊆ interior (Ks (q + 1)))
    (hKΩ : ∀ q, Ks q ⊆ Ω ∩ {x | x 0 < T'}) (hρ : ContinuousOn ρ Ω) (hρ0 : ∀ x ∈ Ω, 0 < ρ x) (q : ℕ) (s : IterState 4)
    (hs : XGood p w n (dom Ω b) om K Ks q s) :
    ∃ s', XGood p w n (dom Ω b) om K Ks (q + 1) s' ∧ XNext (Ω ∩ {x | x 0 < T'}) ρ Ks q s s' := by
  have hp : ∀ k : ℕ, (0:ℝ) < (1 / 2) ^ k := fun k => by positivity
  have hp1 : ∀ k : ℕ, ((1:ℝ) / 2) ^ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have hsub : Ks (q - 1) ⊆ interior (Ks q) := by
    cases q with
    | zero => simp [h0]
    | succ q => exact hKi q
  have hD : IsOpen (dom Ω b q) := hΩ.inter (isOpen_level _)
  have hDΩ : dom Ω b q ⊆ Ω := Set.inter_subset_left
  have hF : Fwd (dom Ω b q) (b (q + 1)) := fwd_inter hfl (hb (Nat.lt_succ_self q)) (hbT q)
  have hΩ' : Ω ∩ {x | x 0 < T'} ⊆ dom Ω b q := fun x hx => ⟨hx.1, lt_trans hx.2 (hbT' q)⟩
  have hK1 : Ks (q + 1) ⊆ dom Ω b q ∩ {x | x 0 < b (q + 1)} := fun x hx =>
    ⟨hΩ' (hKΩ _ hx), lt_trans (hKΩ _ hx).2 (hbT' _)⟩
  obtain ⟨S₂, M', τ₀, hS₂, hS₂Ω, hM', hτ₀, H⟩ := step (dom Ω b q) (b (q + 1)) p w n s.1 s.2.1 (Ks (q - 1)) (Ks q)
    (Ks (q + 1)) s.2.2.1 s.2.2.2 hD hF hs.sub (hKc _) (hKc _) (hKc _) hsub ((hKi q).trans interior_subset) hK1
    hs.one_le hs.pos (hs.small.trans (hp1 q)) (fun x hx => ⟨hs.val x hx, hs.near x hx⟩)
  obtain ⟨τ', hτ'0, hτ'1, hτ'2, hτ'3⟩ := exists_small_tau (hK.2 M') (hp (q + 1)) hτ₀
  have hS₂D : S₂ ⊆ dom Ω b q := hS₂Ω.trans Set.inter_subset_left
  have htΩ : tube S₂ (b (q + 1)) ⊆ Ω := (tube_subset hF hS₂D).trans hDΩ
  have hS₂t : S₂ ⊆ tube S₂ (b (q + 1)) := fun x hx => subset_tube hx (le_of_lt (hS₂Ω hx).2)
  obtain ⟨c, hc, hcρ⟩ := (tube_compact hS₂ (b (q + 1))).exists_forall_le' (hρ.mono htΩ) (a := 0)
    (fun x hx => hρ0 x (htΩ hx))
  have hom' := hom M' τ' hM' hτ'0
  obtain ⟨g', J', h1, h2, h5, h6⟩ := H τ' (min (om M' τ') (min ((1 / 2) ^ (q + 2) * c) ((1 / 2) ^ (q + 1))))
    hτ'0 hτ'1 (lt_min hom' (lt_min (mul_pos (hp _) hc) (hp _)))
  set e := min (om M' τ') (min ((1 / 2) ^ (q + 2) * c) ((1 / 2) ^ (q + 1)))
  have e1 : e ≤ om M' τ' := min_le_left _ _
  have e2 : e ≤ (1 / 2) ^ (q + 2) * c := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : e ≤ (1 / 2) ^ (q + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have e4 : ∀ x ∈ tube S₂ (b (q + 1)), e ≤ (1 / 2) ^ (q + 2) * ρ x := fun x hx =>
    e2.trans (mul_le_mul_of_nonneg_left (hcρ x hx) (hp _).le)
  have e5 : ∀ x ∈ Ω, 0 ≤ (1 / 2) ^ (q + 2) * ρ x := fun x hx => (mul_pos (hp _) (hρ0 x hx)).le
  have e6 : K s.2.2.1 * √s.2.2.2 + e ≤ 2 * (1 / 2) ^ q := by
    have h7 : (1 / 2 : ℝ) ^ (q + 1) ≤ (1 / 2) ^ q := by
      rw [pow_succ]; have := hp q; linarith
    have := hs.small; linarith
  rw [dom_inter hb] at h1
  refine ⟨(g', J', M', τ'), ⟨h1, hM', hτ'0, hτ'2, hτ'3, fun x hx => (h5 x hx).1,
    fun x hx => (h5 x hx).2.mono e1, fun x hx => (h5 x hx).2.mono e3⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨β, b1, b2, b3, b4, b5⟩ := h2.current
    refine ⟨β, b1, b2, fun x hx => ?_, fun x hx => b5 x (hΩ' hx)⟩
    by_cases hxS : x ∈ S₂
    · exact (b4 x).mono (e4 x (hS₂t hxS))
    · intro a b; rw [b3 x hxS]; simpa using e5 x hx.1
  · intro x hx
    have hxb : x 0 < b (q + 1) := lt_trans hx.2 (hbT' _)
    by_cases hxS : x ∈ tube S₂ (b (q + 1))
    · have h7 := h2.close x (hΩ' hx) hxb
      exact ⟨h7.1.mono (e4 x hxS), fun c' a b => (h7.2 c' a b).trans (e4 x hxS)⟩
    · have h7 := h2.eventually_eq hD hS₂ (hΩ' hx) hxb hxS
      refine ⟨fun a b => ?_, fun c' a b => ?_⟩
      · change |g' x a b - s.1 x a b| ≤ _
        rw [h7.self_of_nhds]; simpa using e5 x hx.1
      · have h8 : pd std c' (fun y => g' y a b) x = pd std c' (fun y => s.1 y a b) x :=
          pd_congr std (h7.mono fun y hy => by simp only [hy])
        change |pd std c' (fun y => g' y a b) x - pd std c' (fun y => s.1 y a b) x| ≤ _
        rw [h8]; simpa using e5 x hx.1
  · exact fun x hx => (h6 x hx).1.mono e6
  · exact fun x hx c' d a b => ((h6 x hx).2 c' d a b).trans e6

/-- The first state. -/
theorem xgood_zero {Ωs : ℕ → Set (Pt 4)} {p w n : Pt 4 → ℝ} {om : ℝ → ℝ → ℝ} {K : ℝ → ℝ} (hK : IsConst K)
    {Ks : ℕ → Set (Pt 4)} (h0 : Ks 0 = ∅) {g₀ : Pt 4 → Mat4} {J₀ : Pt 4 → Vec4} (h : ExactSub (Ωs 0) p w n g₀ J₀) :
    ∃ τ, XGood p w n Ωs om K Ks 0 (g₀, J₀, 1, τ) := by
  obtain ⟨τ, t1, -, t2, t3⟩ := exists_small_tau (hK.2 1) one_pos one_pos
  exact ⟨τ, h, le_rfl, t1, by simpa using t2, by simpa using t3, by simp [h0], by simp [h0], by simp [h0]⟩

/-- The infinite sequence of states. -/
theorem exists_xstates {Ωs : ℕ → Set (Pt 4)} {Ω' : Set (Pt 4)} {p w n : Pt 4 → ℝ} {om : ℝ → ℝ → ℝ} {K : ℝ → ℝ}
    {Ks : ℕ → Set (Pt 4)} {ρ : Pt 4 → ℝ}
    (hst : ∀ q s, XGood p w n Ωs om K Ks q s → ∃ s', XGood p w n Ωs om K Ks (q + 1) s' ∧ XNext Ω' ρ Ks q s s')
    {s₀ : IterState 4} (h₀ : XGood p w n Ωs om K Ks 0 s₀) :
    ∃ s : ℕ → IterState 4, s 0 = s₀ ∧ ∀ q, XGood p w n Ωs om K Ks q (s q) ∧ XNext Ω' ρ Ks q (s q) (s (q + 1)) := by
  choose F hF using hst
  let S : ∀ q, {s : IterState 4 // XGood p w n Ωs om K Ks q s} := fun q =>
    Nat.rec ⟨s₀, h₀⟩ (fun q s => ⟨F q s.1 s.2, (hF q s.1 s.2).1⟩) q
  exact ⟨fun q => (S q).1, rfl, fun q => ⟨(S q).2, (hF q (S q).1 (S q).2).2⟩⟩

/-! ## 3. The theorem -/

/-- Levels between `T'` and `T`. -/
lemma exists_levels {T T' : ℝ} (h : T' < T) : ∃ b : ℕ → ℝ, StrictAnti b ∧ (∀ q, b q ≤ T) ∧ ∀ q, T' < b q := by
  have h0 : 0 < T - T' := by linarith
  refine ⟨fun q => T' + (T - T') * (1 / 2) ^ q, fun a b hab => ?_, fun q => ?_, fun q => ?_⟩
  · have h1 : ((1:ℝ) / 2) ^ b < (1 / 2) ^ a := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hab
    have := mul_lt_mul_of_pos_left h1 h0
    simp only; linarith
  · have h1 : ((1:ℝ) / 2) ^ q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 h0.le
    simp only; linarith
  · have : 0 < (T - T') * (1 / 2) ^ q := by positivity
    simp only; linarith

/-- **P6b. The theorem from the stages.** -/
theorem theoremExact (hM : MasterExact) : TheoremExact := by
  obtain ⟨om, K, hK, hom, step⟩ := hM
  intro Ω T T' p w n g₀ J₀ η hΩ hfl hTT h hη hη0
  have hΩ' : IsOpen (Ω ∩ {x | x 0 < T'}) := hΩ.inter (isOpen_level _)
  obtain ⟨Ks, hK0, hKc, hKi, hKΩ, hex⟩ := exists_exhaustion hΩ'
  obtain ⟨b, hb, hbT, hbT'⟩ := exists_levels hTT
  obtain ⟨r, hrc, hr, hsafe⟩ := safe_radius Law.dust (t₀ := fun _ => -1) h.smooth_g.continuousOn continuousOn_const
    (fun x hx => (h.strict x hx).lor) (fun x _ => by show (-1:ℝ) < 0; norm_num)
  have hρc : ContinuousOn (fun x => min (r x) (η x)) Ω := hrc.inf hη
  have hρ0 : ∀ x ∈ Ω, 0 < min (r x) (η x) := fun x hx => lt_min (hr x hx).1 (hη0 x hx)
  obtain ⟨τ₁, hg0⟩ := xgood_zero (Ωs := dom Ω b) (om := om) hK hK0 (h.mono Set.inter_subset_left)
  obtain ⟨s, hs0, hs⟩ := exists_xstates
    (xstage hΩ hfl hb hbT hbT' hK hom step hK0 hKc hKi hKΩ hρc hρ0) hg0
  have hhalf : ∀ k : ℕ, 2 * ((1:ℝ) / 2) ^ (k + 1) = (1 / 2) ^ k := fun k => by rw [pow_succ]; ring
  choose β b1 b2 b3 b4 using fun k => (hs k).2.pot
  have key := limit_exact hΩ' hKi hKΩ hex (ρ := fun x => min (r x) (η x)) (η := η)
    (g := fun k => (s k).1) (J := fun k => (s k).2.1) (τ := fun k => (s k).2.2.2) (fun x hx => hρ0 x hx.1)
    (fun x hx => (min_le_left _ _).trans (hr x hx.1).2) (fun x _ => min_le_right _ _)
    (fun k => (hs k).1.sub.mono fun x hx => ⟨hx.1, lt_trans hx.2 (hbT' k)⟩)
    (fun x hx g' h1 h2 => by
      rw [hs0] at h2
      exact (hsafe x hx.1 g' (-1) h1 (h2.mono (min_le_left _ _)) (by simpa using (hr x hx.1).1.le)).1)
    (fun k => (hs k).1.pos) (fun k => (hs k).1.le) (fun k => (hs k).1.err) (fun k => (hs k).2.close)
    (fun k x hx => ((hs (k + 1)).2.cur x hx).mono (hhalf k).le)
    (fun k x hx c d a b => ((hs (k + 1)).2.d2 x hx c d a b).trans (hhalf k).le) b1 b2 b3 b4
  rwa [hs0] at key

/-! ## 4. Together with the other packages -/

/-- The assembly with the corrected package 4 (`TermsExactB`). It replaces `assembly`. -/
theorem assemblyB (p1 : NullGeometry) (p2 : OscOde) (p3 : NullGeometry → OscOde → PatchExact)
    (p4 : PatchExact → TermsExactB) (p5 : DecompExact) (p5b : CompactExact) : TheoremExact :=
  theoremExact (masterExact (p4 (p3 p1 p2)) p5 p5b)

/-- **Theorem B in null coordinates**, without hypotheses: exact solutions with prescribed `p, w = ε + p, n`. -/
theorem exactSolutions : TheoremExact :=
  assemblyB nullGeometry oscOde patchExact termsExactB decompExact compactExact

/-- **Exact radiation solutions near the radiation universe**, without hypotheses. -/
theorem radiationSolutions : RadiationUniverse := radiationUniverse exactSolutions radiationStart

end Exact
end Flexibility
