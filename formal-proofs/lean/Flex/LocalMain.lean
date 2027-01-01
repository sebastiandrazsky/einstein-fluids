import Flex.Main
import Flex.LocalMaster

/-!
# Theorem E, locality

`locality_open`, `locality`: finitely many strict subsolutions for the same law that coincide on an open set (or on a
set contained in the closure of its interior) have exact solutions as in Theorem A that coincide there. The solutions
are limits of the stages of `LocalMaster.lean`, which coincide on that set.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Loc

variable {m : ℕ} (P : Fin 4 → Pt m)

/-- `limit_solution` with the information that the solution is the pointwise limit of the states: `g_n → g'` and
`J_n → n(t') u`. The proof is that of `limit_solution`. -/
theorem limit_solution_tendsto (hP : Dirs P) (L : Law) {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {Ks : ℕ → Set (Pt m)}
    (hKi : ∀ q, Ks q ⊆ interior (Ks (q + 1))) (hKΩ : ∀ q, Ks q ⊆ Ω) (hex : ∀ x ∈ Ω, ∃ q, x ∈ interior (Ks q))
    {ρ η : Pt m → ℝ} (hρ0 : ∀ x ∈ Ω, 0 < ρ x) (hρ1 : ∀ x ∈ Ω, ρ x ≤ 1) (hρη : ∀ x ∈ Ω, ρ x ≤ η x)
    {g : ℕ → Pt m → Mat4} {J : ℕ → Pt m → Vec4} {τ : ℕ → ℝ} (hsub : ∀ n, StrictSub P L Ω (g n) (J n))
    (hsafe : ∀ x ∈ Ω, ∀ (g' : Mat4) (t : ℝ), g'.IsSymm → MLe (g' - g 0 x) (ρ x) → |t - trT P (g 0) x| ≤ ρ x →
      IsLorentzian g' ∧ t ∈ L.I)
    (hτ0 : ∀ n, 0 < τ n) (hτ1 : ∀ n, τ n ≤ (1 / 2) ^ n)
    (herr : ∀ n, ∀ x ∈ Ks n, MLe (L.resid (τ n) (g n x) (energy P (g n) x) (J n x)) ((1 / 2) ^ n))
    (hclose : ∀ n, ∀ x ∈ Ω, C1Le P (g n) (g (n + 1)) x ((1 / 2) ^ (n + 2) * ρ x))
    (htrace : ∀ n, ∀ x ∈ Ω, |trT P (g (n + 1)) x - trT P (g n) x| ≤ (1 / 2) ^ (n + 2) * ρ x)
    (hcur : ∀ n, ∀ x ∈ Ks n, VLe (J (n + 2) x - J (n + 1) x) ((1 / 2) ^ n))
    (hd2 : ∀ n, ∀ x ∈ Ks n, D2Le P (g (n + 1)) (g (n + 2)) x ((1 / 2) ^ n))
    {β : ℕ → Pt m → Mat4} (b1 : ∀ n, ContDiff ℝ ∞ (β n)) (b2 : ∀ n x a b, β n x a b = -β n x b a)
    (b3 : ∀ n, ∀ x ∈ Ω, MLe (β n x) ((1 / 2) ^ (n + 2) * ρ x))
    (b4 : ∀ n, ∀ x ∈ Ω, ∀ a, dens (g (n + 1)) (J (n + 1)) x a
      = dens (g n) (J n) x a + ∑ b, pd P b (fun y => β n y a b) x) :
    ∃ g' u B, Conclusion P L Ω (g 0) (J 0) η g' u B ∧ (∀ x ∈ Ω, Tendsto (fun n => g n x) atTop (𝓝 (g' x))) ∧
      ∀ x ∈ Ω, Tendsto (fun n => J n x) atTop (𝓝 (current P L g' u x)) := by
  have hd : ∀ n, ∀ x ∈ Ω, (g n x).det ≠ 0 := fun n x hx => ((hsub n).lorentz x hx).isUnit_det.ne_zero
  have ha : Summable fun n : ℕ => ((1:ℝ) / 2) ^ n := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsm : ∀ n : ℕ, ∀ x ∈ Ω, (1 / 2 : ℝ) ^ (n + 1 + 2) * ρ x ≤ (1 / 2) ^ n := fun n x hx => by
    have h1 : (0:ℝ) < (1 / 2) ^ n := by positivity
    have h2 := hρ1 x hx
    have h3 := hρ0 x hx
    calc (1 / 2 : ℝ) ^ (n + 1 + 2) * ρ x = (1 / 2) ^ n * (ρ x / 8) := by ring
      _ ≤ (1 / 2) ^ n * 1 := mul_le_mul_of_nonneg_left (by linarith) h1.le
      _ = _ := mul_one _
  obtain ⟨g', hg'2, hg'u, hg'p⟩ := limit_metric P hP hΩ hKi hKΩ hex (g := g) (fun n => (hsub n).smooth_g) ha
    (fun n x hx => by
      have hxΩ := hKΩ n hx
      exact ⟨⟨(hclose (n + 1) x hxΩ).1.mono (hsm n x hxΩ),
        fun c a b => ((hclose (n + 1) x hxΩ).2 c a b).trans (hsm n x hxΩ)⟩, hd2 n x hx⟩)
  obtain ⟨J', hJ'c, hJ'u, hJ'p⟩ := limit_current hΩ hKi hKΩ hex (J := J) (fun n => (hsub n).smooth_J.continuousOn) ha
    hcur
  have hcg : ∀ x ∈ Ω, ∀ a b, |g' x a b - g 0 x a b| ≤ ρ x := fun x hx a b =>
    limit_bound (hρ0 x hx).le (u := fun n => g n x a b) (fun n => (hclose n x hx).1 a b)
      (tendsto_entry (hg'p x hx).1 a b)
  have hcd : ∀ x ∈ Ω, ∀ c a b, |j1 P g' x c a b - j1 P (g 0) x c a b| ≤ ρ x := fun x hx c a b =>
    limit_bound (hρ0 x hx).le (u := fun n => j1 P (g n) x c a b) (fun n => (hclose n x hx).2 c a b)
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hg'p x hx).2.1 c) a) b)
  have hsymm : ∀ x ∈ Ω, (g' x).IsSymm := fun x hx => by
    refine Matrix.IsSymm.ext fun a b => ?_
    have h1 := tendsto_entry (hg'p x hx).1 a b
    have h2 := tendsto_entry (hg'p x hx).1 b a
    have h3 : (fun n => g n x b a) = fun n => g n x a b := by
      funext n; exact ((hsub n).lorentz x hx).symm.apply a b
    rw [h3] at h2
    exact tendsto_nhds_unique h2 h1
  have hlor : ∀ x ∈ Ω, IsLorentzian (g' x) := fun x hx =>
    (hsafe x hx (g' x) (trT P (g 0) x) (hsymm x hx) (hcg x hx) (by simpa using (hρ0 x hx).le)).1
  have hd' : ∀ x ∈ Ω, (g' x).det ≠ 0 := fun x hx => (hlor x hx).isUnit_det.ne_zero
  have hTt : ∀ x ∈ Ω, Tendsto (fun n => energy P (g n) x) atTop (𝓝 (energy P g' x)) := fun x hx =>
    tendsto_energy P hΩ (fun n => (hsub n).smooth_g) hg'2 hx (fun n => hd n x hx) (hd' x hx) (hg'p x hx).1
      (hg'p x hx).2.1 (hg'p x hx).2.2
  have htt : ∀ x ∈ Ω, Tendsto (fun n => trT P (g n) x) atTop (𝓝 (trT P g' x)) := by
    intro x hx
    have h1 := tendsto_gtr (hg'p x hx).1 (hTt x hx)
    unfold trT
    exact h1
  have hct : ∀ x ∈ Ω, |trT P g' x - trT P (g 0) x| ≤ ρ x := fun x hx =>
    limit_bound (hρ0 x hx).le (u := fun n => trT P (g n) x) (fun n => htrace n x hx) (htt x hx)
  have hmem : ∀ x ∈ Ω, trT P g' x ∈ L.I := fun x hx =>
    (hsafe x hx (g' x) (trT P g' x) (hsymm x hx) (hcg x hx) (hct x hx)).2
  -- the equation
  have hpow : Tendsto (fun n : ℕ => ((1:ℝ) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hτ : Tendsto τ atTop (𝓝 0) := squeeze_zero (fun n => (hτ0 n).le) hτ1 hpow
  have hmono : Monotone Ks := monotone_nat_of_le_succ fun q => (hKi q).trans interior_subset
  have hfl := fun x (hx : x ∈ Ω) => limit_fluid L (hg'p x hx).1 (hTt x hx) (hJ'p x hx) hτ hpow (hlor x hx)
    (hmem x hx) (by
      obtain ⟨q, hq⟩ := hex x hx
      filter_upwards [eventually_ge_atTop q] with n hn
      exact herr n x (hmono hn (interior_subset hq)))
  have hnpos : ∀ x ∈ Ω, 0 < L.n (trT P g' x) := fun x hx => L.n_pos _ (hmem x hx)
  have hcur' : ∀ x ∈ Ω, current P L g' (fun x => (L.n (trT P g' x))⁻¹ • J' x) x = J' x := fun x hx => by
    simp only [current, smul_smul, mul_inv_cancel₀ (hnpos x hx).ne', one_smul]
  have htc : ContinuousOn (trT P g') Ω := (continuousOn_energy P hΩ hg'2 hd').2
  have huc : ContinuousOn (fun x => (L.n (trT P g' x))⁻¹ • J' x) Ω :=
    ((L.smooth_n.continuousOn.comp htc hmem).inv₀ fun x hx => (hnpos x hx).ne').smul hJ'c
  -- the current
  have hlim : ∀ S, IsCompact S → S ⊆ Ω → ∀ a, TendstoUniformlyOn (fun n x => dens (g n) (J n) x a)
      (fun x => dens g' J' x a) atTop S := fun S hS hSΩ a =>
    limit_dens hS hSΩ hg'2.continuousOn hJ'c (hg'u S hS hSΩ) (hJ'u S hS hSΩ) a
  obtain ⟨B, B1, B2, B3, B4⟩ := limit_potential P hΩ (fun n => (hsub n).smooth_g) (fun n => (hsub n).smooth_J)
    (fun n => (hsub n).lorentz) (r := ρ) (fun x hx => ⟨(hρ0 x hx).le, hρ1 x hx⟩) b1 b2 b3 b4
    hg'2.continuousOn hJ'c hlim hd'
  have hcons := limit_conserved P hΩ (fun n => (hsub n).smooth_g) (fun n => (hsub n).smooth_J)
    (fun n => (hsub n).lorentz) (fun n => (hsub n).conserved) hg'2.continuousOn hJ'c hlim
  have hdc : ∀ x ∈ Ω, ∀ a, dens g' (current P L g' (fun x => (L.n (trT P g' x))⁻¹ • J' x)) x a = dens g' J' x a :=
    fun x hx a => by simp only [dens, hcur' x hx]
  refine ⟨g', fun x => (L.n (trT P g' x))⁻¹ • J' x, B, ⟨hg'2, huc, hlor, fun x hx => (hfl x hx).1, hmem,
    fun x hx a b => ?_, fun φ hφ => ?_, fun x hx a b => (hcg x hx a b).trans (hρη x hx),
    fun x hx c a b => (hcd x hx c a b).trans (hρη x hx), fun x hx => (hct x hx).trans (hρη x hx), B1, B2,
    fun x hx a b => (B3 x hx a b).trans (hρη x hx), fun φ hφ a => ?_⟩,
    fun x hx => (hg'p x hx).1, fun x hx => by rw [hcur' x hx]; exact hJ'p x hx⟩
  · have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
    have e1 : einstein P g' x = (8 * Real.pi) • energy P g' x := by
      rw [energy, smul_smul, mul_inv_cancel₀ h8, one_smul]
    have e2 := congrFun (congrFun (hfl x hx).2 a) b
    rw [e1, Matrix.smul_apply, e2]
    simp only [Matrix.smul_apply, Matrix.add_apply, dyad_apply, smul_eq_mul]
    rfl
  · rw [← hcons φ hφ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · simp only [hdc x (hφ.2.2 hx)]
    · simp only [pd_eq_zero_of_notMem P hx, mul_zero]
  · rw [← B4 φ hφ a]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · simp only [hdc x (hφ.2.2 hx)]
    · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero]


/-- One stage for one state, when the new state of H3 is given. The proof is the second part of the proof of `stage`. -/
theorem stage_core {L : Law} {Ω : Set (Pt m)} {om : ℝ → ℝ → ℝ} {K : ℝ → ℝ} {Ks : ℕ → Set (Pt m)} {ρ : Pt m → ℝ}
    (hρ0 : ∀ x ∈ Ω, 0 < ρ x) {q : ℕ} {s : IterState m} (hs : Good P L Ω om K Ks q s) {S₂ : Set (Pt m)}
    (hS₂ : IsCompact S₂) {M' τ' c e : ℝ} (hM' : 1 ≤ M') (hτ'0 : 0 < τ') (hτ'2 : K M' * √τ' ≤ (1 / 2) ^ (q + 1))
    (hτ'3 : τ' ≤ (1 / 2) ^ (q + 1)) (hcρ : ∀ x ∈ S₂, c ≤ ρ x) (e1 : e ≤ om M' τ') (e2 : e ≤ (1 / 2) ^ (q + 2) * c)
    (e3 : e ≤ (1 / 2) ^ (q + 1)) {g' : Pt m → Mat4} {J' : Pt m → Vec4}
    (h : StageEst P L Ω (Ks (q - 1)) (Ks (q + 1)) S₂ M' τ' e (K s.2.2.1 * √s.2.2.2) s.1 s.2.1 g' J') :
    Good P L Ω om K Ks (q + 1) (g', J', M', τ') ∧ Next P Ω ρ Ks q s (g', J', M', τ') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hp : ∀ n : ℕ, (0:ℝ) < (1 / 2) ^ n := fun n => by positivity
  have e4 : ∀ x ∈ S₂, e ≤ (1 / 2) ^ (q + 2) * ρ x := fun x hx =>
    e2.trans (mul_le_mul_of_nonneg_left (hcρ x hx) (hp _).le)
  have e5 : ∀ x ∈ Ω, 0 ≤ (1 / 2) ^ (q + 2) * ρ x := fun x hx => (mul_pos (hp _) (hρ0 x hx)).le
  have e6 : K s.2.2.1 * √s.2.2.2 + e ≤ 2 * (1 / 2) ^ q := by
    have h7 : (1 / 2 : ℝ) ^ (q + 1) ≤ (1 / 2) ^ q := by
      rw [pow_succ]; have := hp q; linarith
    have := hs.small; linarith
  refine ⟨⟨h1, hM', hτ'0, hτ'2, hτ'3, fun x hx => (h5 x hx).1,
    fun x hx => (h5 x hx).2.mono e1, fun x hx => (h5 x hx).2.mono e3⟩, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨β, b1, b2, b3, b4, b5⟩ := h2.current
    refine ⟨β, b1, b2, fun x hx => ?_, b5⟩
    by_cases hxS : x ∈ S₂
    · exact (b4 x).mono (e4 x hxS)
    · intro a b; rw [b3 x hxS]; simpa using e5 x hx
  · intro x hx
    by_cases hxS : x ∈ S₂
    · exact ⟨(h2.close x hx).1.mono (e4 x hxS), fun c' a b => ((h2.close x hx).2 c' a b).trans (e4 x hxS)⟩
    · obtain ⟨o1, -, o2, -⟩ := h2.off_all P hS₂.isClosed hxS
      refine ⟨fun a b => ?_, fun c' a b => ?_⟩
      · change |g' x a b - s.1 x a b| ≤ _
        rw [show g' x = s.1 x from o1]; simpa using e5 x hx
      · have := congrFun (congrFun (congrFun o2 c') a) b
        simp only [j1] at this
        rw [show pd P c' (fun y => g' y a b) x = pd P c' (fun y => s.1 y a b) x from this]
        simpa using e5 x hx
  · intro x hx
    by_cases hxS : x ∈ S₂
    · exact (h3 x hx).trans (e4 x hxS)
    · rw [show trT P g' x = trT P s.1 x from h4 x hxS]; simpa using e5 x hx
  · exact fun x hx => (h6 x hx).1.mono e6
  · exact fun x hx c' d a b => ((h6 x hx).2 c' d a b).trans e6


/-! ## The sequence for a family -/

variable {o : Type}

/-- A state of the iteration for a family: metrics, currents, the common bound `M` and the common parameter `τ`. -/
abbrev FamState (o : Type) (m : ℕ) := (o → Pt m → Mat4) × (o → Pt m → Vec4) × ℝ × ℝ

/-- The state number `i` of a family. -/
def FamState.at (s : FamState o m) (i : o) : IterState m := (s.1 i, s.2.1 i, s.2.2.1, s.2.2.2)

/-- What is known at stage `q`: every state is good, and the states coincide on `V`. -/
def GoodF (L : Law) (Ω V : Set (Pt m)) (om : ℝ → ℝ → ℝ) (K : ℝ → ℝ) (Ks : ℕ → Set (Pt m)) (q : ℕ)
    (s : FamState o m) : Prop :=
  (∀ i, Good P L Ω om K Ks q (s.at i)) ∧ ∀ i j, Same V (s.1 i) (s.1 j) (s.2.1 i) (s.2.1 j)

/-- One stage for a family. -/
theorem stage_family [Fintype o] [Nonempty o] (hP : Dirs P) (L : Law) : ∃ (om : ℝ → ℝ → ℝ) (K : ℝ → ℝ), IsConst K ∧
    ∀ (Ω V : Set (Pt m)) (Ks : ℕ → Set (Pt m)) (ρ : Pt m → ℝ), IsOpen Ω → IsOpen V → V ⊆ Ω → Ks 0 = ∅ →
    (∀ q, IsCompact (Ks q)) → (∀ q, Ks q ⊆ interior (Ks (q + 1))) → (∀ q, Ks q ⊆ Ω) → ContinuousOn ρ Ω →
    (∀ x ∈ Ω, 0 < ρ x) → ∀ (q : ℕ) (s : FamState o m), GoodF P L Ω V om K Ks q s →
    ∃ s' : FamState o m, GoodF P L Ω V om K Ks (q + 1) s' ∧ ∀ i, Next P Ω ρ Ks q (s.at i) (s'.at i) := by
  obtain ⟨om, K, hK, hom, step⟩ := master_step_family P hP L
  refine ⟨om, K, hK, ?_⟩
  intro Ω V Ks ρ hΩ hV hVΩ h0 hKc hKi hKΩ hρ hρ0 q s hs
  obtain ⟨hg, hsame⟩ := hs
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
  obtain ⟨S₂, M', τ₀, hS₂, hS₂Ω, hM', hτ₀, H⟩ := step (o := o) Ω V s.1 s.2.1 (Ks (q - 1)) (Ks q) (Ks (q + 1)) s.2.2.1
    s.2.2.2 hΩ hV hVΩ (fun i => (hg i).sub) hsame (hKc _) (hKc _) (hKc _) hsub ((hKi q).trans interior_subset) (hKΩ _)
    g1 g2 (g3.trans (hp1 q)) (fun i x hx => ⟨(hg i).val x hx, (hg i).near x hx⟩)
  obtain ⟨τ', hτ'0, hτ'1, hτ'2, hτ'3⟩ := exists_small_tau (hK.2 M') (hp (q + 1)) hτ₀
  obtain ⟨c, hc, hcρ⟩ := hS₂.exists_forall_le' (hρ.mono hS₂Ω) (a := 0) (fun x hx => hρ0 x (hS₂Ω hx))
  have hom' := hom M' τ' hM' hτ'0
  obtain ⟨g', J', h1, h2⟩ := H τ' (min (om M' τ') (min ((1 / 2) ^ (q + 2) * c) ((1 / 2) ^ (q + 1))))
    hτ'0 hτ'1 (lt_min hom' (lt_min (mul_pos (hp _) hc) (hp _)))
  have key := fun i => stage_core P hρ0 (hg i) hS₂ hM' hτ'0 hτ'2 hτ'3 hcρ (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)) (h1 i)
  exact ⟨(g', J', M', τ'), ⟨fun i => (key i).1, h2⟩, fun i => (key i).2⟩

/-- The infinite sequence of states of a family. -/
theorem exists_states_family {L : Law} {Ω V : Set (Pt m)} {om : ℝ → ℝ → ℝ} {K : ℝ → ℝ} {Ks : ℕ → Set (Pt m)}
    {ρ : Pt m → ℝ}
    (hst : ∀ q (s : FamState o m), GoodF P L Ω V om K Ks q s →
      ∃ s' : FamState o m, GoodF P L Ω V om K Ks (q + 1) s' ∧ ∀ i, Next P Ω ρ Ks q (s.at i) (s'.at i))
    {s₀ : FamState o m} (h₀ : GoodF P L Ω V om K Ks 0 s₀) :
    ∃ s : ℕ → FamState o m, s 0 = s₀ ∧
      ∀ q, GoodF P L Ω V om K Ks q (s q) ∧ ∀ i, Next P Ω ρ Ks q ((s q).at i) ((s (q + 1)).at i) := by
  choose F hF using hst
  let S : ∀ q, {s : FamState o m // GoodF P L Ω V om K Ks q s} := fun q =>
    Nat.rec ⟨s₀, h₀⟩ (fun q s => ⟨F q s.1 s.2, (hF q s.1 s.2).1⟩) q
  exact ⟨fun q => (S q).1, rfl, fun q => ⟨(S q).2, (hF q (S q).1 (S q).2).2⟩⟩

/-- Finitely many positive continuous functions have a common positive continuous lower bound. -/
lemma exists_common_radius [Fintype o] {Ω : Set (Pt m)} {r : o → Pt m → ℝ} (hc : ∀ i, ContinuousOn (r i) Ω)
    (h0 : ∀ i, ∀ x ∈ Ω, 0 < r i x) :
    ∃ ρ : Pt m → ℝ, ContinuousOn ρ Ω ∧ (∀ x ∈ Ω, 0 < ρ x) ∧ ∀ i, ∀ x ∈ Ω, ρ x ≤ r i x := by
  have hs : ∀ x ∈ Ω, 0 ≤ ∑ i, (r i x)⁻¹ := fun x hx => Finset.sum_nonneg fun i _ => (inv_pos.2 (h0 i x hx)).le
  refine ⟨fun x => (1 + ∑ i, (r i x)⁻¹)⁻¹, ?_, fun x hx => ?_, fun i x hx => ?_⟩
  · refine ContinuousOn.inv₀ (continuousOn_const.add (continuousOn_finsetSum _ fun i _ =>
      (hc i).inv₀ fun x hx => (h0 i x hx).ne')) fun x hx => ?_
    have := hs x hx; linarith
  · have := hs x hx; positivity
  · refine inv_le_of_inv_le₀ (h0 i x hx) ?_
    have := Finset.single_le_sum (f := fun i => (r i x)⁻¹) (fun i _ => (inv_pos.2 (h0 i x hx)).le) (Finset.mem_univ i)
    linarith

/-! ## Locality -/

/-- **Theorem E, locality on open sets.** Finitely many strict subsolutions `(g₀ i, J₀ i)` on `Ω` for the same law `L`
coincide on `V ∩ Ω`, `V` open. For every positive continuous `η` there are exact solutions `(g i, u i)` near
`(g₀ i, J₀ i)` as in Theorem A that coincide on `V ∩ Ω`, metric and velocity. -/
theorem locality_open [Fintype o] (hP : Dirs P) (L : Law) {Ω V : Set (Pt m)} {g₀ : o → Pt m → Mat4}
    {J₀ : o → Pt m → Vec4} {η : Pt m → ℝ} (hΩ : IsOpen Ω) (hV : IsOpen V) (h : ∀ i, StrictSub P L Ω (g₀ i) (J₀ i))
    (hs : ∀ i j, ∀ x ∈ V ∩ Ω, g₀ i x = g₀ j x ∧ J₀ i x = J₀ j x) (hη : ContinuousOn η Ω) (hη0 : ∀ x ∈ Ω, 0 < η x) :
    ∃ (g : o → Pt m → Mat4) (u : o → Pt m → Vec4) (B : o → Pt m → Mat4),
      (∀ i, Conclusion P L Ω (g₀ i) (J₀ i) η (g i) (u i) (B i)) ∧
      ∀ i j, ∀ x ∈ V ∩ Ω, g i x = g j x ∧ u i x = u j x := by
  rcases isEmpty_or_nonempty o with ho | ho
  · exact ⟨g₀, J₀, g₀, fun i => ho.elim i, fun i => ho.elim i⟩
  obtain ⟨om, K, hK, step⟩ := stage_family (o := o) P hP L
  obtain ⟨Ks, hK0, hKc, hKi, hKΩ, hex⟩ := exists_exhaustion hΩ
  choose r hrc hr hsafe using fun i => safe_radius L (h i).smooth_g.continuousOn
    (contDiffOn_energy P hΩ (h i).smooth_g fun x hx => ((h i).lorentz x hx).isUnit_det.ne_zero).2.continuousOn
    (h i).lorentz (fun x hx => ((h i).strict x hx).mem)
  obtain ⟨ρ, hρc, hρ0, hρ⟩ := exists_common_radius (r := fun i x => min (r i x) (η x)) (fun i => (hrc i).inf hη)
    fun i x hx => lt_min (hr i x hx).1 (hη0 x hx)
  obtain ⟨τ₁, t1, -, t2, t3⟩ := exists_small_tau (hK.2 1) one_pos one_pos
  have hg0 : GoodF P L Ω (V ∩ Ω) om K Ks 0 ((g₀, J₀, 1, τ₁) : FamState o m) :=
    ⟨fun i => ⟨h i, le_rfl, t1, by simpa [FamState.at] using t2, by simpa [FamState.at] using t3, by simp [hK0], by simp [hK0], by simp [hK0]⟩, hs⟩
  obtain ⟨s, hs0, hst⟩ := exists_states_family P (step Ω (V ∩ Ω) Ks ρ hΩ (hV.inter hΩ) Set.inter_subset_right hK0 hKc hKi
    hKΩ hρc hρ0) hg0
  have hhalf : ∀ n : ℕ, 2 * ((1:ℝ) / 2) ^ (n + 1) = (1 / 2) ^ n := fun n => by rw [pow_succ]; ring
  have key : ∀ i, ∃ g' u B, Conclusion P L Ω (g₀ i) (J₀ i) η g' u B ∧
      (∀ x ∈ Ω, Tendsto (fun n => (s n).1 i x) atTop (𝓝 (g' x))) ∧
      ∀ x ∈ Ω, Tendsto (fun n => (s n).2.1 i x) atTop (𝓝 (current P L g' u x)) := fun i => by
    choose β b1 b2 b3 b4 using fun n => ((hst n).2 i).pot
    have k := limit_solution_tendsto P hP L hΩ hKi hKΩ hex (ρ := ρ) (η := η)
      (g := fun n => (s n).1 i) (J := fun n => (s n).2.1 i) (τ := fun n => (s n).2.2.2) hρ0
      (fun x hx => (hρ i x hx).trans ((min_le_left _ _).trans (hr i x hx).2))
      (fun x hx => (hρ i x hx).trans (min_le_right _ _)) (fun n => ((hst n).1.1 i).sub)
      (fun x hx g' t h1 h2 h3 => by
        rw [hs0] at h2 h3
        exact hsafe i x hx g' t h1 (h2.mono ((hρ i x hx).trans (min_le_left _ _)))
          (h3.trans ((hρ i x hx).trans (min_le_left _ _))))
      (fun n => ((hst n).1.1 i).pos) (fun n => ((hst n).1.1 i).le) (fun n => ((hst n).1.1 i).err)
      (fun n => ((hst n).2 i).close) (fun n => ((hst n).2 i).trace)
      (fun n x hx => (((hst (n + 1)).2 i).cur x hx).mono (hhalf n).le)
      (fun n x hx c d a b => (((hst (n + 1)).2 i).d2 x hx c d a b).trans (hhalf n).le) b1 b2 b3 b4
    rwa [hs0] at k
  choose g u B hC hg hJ using key
  refine ⟨g, u, B, hC, fun i j => ?_⟩
  have e1 : ∀ x ∈ V ∩ Ω, g i x = g j x := fun x hx =>
    tendsto_nhds_unique (hg i x hx.2) ((hg j x hx.2).congr fun n => (((hst n).1.2 i j) x hx).1.symm)
  intro x hx
  refine ⟨e1 x hx, ?_⟩
  have e2 : current P L (g i) (u i) x = current P L (g j) (u j) x :=
    tendsto_nhds_unique (hJ i x hx.2) ((hJ j x hx.2).congr fun n => (((hst n).1.2 i j) x hx).2.symm)
  have e3 : trT P (g i) x = trT P (g j) x :=
    (energy_congr P (by filter_upwards [(hV.inter hΩ).mem_nhds hx] with y hy using e1 y hy)).2
  have hn := L.n_pos _ ((hC j).trace_mem x hx.2)
  simp only [current, e3] at e2
  exact smul_right_injective _ hn.ne' e2

/-- **Theorem E, locality.** The same for a set `Z` with `Z ⊆ closure (interior Z)`: solutions of strict subsolutions
that coincide on `Z ∩ Ω` can be chosen such that they coincide on `Z ∩ Ω`. -/
theorem locality [Fintype o] (hP : Dirs P) (L : Law) {Ω Z : Set (Pt m)} {g₀ : o → Pt m → Mat4}
    {J₀ : o → Pt m → Vec4} {η : Pt m → ℝ} (hΩ : IsOpen Ω) (hZ : Z ⊆ closure (interior Z))
    (h : ∀ i, StrictSub P L Ω (g₀ i) (J₀ i))
    (hs : ∀ i j, ∀ x ∈ Z ∩ Ω, g₀ i x = g₀ j x ∧ J₀ i x = J₀ j x) (hη : ContinuousOn η Ω) (hη0 : ∀ x ∈ Ω, 0 < η x) :
    ∃ (g : o → Pt m → Mat4) (u : o → Pt m → Vec4) (B : o → Pt m → Mat4),
      (∀ i, Conclusion P L Ω (g₀ i) (J₀ i) η (g i) (u i) (B i)) ∧
      ∀ i j, ∀ x ∈ Z ∩ Ω, g i x = g j x ∧ u i x = u j x := by
  obtain ⟨g, u, B, h1, h2⟩ := locality_open P hP L hΩ isOpen_interior h
    (fun i j x hx => hs i j x ⟨interior_subset hx.1, hx.2⟩) hη hη0
  refine ⟨g, u, B, h1, fun i j x hx => ?_⟩
  have hN := hΩ.mem_nhds hx.2
  have hf : (𝓝[interior Z ∩ Ω] x).NeBot := by
    rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hN)]
    exact mem_closure_iff_nhdsWithin_neBot.1 (hZ hx.1)
  have t1 : ∀ i, Tendsto (g i) (𝓝[interior Z ∩ Ω] x) (𝓝 (g i x)) := fun i =>
    (((h1 i).metric_C2.continuousOn.continuousAt hN).tendsto).mono_left nhdsWithin_le_nhds
  have t2 : ∀ i, Tendsto (u i) (𝓝[interior Z ∩ Ω] x) (𝓝 (u i x)) := fun i =>
    (((h1 i).velocity_cont.continuousAt hN).tendsto).mono_left nhdsWithin_le_nhds
  constructor
  · refine tendsto_nhds_unique ((t1 i).congr' ?_) (t1 j)
    filter_upwards [self_mem_nhdsWithin] with y hy using (h2 i j y hy).1
  · refine tendsto_nhds_unique ((t2 i).congr' ?_) (t2 j)
    filter_upwards [self_mem_nhdsWithin] with y hy using (h2 i j y hy).2

end Loc
end Flexibility
