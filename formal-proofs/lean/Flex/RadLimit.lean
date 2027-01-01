import Flex.RadShockStatement

/-!
# Package 2: iteration with bounds, part 1: the limit

* `limit_exact_tendsto`: the limit of a sequence of strict subsolutions, as `Exact.limit_exact`, for a parameter that depends on the
  point, with convergence of the second derivatives at every point.
* `limit_double`: the limit for the stages of `RadLimitMain.lean`. A point of `Ks j` is in the inner set of all stages `q ≥ j`; there the
  parameter `lam` goes down by the factor 16 in each stage and the changes are `≤ A √lam_q + 2^{-q-2}`. So the change is small at stage
  `2k + 2` for all points of `Ks k`, and every second state satisfies the hypotheses of `limit_exact_tendsto`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
open Exact

/-! ## 1. Changes in two steps -/

lemma c1_trans {g g' g'' : Pt 4 → Mat4} {x : Pt 4} {e e' : ℝ} (h : C1Le std g g' x e) (h' : C1Le std g' g'' x e') :
    C1Le std g g'' x (e + e') := by
  refine ⟨fun a c => ?_, fun d a c => ?_⟩
  · have h3 := abs_add_le ((g' x - g x) a c) ((g'' x - g' x) a c)
    have h4 : (g'' x - g x) a c = (g' x - g x) a c + (g'' x - g' x) a c := by simp
    rw [h4]; exact h3.trans (add_le_add (h.1 a c) (h'.1 a c))
  · refine (abs_sub_le _ (pd std d (fun y => g' y a c) x) _).trans ?_
    linarith [h.2 d a c, h'.2 d a c]

lemma d2_trans {g g' g'' : Pt 4 → Mat4} {x : Pt 4} {e e' : ℝ} (h : D2Le std g g' x e) (h' : D2Le std g' g'' x e') :
    D2Le std g g'' x (e + e') := fun c d a b => by
  refine (abs_sub_le _ (pd std c (pd std d fun y => g' y a b) x) _).trans ?_
  linarith [h c d a b, h' c d a b]

lemma v_trans {u v w : Vec4} {e e' : ℝ} (h : VLe (v - u) e) (h' : VLe (w - v) e') : VLe (w - u) (e + e') := by
  have h1 := h.add h'
  rwa [show v - u + (w - v) = w - u by abel] at h1

lemma m_trans {u v w : Mat4} {e e' : ℝ} (h : MLe (v - u) e) (h' : MLe (w - v) e') : MLe (w - u) (e + e') := by
  have h1 := h.add h'
  rwa [show v - u + (w - v) = w - u by abel] at h1

lemma c1_mono {g g' : Pt 4 → Mat4} {x : Pt 4} {e e' : ℝ} (h : C1Le std g g' x e) (he : e ≤ e') : C1Le std g g' x e' :=
  ⟨h.1.mono he, fun c a b => (h.2 c a b).trans he⟩

lemma d2_mono {g g' : Pt 4 → Mat4} {x : Pt 4} {e e' : ℝ} (h : D2Le std g g' x e) (he : e ≤ e') : D2Le std g g' x e' :=
  fun c d a b => (h c d a b).trans he

/-! ## 2. The limit -/

/-- **The limit of a sequence of strict subsolutions with the same functions `p, w, n` is an exact solution.** As
`Exact.limit_exact`, but the parameter and the deviation go to zero at every point only (`hdev`), and the conclusion says in
addition that the second derivatives and the currents converge at every point. -/
theorem limit_exact_tendsto {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) {Ks : ℕ → Set (Pt 4)} (hKi : ∀ q, Ks q ⊆ interior (Ks (q + 1)))
    (hKΩ : ∀ q, Ks q ⊆ Ω) (hex : ∀ x ∈ Ω, ∃ q, x ∈ interior (Ks q)) {p w n : Pt 4 → ℝ} {ρ η : Pt 4 → ℝ}
    (hρ0 : ∀ x ∈ Ω, 0 < ρ x) (hρ1 : ∀ x ∈ Ω, ρ x ≤ 1) (hρη : ∀ x ∈ Ω, ρ x ≤ η x) {g : ℕ → Pt 4 → Mat4}
    {J : ℕ → Pt 4 → Vec4} (hsub : ∀ k, ExactSub Ω p w n (g k) (J k))
    (hsafe : ∀ x ∈ Ω, ∀ g' : Mat4, g'.IsSymm → MLe (g' - g 0 x) (ρ x) → IsLorentzian g')
    (hdev : ∀ x ∈ Ω, ∃ τ e : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, MLe (presid (p x) (w x) (n x) (τ k) (g k x) (energy std (g k) x) (J k x)) (e k))
    (hclose : ∀ k, ∀ x ∈ Ω, C1Le std (g k) (g (k + 1)) x ((1 / 2) ^ (k + 2) * ρ x))
    (hcur : ∀ k, ∀ x ∈ Ks k, VLe (J (k + 2) x - J (k + 1) x) ((1 / 2) ^ k))
    (hd2 : ∀ k, ∀ x ∈ Ks k, D2Le std (g (k + 1)) (g (k + 2)) x ((1 / 2) ^ k))
    {β : ℕ → Pt 4 → Mat4} (b1 : ∀ k, ContDiff ℝ ∞ (β k)) (b2 : ∀ k x a b, β k x a b = -β k x b a)
    (b3 : ∀ k, ∀ x ∈ Ω, MLe (β k x) ((1 / 2) ^ (k + 2) * ρ x))
    (b4 : ∀ k, ∀ x ∈ Ω, ∀ a, dens (g (k + 1)) (J (k + 1)) x a
      = dens (g k) (J k) x a + ∑ b, pd std b (fun y => β k y a b) x) :
    ∃ g' u B, ExactConclusion Ω p w n (g 0) (J 0) η g' u B ∧
      ∀ x ∈ Ω, Tendsto (fun k => j2 std (g k) x) atTop (𝓝 (j2 std g' x)) ∧
        Tendsto (fun k => J k x) atTop (𝓝 (n x • u x)) := by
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
  have hfl : ∀ x ∈ Ω, ip (g' x) ((n x)⁻¹ • J' x) ((n x)⁻¹ • J' x) = -1 ∧
      energy std g' x = w x • dyad ((n x)⁻¹ • J' x) + p x • (g' x)⁻¹ := fun x hx => by
    obtain ⟨τ, e, h1, h2, h3⟩ := hdev x hx
    exact limit_presid (hw x hx) (hn x hx) (hg'p x hx).1 (hTt x hx) (hJ'p x hx) h1 h2 (hlor x hx)
      (fun k => ((hsub k).strict x hx).trace) h3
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
  refine ⟨g', fun x => (n x)⁻¹ • J' x, B, ⟨hg'2, huc, hlor, hnull, fun x hx => (hfl x hx).1,
    fun x hx a b => ?_, fun φ hφ => ?_, fun x hx a b => (hcg x hx a b).trans (hρη x hx),
    fun x hx c a b => (hcd x hx c a b).trans (hρη x hx), B1, B2,
    fun x hx a b => (B3 x hx a b).trans (hρη x hx), fun φ hφ a => ?_⟩,
    fun x hx => ⟨(hg'p x hx).2.2, by rw [hcur' x hx]; exact hJ'p x hx⟩⟩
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

/-! ## 3. The limit of the stages -/

/-- In the inner sets the parameter goes to zero. -/
lemma lam_decay {Ks : ℕ → Set (Pt 4)} (hm : Monotone Ks) {lam : ℕ → Pt 4 → ℝ}
    (hl : ∀ q, ∀ x ∈ Ks q, lam (q + 1) x = lam q x / 16) {j : ℕ} {x : Pt 4} (hx : x ∈ Ks j) (i : ℕ) :
    lam (j + i) x = lam j x * (1 / 16) ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [← add_assoc, hl _ x (hm (Nat.le_add_right j i) hx), ih, pow_succ]; ring

lemma sqrt_decay {Ks : ℕ → Set (Pt 4)} (hm : Monotone Ks) {lam : ℕ → Pt 4 → ℝ}
    (hl : ∀ q, ∀ x ∈ Ks q, lam (q + 1) x = lam q x / 16) {j : ℕ} {x : Pt 4} (hx : x ∈ Ks j) (h0 : 0 ≤ lam j x) (i : ℕ) :
    √(lam (j + i) x) = √(lam j x) * (1 / 4) ^ i := by
  have h1 : (1 / 16 : ℝ) ^ i = ((1 / 4) ^ i) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [lam_decay hm hl hx, Real.sqrt_mul h0, h1, Real.sqrt_sq (by positivity)]

/-- **The limit of the stages.** -/
theorem limit_double {Ω : Set (Pt 4)} (hΩ : IsOpen Ω) {Ks : ℕ → Set (Pt 4)} (hKi : ∀ q, Ks q ⊆ interior (Ks (q + 1)))
    (hKΩ : ∀ q, Ks q ⊆ Ω) (hex : ∀ x ∈ Ω, ∃ q, x ∈ interior (Ks q)) {p w n : Pt 4 → ℝ} {ρ η : Pt 4 → ℝ}
    (hρ0 : ∀ x ∈ Ω, 0 < ρ x) (hρ1 : ∀ x ∈ Ω, ρ x ≤ 1) (hρη : ∀ x ∈ Ω, ρ x ≤ η x) {g : ℕ → Pt 4 → Mat4}
    {J : ℕ → Pt 4 → Vec4} {lam : ℕ → Pt 4 → ℝ} {A : ℝ} (hsub : ∀ k, ExactSub Ω p w n (g k) (J k))
    (hsafe : ∀ x ∈ Ω, ∀ g' : Mat4, g'.IsSymm → MLe (g' - g 0 x) (ρ x) → IsLorentzian g')
    (hl0 : ∀ q, ∀ x ∈ Ω, 0 < lam q x ∧ A * √(lam q x) ≤ 1) (hl : ∀ q, ∀ x ∈ Ks q, lam (q + 1) x = lam q x / 16)
    (hdev : ∀ q, ∀ x ∈ Ks q, MLe (dev p w n (lam (q + 1)) (g (q + 1)) (J (q + 1)) x) ((1 / 2) ^ q))
    (hclose : ∀ q, ∀ x ∈ Ω, C1Le std (g q) (g (q + 1)) x ((1 / 2) ^ (q + 3) * ρ x))
    (hstep : ∀ q, ∀ x ∈ Ks q, VLe (J (q + 1) x - J q x) (A * √(lam q x) + (1 / 2) ^ (q + 2)) ∧
      D2Le std (g q) (g (q + 1)) x (A * √(lam q x) + (1 / 2) ^ (q + 2)))
    {β : ℕ → Pt 4 → Mat4} (b1 : ∀ k, ContDiff ℝ ∞ (β k)) (b2 : ∀ k x a b, β k x a b = -β k x b a)
    (b3 : ∀ k, ∀ x ∈ Ω, MLe (β k x) ((1 / 2) ^ (k + 3) * ρ x))
    (b4 : ∀ k, ∀ x ∈ Ω, ∀ a, dens (g (k + 1)) (J (k + 1)) x a
      = dens (g k) (J k) x a + ∑ b, pd std b (fun y => β k y a b) x) :
    ∃ g' u B, ExactConclusion Ω p w n (g 0) (J 0) η g' u B ∧
      ∀ x ∈ Ω, Tendsto (fun k => j2 std (g (2 * k)) x) atTop (𝓝 (j2 std g' x)) ∧
        Tendsto (fun k => J (2 * k) x) atTop (𝓝 (n x • u x)) := by
  have hm : Monotone Ks := I4_mono hKi
  have hp : ∀ k : ℕ, (0:ℝ) < (1 / 2) ^ k := fun k => by positivity
  have hp1 : ∀ k : ℕ, ((1:ℝ) / 2) ^ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have h2k : ∀ k i : ℕ, (1 / 2 : ℝ) ^ (2 * k + i) ≤ (1 / 2) ^ k * (1 / 2) ^ i := fun k i => by
    rw [← pow_add]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  -- two stages together
  have e1 : ∀ k, 2 * (k + 1) = 2 * k + 1 + 1 := fun k => by ring
  have hsum : ∀ k, ∀ x ∈ Ω, (1 / 2 : ℝ) ^ (2 * k + 3) * ρ x + (1 / 2) ^ (2 * k + 1 + 3) * ρ x ≤ (1 / 2) ^ (k + 2) * ρ x :=
    fun k x hx => by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hρ0 x hx).le
      have h1 := h2k k 3
      have h2 := h2k k 4
      have h3 := hp k
      rw [show 2 * k + 1 + 3 = 2 * k + 4 by ring, pow_add _ k 2]
      norm_num at h1 h2 ⊢
      linarith
  have hsmall : ∀ k, ∀ x ∈ Ks k, (A * √(lam (2 * (k + 1)) x) + (1 / 2) ^ (2 * (k + 1) + 2))
      + (A * √(lam (2 * (k + 1) + 1) x) + (1 / 2) ^ (2 * (k + 1) + 1 + 2)) ≤ (1 / 2) ^ k := fun k x hx => by
    obtain ⟨h0, h1⟩ := hl0 k x (hKΩ k hx)
    have h2 : ∀ i, A * √(lam (k + i) x) ≤ (1 / 4) ^ i := fun i => by
      rw [sqrt_decay hm hl hx h0.le, ← mul_assoc]
      exact mul_le_of_le_one_left (by positivity) h1
    have h3 : ∀ i : ℕ, (1 / 4 : ℝ) ^ i = (1 / 2) ^ (2 * i) := fun i => by rw [pow_mul]; norm_num
    have h4 := h2 (k + 2)
    have h5 := h2 (k + 3)
    rw [show k + (k + 2) = 2 * (k + 1) by ring, h3] at h4
    rw [show k + (k + 3) = 2 * (k + 1) + 1 by ring, h3] at h5
    have h6 := h2k k 4
    have h7 := h2k k 5
    have h8 := h2k k 6
    have h9 := hp k
    rw [show 2 * (k + 2) = 2 * k + 4 by ring] at h4
    rw [show 2 * (k + 3) = 2 * k + 6 by ring] at h5
    rw [show 2 * (k + 1) + 2 = 2 * k + 4 by ring, show 2 * (k + 1) + 1 + 2 = 2 * k + 5 by ring]
    norm_num at h6 h7 h8 h4 h5 ⊢
    linarith
  refine limit_exact_tendsto hΩ hKi hKΩ hex hρ0 hρ1 hρη (g := fun k => g (2 * k)) (J := fun k => J (2 * k))
    (fun k => hsub _) hsafe (fun x hx => ?_) (fun k x hx => ?_) (fun k x hx => ?_) (fun k x hx => ?_)
    (β := fun k x => β (2 * k) x + β (2 * k + 1) x) (fun k => (b1 _).add (b1 _)) (fun k x a b => ?_) (fun k x hx => ?_)
    (fun k x hx a => ?_)
  · obtain ⟨j, hj⟩ := hex x hx
    have hxj := interior_subset hj
    have hpow : Tendsto (fun k : ℕ => ((1:ℝ) / 2) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have ht : Tendsto (fun q => lam q x) atTop (𝓝 0) := by
      refine (tendsto_add_atTop_iff_nat j).1 ?_
      have h1 : Tendsto (fun i : ℕ => lam j x * (1 / 16) ^ i) atTop (𝓝 (lam j x * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
      rw [mul_zero] at h1
      exact h1.congr fun i => by rw [add_comm i j, lam_decay hm hl hxj]
    have h2 : Tendsto (fun k : ℕ => 2 * k) atTop atTop := tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
    refine ⟨fun k => lam (2 * k) x, fun k => 2 * (1 / 2) ^ k, ht.comp h2, by simpa using hpow.const_mul 2, ?_⟩
    filter_upwards [eventually_ge_atTop (j + 1)] with k hk
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    refine (hdev (2 * i + 1) x (hm (by omega) hxj)).mono ?_
    have h3 := h2k i 1
    have h4 := hp i
    rw [pow_succ _ i]
    norm_num at h3 ⊢
    linarith
  · exact c1_mono (c1_trans (hclose _ x hx) (hclose _ x hx)) (hsum k x hx)
  · have hk : Ks k ⊆ Ks (2 * (k + 1)) := hm (by omega)
    have hk' : Ks k ⊆ Ks (2 * (k + 1) + 1) := hm (by omega)
    exact (v_trans (hstep _ x (hk hx)).1 (hstep _ x (hk' hx)).1).mono (hsmall k x hx)
  · have hk : Ks k ⊆ Ks (2 * (k + 1)) := hm (by omega)
    have hk' : Ks k ⊆ Ks (2 * (k + 1) + 1) := hm (by omega)
    exact d2_mono (d2_trans (hstep _ x (hk hx)).2 (hstep _ x (hk' hx)).2) (hsmall k x hx)
  · simp only [Matrix.add_apply]
    rw [b2 (2 * k) x a b, b2 (2 * k + 1) x a b]; ring
  · exact ((b3 _ x hx).add (b3 _ x hx)).mono (hsum k x hx)
  · have d1 : ∀ i c, DifferentiableAt ℝ (fun y => β i y a c) x := fun i c =>
      (contDiffOn_univ.1 (contDiffOn_entry (b1 i).contDiffOn a c)).contDiffAt.differentiableAt (by simp)
    show dens (g (2 * k + 1 + 1)) (J (2 * k + 1 + 1)) x a = _
    rw [b4 _ x hx a, b4 _ x hx a, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun c _ => (pd_add std (d1 _ c) (d1 _ c)).symm

end RadShock
end Flexibility
