import Flex.Statement
import Flex.Master
import Flex.Limit

/-!
# Theorem A from the lemmas

This file contains no `sorry`: `theoremA` follows from the lemmas of the other files.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

/-- Steps of size `c 2^{-n-2}` move a sequence by at most `c`. -/
lemma telescope_bound {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ n, |u (n + 1) - u n| ≤ (1 / 2) ^ (n + 2) * c) (n : ℕ) :
    |u n - u 0| ≤ c := by
  have H : ∀ n, |u n - u 0| ≤ (1 / 2 - (1 / 2) ^ (n + 1)) * c := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc |u (n + 1) - u 0| = |(u (n + 1) - u n) + (u n - u 0)| := by ring_nf
        _ ≤ |u (n + 1) - u n| + |u n - u 0| := abs_add_le _ _
        _ ≤ (1 / 2) ^ (n + 2) * c + (1 / 2 - (1 / 2) ^ (n + 1)) * c := add_le_add (h n) ih
        _ = (1 / 2 - (1 / 2) ^ (n + 1 + 1)) * c := by ring
  refine (H n).trans ?_
  have : (0:ℝ) < (1 / 2) ^ (n + 1) := by positivity
  nlinarith

lemma limit_bound {u : ℕ → ℝ} {c v : ℝ} (hc : 0 ≤ c) (h : ∀ n, |u (n + 1) - u n| ≤ (1 / 2) ^ (n + 2) * c)
    (hv : Tendsto u atTop (𝓝 v)) : |v - u 0| ≤ c :=
  le_of_tendsto ((hv.sub_const _).abs) (Eventually.of_forall (telescope_bound hc h))

lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := by
  exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

variable {m : ℕ} (P : Fin 4 → Pt m)

/-- Pointwise convergence of the energy tensors. -/
lemma tendsto_energy {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : ℕ → Pt m → Mat4} {g' : Pt m → Mat4}
    (hg : ∀ n, ContDiffOn ℝ ∞ (g n) Ω) (hg' : ContDiffOn ℝ 2 g' Ω) {x : Pt m} (hx : x ∈ Ω)
    (hd : ∀ n, (g n x).det ≠ 0) (hd' : (g' x).det ≠ 0) (h0 : Tendsto (fun n => g n x) atTop (𝓝 (g' x)))
    (h1 : Tendsto (fun n => j1 P (g n) x) atTop (𝓝 (j1 P g' x)))
    (h2 : Tendsto (fun n => j2 P (g n) x) atTop (𝓝 (j2 P g' x))) :
    Tendsto (fun n => energy P (g n) x) atTop (𝓝 (energy P g' x)) := by
  have hN := hΩ.mem_nhds hx
  have e : ∀ n, energy P (g n) x = jetT (g n x) (j1 P (g n) x) (j2 P (g n) x) := fun n =>
    energy_eq_jet P (((hg n).contDiffAt hN).of_le two_le_infty) (hd n)
  have h3 : Tendsto (fun n => (g n x, j1 P (g n) x, j2 P (g n) x)) atTop (𝓝 (g' x, j1 P g' x, j2 P g' x)) :=
    h0.prodMk_nhds (h1.prodMk_nhds h2)
  have h4 := (jetT_continuousAt (z := (g' x, j1 P g' x, j2 P g' x)) hd').tendsto
  have h5 := h4.comp h3
  rw [energy_eq_jet P (hg'.contDiffAt hN) hd']
  exact h5.congr fun n => (e n).symm

/-! ## The sequence of states -/

/-- A state of the iteration: metric, current, bound `M`, parameter `τ`. -/
abbrev IterState (m : ℕ) := (Pt m → Mat4) × (Pt m → Vec4) × ℝ × ℝ

/-- What is known at stage `q`: a strict subsolution on `Ω`, on `Ks q` bounded by `M` and near a fluid with
parameter `τ`. -/
structure Good (L : Law) (Ω : Set (Pt m)) (om : ℝ → ℝ → ℝ) (K : ℝ → ℝ) (Ks : ℕ → Set (Pt m)) (q : ℕ)
    (s : IterState m) : Prop where
  sub : StrictSub P L Ω s.1 s.2.1
  one_le : 1 ≤ s.2.2.1
  pos : 0 < s.2.2.2
  small : K s.2.2.1 * √s.2.2.2 ≤ (1 / 2) ^ q
  le : s.2.2.2 ≤ (1 / 2) ^ q
  val : ∀ x ∈ Ks q, L.Val s.2.2.1 (s.1 x) (s.2.1 x) (trT P s.1 x)
  near : ∀ x ∈ Ks q, MLe (L.resid s.2.2.2 (s.1 x) (energy P s.1 x) (s.2.1 x)) (om s.2.2.1 s.2.2.2)
  err : ∀ x ∈ Ks q, MLe (L.resid s.2.2.2 (s.1 x) (energy P s.1 x) (s.2.1 x)) ((1 / 2) ^ q)

/-- The change from stage `q` to stage `q + 1`. -/
structure Next (Ω : Set (Pt m)) (ρ : Pt m → ℝ) (Ks : ℕ → Set (Pt m)) (q : ℕ) (s s' : IterState m) : Prop where
  pot : ∃ β : Pt m → Mat4, ContDiff ℝ ∞ β ∧ (∀ x a b, β x a b = -β x b a) ∧
    (∀ x ∈ Ω, MLe (β x) ((1 / 2) ^ (q + 2) * ρ x)) ∧
    ∀ x ∈ Ω, ∀ a, dens s'.1 s'.2.1 x a = dens s.1 s.2.1 x a + ∑ b, pd P b (fun y => β y a b) x
  close : ∀ x ∈ Ω, C1Le P s.1 s'.1 x ((1 / 2) ^ (q + 2) * ρ x)
  trace : ∀ x ∈ Ω, |trT P s'.1 x - trT P s.1 x| ≤ (1 / 2) ^ (q + 2) * ρ x
  cur : ∀ x ∈ Ks (q - 1), VLe (s'.2.1 x - s.2.1 x) (2 * (1 / 2) ^ q)
  d2 : ∀ x ∈ Ks (q - 1), D2Le P s.1 s'.1 x (2 * (1 / 2) ^ q)

/-- A small parameter: `K √τ ≤ e`, `τ ≤ e`, `τ < τ₀`. -/
lemma exists_small_tau {k e τ₀ : ℝ} (hk : 1 ≤ k) (he : 0 < e) (h0 : 0 < τ₀) :
    ∃ τ, 0 < τ ∧ τ < τ₀ ∧ k * √τ ≤ e ∧ τ ≤ e := by
  have hk0 : 0 < k := by linarith
  refine ⟨min (τ₀ / 2) (min e ((e / k) ^ 2)), by positivity, ?_, ?_, ?_⟩
  · exact (min_le_left _ _).trans_lt (by linarith)
  · have h1 : √(min (τ₀ / 2) (min e ((e / k) ^ 2))) ≤ e / k :=
      Real.sqrt_le_iff.2 ⟨by positivity, (min_le_right _ _).trans (min_le_right _ _)⟩
    calc k * √(min (τ₀ / 2) (min e ((e / k) ^ 2))) ≤ k * (e / k) := by gcongr
      _ = e := by field_simp
  · exact (min_le_right _ _).trans (min_le_left _ _)

/-- One stage: from `Good q` to `Good (q+1)`, by `master_step`. -/
lemma stage {L : Law} {Ω : Set (Pt m)} {om : ℝ → ℝ → ℝ} {K : ℝ → ℝ} {Ks : ℕ → Set (Pt m)} {ρ : Pt m → ℝ}
    (hΩ : IsOpen Ω) (hK : IsConst K) (hom : ∀ M τ, 1 ≤ M → 0 < τ → 0 < om M τ)
    (step : ∀ (Ω : Set (Pt m)) (g : Pt m → Mat4) (J : Pt m → Vec4)
      (L₀ S₀ S₁ : Set (Pt m)) (M τ : ℝ), IsOpen Ω → StrictSub P L Ω g J → IsCompact L₀ → IsCompact S₀ → IsCompact S₁ →
      L₀ ⊆ interior S₀ → S₀ ⊆ S₁ → S₁ ⊆ Ω → 1 ≤ M → 0 < τ → K M * √τ ≤ 1 →
      (∀ x ∈ S₀, L.Val M (g x) (J x) (trT P g x) ∧ MLe (L.resid τ (g x) (energy P g x) (J x)) (om M τ)) →
      ∃ (S₂ : Set (Pt m)) (M' τ₀ : ℝ), IsCompact S₂ ∧ S₂ ⊆ Ω ∧ 1 ≤ M' ∧ 0 < τ₀ ∧
        ∀ τ' η : ℝ, 0 < τ' → τ' < τ₀ → 0 < η → ∃ (g' : Pt m → Mat4) (J' : Pt m → Vec4),
          StrictSub P L Ω g' J' ∧ Move P Ω S₂ η g J g' J' ∧ (∀ x ∈ Ω, |trT P g' x - trT P g x| ≤ η) ∧
          (∀ x, x ∉ S₂ → trT P g' x = trT P g x) ∧
          (∀ x ∈ S₁, L.Val M' (g' x) (J' x) (trT P g' x) ∧ MLe (L.resid τ' (g' x) (energy P g' x) (J' x)) η) ∧
          ∀ x ∈ L₀, VLe (J' x - J x) (K M * √τ + η) ∧ D2Le P g g' x (K M * √τ + η))
    (h0 : Ks 0 = ∅) (hKc : ∀ q, IsCompact (Ks q)) (hKi : ∀ q, Ks q ⊆ interior (Ks (q + 1))) (hKΩ : ∀ q, Ks q ⊆ Ω)
    (hρ : ContinuousOn ρ Ω) (hρ0 : ∀ x ∈ Ω, 0 < ρ x) (q : ℕ) (s : IterState m) (hs : Good P L Ω om K Ks q s) :
    ∃ s', Good P L Ω om K Ks (q + 1) s' ∧ Next P Ω ρ Ks q s s' := by
  have hp : ∀ n : ℕ, (0:ℝ) < (1 / 2) ^ n := fun n => by positivity
  have hp1 : ∀ n : ℕ, ((1:ℝ) / 2) ^ n ≤ 1 := fun n => pow_le_one₀ (by norm_num) (by norm_num)
  have hsub : Ks (q - 1) ⊆ interior (Ks q) := by
    cases q with
    | zero => simp [h0]
    | succ q => exact hKi q
  obtain ⟨S₂, M', τ₀, hS₂, hS₂Ω, hM', hτ₀, H⟩ := step Ω s.1 s.2.1 (Ks (q - 1)) (Ks q) (Ks (q + 1)) s.2.2.1 s.2.2.2 hΩ
    hs.sub (hKc _) (hKc _) (hKc _) hsub ((hKi q).trans interior_subset) (hKΩ _) hs.one_le hs.pos
    (hs.small.trans (hp1 q)) (fun x hx => ⟨hs.val x hx, hs.near x hx⟩)
  obtain ⟨τ', hτ'0, hτ'1, hτ'2, hτ'3⟩ := exists_small_tau (hK.2 M') (hp (q + 1)) hτ₀
  obtain ⟨c, hc, hcρ⟩ := hS₂.exists_forall_le' (hρ.mono hS₂Ω) (a := 0) (fun x hx => hρ0 x (hS₂Ω hx))
  have hom' := hom M' τ' hM' hτ'0
  obtain ⟨g', J', h1, h2, h3, h4, h5, h6⟩ := H τ' (min (om M' τ') (min ((1 / 2) ^ (q + 2) * c) ((1 / 2) ^ (q + 1))))
    hτ'0 hτ'1 (lt_min hom' (lt_min (mul_pos (hp _) hc) (hp _)))
  set e := min (om M' τ') (min ((1 / 2) ^ (q + 2) * c) ((1 / 2) ^ (q + 1)))
  have e1 : e ≤ om M' τ' := min_le_left _ _
  have e2 : e ≤ (1 / 2) ^ (q + 2) * c := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : e ≤ (1 / 2) ^ (q + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have e4 : ∀ x ∈ S₂, e ≤ (1 / 2) ^ (q + 2) * ρ x := fun x hx =>
    e2.trans (mul_le_mul_of_nonneg_left (hcρ x hx) (hp _).le)
  have e5 : ∀ x ∈ Ω, 0 ≤ (1 / 2) ^ (q + 2) * ρ x := fun x hx => (mul_pos (hp _) (hρ0 x hx)).le
  have e6 : K s.2.2.1 * √s.2.2.2 + e ≤ 2 * (1 / 2) ^ q := by
    have h7 : (1 / 2 : ℝ) ^ (q + 1) ≤ (1 / 2) ^ q := by
      rw [pow_succ]; have := hp q; linarith
    have := hs.small; linarith
  refine ⟨(g', J', M', τ'), ⟨h1, hM', hτ'0, hτ'2, hτ'3, fun x hx => (h5 x hx).1,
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

/-- The first state. -/
lemma good_zero {L : Law} {Ω : Set (Pt m)} {om : ℝ → ℝ → ℝ} {K : ℝ → ℝ} (hK : IsConst K) {Ks : ℕ → Set (Pt m)}
    (h0 : Ks 0 = ∅) {g₀ : Pt m → Mat4} {J₀ : Pt m → Vec4} (h : StrictSub P L Ω g₀ J₀) :
    ∃ τ, Good P L Ω om K Ks 0 (g₀, J₀, 1, τ) := by
  obtain ⟨τ, t1, -, t2, t3⟩ := exists_small_tau (hK.2 1) one_pos one_pos
  exact ⟨τ, h, le_rfl, t1, by simpa using t2, by simpa using t3, by simp [h0], by simp [h0], by simp [h0]⟩

/-- The infinite sequence of states. -/
lemma exists_states {L : Law} {Ω : Set (Pt m)} {om : ℝ → ℝ → ℝ} {K : ℝ → ℝ} {Ks : ℕ → Set (Pt m)} {ρ : Pt m → ℝ}
    (hst : ∀ q s, Good P L Ω om K Ks q s → ∃ s', Good P L Ω om K Ks (q + 1) s' ∧ Next P Ω ρ Ks q s s')
    {s₀ : IterState m} (h₀ : Good P L Ω om K Ks 0 s₀) :
    ∃ s : ℕ → IterState m, s 0 = s₀ ∧ ∀ q, Good P L Ω om K Ks q (s q) ∧ Next P Ω ρ Ks q (s q) (s (q + 1)) := by
  choose F hF using hst
  let S : ∀ q, {s : IterState m // Good P L Ω om K Ks q s} := fun q =>
    Nat.rec ⟨s₀, h₀⟩ (fun q s => ⟨F q s.1 s.2, (hF q s.1 s.2).1⟩) q
  exact ⟨fun q => (S q).1, rfl, fun q => ⟨(S q).2, (hF q (S q).1 (S q).2).2⟩⟩

/-! ## The theorem -/

lemma pd_eq_zero_of_notMem {φ : Pt m → ℝ} {x : Pt m} (hx : x ∉ tsupport φ) (a : Fin 4) : pd P a φ x = 0 := by
  have h : φ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  rw [pd_congr P h, pd_const]

/-- **The limit of a sequence of states is a solution.** -/
lemma limit_solution (hP : Dirs P) (L : Law) {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {Ks : ℕ → Set (Pt m)}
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
    ∃ g' u B, Conclusion P L Ω (g 0) (J 0) η g' u B := by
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
  refine ⟨g', fun x => (L.n (trT P g' x))⁻¹ • J' x, B, hg'2, huc, hlor, fun x hx => (hfl x hx).1, hmem,
    fun x hx a b => ?_, fun φ hφ => ?_, fun x hx a b => (hcg x hx a b).trans (hρη x hx),
    fun x hx c a b => (hcd x hx c a b).trans (hρη x hx), fun x hx => (hct x hx).trans (hρη x hx), B1, B2,
    fun x hx a b => (B3 x hx a b).trans (hρη x hx), fun φ hφ a => ?_⟩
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

/-- **Theorem A for general directions `P`** that span a coordinate space of dimension at least 3. -/
theorem flexibility (hP : Dirs P) (L : Law) {Ω : Set (Pt m)} {g₀ : Pt m → Mat4} {J₀ : Pt m → Vec4} {η : Pt m → ℝ}
    (hΩ : IsOpen Ω) (h : StrictSub P L Ω g₀ J₀) (hη : ContinuousOn η Ω) (hη0 : ∀ x ∈ Ω, 0 < η x) :
    ∃ g u B, Conclusion P L Ω g₀ J₀ η g u B := by
  obtain ⟨om, K, hK, hom, step⟩ := master_step P hP L
  obtain ⟨Ks, hK0, hKc, hKi, hKΩ, hex⟩ := exists_exhaustion hΩ
  have hd₀ : ∀ x ∈ Ω, (g₀ x).det ≠ 0 := fun x hx => (h.lorentz x hx).isUnit_det.ne_zero
  obtain ⟨r, hrc, hr, hsafe⟩ := safe_radius L h.smooth_g.continuousOn
    (contDiffOn_energy P hΩ h.smooth_g hd₀).2.continuousOn h.lorentz (fun x hx => (h.strict x hx).mem)
  have hρc : ContinuousOn (fun x => min (r x) (η x)) Ω := hrc.inf hη
  have hρ0 : ∀ x ∈ Ω, 0 < min (r x) (η x) := fun x hx => lt_min (hr x hx).1 (hη0 x hx)
  obtain ⟨τ₁, hg0⟩ := good_zero P (om := om) hK hK0 h
  obtain ⟨s, hs0, hs⟩ := exists_states P (stage P hΩ hK hom step hK0 hKc hKi hKΩ hρc hρ0) hg0
  have hhalf : ∀ n : ℕ, 2 * ((1:ℝ) / 2) ^ (n + 1) = (1 / 2) ^ n := fun n => by rw [pow_succ]; ring
  choose β b1 b2 b3 b4 using fun n => (hs n).2.pot
  have key := limit_solution P hP L hΩ hKi hKΩ hex (ρ := fun x => min (r x) (η x)) (η := η)
    (g := fun n => (s n).1) (J := fun n => (s n).2.1) (τ := fun n => (s n).2.2.2) hρ0
    (fun x hx => (min_le_left _ _).trans (hr x hx).2) (fun x _ => min_le_right _ _) (fun n => (hs n).1.sub)
    (fun x hx g' t h1 h2 h3 => by
      rw [hs0] at h2 h3
      exact hsafe x hx g' t h1 (h2.mono (min_le_left _ _)) (h3.trans (min_le_left _ _)))
    (fun n => (hs n).1.pos) (fun n => (hs n).1.le) (fun n => (hs n).1.err) (fun n => (hs n).2.close)
    (fun n => (hs n).2.trace) (fun n x hx => ((hs (n + 1)).2.cur x hx).mono (hhalf n).le)
    (fun n x hx c d a b => ((hs (n + 1)).2.d2 x hx c d a b).trans (hhalf n).le) b1 b2 b3 b4
  rwa [hs0] at key

/-- The standard directions satisfy the assumption. -/
lemma dirs_std : Dirs std := by
  refine ⟨by norm_num, ?_⟩
  have h := (Pi.basisFun ℝ (Fin 4)).span_eq
  convert h using 2
  ext i; simp [std]

/-- **Theorem A**, parts 1 to 3. -/
theorem theoremA : TheoremA := fun L _ _ _ _ hΩ h hη hη0 => flexibility std dirs_std L hΩ h hη hη0

end Flexibility
