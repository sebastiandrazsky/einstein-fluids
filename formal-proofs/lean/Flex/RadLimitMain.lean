import Flex.RadLimit

/-!
# Package 2: iteration with bounds, part 2: the stages and the theorem (`BoundedExact`)

`boundedExact : NearStage → BoundedExact`. Levels `T' < … < b_1 < b_0 < T`, `Ω_q = Ω ∩ {x⁰ < b_q}`; compact sets `Ks q` that exhaust
`Ω' = Ω ∩ {x⁰ < T'}`, `Ks 0 = ∅`. Stage `q` is `NearStage` on `Ω_q` with `L = Ks q`, `S = Ks (q+1)`.

At every point `x ∈ Ω_q` (`RGood`), with `a = A √lam₀(x)`, `A = K(2M)`:

* outside `Ks q` the point was not touched: `lam`, `J` are the old ones, metric and deviation have changed by small errors only;
* `|E| ≤ c(2M) lam³` everywhere;
* the changes of `J` and `∂∂g` are at most `(7/3) a - (4/3) A √lam_q(x) + 1/16`. A stage in `L` changes them by `A √lam_q` and
  divides `√lam_q` by 4, so the bound is kept; the stage in which a point is touched for the first time changes them by at most `a`.

So the changes stay below `(7/3) a + 1/16 ≤ 1`, and all values stay in the class `2M`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace RadShock
open Exact

/-! ## 1. The invariants -/

/-- The conclusion of `NearStage` for given constants. -/
def NStep (c K : ℝ → ℝ) : Prop :=
  ∀ (M b : ℝ) (Ω : Set (Pt 4)) (p w n lam : Pt 4 → ℝ) (g : Pt 4 → Mat4) (J : Pt 4 → Vec4) (L S : Set (Pt 4)),
    1 ≤ M → IsOpen Ω → Fwd Ω b → ExactSub Ω p w n g J → ContDiffOn ℝ ∞ lam Ω →
    (∀ x ∈ Ω, 0 < lam x ∧ K M * √(lam x) ≤ 1 ∧ PVal M (p x) (w x) (n x) (g x) (J x) ∧
      MLe (dev p w n lam g J x) (c M * lam x ^ 3)) →
    IsCompact L → IsCompact S → L ⊆ interior S → S ⊆ Ω ∩ {x | x 0 < b} →
    ∃ lam' : Pt 4 → ℝ, ContDiffOn ℝ ∞ lam' Ω ∧ (∀ x ∈ Ω, 0 < lam' x ∧ lam' x ≤ lam x) ∧ (∀ x ∈ L, lam' x = lam x / 16) ∧
      (∀ x, x ∉ S → lam' x = lam x) ∧ ∀ e : ℝ, 0 < e → ∃ (g' : Pt 4 → Mat4) (J' : Pt 4 → Vec4),
        ExactSub (Ω ∩ {x | x 0 < b}) p w n g' J' ∧ XMove Ω S b e g J g' J' ∧
        (∀ x ∈ S, StepSize std g J g' J' x (K M * √(lam x) + e)) ∧
        (∀ x ∈ L, MLe (dev p w n lam' g' J' x) e) ∧
        ∀ x ∈ Ω, x 0 < b → MLe (dev p w n lam' g' J' x) e ∨
          (lam x / 4 ≤ lam' x ∧ ∀ B, MLe (dev p w n lam g J x) B → MLe (dev p w n lam' g' J' x) (B + e))

/-- A state: metric, current, parameter. -/
abbrev RState := (Pt 4 → Mat4) × (Pt 4 → Vec4) × (Pt 4 → ℝ)

/-- The bound for the changes at stage `q`. -/
def bnd (A l₀ l : ℝ) (q : ℕ) : ℝ := 7 / 3 * (A * √l₀) - 4 / 3 * (A * √l) + (1 - (1 / 2) ^ q) / 16

/-- What is known at stage `q`. -/
structure RGood (A C : ℝ) (Ωs : ℕ → Set (Pt 4)) (p w n lam₀ : Pt 4 → ℝ) (g₀ : Pt 4 → Mat4) (J₀ : Pt 4 → Vec4) (ρ : Pt 4 → ℝ)
    (Ks : ℕ → Set (Pt 4)) (q : ℕ) (s : RState) : Prop where
  sub : ExactSub (Ωs q) p w n s.1 s.2.1
  smooth : ContDiffOn ℝ ∞ s.2.2 (Ωs q)
  pos : ∀ x ∈ Ωs q, 0 < s.2.2 x ∧ s.2.2 x ≤ lam₀ x
  near : ∀ x ∈ Ωs q, MLe (dev p w n s.2.2 s.1 s.2.1 x) (C * s.2.2 x ^ 3)
  fresh : ∀ x ∈ Ωs q, x ∉ Ks q → s.2.2 x = lam₀ x ∧ s.2.1 x = J₀ x ∧ D2Le std g₀ s.1 x ((1 - (1 / 2) ^ q) / 16) ∧
    MLe (dev p w n s.2.2 s.1 s.2.1 x) ((1 - (1 / 2) ^ q) * (C * lam₀ x ^ 3 / 128))
  size : ∀ x ∈ Ωs q, VLe (s.2.1 x - J₀ x) (bnd A (lam₀ x) (s.2.2 x) q) ∧ D2Le std g₀ s.1 x (bnd A (lam₀ x) (s.2.2 x) q)
  close : ∀ x ∈ Ωs q, MLe (s.1 x - g₀ x) ((1 - (1 / 2) ^ q) * ρ x)

/-- The change from stage `q` to stage `q + 1`, on the final domain `Ω'`. -/
structure RNext (A : ℝ) (Ω' : Set (Pt 4)) (p w n ρ : Pt 4 → ℝ) (Ks : ℕ → Set (Pt 4)) (q : ℕ) (s s' : RState) : Prop where
  pot : ∃ β : Pt 4 → Mat4, ContDiff ℝ ∞ β ∧ (∀ x a b, β x a b = -β x b a) ∧
    (∀ x ∈ Ω', MLe (β x) ((1 / 2) ^ (q + 3) * ρ x)) ∧
    ∀ x ∈ Ω', ∀ a, dens s'.1 s'.2.1 x a = dens s.1 s.2.1 x a + ∑ b, pd std b (fun y => β y a b) x
  close : ∀ x ∈ Ω', C1Le std s.1 s'.1 x ((1 / 2) ^ (q + 3) * ρ x)
  lam : ∀ x ∈ Ks q, s'.2.2 x = s.2.2 x / 16
  dev : ∀ x ∈ Ks q, MLe (dev p w n s'.2.2 s'.1 s'.2.1 x) ((1 / 2) ^ q)
  step : ∀ x ∈ Ks q, VLe (s'.2.1 x - s.2.1 x) (A * √(s.2.2 x) + (1 / 2) ^ (q + 2)) ∧
    D2Le std s.1 s'.1 x (A * √(s.2.2 x) + (1 / 2) ^ (q + 2))

lemma bnd_le {A l₀ l : ℝ} (hA : 0 ≤ A) (h : A * √l₀ ≤ 1 / 3) (q : ℕ) : bnd A l₀ l q ≤ 1 := by
  have h1 : 0 ≤ A * √l := mul_nonneg hA (Real.sqrt_nonneg _)
  have h2 : (0:ℝ) < (1 / 2) ^ q := by positivity
  rw [bnd]; linarith

/-- The first state. -/
theorem rgood_zero {A C : ℝ} {Ωs : ℕ → Set (Pt 4)} {p w n lam : Pt 4 → ℝ} {g₀ : Pt 4 → Mat4} {J₀ : Pt 4 → Vec4} {ρ : Pt 4 → ℝ}
    {Ks : ℕ → Set (Pt 4)} (hA : 0 ≤ A) (hC : 0 < C) (h : ExactSub (Ωs 0) p w n g₀ J₀) (hl : ContDiffOn ℝ ∞ lam (Ωs 0))
    (h1 : ∀ x ∈ Ωs 0, 0 < lam x ∧ dev p w n lam g₀ J₀ x = 0) :
    RGood A C Ωs p w n lam g₀ J₀ ρ Ks 0 (g₀, J₀, lam) := by
  have hz : ∀ x c d a b, |pd std c (pd std d fun y => g₀ y a b) x - pd std c (pd std d fun y => g₀ y a b) x| ≤ 0 :=
    fun x c d a b => by simp
  have hb : ∀ x, 0 ≤ bnd A (lam x) (lam x) 0 := fun x => by
    have : 0 ≤ A * √(lam x) := mul_nonneg hA (Real.sqrt_nonneg _)
    rw [bnd, pow_zero]; linarith
  refine ⟨h, hl, fun x hx => ⟨(h1 x hx).1, le_rfl⟩, fun x hx => ?_, fun x hx _ => ⟨rfl, rfl, ?_, ?_⟩, fun x hx => ⟨?_, ?_⟩,
    fun x hx => ?_⟩
  · have := (h1 x hx).1
    show MLe (dev p w n lam g₀ J₀ x) _
    rw [(h1 x hx).2]
    intro a b; simp only [Matrix.zero_apply, abs_zero]; positivity
  · intro c d a b; simp
  · show MLe (dev p w n lam g₀ J₀ x) _
    rw [(h1 x hx).2]
    intro a b; simp
  · intro a; simpa using hb x
  · intro c d a b; exact (hz x c d a b).trans (hb x)
  · intro a b; simp

/-! ## 2. One stage -/

/-- Values near the start are in the class `2M`. -/
lemma pval_near {M p w n : ℝ} {g₀ g : Mat4} {J₀ J : Vec4} (hM : 1 ≤ M) (h : PVal M p w n g₀ J₀) (hg₀ : IsLorentzian g₀)
    (hg : IsLorentzian g) (hgg : MLe (g - g₀) (32 * M)⁻¹) (hJ : VLe (J - J₀) 1) : PVal (2 * M) p w n g J := by
  have h1 := PVal.after hM h hg₀ hg hgg h.J_le
  refine ⟨h1.g_le, h1.inv_le, fun a => ?_, h1.p_le, h1.w_ge, h1.w_le, h1.n_ge, h1.n_le⟩
  have h2 : J a = J₀ a + (J - J₀) a := by simp
  rw [h2]
  refine (abs_add_le _ _).trans ?_
  linarith [h.J_le a, hJ a]

/-- **One stage**: from `RGood q` to `RGood (q+1)`. The error is chosen after the new parameter, small against its minimum on the tube
over `Ks (q+1)`, which is compact; outside the tube nothing changes. -/
theorem rstage {c K : ℝ → ℝ} (step : NStep c K) {M A C : ℝ} (hM : 1 ≤ M) (hA : A = K (2 * M)) (hC : C = c (2 * M)) (hA0 : 0 ≤ A)
    (hC0 : 0 < C) {Ω : Set (Pt 4)} {T T' : ℝ} {b : ℕ → ℝ} {p w n lam₀ : Pt 4 → ℝ} {g₀ : Pt 4 → Mat4} {J₀ : Pt 4 → Vec4}
    {ρ : Pt 4 → ℝ} {Ks : ℕ → Set (Pt 4)} (hΩ : IsOpen Ω)
    (hfl : ∀ x ∈ Ω, ∀ s : ℝ, 0 ≤ s → x 0 + s < T → x + s • std 0 ∈ Ω) (hb : StrictAnti b) (hbT : ∀ q, b q ≤ T)
    (hbT' : ∀ q, T' < b q) (hKc : ∀ q, IsCompact (Ks q)) (hKi : ∀ q, Ks q ⊆ interior (Ks (q + 1)))
    (hKΩ : ∀ q, Ks q ⊆ Ω ∩ {x | x 0 < T'})
    (h₀ : ∀ x ∈ Ω, 0 < lam₀ x ∧ A * √(lam₀ x) ≤ 1 / 3 ∧ PVal M (p x) (w x) (n x) (g₀ x) (J₀ x) ∧ IsLorentzian (g₀ x))
    (hρ : ContinuousOn ρ Ω) (hρ0 : ∀ x ∈ Ω, 0 < ρ x) (hρM : ∀ x ∈ Ω, ρ x ≤ (32 * M)⁻¹) (q : ℕ) (s : RState)
    (hs : RGood A C (dom Ω b) p w n lam₀ g₀ J₀ ρ Ks q s) :
    ∃ s', RGood A C (dom Ω b) p w n lam₀ g₀ J₀ ρ Ks (q + 1) s' ∧ RNext A (Ω ∩ {x | x 0 < T'}) p w n ρ Ks q s s' := by
  obtain ⟨g, J, lam⟩ := s
  obtain ⟨sub, smooth, pos, near, fresh, size, close⟩ := hs
  simp only at sub smooth pos near fresh size close
  have hp : ∀ k : ℕ, (0:ℝ) < (1 / 2) ^ k := fun k => by positivity
  have hp1 : ∀ k : ℕ, ((1:ℝ) / 2) ^ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have hD : IsOpen (dom Ω b q) := hΩ.inter (isOpen_level _)
  have hDΩ : dom Ω b q ⊆ Ω := Set.inter_subset_left
  have hF : Fwd (dom Ω b q) (b (q + 1)) := fwd_inter hfl (hb (Nat.lt_succ_self q)) (hbT q)
  have hΩ' : Ω ∩ {x | x 0 < T'} ⊆ dom Ω b q := fun x hx => ⟨hx.1, lt_trans hx.2 (hbT' q)⟩
  have hΩ'1 : Ω ∩ {x | x 0 < T'} ⊆ dom Ω b (q + 1) := fun x hx => ⟨hx.1, lt_trans hx.2 (hbT' _)⟩
  have hDD : dom Ω b (q + 1) ⊆ dom Ω b q := fun x hx => ⟨hx.1, lt_trans hx.2 (hb (Nat.lt_succ_self q))⟩
  have hSD : Ks (q + 1) ⊆ dom Ω b q ∩ {x | x 0 < b (q + 1)} := fun x hx =>
    ⟨hΩ' (hKΩ _ hx), lt_trans (hKΩ _ hx).2 (hbT' _)⟩
  have hLS : Ks q ⊆ Ks (q + 1) := (hKi q).trans interior_subset
  have hsq : ∀ x ∈ dom Ω b q, A * √(lam x) ≤ A * √(lam₀ x) := fun x hx =>
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (pos x hx).2) hA0
  obtain ⟨lam', l1, l2, l3, l4, H⟩ := step (2 * M) (b (q + 1)) (dom Ω b q) p w n lam g J (Ks q) (Ks (q + 1)) (by linarith) hD hF
    sub smooth (fun x hx => by
      obtain ⟨k1, k2, k3, k4⟩ := h₀ x (hDΩ hx)
      rw [← hA, ← hC]
      refine ⟨(pos x hx).1, (hsq x hx).trans (k2.trans (by norm_num)), pval_near hM k3 k4 (sub.strict x hx).lor ?_ ?_, near x hx⟩
      · refine (close x hx).mono (le_trans ?_ (hρM x (hDΩ hx)))
        exact mul_le_of_le_one_left (hρ0 x (hDΩ hx)).le (by linarith [hp q])
      · exact (size x hx).1.mono (bnd_le hA0 k2 q)) (hKc _) (hKc _) (hKi q) hSD
  rw [← hA] at H
  -- the error
  set Tb := tube (Ks (q + 1)) (b (q + 1)) with hTb
  have hSD' : Ks (q + 1) ⊆ dom Ω b q := hSD.trans Set.inter_subset_left
  have htD : Tb ⊆ dom Ω b q := tube_subset hF hSD'
  have hSt : Ks (q + 1) ⊆ Tb := fun x hx => subset_tube hx (le_of_lt (hSD hx).2)
  have hmc : ContinuousOn (fun x => min (ρ x) (C * lam' x ^ 3 / 128)) (dom Ω b q) :=
    (hρ.mono hDΩ).inf ((continuousOn_const.mul (l1.continuousOn.pow 3)).div_const _)
  obtain ⟨m, hm, hmT⟩ := (tube_compact (hKc (q + 1)) (b (q + 1))).exists_forall_le' (hmc.mono htD) (a := 0)
    (fun x hx => by
      have := (l2 x (htD hx)).1
      exact lt_min (hρ0 x (hDΩ (htD hx))) (by positivity))
  obtain ⟨g', J', h1, h2, h3, h4, h5⟩ := H ((1 / 2) ^ (q + 5) * min 1 m) (mul_pos (hp _) (lt_min one_pos hm))
  set e := (1 / 2 : ℝ) ^ (q + 5) * min 1 m with he
  have e0 : 0 < e := mul_pos (hp _) (lt_min one_pos hm)
  have e1 : e ≤ (1 / 2) ^ (q + 5) := mul_le_of_le_one_right (hp _).le (min_le_left _ _)
  have e2 : ∀ x ∈ Tb, e ≤ (1 / 2) ^ (q + 5) * ρ x := fun x hx =>
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((hmT x hx).trans (min_le_left _ _))) (hp _).le
  have e3 : ∀ x ∈ Tb, e ≤ (1 / 2) ^ (q + 5) * (C * lam' x ^ 3 / 128) := fun x hx =>
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((hmT x hx).trans (min_le_right _ _))) (hp _).le
  have p5 : (1 / 2 : ℝ) ^ (q + 5) = (1 / 2) ^ q / 32 := by rw [pow_add]; norm_num; ring
  have p3 : (1 / 2 : ℝ) ^ (q + 3) = (1 / 2) ^ q / 8 := by rw [pow_add]; norm_num; ring
  have p2 : (1 / 2 : ℝ) ^ (q + 2) = (1 / 2) ^ q / 4 := by rw [pow_add]; norm_num; ring
  have p1 : (1 / 2 : ℝ) ^ (q + 1) = (1 / 2) ^ q / 2 := by rw [pow_add]; norm_num; ring
  have hq := hp q
  have hq1 := hp1 q
  rw [dom_inter hb] at h1
  -- outside the tube
  have out : ∀ x ∈ dom Ω b (q + 1), x ∉ Tb → g' =ᶠ[𝓝 x] g ∧ J' x = J x ∧ lam' x = lam x := fun x hx hxt =>
    ⟨h2.eventually_eq hD (hKc _) (hDD hx) hx.2 hxt, h2.off_J x fun h => hxt (hSt h), l4 x fun h => hxt (hSt h)⟩
  have out_dev : ∀ x ∈ dom Ω b (q + 1), x ∉ Tb → dev p w n lam' g' J' x = dev p w n lam g J x := fun x hx hxt => by
    obtain ⟨o1, o2, o3⟩ := out x hx hxt
    rw [dev, dev, (energy_congr std o1).1, o1.self_of_nhds, o2, o3]
  -- the metric
  have c1 : ∀ x ∈ dom Ω b (q + 1), C1Le std g g' x ((1 / 2) ^ (q + 5) * ρ x) := fun x hx => by
    have hr := hρ0 x hx.1
    by_cases hxt : x ∈ Tb
    · exact c1_mono (h2.close x (hDD hx) hx.2) (e2 x hxt)
    · obtain ⟨o1, -, -⟩ := out x hx hxt
      refine ⟨fun a d => ?_, fun d a a' => ?_⟩
      · rw [o1.self_of_nhds, sub_self, Matrix.zero_apply, abs_zero]; positivity
      · have h8 : pd std d (fun y => g' y a a') x = pd std d (fun y => g y a a') x :=
          pd_congr std (o1.mono fun y hy => by simp only [hy])
        rw [h8, sub_self, abs_zero]; positivity
  have d2 : ∀ x ∈ dom Ω b (q + 1), x ∉ Ks (q + 1) → D2Le std g g' x ((1 / 2) ^ (q + 5)) := fun x hx hxS => by
    exact d2_mono (h2.quiet x (hDD hx) hx.2 hxS).1 e1
  refine ⟨(g', J', lam'), ⟨h1, l1.mono hDD, fun x hx => ⟨(l2 x (hDD hx)).1, (l2 x (hDD hx)).2.trans (pos x (hDD hx)).2⟩,
    fun x hx => ?_, fun x hx hxK => ?_, fun x hx => ?_, fun x hx => ?_⟩, ⟨?_, ?_, l3, fun x hx => ?_, fun x hx => ?_⟩⟩
  · -- the deviation is small against `lam'³`
    show MLe (dev p w n lam' g' J' x) (C * lam' x ^ 3)
    by_cases hxt : x ∈ Tb
    · have hl' := (l2 x (hDD hx)).1
      have k1 : 0 < C * lam' x ^ 3 := by positivity
      have k2 : e ≤ C * lam' x ^ 3 / 128 := (e3 x hxt).trans (mul_le_of_le_one_left (by positivity) (hp1 _))
      by_cases hxK : x ∈ Ks q
      · exact (h4 x hxK).mono (by linarith)
      · obtain ⟨f1, -, -, f4⟩ := fresh x (hDD hx) hxK
        rcases h5 x (hDD hx) hx.2 with h6 | ⟨h6, h7⟩
        · exact h6.mono (by linarith)
        · refine (h7 _ f4).mono ?_
          rw [f1] at h6
          have k3 : lam₀ x ^ 3 ≤ (4 * lam' x) ^ 3 := pow_le_pow_left₀ (h₀ x hx.1).1.le (by linarith) 3
          have k4 : C * lam₀ x ^ 3 ≤ C * (4 * lam' x) ^ 3 := mul_le_mul_of_nonneg_left k3 hC0.le
          have k5 : 0 ≤ C * lam₀ x ^ 3 / 128 := by have := (h₀ x hx.1).1; positivity
          have k6 : (1 - (1 / 2) ^ q) * (C * lam₀ x ^ 3 / 128) ≤ C * lam₀ x ^ 3 / 128 := mul_le_of_le_one_left k5 (by linarith)
          have k7 : C * (4 * lam' x) ^ 3 = 64 * (C * lam' x ^ 3) := by ring
          rw [k7] at k4
          linarith
    · rw [out_dev x hx hxt, (out x hx hxt).2.2]; exact near x (hDD hx)
  · -- points that are not yet touched
    have hxK' : x ∉ Ks q := fun h => hxK (hLS h)
    obtain ⟨f1, f2, f3, f4⟩ := fresh x (hDD hx) hxK'
    have k0 : lam' x = lam₀ x := (l4 x hxK).trans f1
    have k5 : 0 ≤ C * lam₀ x ^ 3 / 128 := by have := (h₀ x hx.1).1; positivity
    refine ⟨k0, (h2.off_J x hxK).trans f2, d2_mono (d2_trans f3 (d2 x hx hxK)) (by rw [p1, p5]; linarith), ?_⟩
    show MLe (dev p w n lam' g' J' x) _
    have k6 : 0 ≤ (1 - (1 / 2 : ℝ) ^ q) * (C * lam₀ x ^ 3 / 128) := mul_nonneg (by linarith) k5
    have k8 := mul_nonneg hq.le k5
    by_cases hxt : x ∈ Tb
    · have k7 := e3 x hxt
      rw [k0, p5] at k7
      have k9 : (1 - (1 / 2 : ℝ) ^ q) * (C * lam₀ x ^ 3 / 128) + e ≤ (1 - (1 / 2) ^ (q + 1)) * (C * lam₀ x ^ 3 / 128) := by
        rw [p1]; linarith
      rcases h5 x (hDD hx) hx.2 with h6 | ⟨-, h7⟩
      · exact h6.mono (by linarith)
      · exact (h7 _ f4).mono k9
    · rw [out_dev x hx hxt]
      refine f4.mono ?_
      rw [p1]; linarith
  · -- the size of the changes
    show VLe (J' x - J₀ x) (bnd A (lam₀ x) (lam' x) (q + 1)) ∧ D2Le std g₀ g' x (bnd A (lam₀ x) (lam' x) (q + 1))
    obtain ⟨s1, s2⟩ := size x (hDD hx)
    by_cases hxS : x ∈ Ks (q + 1)
    · obtain ⟨t1, t2⟩ := h3 x hxS
      by_cases hxK : x ∈ Ks q
      · have k1 : √(lam' x) = √(lam x) / 4 := by
          rw [l3 x hxK, Real.sqrt_div (pos x (hDD hx)).1.le, show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have k2 : bnd A (lam₀ x) (lam x) q + (A * √(lam x) + e) ≤ bnd A (lam₀ x) (lam' x) (q + 1) := by
          rw [bnd, bnd, k1, p1]; rw [p5] at e1; linarith
        exact ⟨(v_trans s1 t1).mono k2, d2_mono (d2_trans s2 t2) k2⟩
      · obtain ⟨f1, f2, f3, -⟩ := fresh x (hDD hx) hxK
        have k1 : A * √(lam' x) ≤ A * √(lam₀ x) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((l2 x (hDD hx)).2.trans (pos x (hDD hx)).2)) hA0
        have k2 : (1 - (1 / 2) ^ q) / 16 + (A * √(lam x) + e) ≤ bnd A (lam₀ x) (lam' x) (q + 1) := by
          rw [bnd, f1, p1]; rw [p5] at e1; linarith
        refine ⟨?_, d2_mono (d2_trans f3 t2) k2⟩
        rw [f2] at t1
        exact t1.mono (by linarith)
    · have k2 : bnd A (lam₀ x) (lam x) q + (1 / 2) ^ (q + 5) ≤ bnd A (lam₀ x) (lam' x) (q + 1) := by
        rw [bnd, bnd, l4 x hxS, p1, p5]; linarith
      refine ⟨?_, d2_mono (d2_trans s2 (d2 x hx hxS)) k2⟩
      rw [h2.off_J x hxS]
      exact s1.mono (by linarith [hp (q + 5)])
  · -- the metric is near `g₀`
    have hr := hρ0 x hx.1
    refine (m_trans (close x (hDD hx)) (c1 x hx).1).mono ?_
    rw [p1, p5]
    have := mul_pos hq hr
    linarith
  · obtain ⟨β, b1, b2, b3, b4, b5⟩ := h2.current
    refine ⟨β, b1, b2, fun x hx => ?_, fun x hx => b5 x (hΩ' hx)⟩
    have hr := mul_pos hq (hρ0 x hx.1)
    by_cases hxS : x ∈ Ks (q + 1)
    · refine (b4 x).mono ((e2 x (hSt hxS)).trans ?_)
      rw [p3, p5]; linarith
    · intro a d
      rw [b3 x hxS, Matrix.zero_apply, abs_zero, p3]; linarith
  · intro x hx
    have hr := mul_pos hq (hρ0 x hx.1)
    refine c1_mono (c1 x (hΩ'1 hx)) ?_
    rw [p3, p5]; linarith
  · exact (h4 x hx).mono (by rw [p5] at e1; linarith)
  · have k2 : A * √(lam x) + e ≤ A * √(lam x) + (1 / 2) ^ (q + 2) := by rw [p2]; rw [p5] at e1; linarith
    exact ⟨(h3 x (hLS hx)).cur.mono k2, d2_mono (h3 x (hLS hx)).d2 k2⟩

/-! ## 3. The theorem -/

/-- The constant of the theorem. -/
def Kbd (K : ℝ → ℝ) (M : ℝ) : ℝ := 3 * K (2 * M) + 2 * max M 1 ^ 2

lemma isConst_Kbd {K : ℝ → ℝ} (hK : IsConst K) : IsConst (Kbd K) := by
  refine ⟨fun M M' h => ?_, fun M => ?_⟩
  · have h1 := hK.1 (by linarith : 2 * M ≤ 2 * M')
    have h2 : max M 1 ^ 2 ≤ max M' 1 ^ 2 :=
      pow_le_pow_left₀ (zero_le_one.trans (le_max_right _ _)) (max_le_max_right 1 h) 2
    show 3 * K (2 * M) + 2 * max M 1 ^ 2 ≤ 3 * K (2 * M') + 2 * max M' 1 ^ 2
    linarith
  · have h1 := hK.2 (2 * M)
    have h2 : 0 ≤ max M 1 ^ 2 := sq_nonneg _
    show 1 ≤ 3 * K (2 * M) + 2 * max M 1 ^ 2
    linarith

/-- **P2a. Exact solutions with bounded second derivatives**, from the stages. -/
theorem boundedExact (hN : NearStage) : BoundedExact := by
  obtain ⟨c, K, hK, hc, step⟩ := hN
  refine ⟨Kbd K, isConst_Kbd hK, ?_⟩
  intro M T T' Ω p w n lam g₀ J₀ η hM hΩ hfl hTT h hl h₀ hη hη0
  have hA1 : 1 ≤ K (2 * M) := hK.2 _
  have hA0 : 0 ≤ K (2 * M) := by linarith
  have hC0 : 0 < c (2 * M) := hc _ (by linarith)
  have hM0 : 0 < M := by linarith
  have hmax : max M 1 = M := max_eq_left hM
  have hΩ' : IsOpen (Ω ∩ {x | x 0 < T'}) := hΩ.inter (isOpen_level _)
  obtain ⟨Ks, hK0, hKc, hKi, hKΩ, hex⟩ := exists_exhaustion hΩ'
  obtain ⟨b, hb, hbT, hbT'⟩ := exists_levels hTT
  obtain ⟨r, hrc, hr, hsafe⟩ := safe_radius Law.dust (t₀ := fun _ => -1) h.smooth_g.continuousOn continuousOn_const
    (fun x hx => (h.strict x hx).lor) (fun x _ => by show (-1:ℝ) < 0; norm_num)
  set ρ : Pt 4 → ℝ := fun x => min (min (r x) (η x)) (32 * M)⁻¹ with hρ
  have hρc : ContinuousOn ρ Ω := (hrc.inf hη).inf continuousOn_const
  have hρ0 : ∀ x ∈ Ω, 0 < ρ x := fun x hx => lt_min (lt_min (hr x hx).1 (hη0 x hx)) (by positivity)
  have hρr : ∀ x, ρ x ≤ r x := fun x => (min_le_left _ _).trans (min_le_left _ _)
  have hρη : ∀ x, ρ x ≤ η x := fun x => (min_le_left _ _).trans (min_le_right _ _)
  have h₁ : ∀ x ∈ Ω, 0 < lam x ∧ K (2 * M) * √(lam x) ≤ 1 / 3 ∧ PVal M (p x) (w x) (n x) (g₀ x) (J₀ x) ∧ IsLorentzian (g₀ x) :=
    fun x hx => by
      obtain ⟨k1, k2, k3, -⟩ := h₀ x hx
      refine ⟨k1, ?_, k3, (h.strict x hx).lor⟩
      have k4 : 3 * K (2 * M) * √(lam x) ≤ Kbd K M * √(lam x) :=
        mul_le_mul_of_nonneg_right (by rw [Kbd]; linarith [sq_nonneg (max M 1)]) (Real.sqrt_nonneg _)
      linarith
  have hD0 : dom Ω b 0 ⊆ Ω := Set.inter_subset_left
  have hg0 : RGood (K (2 * M)) (c (2 * M)) (dom Ω b) p w n lam g₀ J₀ ρ Ks 0 (g₀, J₀, lam) :=
    rgood_zero hA0 hC0 (h.mono hD0) (hl.mono hD0) fun x hx => ⟨(h₀ x (hD0 hx)).1, (h₀ x (hD0 hx)).2.2.2⟩
  obtain ⟨s, hs0, hs⟩ := exists_states_general
    (rstage (c := c) (K := K) step hM rfl rfl hA0 hC0 hΩ hfl hb hbT hbT' hKc hKi hKΩ h₁ hρc hρ0
      (fun x _ => min_le_right _ _)) hg0
  have hin : ∀ q, Ω ∩ {x | x 0 < T'} ⊆ dom Ω b q := fun q x hx => ⟨hx.1, lt_trans hx.2 (hbT' q)⟩
  choose β b1 b2 b3 b4 using fun k => (hs k).2.pot
  have key := limit_double hΩ' hKi hKΩ hex (ρ := ρ) (η := η) (g := fun k => (s k).1) (J := fun k => (s k).2.1)
    (lam := fun k => (s k).2.2) (A := K (2 * M)) (fun x hx => hρ0 x hx.1) (fun x hx => (hρr x).trans (hr x hx.1).2)
    (fun x _ => hρη x) (fun k => (hs k).1.sub.mono (hin k))
    (fun x hx g' k1 k2 => by
      rw [hs0] at k2
      exact (hsafe x hx.1 g' (-1) k1 (k2.mono (hρr x)) (by simpa using (hr x hx.1).1.le)).1)
    (fun q x hx => ⟨((hs q).1.pos x (hin q hx)).1, by
      have k1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((hs q).1.pos x (hin q hx)).2) hA0
      have k2 := (h₁ x hx.1).2.1
      linarith⟩)
    (fun q => (hs q).2.lam) (fun q => (hs q).2.dev) (fun q => (hs q).2.close) (fun q => (hs q).2.step) b1 b2 b3 b4
  obtain ⟨g, u, B, hC, hlim⟩ := key
  rw [hs0] at hC
  refine ⟨g, u, B, hC, fun x hx hxT => ?_⟩
  have hx' : x ∈ Ω ∩ {x | x 0 < T'} := ⟨hx, hxT⟩
  obtain ⟨t1, t2⟩ := hlim x hx'
  obtain ⟨-, k2, k3, -⟩ := h₁ x hx
  have hsz : ∀ k, VLe ((s (2 * k)).2.1 x - J₀ x) 1 ∧ D2Le std g₀ (s (2 * k)).1 x 1 := fun k => by
    obtain ⟨z1, z2⟩ := (hs (2 * k)).1.size x (hin _ hx')
    exact ⟨z1.mono (bnd_le hA0 k2 _), d2_mono z2 (bnd_le hA0 k2 _)⟩
  refine ⟨fun c' d a a' => ?_, fun a => ?_⟩
  · have z1 : Tendsto (fun k => pd std c' (pd std d fun y => (s (2 * k)).1 y a a') x) atTop
        (𝓝 (pd std c' (pd std d fun y => g y a a') x)) :=
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t1 c') d) a) a'
    exact (le_of_tendsto ((z1.sub_const _).abs) (Eventually.of_forall fun k => (hsz k).2 c' d a a')).trans
      ((isConst_Kbd hK).2 M)
  · have z1 := le_of_tendsto (((tendsto_pi_nhds.1 t2 a).sub_const (J₀ x a)).abs)
      (Eventually.of_forall fun k => (hsz k).1 a)
    have z2 : |n x * u x a| ≤ 2 * M := by
      have z3 : n x * u x a = (n x * u x a - J₀ x a) + J₀ x a := by ring
      have z4 : |n x * u x a - J₀ x a| ≤ 1 := z1
      rw [z3]
      refine (abs_add_le _ _).trans ?_
      linarith [k3.J_le a]
    have hn : 0 < n x := (inv_pos.2 hM0).trans_le k3.n_ge
    have z5 : 1 ≤ M * n x := by
      have := mul_le_mul_of_nonneg_left k3.n_ge hM0.le
      rwa [mul_inv_cancel₀ hM0.ne'] at this
    rw [abs_mul, abs_of_pos hn] at z2
    calc |u x a| ≤ M * n x * |u x a| := le_mul_of_one_le_left (abs_nonneg _) z5
      _ = M * (n x * |u x a|) := by ring
      _ ≤ M * (2 * M) := mul_le_mul_of_nonneg_left z2 hM0.le
      _ = 2 * max M 1 ^ 2 := by rw [hmax]; ring
      _ ≤ Kbd K M := by rw [Kbd]; linarith

end RadShock
end Flexibility
