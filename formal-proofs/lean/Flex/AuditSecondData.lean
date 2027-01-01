import Flex.DataFinal

/-!
# Tests of the theorem on two streams (`DataFinal.lean`)

No other proof uses this file. `S` is the data surface `x⁰ = -b/2` in `slab b`.

1. `past_smooth`: metric and fluid are `C^∞` on the open set `x⁰ < 0`, which contains `S`.
2. `surface_once`: every past inextendible causal curve from a point later than `S` meets `S` exactly once. So `S` is a Cauchy surface for
   everything later than `S`.
3. `surface_not_cauchy`: `S` is NOT a Cauchy surface of the whole space-time `slab b`. There are particles of the right cloud whose
   complete worldline in `slab b` lies before `S`; they leave `slab b` through the side.
4. `gas_thermo`: for `ε > n` the law is `p = n T` with the entropy `3 log s` per particle, `T > 0`, and the first law of thermodynamics.
5. `temperature`: in the mixing region `p/n = K n^{1/3}/3`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace AuditSecond
open Shock Loc Data

section
variable {b : ℝ} {g : ℝ → Pt 4 → Mat4} {f : ℝ → Fluid} {K : ℝ}

/-- The part of the space-time before the contact. -/
def before (b : ℝ) : Set (Pt 4) := slab b ∩ {x | x 0 < 0}

lemma before_sub (b : ℝ) : before b ⊆ slab b \ wedgeC := fun _ hx => ⟨hx.1, fun h => absurd h.1 (not_le.2 hx.2)⟩

/-- **The solution is smooth before the contact**, on an open set that contains the data surface. -/
theorem past_smooth (hb : 0 < b) (h : StreamsMeet b g f) (hK : K ∈ Set.Ioc (0:ℝ) 1) : IsOpen (before b) ∧
    (∀ x ∈ slab b, x 0 = -(b / 2) → x ∈ before b) ∧ ContDiffOn ℝ ∞ (g K) (before b) ∧ ContDiffOn ℝ ∞ (f K).ε (before b) ∧
    ContDiffOn ℝ ∞ (f K).p (before b) ∧ ContDiffOn ℝ ∞ (f K).n (before b) ∧ ContDiffOn ℝ ∞ (f K).s (before b) ∧
    ContDiffOn ℝ ∞ (f K).u (before b) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.smooth K hK
  have hs := before_sub b
  refine ⟨(Asm.isOpen_slab b).inter (isOpen_lt (continuous_apply 0) continuous_const), fun x hx h0 => ⟨hx, ?_⟩, h1.mono hs, h2.mono hs,
    h3.mono hs, h4.mono hs, h5.mono hs, h6.mono hs⟩
  show x 0 < 0
  rw [h0]; linarith

/-- **Later than the data surface it is a Cauchy surface**: it is met exactly once. -/
theorem surface_once (h : StreamsMeet b g f) (hK : K ∈ Set.Ioc (0:ℝ) 1) {x : Pt 4} (hx : x ∈ slab b) (hx0 : -(b / 2) < x 0)
    {a c : ℝ} {γ : ℝ → Pt 4} (hac : a < c) (hc : γ c = x)
    (hγ : ∀ s ∈ Set.Ioc a c, γ s ∈ slab b ∧ ∃ v, HasDerivWithinAt γ v (Set.Ioc a c) s ∧ ip (g K (γ s)) v v ≤ 0 ∧ 0 < v 0)
    (hend : ¬∃ y ∈ slab b, Tendsto γ (𝓝[>] a) (𝓝 y)) : ∃! s, s ∈ Set.Ioc a c ∧ γ s 0 = -(b / 2) := by
  obtain ⟨s, hs, hsS⟩ := h.domain K hK x hx hx0 a c γ hac hc hγ hend
  have hm : StrictMonoOn (fun s => γ s 0) (Set.Ioc a c) := by
    choose! v hv using fun s hs => (hγ s hs).2
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun s => v s 0) (convex_Ioc a c)
      (fun s hs => ((hasDerivWithinAt_pi.1 (hv s hs).1) 0).continuousWithinAt) (fun s hs => ?_) fun s hs => (hv s (interior_subset hs)).2.2
    exact ((hasDerivWithinAt_pi.1 (hv s (interior_subset hs)).1) 0).mono interior_subset
  refine ⟨s, ⟨hs, hsS.2⟩, fun s' hs' => hm.injOn hs'.1 hs ?_⟩
  show γ s' 0 = γ s 0
  rw [hs'.2, hsS.2]

/-- The worldline of a particle of the right cloud near the side of `slab b`. -/
def wl (b s : ℝ) : Pt 4 := pt (-(9 / 10 * b) + 5 / 3 * s) (57 / 10 * b - 4 / 3 * s)

lemma wl_deriv (b s : ℝ) : HasDerivAt (wl b) (![5 / 3, -(4 / 3), 0, 0] : Vec4) s := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa [wl, pt] using ((hasDerivAt_id s).const_mul (5 / 3 : ℝ)).const_add (-(9 / 10 * b))
  · simpa [wl, pt] using ((hasDerivAt_id s).const_mul (4 / 3 : ℝ)).const_sub (57 / 10 * b)
  · exact hasDerivAt_const s _
  · exact hasDerivAt_const s _

/-- **The data surface is not a Cauchy surface of `slab b`.** `wl b` is the worldline of a particle (its tangent is the velocity `u` of the
gas), it starts in `slab b` before the data surface, it has no end point in `slab b` for `s → b/20`, and it never meets the surface. -/
theorem surface_not_cauchy (hb : 0 < b) (h : StreamsMeet b g f) (hK : K ∈ Set.Ioc (0:ℝ) 1) :
    (∀ s ∈ Set.Ico 0 (b / 20), wl b s ∈ slab b ∧ HasDerivAt (wl b) ((f K).u (wl b s)) s ∧
      ip (g K (wl b s)) ((f K).u (wl b s)) ((f K).u (wl b s)) = -1 ∧ wl b s 0 < -(b / 2)) ∧
    ¬∃ y ∈ slab b, Tendsto (wl b) (𝓝[<] (b / 20)) (𝓝 y) := by
  have e0 : ∀ s, wl b s 0 = -(9 / 10 * b) + 5 / 3 * s := fun s => rfl
  have e1 : ∀ s, wl b s 1 = 57 / 10 * b - 4 / 3 * s := fun s => rfl
  constructor
  · rintro s ⟨hs, hs'⟩
    have p1 : 0 < wl b s 1 := by rw [e1]; linarith
    have hin : wl b s ∈ slab b := by
      refine ⟨?_, ?_⟩
      · rw [e0]; exact abs_lt.2 ⟨by linarith, by linarith⟩
      · rw [abs_of_pos p1, e0, e1]; linarith
    have hu : (f K).u (wl b s) = ![5 / 3, -(4 / 3), 0, 0] := by
      have := (h.clouds K hK _ hin (fun hw => by have := hw.1; rw [e0] at this; linarith) (by rw [abs_of_pos p1, e0, e1]; linarith)).2.2.2.2
      rw [this, sgn, sign_pos p1]; simp
    exact ⟨hin, by rw [hu]; exact wl_deriv b s, (h.sol K hK).unit _ hin, by rw [e0]; linarith⟩
  · rintro ⟨y, hy, hlim⟩
    have hc : Tendsto (wl b) (𝓝[<] (b / 20)) (𝓝 (wl b (b / 20))) := ((wl_deriv b (b / 20)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have := tendsto_nhds_unique hlim hc
    rw [this] at hy
    have h2 := hy.2
    rw [e0, e1, abs_of_pos (by linarith)] at h2
    linarith

/-- **Temperature**: in the mixing region `p/n = K n^{1/3}/3`. -/
theorem temperature (h : StreamsMeet b g f) (hK : K ∈ Set.Ioc (0:ℝ) 1) {x : Pt 4} (hx : x ∈ slab b ∩ wedge) :
    (f K).p x / (f K).n x = K * (f K).n x ^ (1 / 3 : ℝ) / 3 := by
  obtain ⟨h1, h2, h3⟩ := h.hot K hK x hx
  obtain ⟨e1, e2⟩ := Iso.state ((h.sol K hK).law x hx.1) h2
  have e3 : (f K).n x ^ (-(4 / 3) : ℝ) * (f K).n x ^ (1 / 3 : ℝ) = ((f K).n x)⁻¹ := by
    rw [← Real.rpow_add h1, ← Real.rpow_neg_one]; norm_num
  have e4 : K * (f K).n x ^ (1 / 3 : ℝ) = 3 * (f K).p x * ((f K).n x)⁻¹ := by
    have e5 : K = ((f K).ε x - (f K).n x) * (f K).n x ^ (-(4 / 3) : ℝ) := h3.symm.trans e2
    have e6 : (f K).ε x - (f K).n x = 3 * (f K).p x := by linarith
    rw [e6] at e5
    calc K * (f K).n x ^ (1 / 3 : ℝ) = 3 * (f K).p x * (f K).n x ^ (-(4 / 3) : ℝ) * (f K).n x ^ (1 / 3 : ℝ) := congrArg (· * _) e5
      _ = _ := by rw [mul_assoc, e3]
  rw [e4, div_eq_mul_inv]; ring
end

/-- **The gas is the usual ideal gas**: `T = p/n > 0`, and the entropy `S = 3 log s` per particle satisfies the first law
`n T dS = dε - ((ε+p)/n) dn`. -/
theorem gas_thermo {ε n : ℝ} (hn : 0 < n) (h : n < ε) : 0 < coldGas.p (ε, n) ∧
    HasDerivAt (fun e => 3 * Real.log (coldGas.s (e, n))) (1 / coldGas.p (ε, n)) ε ∧
    HasDerivAt (fun m => 3 * Real.log (coldGas.s (ε, m))) (-((ε + coldGas.p (ε, n)) / n) * (1 / coldGas.p (ε, n))) n := by
  have hp : coldGas.p (ε, n) = (ε - n) / 3 := rfl
  have h0 : 0 < ε - n := by linarith
  have hs : ∀ e m : ℝ, 0 < m → m < e → 3 * Real.log (coldGas.s (e, m)) = 3 * Real.log (e - m) - 4 * Real.log m := fun e m hm he => by
    show 3 * Real.log ((e - m) * m ^ (-(4 / 3) : ℝ)) = _
    rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hm _).ne', Real.log_rpow hm]; ring
  refine ⟨by rw [hp]; positivity, ?_, ?_⟩
  · have h1 : HasDerivAt (fun e => 3 * Real.log (e - n) - 4 * Real.log n) (3 * (1 / (ε - n))) ε :=
      ((((hasDerivAt_id ε).sub_const n).log h0.ne').const_mul 3).sub_const _
    have h2 : 1 / coldGas.p (ε, n) = 3 * (1 / (ε - n)) := by rw [hp]; field_simp
    rw [h2]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with e he using hs e n hn he
  · have h1 : HasDerivAt (fun m => 3 * Real.log (ε - m) - 4 * Real.log m) (3 * (-1 / (ε - n)) - 4 * (1 / n)) n :=
      ((((hasDerivAt_id n).const_sub ε).log h0.ne').const_mul 3).sub (((hasDerivAt_id n).log hn.ne').const_mul 4)
    have h2 : -((ε + coldGas.p (ε, n)) / n) * (1 / coldGas.p (ε, n)) = 3 * (-1 / (ε - n)) - 4 * (1 / n) := by
      rw [hp]; field_simp; ring
    rw [h2]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hn, gt_mem_nhds h] with m hm hm' using hs ε m hm hm'

/-- One state with numbers: `n = 1`, `ε = 2`: `p = 1/3`, `s = 1`, `c_s² = 4/21`. -/
example : coldGas.p (2, 1) = 1 / 3 ∧ coldGas.s (2, 1) = 1 ∧ coldGas.cs2 (2, 1) = 4 / 21 := by
  have hp : coldGas.p (2, 1) = 1 / 3 := by show ((2:ℝ) - 1) / 3 = 1 / 3; norm_num
  refine ⟨hp, ?_, ?_⟩
  · show ((2:ℝ) - 1) * 1 ^ (-(4 / 3) : ℝ) = 1; rw [Real.one_rpow]; norm_num
  · rw [cs2_eq one_pos (by norm_num), hp]; norm_num

/-- **All together, for the solutions of the theorem.** -/
theorem data_tests : ∃ b > 0, ∃ (g : ℝ → Pt 4 → Mat4) (f : ℝ → Fluid), StreamsMeet b g f ∧ ∀ K ∈ Set.Ioc (0:ℝ) 1,
    (∀ s ∈ Set.Ico 0 (b / 20), wl b s ∈ slab b ∧ wl b s 0 < -(b / 2)) ∧ (¬∃ y ∈ slab b, Tendsto (wl b) (𝓝[<] (b / 20)) (𝓝 y)) ∧
      ∀ x ∈ slab b ∩ wedge, (f K).p x / (f K).n x = K * (f K).n x ^ (1 / 3 : ℝ) / 3 := by
  obtain ⟨b, hb, g, f, h⟩ := smoothData
  exact ⟨b, hb, g, f, h, fun K hK => ⟨fun s hs => ⟨((surface_not_cauchy hb h hK).1 s hs).1, ((surface_not_cauchy hb h hK).1 s hs).2.2.2⟩,
    (surface_not_cauchy hb h hK).2, fun x hx => temperature h hK hx⟩⟩

end AuditSecond
end Flexibility

open Flexibility
#print axioms AuditSecond.past_smooth
#print axioms AuditSecond.surface_once
#print axioms AuditSecond.surface_not_cauchy
#print axioms AuditSecond.temperature
#print axioms AuditSecond.gas_thermo
#print axioms AuditSecond.data_tests
#print axioms Data.two_streams_meet
#print axioms Data.StreamsMeet.no_local_isometry
#print axioms Data.StreamsMeet.entropy_strict
