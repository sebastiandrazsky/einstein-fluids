import Flex.Closure

/-!
# Theorem C in the words of the paper

In `theoremA4` the traces `t_n` are assumed to converge to `tr T[g]`, and `tr T[g] ∈ I` is assumed, too. In the paper the
parameters `s_n` converge to some continuous function `s` with values in `I`, and `tr T[g] = 3p(s) - ε(s)` is a conclusion.
`theoremC_text` has the hypotheses and conclusions of the paper, for laws in the sense of `Law`. There the parameter is
`3p - ε`, so the first conclusion reads `tr T[g] = s`.

* `trace_limit`: if `g_n → g` in `C¹_loc` and `tr T[g_n] → s` locally uniformly with a continuous `s`, then `tr T[g] = s`.
* `trace_eq_param`: Einstein's equations with the parameter `s` give `tr T = s`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Closure

variable {m : ℕ} {P : Fin 4 → Pt m} {Ω : Set (Pt m)}

/-- **The trace of the limit.** Weak limits and locally uniform limits agree: `tr T[g_n] → tr T[g]` as distributions. -/
theorem trace_limit (hΩ : IsOpen Ω) {g : ℕ → Pt m → Mat4} {g' : Pt m → Mat4} (hg : ∀ n, ContDiffOn ℝ 2 (g n) Ω)
    (hl : ∀ n, ∀ x ∈ Ω, IsLorentzian (g n x)) (hg' : ContDiffOn ℝ 2 g' Ω) (hl' : ∀ x ∈ Ω, IsLorentzian (g' x))
    (h : C1Lim P Ω g g') {s : Pt m → ℝ} (hs : ContinuousOn s Ω)
    (hlim : TendstoLocallyUniformlyOn (fun n => trT P (g n)) s atTop Ω) : ∀ x ∈ Ω, trT P g' x = s x := by
  have hd : ∀ n, ∀ x ∈ Ω, (g n x).det ≠ 0 := fun n x hx => (hl n x hx).isUnit_det.ne_zero
  have hd' : ∀ x ∈ Ω, (g' x).det ≠ 0 := fun x hx => (hl' x hx).isUnit_det.ne_zero
  have h1 := h.trT hΩ hg hg' hd hd'
  have h2 : Wk P Ω (fun n x => trT P (g n) x) s :=
    Wk.of_lu hΩ (LU.of_tlu (fun n => (continuousOn_energy P hΩ (hg n) (hd n)).2) hs hlim)
  intro x hx
  have a := (h1.sub hΩ h2).nonneg hΩ (fun n y _ => by simp) x hx
  have b := (h2.sub hΩ h1).nonneg hΩ (fun n y _ => by simp) x hx
  linarith

/-- Einstein's equations for the law `L` with the parameter `s` at the point `x` give `tr T[g] = s` there. -/
theorem trace_eq_param (L : Law) {g : Pt m → Mat4} {u : Pt m → Vec4} {s : ℝ} {x : Pt m} (hl : IsLorentzian (g x))
    (hu : ip (g x) (u x) (u x) = -1) (hs : s ∈ L.I) (h : ∀ a b, einstein P g x a b
      = 8 * Real.pi * ((L.ε s + L.p s) * (u x a * u x b) + L.p s * (g x)⁻¹ a b)) : trT P g x = s := by
  have h8 : (8 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : energy P g x = (L.ε s + L.p s) • dyad (u x) + L.p s • (g x)⁻¹ := by
    ext a b
    rw [energy, Matrix.smul_apply, h a b, smul_eq_mul, inv_mul_cancel_left₀ h8]
    simp [dyad_apply]
  have h2 := L.trace_eq s hs
  rw [trT, h1, gtr_add, gtr_smul, gtr_smul, gtr_dyad, hu, gtr_inv hl]
  simp only [Fintype.card_fin]; push_cast; linarith

/-- **Theorem C as in the paper**, for laws in the sense of `Law` (parameter `s = 3p - ε`). Let `g_n ∈ C²(Ω)` be Lorentzian,
`s_n : Ω → I`, and let `u_n` be measurable unit timelike vector fields with

* (i) `G^{ab}[g_n] = 8π [(ε(s_n) + p(s_n)) u_n^a u_n^b + p(s_n) g_n^{ab}]` at every point of `Ω`,
* (ii) `∇_a (n(s_n) u_n^a) = 0` in the sense of distributions.

Let `g_n → g'` in `C¹_loc(Ω)` with a Lorentzian `g' ∈ C²(Ω)`, let `θ` be a continuous timelike vector field for `g'`, which
defines the future, and let the `u_n` be future directed. Let `s_n → s` locally uniformly with a continuous `s : Ω → I`. Then
`tr T[g'] = s`, a subsequence of the currents `n(s_n) u_n` converges weakly in `L²_loc(Ω)` to a measurable `J`, bounded almost
everywhere on compact subsets of `Ω`, with `∇_a J^a = 0`, and almost everywhere `T[g'] - p(s) g'⁻¹ - κ(s) J J ≥ 0`, `J` is
timelike and future directed, `|J| ≥ n(s)`. -/
theorem theoremC_text (L : Law) (hΩ : IsOpen Ω) {g : ℕ → Pt m → Mat4} {s : ℕ → Pt m → ℝ} {u : ℕ → Pt m → Vec4}
    (hg : ∀ n, ContDiffOn ℝ 2 (g n) Ω) (hl : ∀ n, ∀ x ∈ Ω, IsLorentzian (g n x)) (hsI : ∀ n, ∀ x ∈ Ω, s n x ∈ L.I)
    (hm : ∀ n, AEMeasurable (u n) (volume.restrict Ω)) (hu : ∀ n, ∀ x ∈ Ω, ip (g n x) (u n x) (u n x) = -1)
    (hi : ∀ n, ∀ x ∈ Ω, ∀ a b, einstein P (g n) x a b
      = 8 * Real.pi * ((L.ε (s n x) + L.p (s n x)) * (u n x a * u n x b) + L.p (s n x) * (g n x)⁻¹ a b))
    (hii : ∀ n φ, IsTest Ω φ → ∫ x, ∑ a, dens (g n) (fun y => L.n (s n y) • u n y) x a * pd P a φ x = 0)
    {g' : Pt m → Mat4} (hg' : ContDiffOn ℝ 2 g' Ω) (hl' : ∀ x ∈ Ω, IsLorentzian (g' x)) (hlim : C1Lim P Ω g g')
    {s' : Pt m → ℝ} (hs' : ContinuousOn s' Ω) (hsI' : ∀ x ∈ Ω, s' x ∈ L.I) (hs : TendstoLocallyUniformlyOn s s' atTop Ω)
    {θ : Pt m → Vec4} (hθ : ContinuousOn θ Ω) (hθt : ∀ x ∈ Ω, ip (g' x) (θ x) (θ x) < 0)
    (hfut : ∀ n, ∀ x ∈ Ω, ip (g n x) (θ x) (θ x) < 0 → ip (g n x) (u n x) (θ x) < 0) :
    (∀ x ∈ Ω, trT P g' x = s' x) ∧
    ∃ (k : ℕ → ℕ) (J : Pt m → Vec4), StrictMono k ∧
      (∀ a, AEStronglyMeasurable (fun x => J x a) (volume.restrict Ω)) ∧
      (∀ S, IsCompact S → S ⊆ Ω → ∃ M : ℝ, ∀ᵐ x, x ∈ S → ∀ a, |J x a| ≤ M) ∧
      (∀ a, WeakL2loc Ω (fun j x => L.n (s (k j) x) * u (k j) x a) (fun x => J x a)) ∧
      (∀ φ, IsTest Ω φ → ∫ x, ∑ a, dens g' J x a * pd P a φ x = 0) ∧
      ∀ᵐ x, x ∈ Ω → (energy P g' x - L.p (s' x) • (g' x)⁻¹ - L.κ (s' x) • dyad (J x)).PosSemidef ∧
        ip (g' x) (J x) (J x) < 0 ∧ ip (g' x) (J x) (θ x) < 0 ∧ L.n (s' x) ≤ tlen (g' x) (J x) := by
  -- the parameter is the trace
  have ht : ∀ n, ∀ x ∈ Ω, trT P (g n) x = s n x := fun n x hx =>
    trace_eq_param L (hl n x hx) (hu n x hx) (hsI n x hx) (hi n x hx)
  have hF : ∀ n, IsFluid P L Ω (g n) (u n) := fun n => by
    refine ⟨hg n, hl n, hu n, fun x hx => by rw [ht n x hx]; exact hsI n x hx, fun x hx a b => by
      rw [ht n x hx]; exact hi n x hx a b, fun φ hφ => ?_⟩
    rw [← hii n φ hφ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show ∑ a, dens (g n) (current P L (g n) (u n)) x a * pd P a φ x
      = ∑ a, dens (g n) (fun y => L.n (s n y) • u n y) x a * pd P a φ x
    by_cases hx : x ∈ Ω
    · simp only [dens, current, ht n x hx]
    · simp only [pd_eq_zero_of_notMem P fun h => hx (hφ.2.2 h), mul_zero]
  have htl : TendstoLocallyUniformlyOn (fun n => trT P (g n)) s' atTop Ω :=
    hs.congr fun n x hx => (ht n x hx).symm
  have h1 := trace_limit hΩ hg hl hg' hl' hlim hs' htl
  have H : Conv P L Ω g u g' := ⟨hF, hg', hl', hlim, htl.congr_right fun x hx => (h1 x hx).symm, fun x hx => by
    rw [h1 x hx]; exact hsI' x hx⟩
  obtain ⟨k, J, k1, k2, k3, k4, k5, k6⟩ := theoremA4 hΩ H hm hθ hθt hfut
  refine ⟨h1, k, J, k1, k2, k3, fun a ψ hψ hS => ?_, k5, ?_⟩
  · refine (k4 a ψ hψ hS).congr fun j => integral_congr_ae (Eventually.of_forall fun x => ?_)
    obtain ⟨S, -, hSΩ, hS0⟩ := hS
    by_cases hx : x ∈ S
    · show current P L (g (k j)) (u (k j)) x a * ψ x = L.n (s (k j) x) * u (k j) x a * ψ x
      rw [current, ht _ x (hSΩ hx)]; rfl
    · show current P L (g (k j)) (u (k j)) x a * ψ x = L.n (s (k j) x) * u (k j) x a * ψ x
      rw [hS0 x hx, mul_zero, mul_zero]
  · filter_upwards [k6] with x hx hxΩ
    obtain ⟨p1, p2, p3, p4⟩ := hx hxΩ
    have e : gtr (g' x) (energy P g' x) = s' x := h1 x hxΩ
    rw [Law.A, e] at p1
    rw [h1 x hxΩ] at p4
    exact ⟨p1, p2, p3, p4⟩

end Closure
end Flexibility
