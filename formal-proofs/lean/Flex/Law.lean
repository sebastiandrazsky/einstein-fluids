import Flex.Basic

open Matrix
open scoped ContDiff
noncomputable section
namespace Flexibility

/-! ## 1. The law of matter and formula (2.4) -/

/-- Vectors at a point of spacetime. -/
abbrev Vec4 := Fin 4 → ℝ
/-- Tensors with two indices at a point of spacetime. -/
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

/-- **Law of matter, Definition 2.1.** An open interval `I` with smooth functions `ε, p, n` of the trace `t` with
`3p - ε = t`, `ε + p > 0`, `n > 0` on `I`. (Outside `I` the functions have no meaning.) -/
structure Law where
  I : Set ℝ
  isOpen_I : IsOpen I
  interval_I : I.OrdConnected
  ε : ℝ → ℝ
  p : ℝ → ℝ
  n : ℝ → ℝ
  smooth_ε : ContDiffOn ℝ ∞ ε I
  smooth_p : ContDiffOn ℝ ∞ p I
  smooth_n : ContDiffOn ℝ ∞ n I
  trace_eq : ∀ t ∈ I, 3 * p t - ε t = t
  w_pos' : ∀ t ∈ I, 0 < ε t + p t
  n_pos : ∀ t ∈ I, 0 < n t

namespace Law

/-- `w = ε + p`. -/
def w (L : Law) (t : ℝ) : ℝ := L.ε t + L.p t
/-- `κ = w / n²`. -/
def κ (L : Law) (t : ℝ) : ℝ := L.w t / L.n t ^ 2

lemma w_pos (L : Law) {t : ℝ} (ht : t ∈ L.I) : 0 < L.w t := L.w_pos' t ht
lemma κ_pos (L : Law) {t : ℝ} (ht : t ∈ L.I) : 0 < L.κ t :=
  div_pos (L.w_pos ht) (pow_pos (L.n_pos t ht) 2)

/-- Consequence of Definition 2.1: `w = 4p - t`. -/
lemma w_eq (L : Law) {t : ℝ} (ht : t ∈ L.I) : L.w t = 4 * L.p t - t := by
  have := L.trace_eq t ht; unfold w; linarith

lemma κ_mul (L : Law) {t : ℝ} (ht : t ∈ L.I) : L.κ t * L.n t ^ 2 = L.w t :=
  div_mul_cancel₀ _ (pow_pos (L.n_pos t ht) 2).ne'

/-- Dust, `p = 0`, `ε = n = -t`, `I = (-∞,0)`: an example, which shows that the definition is not empty. -/
def dust : Law where
  I := Set.Iio 0
  isOpen_I := isOpen_Iio
  interval_I := Set.ordConnected_Iio
  ε t := -t
  p _ := 0
  n t := -t
  smooth_ε := contDiff_neg.contDiffOn
  smooth_p := contDiffOn_const
  smooth_n := contDiff_neg.contDiffOn
  trace_eq t _ := by ring
  w_pos' t ht := by simpa using ht
  n_pos t ht := by simpa using ht

/-- The tensor `A^{ab} = T^{ab} - p(t) g^{ab} - κ(t) J^a J^b` of (2.3), with `t = g_{ab} T^{ab}`. -/
def A (L : Law) (g T : Mat4) (J : Vec4) : Mat4 :=
  T - L.p (gtr g T) • g⁻¹ - L.κ (gtr g T) • dyad J

/-- **(2.3) at one point.** `T`, `J` are the values of the energy tensor and of the current of a strict
subsolution: `J` is timelike, `t ∈ I`, `A` is positive definite and `|J| > n(t)`. -/
structure StrictAt (L : Law) (g T : Mat4) (J : Vec4) : Prop where
  timelike : ip g J J < 0
  mem : gtr g T ∈ L.I
  posDef : (L.A g T J).PosDef
  flow : L.n (gtr g T) < tlen g J

end Law

lemma tlen_sq {ι : Type*} [Fintype ι] {g : Matrix ι ι ℝ} {J : ι → ℝ} (hJ : ip g J J < 0) :
    tlen g J ^ 2 = -ip g J J := Real.sq_sqrt (by linarith)

lemma tlen_pos {ι : Type*} [Fintype ι] {g : Matrix ι ι ℝ} {J : ι → ℝ} (hJ : ip g J J < 0) :
    0 < tlen g J := Real.sqrt_pos.2 (by linarith)

/-- **(2.4)**, both equalities: `tr A = t - 4p + κ|J|² = κ(|J|² - n²)`. -/
theorem trace_stress (L : Law) {g T : Mat4} {J : Vec4} (hg : IsLorentzian g) (hJ : ip g J J < 0)
    (ht : gtr g T ∈ L.I) :
    gtr g (L.A g T J) = gtr g T - 4 * L.p (gtr g T) + L.κ (gtr g T) * tlen g J ^ 2 ∧
    gtr g (L.A g T J) = L.κ (gtr g T) * (tlen g J ^ 2 - L.n (gtr g T) ^ 2) := by
  have h1 : gtr g (L.A g T J) = gtr g T - 4 * L.p (gtr g T) + L.κ (gtr g T) * tlen g J ^ 2 := by
    rw [Law.A, gtr_sub, gtr_sub, gtr_smul, gtr_smul, gtr_dyad, gtr_inv hg, tlen_sq hJ]
    simp; ring
  refine ⟨h1, ?_⟩
  rw [h1, mul_sub, L.κ_mul ht, L.w_eq ht]; ring

/-- **(2.4), consequence:** the second condition of (2.3), `|J| > n`, is the condition `tr A > 0`. -/
theorem trace_stress_pos_iff (L : Law) {g T : Mat4} {J : Vec4} (hg : IsLorentzian g) (hJ : ip g J J < 0)
    (ht : gtr g T ∈ L.I) : 0 < gtr g (L.A g T J) ↔ L.n (gtr g T) < tlen g J := by
  rw [(trace_stress L hg hJ ht).2, mul_pos_iff_of_pos_left (L.κ_pos ht), sub_pos,
    pow_lt_pow_iff_left₀ (L.n_pos _ ht).le (tlen_pos hJ).le two_ne_zero]

/-- **A perfect fluid has `A = 0`, `|J| = n`** (remark after (2.4)). If `A = 0`, then `|J| = n` and, with
`u = J/n`, `T = (ε+p) u u + p g⁻¹` and `u` is a unit vector. -/
theorem fluid_of_stress_zero (L : Law) {g T : Mat4} {J : Vec4} (hg : IsLorentzian g) (hJ : ip g J J < 0)
    (ht : gtr g T ∈ L.I) (hA : L.A g T J = 0) :
    tlen g J = L.n (gtr g T) ∧ ip g ((L.n (gtr g T))⁻¹ • J) ((L.n (gtr g T))⁻¹ • J) = -1 ∧
    T = (L.ε (gtr g T) + L.p (gtr g T)) • dyad ((L.n (gtr g T))⁻¹ • J) + L.p (gtr g T) • g⁻¹ := by
  have hn := L.n_pos _ ht
  have h := (trace_stress L hg hJ ht).2
  rw [hA] at h
  have h0 : tlen g J ^ 2 = L.n (gtr g T) ^ 2 := by
    have : gtr g (0 : Mat4) = 0 := by simp [gtr]
    rw [this] at h
    have := (mul_eq_zero.1 h.symm).resolve_left (L.κ_pos ht).ne'
    linarith
  refine ⟨(pow_left_inj₀ (tlen_pos hJ).le hn.le two_ne_zero).1 h0, ?_, ?_⟩
  · rw [ip_smul_left, ip_smul_right]
    have : ip g J J = -L.n (gtr g T) ^ 2 := by rw [← h0, tlen_sq hJ]; ring
    rw [this]; field_simp
  · rw [Law.A, sub_sub, sub_eq_zero] at hA
    rw [dyad_smul, smul_smul]
    have : (L.ε (gtr g T) + L.p (gtr g T)) * (L.n (gtr g T))⁻¹ ^ 2 = L.κ (gtr g T) := by
      unfold Law.κ Law.w; field_simp
    rw [this]; conv_lhs => rw [hA]
    abel


end Flexibility
