import Flex.Statement
import Flex.Calc

/-!
# Audit: tests of the definitions (complete, no `sorry`, not used in the proof)

1. `einstein_const`: a constant metric has `G = 0`, for every signature. `minkowski_lorentzian`: Minkowski space
   is Lorentzian in the sense of `IsLorentzian`.
2. `einstein_frw`: for `g = -dt² + e^{h(t)} (dx² + dy² + dz²)`, scale factor `a = e^{h/2}`,
   `G^{00} = ¾ h'² = 3 (a'/a)²` and `G^{ii} = -e^{-h}(h'' + ¾ h'²)`, that is `-(2 a''/a + (a'/a)²) a⁻²`: the Friedmann equations.
3. `einstein_deSitter`: `h = 2Ht` gives `G^{ab} = -3H² g^{ab}`, a positive cosmological constant `Λ = 3H²`.
4. `strictSub_frw`: a strict subsolution for dust on a nonempty open set of `ℝ⁴` (a Friedmann universe with a small
   positive pressure). So the hypotheses of `TheoremA` are not contradictory.
5. `einstein_plane`, `strictSub_plane`: the same for a static metric `-e^{2A(z)} dt² + e^{2B(z)}(dx² + dy²) + dz²`
   with `G^{zz} = 2ab + b²`, `a = A'`, `b = B'`, for the hypotheses of `TheoremAStationary` (part 4).
-/

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility

/-! ## 1. Constant metrics -/

theorem einstein_const {m : ℕ} (P : Fin 4 → Pt m) (A : Mat4) (x : Pt m) : einstein P (fun _ => A) x = 0 := by
  have h1 : ∀ y a b c, christoffel P (fun _ => A) y a b c = 0 := fun y a b c => by simp [christoffel, pd_const]
  have h2 : ∀ b c, ricci P (fun _ => A) x b c = 0 := fun b c => by simp [ricci, h1, pd_const]
  ext a b
  simp [einstein, einsteinLow, scalarCurv, h2]

/-! ## 2. Flat Friedmann metrics -/

/-- `diag(-1, e^s, e^s, e^s)`. -/
def frwE (s : ℝ) : Mat4 := Matrix.diagonal ![-1, Real.exp s, Real.exp s, Real.exp s]

/-- `-dt² + e^{h(t)} (dx² + dy² + dz²)`. -/
def frw (h : ℝ → ℝ) (x : Pt 4) : Mat4 := frwE (h (x 0))

lemma frwE_inv (s : ℝ) : (frwE s)⁻¹ = Matrix.diagonal ![-1, Real.exp (-s), Real.exp (-s), Real.exp (-s)] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [frwE, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  fin_cases a <;> simp [← Real.exp_add]

lemma frwE_lorentzian (s : ℝ) : IsLorentzian (frwE s) := by
  have he := Real.exp_pos s
  refine ⟨Matrix.isSymm_diagonal _, Pi.single 0 1, ?_, fun v h1 h2 => ?_⟩
  · simp [ip_eq_sum, frwE, Fin.sum_univ_four]
  · have h0 : v 0 = 0 := by simpa [ip_eq_sum, frwE, Fin.sum_univ_four] using h1
    have h3 : ip (frwE s) v v = Real.exp s * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
      simp [ip_eq_sum, frwE, Fin.sum_univ_four, h0]; ring
    rw [h3]
    refine mul_pos he ?_
    by_contra h4
    refine h2 (funext fun a => ?_)
    have h5 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h6 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h7 : v 3 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    fin_cases a <;> assumption

/-- Minkowski space has the signature `(-,+,+,+)` of `IsLorentzian`. -/
theorem minkowski_lorentzian : IsLorentzian (Matrix.diagonal ![-1, 1, 1, 1] : Mat4) := by
  simpa [frwE] using frwE_lorentzian 0

/-- `∂_c` of a function of one coordinate `xⁱ`. -/
lemma pd_coord (i : Fin 4) {F : ℝ → ℝ} {F' : ℝ} {x : Pt 4} (hF : HasDerivAt F F' (x i)) (c : Fin 4) :
    pd std c (fun y => F (y i)) x = if c = i then F' else 0 := by
  have h1 : HasFDerivAt (fun y : Pt 4 => F (y i)) (F' • (ContinuousLinearMap.proj i : Pt 4 →L[ℝ] ℝ)) x :=
    hF.comp_hasFDerivAt x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt
  unfold pd
  rw [h1.fderiv]
  by_cases h : c = i
  · subst h; simp [std]
  · simp [std, h, Ne.symm h]

lemma pd_time {F : ℝ → ℝ} {F' : ℝ} {x : Pt 4} (hF : HasDerivAt F F' (x 0)) (c : Fin 4) :
    pd std c (fun y => F (y 0)) x = if c = 0 then F' else 0 := pd_coord 0 hF c

variable {h u v : ℝ → ℝ}

lemma pd_frw (h1 : ∀ t, HasDerivAt h (u t) t) (x : Pt 4) (c a b : Fin 4) :
    pd std c (fun y => frw h y a b) x = if c = 0 ∧ a = b ∧ a ≠ 0 then u (x 0) * Real.exp (h (x 0)) else 0 := by
  have h2 : HasDerivAt (fun t => Real.exp (h t)) (u (x 0) * Real.exp (h (x 0))) (x 0) := by
    simpa [mul_comm] using (h1 (x 0)).exp
  have h3 := pd_time h2 c
  by_cases hab : a = b
  · subst hab
    by_cases ha : a = 0
    · subst ha
      have : (fun y => frw h y 0 0) = fun _ => (-1:ℝ) := by funext y; simp [frw, frwE]
      rw [this, pd_const]; simp
    · have : (fun y => frw h y a a) = fun y => Real.exp (h (y 0)) := by
        funext y; fin_cases a <;> simp_all [frw, frwE]
      rw [this, h3]; simp [ha]
  · have : (fun y => frw h y a b) = fun _ => (0:ℝ) := by funext y; simp [frw, frwE, hab]
    rw [this, pd_const]; simp [hab]

/-- The Christoffel symbols: `Γ^0_{ii} = p`, `Γ^i_{0i} = Γ^i_{i0} = q`. -/
def chrF (p q : ℝ) (a b c : Fin 4) : ℝ :=
  if a = 0 then (if b = c ∧ b ≠ 0 then p else 0) else if (a = b ∧ c = 0) ∨ (a = c ∧ b = 0) then q else 0

lemma christoffel_frw (h1 : ∀ t, HasDerivAt h (u t) t) (x : Pt 4) (a b c : Fin 4) :
    christoffel std (frw h) x a b c = chrF (u (x 0) * Real.exp (h (x 0)) / 2) (u (x 0) / 2) a b c := by
  have he : Real.exp (-h (x 0)) * Real.exp (h (x 0)) = 1 := by rw [← Real.exp_add]; simp
  have hinv : (frw h x)⁻¹ = _ := frwE_inv (h (x 0))
  unfold christoffel
  simp only [pd_frw h1, hinv]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Fin.sum_univ_four, chrF] <;>
    first | ring1 | linear_combination (u (x 0) / 2) * he

lemma pd_chrF {p q p' q' : ℝ → ℝ} {x : Pt 4} (hp : HasDerivAt p (p' (x 0)) (x 0)) (hq : HasDerivAt q (q' (x 0)) (x 0))
    (e a b c : Fin 4) : pd std e (fun y => chrF (p (y 0)) (q (y 0)) a b c) x
      = if e = 0 then chrF (p' (x 0)) (q' (x 0)) a b c else 0 := by
  have h3 : HasDerivAt (fun t => chrF (p t) (q t) a b c) (chrF (p' (x 0)) (q' (x 0)) a b c) (x 0) := by
    unfold chrF
    split_ifs
    · exact hp
    · exact hasDerivAt_const _ _
    · exact hq
    · exact hasDerivAt_const _ _
  exact pd_time h3 e

/-- `R_{00} = -3 a''/a`, `R_{ii} = a a'' + 2 a'²`. -/
lemma ricci_frw (h1 : ∀ t, HasDerivAt h (u t) t) (h2 : ∀ t, HasDerivAt u (v t) t) (x : Pt 4) (b c : Fin 4) :
    ricci std (frw h) x b c = if b = c then (if b = 0 then -3 * (v (x 0) / 2 + u (x 0) ^ 2 / 4)
      else Real.exp (h (x 0)) * (v (x 0) / 2 + 3 / 4 * u (x 0) ^ 2)) else 0 := by
  have hp : HasDerivAt (fun t => u t * Real.exp (h t) / 2) ((v (x 0) + u (x 0) ^ 2) * Real.exp (h (x 0)) / 2) (x 0) := by
    have := ((h2 (x 0)).mul (h1 (x 0)).exp).div_const 2
    convert this using 1; ring
  have hq : HasDerivAt (fun t => u t / 2) (v (x 0) / 2) (x 0) := (h2 (x 0)).div_const 2
  have h3 : ∀ e a b c, pd std e (fun y => christoffel std (frw h) y a b c) x
      = if e = 0 then chrF ((v (x 0) + u (x 0) ^ 2) * Real.exp (h (x 0)) / 2) (v (x 0) / 2) a b c else 0 := by
    intro e a b c
    have : (fun y => christoffel std (frw h) y a b c)
        = fun y => chrF ((fun t => u t * Real.exp (h t) / 2) (y 0)) ((fun t => u t / 2) (y 0)) a b c :=
      funext fun y => christoffel_frw h1 y a b c
    rw [this]
    exact pd_chrF (p' := fun t => (v t + u t ^ 2) * Real.exp (h t) / 2) (q' := fun t => v t / 2) hp hq e a b c
  unfold ricci
  simp only [h3]
  simp only [christoffel_frw h1]
  fin_cases b <;> fin_cases c <;> simp [Fin.sum_univ_four, chrF] <;> ring1

/-- **The Friedmann equations.** -/
theorem einstein_frw (h1 : ∀ t, HasDerivAt h (u t) t) (h2 : ∀ t, HasDerivAt u (v t) t) (x : Pt 4) :
    einstein std (frw h) x = Matrix.diagonal ![3 / 4 * u (x 0) ^ 2,
      -Real.exp (-h (x 0)) * (v (x 0) + 3 / 4 * u (x 0) ^ 2), -Real.exp (-h (x 0)) * (v (x 0) + 3 / 4 * u (x 0) ^ 2),
      -Real.exp (-h (x 0)) * (v (x 0) + 3 / 4 * u (x 0) ^ 2)] := by
  have he : Real.exp (-h (x 0)) * Real.exp (h (x 0)) = 1 := by rw [← Real.exp_add]; simp
  have hinv : (frw h x)⁻¹ = _ := frwE_inv (h (x 0))
  have hR : scalarCurv std (frw h) x = 3 * (v (x 0) + u (x 0) ^ 2) := by
    unfold scalarCurv
    simp only [ricci_frw h1 h2, hinv]
    simp [Fin.sum_univ_four]
    linear_combination 3 * (v (x 0) / 2 + 3 / 4 * u (x 0) ^ 2) * he
  ext a b
  unfold einstein einsteinLow
  simp only [hR, ricci_frw h1 h2, hinv, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four, frw, frwE]
  · ring
  all_goals linear_combination (-(v (x 0) + 3 / 4 * u (x 0) ^ 2) * Real.exp (-h (x 0))) * he

/-- **De Sitter space** in flat slicing: `G^{ab} = -Λ g^{ab}`, `Λ = 3H²`. -/
theorem einstein_deSitter (H : ℝ) (x : Pt 4) :
    einstein std (frw fun t => 2 * H * t) x = -(3 * H ^ 2) • (frw (fun t => 2 * H * t) x)⁻¹ := by
  rw [einstein_frw (u := fun _ => 2 * H) (v := fun _ => 0) (fun t => by simpa using (hasDerivAt_id t).const_mul (2 * H))
    (fun t => hasDerivAt_const _ _) x]
  have hinv : (frw (fun t => 2 * H * t) x)⁻¹ = _ := frwE_inv (2 * H * x 0)
  rw [hinv]
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> ring

/-! ## 4. A strict subsolution for dust: the hypotheses can be satisfied

`h = 2t - (8/5) t²`, `u = h'`. In units of `1/8π`: energy density `E = ¾u²`, pressure `q = 16/5 - ¾u²`,
`n = -t = E - 3q`, current `N e_0` with `N = (5/2) e^{-3h/2}`, so that `√|g| N` is constant. At `x⁰ = 0`:
`E = 3`, `q = 1/5`, `n = 12/5 < N = 5/2` and `N² = 6.25 < n E = 7.2`. -/

def exH (t : ℝ) : ℝ := 2 * t - 8 / 5 * t ^ 2
def exU (t : ℝ) : ℝ := 2 - 16 / 5 * t
/-- `8π` times the pressure. -/
def exQ (t : ℝ) : ℝ := 16 / 5 - 3 / 4 * exU t ^ 2
/-- `8π` times the density `n` of the dust. -/
def exM (t : ℝ) : ℝ := 3 / 4 * exU t ^ 2 - 3 * exQ t
/-- `8π |J|`. -/
def exN (t : ℝ) : ℝ := 5 / 2 * Real.exp (-(3 / 2 * exH t))

/-- The open set on which the inequalities (2.3) hold. -/
def exΩ : Set (Pt 4) := {x | 0 < exQ (x 0) ∧ 0 < exM (x 0) ∧ exM (x 0) < exN (x 0) ∧
  exN (x 0) ^ 2 < exM (x 0) * (3 / 4 * exU (x 0) ^ 2)}

def exg : Pt 4 → Mat4 := frw exH
def exJ (x : Pt 4) : Vec4 := Pi.single 0 ((8 * Real.pi)⁻¹ * exN (x 0))

lemma exΩ_isOpen : IsOpen exΩ := by
  have c1 : Continuous fun x : Pt 4 => exU (x 0) := by unfold exU; fun_prop
  have c2 : Continuous fun x : Pt 4 => exQ (x 0) := by unfold exQ; fun_prop
  have c3 : Continuous fun x : Pt 4 => exM (x 0) := by unfold exM; fun_prop
  have c4 : Continuous fun x : Pt 4 => exN (x 0) := by unfold exN exH; fun_prop
  exact (isOpen_lt continuous_const c2).inter ((isOpen_lt continuous_const c3).inter
    ((isOpen_lt c3 c4).inter (isOpen_lt (c4.pow 2) (c3.mul (continuous_const.mul (c1.pow 2))))))

lemma exΩ_nonempty : (0 : Pt 4) ∈ exΩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [exQ, exM, exN, exU, exH]

lemma exH_deriv (t : ℝ) : HasDerivAt exH (exU t) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t - 8 / 5 * t ^ 2) (2 * 1 - 8 / 5 * ((2 : ℕ) * t ^ (2 - 1))) t :=
    ((hasDerivAt_id' t).const_mul 2).sub ((hasDerivAt_pow 2 t).const_mul (8 / 5))
  have h2 : (2 * 1 - 8 / 5 * ((2 : ℕ) * t ^ (2 - 1)) : ℝ) = exU t := by unfold exU; push_cast; ring
  rw [← h2]; exact h1

lemma exU_deriv (t : ℝ) : HasDerivAt exU (-(16 / 5)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 - 16 / 5 * t) (-(16 / 5 * 1)) t :=
    ((hasDerivAt_id' t).const_mul (16 / 5)).const_sub 2
  rw [mul_one] at h1; exact h1

lemma ex_energy (x : Pt 4) : energy std exg x = (8 * Real.pi)⁻¹ • Matrix.diagonal ![3 / 4 * exU (x 0) ^ 2,
    Real.exp (-exH (x 0)) * exQ (x 0), Real.exp (-exH (x 0)) * exQ (x 0), Real.exp (-exH (x 0)) * exQ (x 0)] := by
  rw [energy, exg, einstein_frw exH_deriv exU_deriv x]
  congr 2
  have : -Real.exp (-exH (x 0)) * (-(16 / 5) + 3 / 4 * exU (x 0) ^ 2) = Real.exp (-exH (x 0)) * exQ (x 0) := by
    unfold exQ; ring
  rw [this]

lemma ex_trace (x : Pt 4) : gtr (exg x) (energy std exg x) = -((8 * Real.pi)⁻¹ * exM (x 0)) := by
  have he : Real.exp (exH (x 0)) * Real.exp (-exH (x 0)) = 1 := by rw [← Real.exp_add]; simp
  rw [ex_energy]
  simp [gtr, Fin.sum_univ_four, exg, frw, frwE, exM]
  linear_combination 3 * ((Real.pi)⁻¹ * 8⁻¹) * exQ (x 0) * he

lemma ex_ip (x : Pt 4) : ip (exg x) (exJ x) (exJ x) = -((8 * Real.pi)⁻¹ * exN (x 0)) ^ 2 := by
  simp [ip_eq_sum, Fin.sum_univ_four, exg, frw, frwE, exJ]; ring

lemma ex_dens (x : Pt 4) (a : Fin 4) : dens exg exJ x a = if a = 0 then (8 * Real.pi)⁻¹ * (5 / 2) else 0 := by
  have hdet : (exg x).det = -Real.exp (3 * exH (x 0)) := by
    have : Real.exp (3 * exH (x 0)) = Real.exp (exH (x 0)) * Real.exp (exH (x 0)) * Real.exp (exH (x 0)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [this, exg, frw, frwE, Matrix.det_diagonal]
    simp [Fin.prod_univ_four]
  have hs : √|(exg x).det| = Real.exp (3 / 2 * exH (x 0)) := by
    rw [hdet, abs_neg, abs_of_pos (Real.exp_pos _)]
    have : Real.exp (3 * exH (x 0)) = Real.exp (3 / 2 * exH (x 0)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this, Real.sqrt_sq (Real.exp_pos _).le]
  have he : Real.exp (3 / 2 * exH (x 0)) * Real.exp (-(3 / 2 * exH (x 0))) = 1 := by rw [← Real.exp_add]; simp
  unfold dens
  rw [hs]
  by_cases ha : a = 0
  · subst ha
    simp only [exJ, Pi.single_eq_same, exN, ite_true]
    linear_combination (8 * Real.pi)⁻¹ * (5 / 2) * he
  · simp [exJ, ha]

/-- **The hypotheses of Theorem A can be satisfied:** a strict subsolution for dust on a nonempty open set. -/
theorem strictSub_frw : IsOpen exΩ ∧ exΩ.Nonempty ∧ StrictSub std Law.dust exΩ exg exJ := by
  refine ⟨exΩ_isOpen, ⟨0, exΩ_nonempty⟩, ?_, ?_, fun x _ => frwE_lorentzian _, fun x _ => ?_, fun x hx => ?_⟩
  · refine contDiffOn_mat.2 fun a b => ContDiff.contDiffOn ?_
    have h1 : ContDiff ℝ ∞ fun x : Pt 4 => Real.exp (exH (x 0)) := by unfold exH; fun_prop
    by_cases hab : a = b
    · subst hab
      fin_cases a
      · simpa [exg, frw, frwE] using contDiff_const
      all_goals simpa [exg, frw, frwE] using h1
    · simpa [exg, frw, frwE, hab] using contDiff_const
  · refine contDiffOn_vec.2 fun a => ContDiff.contDiffOn ?_
    by_cases ha : a = 0
    · subst ha
      simp only [exJ, Pi.single_eq_same, exN, exH]; fun_prop
    · simpa [exJ, ha] using contDiff_const
  · have h1 : ∀ a, (fun y => dens exg exJ y a) = fun _ => if a = 0 then (8 * Real.pi)⁻¹ * (5 / 2) else 0 :=
      fun a => funext fun y => ex_dens y a
    simp only [divDens, h1, pd_const, Finset.sum_const_zero]
  · obtain ⟨h1, h2, h3, h4⟩ := hx
    have hc : 0 < (8 * Real.pi)⁻¹ := by positivity
    set c := (8 * Real.pi)⁻¹ with hcdef
    have hN : 0 < exN (x 0) := h2.trans h3
    have hJ : ip (exg x) (exJ x) (exJ x) < 0 := by
      rw [ex_ip, neg_lt_zero]; positivity
    have ht := ex_trace x
    rw [← hcdef] at ht
    refine ⟨hJ, ?_, ?_, ?_⟩
    · rw [ht]; exact neg_lt_zero.2 (mul_pos hc h2)
    · have hA : Law.dust.A (exg x) (energy std exg x) (exJ x) = Matrix.diagonal
          ![c * (3 / 4 * exU (x 0) ^ 2 - exN (x 0) ^ 2 / exM (x 0)), c * (Real.exp (-exH (x 0)) * exQ (x 0)),
            c * (Real.exp (-exH (x 0)) * exQ (x 0)), c * (Real.exp (-exH (x 0)) * exQ (x 0))] := by
        rw [Law.A, ht, ex_energy, ← hcdef]
        have hk : Law.dust.κ (-(c * exM (x 0))) = (c * exM (x 0))⁻¹ := by
          have : c * exM (x 0) ≠ 0 := (mul_pos hc h2).ne'
          simp only [Law.κ, Law.w, Law.dust]
          field_simp
          ring
        have hp : Law.dust.p (-(c * exM (x 0))) = 0 := rfl
        rw [hk, hp]
        have h2' := h2.ne'
        have hc' := hc.ne'
        ext a b
        fin_cases a <;> fin_cases b <;> simp [exJ, ← hcdef]
        field_simp
      rw [hA]
      refine Matrix.PosDef.diagonal fun a => ?_
      have h5 : 0 < 3 / 4 * exU (x 0) ^ 2 - exN (x 0) ^ 2 / exM (x 0) := by
        rw [sub_pos, div_lt_iff₀ h2]; linarith
      have h6 := Real.exp_pos (-exH (x 0))
      fin_cases a <;> simp <;> positivity
    · have h7 : tlen (exg x) (exJ x) = c * exN (x 0) := by
        rw [tlen, ex_ip, neg_neg, ← hcdef, Real.sqrt_sq (mul_pos hc hN).le]
      rw [h7, ht]
      show - -(c * exM (x 0)) < _
      rw [neg_neg]
      exact mul_lt_mul_of_pos_left h3 hc

/-! ## 5. A static example -/

/-- `diag(-e^r, e^s, e^s, 1)`. -/
def plE (r s : ℝ) : Mat4 := Matrix.diagonal ![-Real.exp r, Real.exp s, Real.exp s, 1]

/-- `-e^{α(z)} dt² + e^{β(z)} (dx² + dy²) + dz²`, `z = x³`. -/
def pl (α β : ℝ → ℝ) (x : Pt 4) : Mat4 := plE (α (x 3)) (β (x 3))

lemma plE_inv (r s : ℝ) : (plE r s)⁻¹ = Matrix.diagonal ![-Real.exp (-r), Real.exp (-s), Real.exp (-s), 1] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [plE, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  fin_cases a <;> simp [← Real.exp_add]

lemma plE_lorentzian (r s : ℝ) : IsLorentzian (plE r s) := by
  have hr := Real.exp_pos r
  have hs := Real.exp_pos s
  refine ⟨Matrix.isSymm_diagonal _, Pi.single 0 1, ?_, fun v h1 h2 => ?_⟩
  · simp [ip_eq_sum, plE, Fin.sum_univ_four, hr]
  · have h0 : v 0 = 0 := by simpa [ip_eq_sum, plE, Fin.sum_univ_four] using h1
    have h3 : ip (plE r s) v v = Real.exp s * (v 1 ^ 2 + v 2 ^ 2) + v 3 ^ 2 := by
      simp [ip_eq_sum, plE, Fin.sum_univ_four, h0]; ring
    rw [h3]
    by_cases h4 : v 3 = 0
    · have h5 : 0 < v 1 ^ 2 + v 2 ^ 2 := by
        by_contra h6
        refine h2 (funext fun a => ?_)
        have h7 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
        have h8 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
        fin_cases a <;> assumption
      positivity
    · positivity

variable {α β a b a₁ b₁ : ℝ → ℝ}

lemma pd_pl (h1 : ∀ t, HasDerivAt α (2 * a t) t) (h2 : ∀ t, HasDerivAt β (2 * b t) t) (x : Pt 4) (c i j : Fin 4) :
    pd std c (fun y => pl α β y i j) x = if c = 3 ∧ i = j then
      ![-(2 * a (x 3) * Real.exp (α (x 3))), 2 * b (x 3) * Real.exp (β (x 3)), 2 * b (x 3) * Real.exp (β (x 3)), 0] i
      else 0 := by
  have e1 : HasDerivAt (fun t => -Real.exp (α t)) (-(2 * a (x 3) * Real.exp (α (x 3)))) (x 3) := by
    simpa [mul_comm, mul_left_comm] using ((h1 (x 3)).exp).fun_neg
  have e2 : HasDerivAt (fun t => Real.exp (β t)) (2 * b (x 3) * Real.exp (β (x 3))) (x 3) := by
    simpa [mul_comm, mul_left_comm] using (h2 (x 3)).exp
  by_cases hij : i = j
  · subst hij
    have h3 := pd_coord 3 e1 c
    have h4 := pd_coord 3 e2 c
    fin_cases i
    · have : (fun y => pl α β y 0 0) = fun y => -Real.exp (α (y 3)) := by funext y; simp [pl, plE]
      show pd std c (fun y => pl α β y 0 0) x = _
      rw [this, h3]; simp
    · have : (fun y => pl α β y 1 1) = fun y => Real.exp (β (y 3)) := by funext y; simp [pl, plE]
      show pd std c (fun y => pl α β y 1 1) x = _
      rw [this, h4]; simp
    · have : (fun y => pl α β y 2 2) = fun y => Real.exp (β (y 3)) := by funext y; simp [pl, plE]
      show pd std c (fun y => pl α β y 2 2) x = _
      rw [this, h4]; simp
    · have : (fun y => pl α β y 3 3) = fun _ => (1:ℝ) := by funext y; simp [pl, plE]
      show pd std c (fun y => pl α β y 3 3) x = _
      rw [this, pd_const]; simp
  · have : (fun y => pl α β y i j) = fun _ => (0:ℝ) := by funext y; simp [pl, plE, hij]
    rw [this, pd_const]; simp [hij]

/-- `Γ^3_{00} = A`, `Γ^3_{11} = Γ^3_{22} = B`, `Γ^0_{03} = p`, `Γ^1_{13} = Γ^2_{23} = q`. -/
def chrP (A B p q : ℝ) (i j k : Fin 4) : ℝ :=
  if i = 3 then (if j = k then (if j = 3 then 0 else if j = 0 then A else B) else 0)
  else if (i = j ∧ k = 3) ∨ (i = k ∧ j = 3) then (if i = 0 then p else q) else 0

lemma christoffel_pl (h1 : ∀ t, HasDerivAt α (2 * a t) t) (h2 : ∀ t, HasDerivAt β (2 * b t) t) (x : Pt 4)
    (i j k : Fin 4) : christoffel std (pl α β) x i j k
      = chrP (a (x 3) * Real.exp (α (x 3))) (-(b (x 3) * Real.exp (β (x 3)))) (a (x 3)) (b (x 3)) i j k := by
  have he : Real.exp (-α (x 3)) * Real.exp (α (x 3)) = 1 := by rw [← Real.exp_add]; simp
  have he' : Real.exp (-β (x 3)) * Real.exp (β (x 3)) = 1 := by rw [← Real.exp_add]; simp
  have hinv : (pl α β x)⁻¹ = _ := plE_inv (α (x 3)) (β (x 3))
  unfold christoffel
  simp only [pd_pl h1 h2, hinv]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_four, chrP] <;>
    first | ring1 | linear_combination (a (x 3)) * he | linear_combination (b (x 3)) * he'

lemma pd_chrP {A B p q A' B' p' q' : ℝ → ℝ} {x : Pt 4} (hA : HasDerivAt A (A' (x 3)) (x 3))
    (hB : HasDerivAt B (B' (x 3)) (x 3)) (hp : HasDerivAt p (p' (x 3)) (x 3)) (hq : HasDerivAt q (q' (x 3)) (x 3))
    (e i j k : Fin 4) : pd std e (fun y => chrP (A (y 3)) (B (y 3)) (p (y 3)) (q (y 3)) i j k) x
      = if e = 3 then chrP (A' (x 3)) (B' (x 3)) (p' (x 3)) (q' (x 3)) i j k else 0 := by
  have h3 : HasDerivAt (fun t => chrP (A t) (B t) (p t) (q t) i j k)
      (chrP (A' (x 3)) (B' (x 3)) (p' (x 3)) (q' (x 3)) i j k) (x 3) := by
    unfold chrP
    split_ifs <;> first | exact hA | exact hB | exact hp | exact hq | exact hasDerivAt_const _ _
  exact pd_coord 3 h3 e

lemma ricci_pl (h1 : ∀ t, HasDerivAt α (2 * a t) t) (h2 : ∀ t, HasDerivAt β (2 * b t) t)
    (h3 : ∀ t, HasDerivAt a (a₁ t) t) (h4 : ∀ t, HasDerivAt b (b₁ t) t) (x : Pt 4) (i j : Fin 4) :
    ricci std (pl α β) x i j = Matrix.diagonal
      ![Real.exp (α (x 3)) * (a₁ (x 3) + a (x 3) ^ 2 + 2 * a (x 3) * b (x 3)),
        -(Real.exp (β (x 3)) * (b₁ (x 3) + 2 * b (x 3) ^ 2 + a (x 3) * b (x 3))),
        -(Real.exp (β (x 3)) * (b₁ (x 3) + 2 * b (x 3) ^ 2 + a (x 3) * b (x 3))),
        -(2 * b₁ (x 3) + 2 * b (x 3) ^ 2 + a₁ (x 3) + a (x 3) ^ 2)] i j := by
  have hA : HasDerivAt (fun t => a t * Real.exp (α t)) ((a₁ (x 3) + 2 * a (x 3) ^ 2) * Real.exp (α (x 3))) (x 3) := by
    have := (h3 (x 3)).mul (h1 (x 3)).exp
    convert this using 1; ring
  have hB : HasDerivAt (fun t => -(b t * Real.exp (β t))) (-((b₁ (x 3) + 2 * b (x 3) ^ 2) * Real.exp (β (x 3)))) (x 3) := by
    have := ((h4 (x 3)).mul (h2 (x 3)).exp).neg
    convert this using 1; ring
  have h5 : ∀ e i j k, pd std e (fun y => christoffel std (pl α β) y i j k) x
      = if e = 3 then chrP ((a₁ (x 3) + 2 * a (x 3) ^ 2) * Real.exp (α (x 3)))
        (-((b₁ (x 3) + 2 * b (x 3) ^ 2) * Real.exp (β (x 3)))) (a₁ (x 3)) (b₁ (x 3)) i j k else 0 := by
    intro e i j k
    have : (fun y => christoffel std (pl α β) y i j k) = fun y => chrP ((fun t => a t * Real.exp (α t)) (y 3))
        ((fun t => -(b t * Real.exp (β t))) (y 3)) (a (y 3)) (b (y 3)) i j k :=
      funext fun y => christoffel_pl h1 h2 y i j k
    rw [this]
    exact pd_chrP (A' := fun t => (a₁ t + 2 * a t ^ 2) * Real.exp (α t))
      (B' := fun t => -((b₁ t + 2 * b t ^ 2) * Real.exp (β t))) hA hB (h3 (x 3)) (h4 (x 3)) e i j k
  unfold ricci
  simp only [h5]
  simp only [christoffel_pl h1 h2]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, chrP] <;> ring1

/-- The Einstein tensor of a static metric with plane symmetry. -/
theorem einstein_plane (h1 : ∀ t, HasDerivAt α (2 * a t) t) (h2 : ∀ t, HasDerivAt β (2 * b t) t)
    (h3 : ∀ t, HasDerivAt a (a₁ t) t) (h4 : ∀ t, HasDerivAt b (b₁ t) t) (x : Pt 4) :
    einstein std (pl α β) x = Matrix.diagonal ![Real.exp (-α (x 3)) * (-2 * b₁ (x 3) - 3 * b (x 3) ^ 2),
      Real.exp (-β (x 3)) * (a₁ (x 3) + a (x 3) ^ 2 + b₁ (x 3) + b (x 3) ^ 2 + a (x 3) * b (x 3)),
      Real.exp (-β (x 3)) * (a₁ (x 3) + a (x 3) ^ 2 + b₁ (x 3) + b (x 3) ^ 2 + a (x 3) * b (x 3)),
      2 * a (x 3) * b (x 3) + b (x 3) ^ 2] := by
  have he : Real.exp (-α (x 3)) * Real.exp (α (x 3)) = 1 := by rw [← Real.exp_add]; simp
  have he' : Real.exp (-β (x 3)) * Real.exp (β (x 3)) = 1 := by rw [← Real.exp_add]; simp
  have hinv : (pl α β x)⁻¹ = _ := plE_inv (α (x 3)) (β (x 3))
  have hR : scalarCurv std (pl α β) x = -(4 * b₁ (x 3) + 6 * b (x 3) ^ 2 + 2 * a₁ (x 3) + 2 * a (x 3) ^ 2
      + 4 * a (x 3) * b (x 3)) := by
    unfold scalarCurv
    simp only [ricci_pl h1 h2 h3 h4, hinv]
    simp [Fin.sum_univ_four]
    linear_combination -(a₁ (x 3) + a (x 3) ^ 2 + 2 * a (x 3) * b (x 3)) * he
      - 2 * (b₁ (x 3) + 2 * b (x 3) ^ 2 + a (x 3) * b (x 3)) * he'
  ext i j
  unfold einstein einsteinLow
  simp only [hR, ricci_pl h1 h2 h3 h4, hinv, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, pl, plE]
  · linear_combination ((-2 * b₁ (x 3) - 3 * b (x 3) ^ 2) * Real.exp (-α (x 3))) * he
  · linear_combination ((a₁ (x 3) + a (x 3) ^ 2 + b₁ (x 3) + b (x 3) ^ 2 + a (x 3) * b (x 3)) * Real.exp (-β (x 3))) * he'
  · linear_combination ((a₁ (x 3) + a (x 3) ^ 2 + b₁ (x 3) + b (x 3) ^ 2 + a (x 3) * b (x 3)) * Real.exp (-β (x 3))) * he'
  · ring

/-! The example: `a = 1 + 3z`, `b = 1 - 5z`, dust with `J = (3/8π) e_0`. In units of `1/8π`, at `z = 0`:
`E = 7`, `p_x = p_y = 1`, `p_z = 3`, `n = E - ∑ p_i = 2 < |J| = 3`, `|J|² = 9 < n E = 14`. -/

def sA (t : ℝ) : ℝ := 1 + 3 * t
def sB (t : ℝ) : ℝ := 1 - 5 * t
def sα (t : ℝ) : ℝ := 2 * t + 3 * t ^ 2
def sβ (t : ℝ) : ℝ := 2 * t - 5 * t ^ 2
/-- `8π` times the energy density and the pressures. -/
def sE (t : ℝ) : ℝ := 10 - 3 * sB t ^ 2
def sX (t : ℝ) : ℝ := -2 + sA t ^ 2 + sB t ^ 2 + sA t * sB t
def sZ (t : ℝ) : ℝ := 2 * sA t * sB t + sB t ^ 2
/-- `8π n`. -/
def sM (t : ℝ) : ℝ := sE t - 2 * sX t - sZ t

/-- The values of `z` for which (2.3) holds. -/
def sI : Set ℝ := {t | 0 < sX t ∧ 0 < sZ t ∧ 0 < sM t ∧ sM t ^ 2 < 9 * Real.exp (sα t) ∧ 9 * Real.exp (sα t) < sM t * sE t}

lemma sI_isOpen : IsOpen sI := by
  have c1 : Continuous sX := by unfold sX sA sB; fun_prop
  have c2 : Continuous sZ := by unfold sZ sA sB; fun_prop
  have c3 : Continuous sM := by unfold sM sE sX sZ sA sB; fun_prop
  have c4 : Continuous sE := by unfold sE sB; fun_prop
  have c5 : Continuous fun t => 9 * Real.exp (sα t) := by unfold sα; fun_prop
  exact (isOpen_lt continuous_const c1).inter ((isOpen_lt continuous_const c2).inter
    ((isOpen_lt continuous_const c3).inter ((isOpen_lt (c3.pow 2) c5).inter (isOpen_lt c5 (c3.mul c4)))))

lemma sI_zero : (0:ℝ) ∈ sI := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [sX, sZ, sM, sE, sA, sB, sα]

lemma lin_deriv (c d t : ℝ) : HasDerivAt (fun t : ℝ => c + d * t) d t := by
  simpa using ((hasDerivAt_id' t).const_mul d).const_add c

lemma sα_deriv (t : ℝ) : HasDerivAt sα (2 * sA t) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t + 3 * t ^ 2) (2 * 1 + 3 * ((2 : ℕ) * t ^ (2 - 1))) t :=
    ((hasDerivAt_id' t).const_mul 2).add ((hasDerivAt_pow 2 t).const_mul 3)
  have h2 : (2 * 1 + 3 * ((2 : ℕ) * t ^ (2 - 1)) : ℝ) = 2 * sA t := by unfold sA; push_cast; ring
  rw [← h2]; exact h1

lemma sβ_deriv (t : ℝ) : HasDerivAt sβ (2 * sB t) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t - 5 * t ^ 2) (2 * 1 - 5 * ((2 : ℕ) * t ^ (2 - 1))) t :=
    ((hasDerivAt_id' t).const_mul 2).sub ((hasDerivAt_pow 2 t).const_mul 5)
  have h2 : (2 * 1 - 5 * ((2 : ℕ) * t ^ (2 - 1)) : ℝ) = 2 * sB t := by unfold sB; push_cast; ring
  rw [← h2]; exact h1

lemma sA_deriv (t : ℝ) : HasDerivAt sA 3 t := lin_deriv 1 3 t
lemma sB_deriv (t : ℝ) : HasDerivAt sB (-5) t := by
  have h1 := lin_deriv 1 (-5) t
  have h2 : (fun t : ℝ => 1 + -5 * t) = sB := by funext t; unfold sB; ring
  rw [h2] at h1; exact h1

def sg (t : ℝ) : Mat4 := plE (sα t) (sβ t)
def sJ : Vec4 := Pi.single 0 ((8 * Real.pi)⁻¹ * 3)

lemma s_energy (x : Pt 4) : energy std (fun y => sg (y 3)) x = (8 * Real.pi)⁻¹ • Matrix.diagonal
    ![Real.exp (-sα (x 3)) * sE (x 3), Real.exp (-sβ (x 3)) * sX (x 3), Real.exp (-sβ (x 3)) * sX (x 3), sZ (x 3)] := by
  have h1 := einstein_plane (a₁ := fun _ => 3) (b₁ := fun _ => -5) sα_deriv sβ_deriv sA_deriv sB_deriv x
  have h2 : (fun y : Pt 4 => sg (y 3)) = pl sα sβ := rfl
  rw [energy, h2, h1]
  have e1 : -2 * -5 - 3 * sB (x 3) ^ 2 = sE (x 3) := by unfold sE; ring
  have e2 : 3 + sA (x 3) ^ 2 + -5 + sB (x 3) ^ 2 + sA (x 3) * sB (x 3) = sX (x 3) := by unfold sX; ring
  have e3 : 2 * sA (x 3) * sB (x 3) + sB (x 3) ^ 2 = sZ (x 3) := rfl
  rw [e1, e2, e3]

/-- **The hypotheses of the stationary part can be satisfied:** a static strict subsolution for dust, not constant. -/
theorem strictSub_plane : IsOpen sI ∧ sI.Nonempty ∧
    StrictSub std Law.dust {x | x 3 ∈ sI} (fun x => sg (x 3)) (fun _ => sJ) := by
  refine ⟨sI_isOpen, ⟨0, sI_zero⟩, ?_, contDiffOn_const, fun x _ => plE_lorentzian _ _, fun x _ => ?_, fun x hx => ?_⟩
  · refine contDiffOn_mat.2 fun i j => ContDiff.contDiffOn ?_
    have h1 : ContDiff ℝ ∞ fun x : Pt 4 => -Real.exp (sα (x 3)) := by unfold sα; fun_prop
    have h2 : ContDiff ℝ ∞ fun x : Pt 4 => Real.exp (sβ (x 3)) := by unfold sβ; fun_prop
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · simpa [sg, plE] using h1
      · simpa [sg, plE] using h2
      · simpa [sg, plE] using h2
      · simpa [sg, plE] using contDiff_const
    · simpa [sg, plE, hij] using contDiff_const
  · -- the density depends on `z` only and has a time component only
    have h1 : ∀ i : Fin 4, i ≠ 0 → (fun y : Pt 4 => dens (fun x => sg (x 3)) (fun _ => sJ) y i) = fun _ => 0 :=
      fun i hi => by funext y; simp [dens, sJ, hi]
    have h2 : pd std 0 (fun y : Pt 4 => dens (fun x => sg (x 3)) (fun _ => sJ) y 0) x = 0 := by
      have h3 : ContDiffOn ℝ ∞ (fun t : ℝ => √|(sg t).det| * sJ 0) Set.univ := by
        refine (contDiffOn_sqrtDet ?_ fun t _ => (plE_lorentzian _ _).isUnit_det.ne_zero).mul contDiffOn_const
        refine contDiffOn_mat.2 fun i j => ContDiff.contDiffOn ?_
        by_cases hij : i = j
        · subst hij
          fin_cases i
          · simpa [sg, plE] using (by unfold sα; fun_prop : ContDiff ℝ ∞ fun t : ℝ => -Real.exp (sα t))
          · simpa [sg, plE] using (by unfold sβ; fun_prop : ContDiff ℝ ∞ fun t : ℝ => Real.exp (sβ t))
          · simpa [sg, plE] using (by unfold sβ; fun_prop : ContDiff ℝ ∞ fun t : ℝ => Real.exp (sβ t))
          · simpa [sg, plE] using contDiff_const
        · simpa [sg, plE, hij] using contDiff_const
      have h4 := ((contDiffOn_univ.1 h3).differentiable (by simp) (x 3)).hasDerivAt
      exact (pd_coord 3 h4 0).trans (by simp)
    unfold divDens
    rw [Fin.sum_univ_four, h2, h1 1 (by decide), h1 2 (by decide), h1 3 (by decide)]
    simp [pd_const]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hx
    have hc : 0 < (8 * Real.pi)⁻¹ := by positivity
    have hE := s_energy x
    set c := (8 * Real.pi)⁻¹ with hcdef
    have he : Real.exp (-sα (x 3)) * Real.exp (sα (x 3)) = 1 := by rw [← Real.exp_add]; simp
    have he' : Real.exp (-sβ (x 3)) * Real.exp (sβ (x 3)) = 1 := by rw [← Real.exp_add]; simp
    have p1 := Real.exp_pos (sα (x 3))
    have p2 := Real.exp_pos (-sα (x 3))
    have p3 := Real.exp_pos (-sβ (x 3))
    have ht : gtr (sg (x 3)) (energy std (fun y => sg (y 3)) x) = -(c * sM (x 3)) := by
      rw [hE]
      simp [gtr, Fin.sum_univ_four, sg, plE]
      unfold sM
      linear_combination -c * sE (x 3) * he + 2 * c * sX (x 3) * he'
    have hip : ip (sg (x 3)) sJ sJ = -(c ^ 2 * (9 * Real.exp (sα (x 3)))) := by
      simp [ip_eq_sum, Fin.sum_univ_four, sg, plE, sJ, ← hcdef]; ring
    have hJ : ip (sg (x 3)) sJ sJ < 0 := by rw [hip, neg_lt_zero]; positivity
    refine ⟨hJ, ?_, ?_, ?_⟩
    · show gtr (sg (x 3)) (energy std (fun y => sg (y 3)) x) ∈ _
      rw [ht]; exact neg_lt_zero.2 (mul_pos hc h3)
    · have hA : Law.dust.A (sg (x 3)) (energy std (fun y => sg (y 3)) x) sJ = Matrix.diagonal
          ![c * (Real.exp (-sα (x 3)) * sE (x 3) - 9 / sM (x 3)), c * (Real.exp (-sβ (x 3)) * sX (x 3)),
            c * (Real.exp (-sβ (x 3)) * sX (x 3)), c * sZ (x 3)] := by
        have hk : Law.dust.κ (-(c * sM (x 3))) = (c * sM (x 3))⁻¹ := by
          have : c * sM (x 3) ≠ 0 := (mul_pos hc h3).ne'
          simp only [Law.κ, Law.w, Law.dust]
          field_simp
          ring
        have hp : Law.dust.p (-(c * sM (x 3))) = 0 := rfl
        rw [Law.A, ht, hE, hk, hp]
        have h3' := h3.ne'
        have hc' := hc.ne'
        ext i j
        fin_cases i <;> fin_cases j <;> simp [sJ, ← hcdef]
        field_simp
        try ring
      show (Law.dust.A (sg (x 3)) (energy std (fun y => sg (y 3)) x) sJ).PosDef
      rw [hA]
      refine Matrix.PosDef.diagonal fun i => ?_
      have h6 : 0 < Real.exp (-sα (x 3)) * sE (x 3) - 9 / sM (x 3) := by
        rw [sub_pos, div_lt_iff₀ h3]
        calc (9:ℝ) = Real.exp (-sα (x 3)) * (9 * Real.exp (sα (x 3))) := by linear_combination -9 * he
          _ < Real.exp (-sα (x 3)) * (sM (x 3) * sE (x 3)) := mul_lt_mul_of_pos_left h5 p2
          _ = _ := by ring
      fin_cases i <;> simp <;> positivity
    · show Law.dust.n (gtr (sg (x 3)) (energy std (fun y => sg (y 3)) x)) < tlen (sg (x 3)) sJ
      rw [ht, tlen, hip, neg_neg]
      show - -(c * sM (x 3)) < _
      rw [neg_neg]
      refine Real.lt_sqrt_of_sq_lt ?_
      rw [mul_pow]
      exact mul_lt_mul_of_pos_left h4 (by positivity)

end Flexibility
