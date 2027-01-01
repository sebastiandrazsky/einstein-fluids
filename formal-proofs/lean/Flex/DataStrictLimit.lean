import Flex.DataStatement

/-!
# Package 2 (Strict), part 1: the limit is a strict subsolution for dust

`limitStatement : LimitStatement`. The energy tensor of the limit is computed from the explicit derivatives of the entries
of `limf`; the inequalities are inequalities between polynomials in `u = z²` on `[0, 1]`, after bounds for the exponential.
-/

open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Data
namespace Strict

/-! ## 1. Derivatives of the entries of `limf` -/

lemma hasDeriv_limE (z : ℝ) : HasDerivAt limE (3 / 64 * z * limE z) z := by
  have h : HasDerivAt (fun y : ℝ => 3 / 128 * (1 + y ^ 2)) (3 / 64 * z) z := by
    refine (((hasDerivAt_pow 2 z).const_add 1).const_mul (3 / 128 : ℝ)).congr_deriv ?_
    norm_num; ring
  exact h.exp.congr_deriv (by simp only [limE]; ring)

/-- The derivative of a polynomial of degree 9. -/
lemma pl10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 z : ℝ) :
    HasDerivAt (fun y : ℝ => c0 + c1 * y + c2 * y ^ 2 + c3 * y ^ 3 + c4 * y ^ 4 + c5 * y ^ 5 + c6 * y ^ 6 + c7 * y ^ 7
        + c8 * y ^ 8 + c9 * y ^ 9)
      (c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3 + 5 * c5 * z ^ 4 + 6 * c6 * z ^ 5 + 7 * c7 * z ^ 6 + 8 * c8 * z ^ 7
        + 9 * c9 * z ^ 8) z := by
  have h := ((((((((((hasDerivAt_id' z).const_mul c1).const_add c0).add
    ((hasDerivAt_pow 2 z).const_mul c2)).add
    ((hasDerivAt_pow 3 z).const_mul c3)).add
    ((hasDerivAt_pow 4 z).const_mul c4)).add
    ((hasDerivAt_pow 5 z).const_mul c5)).add
    ((hasDerivAt_pow 6 z).const_mul c6)).add
    ((hasDerivAt_pow 7 z).const_mul c7)).add
    ((hasDerivAt_pow 8 z).const_mul c8)).add
    ((hasDerivAt_pow 9 z).const_mul c9)
  refine h.congr_deriv ?_
  norm_num; ring

lemma dE (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 z : ℝ) :
    HasDerivAt (fun y : ℝ => limE y * (a0 + a1 * y + a2 * y ^ 2 + a3 * y ^ 3 + a4 * y ^ 4 + a5 * y ^ 5 + a6 * y ^ 6 + a7 * y ^ 7
        + a8 * y ^ 8 + a9 * y ^ 9) + (b0 + b1 * y + b2 * y ^ 2 + b3 * y ^ 3 + b4 * y ^ 4 + b5 * y ^ 5 + b6 * y ^ 6 + b7 * y ^ 7
        + b8 * y ^ 8 + b9 * y ^ 9))
      (3 / 64 * z * limE z * (a0 + a1 * z + a2 * z ^ 2 + a3 * z ^ 3 + a4 * z ^ 4 + a5 * z ^ 5 + a6 * z ^ 6 + a7 * z ^ 7
        + a8 * z ^ 8 + a9 * z ^ 9) + limE z * (a1 + 2 * a2 * z + 3 * a3 * z ^ 2 + 4 * a4 * z ^ 3 + 5 * a5 * z ^ 4
        + 6 * a6 * z ^ 5 + 7 * a7 * z ^ 6 + 8 * a8 * z ^ 7 + 9 * a9 * z ^ 8)
        + (b1 + 2 * b2 * z + 3 * b3 * z ^ 2 + 4 * b4 * z ^ 3 + 5 * b5 * z ^ 4 + 6 * b6 * z ^ 5 + 7 * b7 * z ^ 6
        + 8 * b8 * z ^ 7 + 9 * b9 * z ^ 8)) z :=
  ((hasDeriv_limE z).mul (pl10 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 z)).add (pl10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 z)

/-! The entries of `limf` (`L·0`), their first (`L·1`) and second (`L·2`) derivatives. -/

def LA0 (z : ℝ) : ℝ := limE z * ((-9681 / 409600) + (-4881 / 204800) * z ^ 2 + (-81 / 409600) * z ^ 4)
  + ((-9 / 500) + 21 / 500 * z ^ 2 + (-3 / 100) * z ^ 4 + 3 / 500 * z ^ 6)

def LA1 (z : ℝ) : ℝ := limE z * ((-1278579 / 26214400) * z + (-25011 / 13107200) * z ^ 3 + (-243 / 26214400) * z ^ 5)
  + (21 / 250 * z + (-3 / 25) * z ^ 3 + 9 / 250 * z ^ 5)

def LA2 (z : ℝ) : ℝ := limE z * ((-1278579 / 26214400) + (-13439961 / 1677721600) * z ^ 2 + (-113913 / 838860800) * z ^ 4 + (-729 / 1677721600) * z ^ 6)
  + (21 / 250 + (-9 / 25) * z ^ 2 + 9 / 50 * z ^ 4)

lemma hasDeriv_LA0 (z : ℝ) : HasDerivAt LA0 (LA1 z) z := by
  refine ((dE (-9681 / 409600) (0) (-4881 / 204800) (0) (-81 / 409600) (0) (0) (0) (0) (0)
    (-9 / 500) (0) (21 / 500) (0) (-3 / 100) (0) (3 / 500) (0) (0) (0) z).congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [LA0]; ring
  · simp only [LA1]; ring

lemma hasDeriv_LA1 (z : ℝ) : HasDerivAt LA1 (LA2 z) z := by
  refine ((dE (0) (-1278579 / 26214400) (0) (-25011 / 13107200) (0) (-243 / 26214400) (0) (0) (0) (0)
    (0) (21 / 250) (0) (-3 / 25) (0) (9 / 250) (0) (0) (0) (0) z).congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [LA1]; ring
  · simp only [LA2]; ring

def LB0 (z : ℝ) : ℝ := limE z * ((-29043 / 655360) * z + (-3921 / 131072) * z ^ 3 + 9519 / 655360 * z ^ 5 + 81 / 655360 * z ^ 7)
  + (0)

def LB1 (z : ℝ) : ℝ := limE z * ((-29043 / 655360) + (-3851289 / 41943040) * z ^ 2 + 597453 / 8388608 * z ^ 4 + 12969 / 8388608 * z ^ 6 + 243 / 41943040 * z ^ 8)
  + (0)

def LB2 (z : ℝ) : ℝ := limE z * ((-7789707 / 41943040) * z + 753185973 / 2684354560 * z ^ 3 + 6772455 / 536870912 * z ^ 5 + 318951 / 2684354560 * z ^ 7 + 729 / 2684354560 * z ^ 9)
  + (0)

lemma hasDeriv_LB0 (z : ℝ) : HasDerivAt LB0 (LB1 z) z := by
  refine ((dE (0) (-29043 / 655360) (0) (-3921 / 131072) (0) (9519 / 655360) (0) (81 / 655360) (0) (0)
    (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) z).congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [LB0]; ring
  · simp only [LB1]; ring

lemma hasDeriv_LB1 (z : ℝ) : HasDerivAt LB1 (LB2 z) z := by
  refine ((dE (-29043 / 655360) (0) (-3851289 / 41943040) (0) (597453 / 8388608) (0) (12969 / 8388608) (0) (243 / 41943040) (0)
    (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) z).congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [LB1]; ring
  · simp only [LB2]; ring

def LC0 (z : ℝ) : ℝ := limE z * ((-9681 / 262144) + (-4881 / 131072) * z ^ 2 + (-81 / 262144) * z ^ 4)
  + ((-125) + 250 * z ^ 2 + (-125) * z ^ 4)

def LC1 (z : ℝ) : ℝ := limE z * ((-1278579 / 16777216) * z + (-25011 / 8388608) * z ^ 3 + (-243 / 16777216) * z ^ 5)
  + (500 * z + (-500) * z ^ 3)

def LC2 (z : ℝ) : ℝ := limE z * ((-1278579 / 16777216) + (-13439961 / 1073741824) * z ^ 2 + (-113913 / 536870912) * z ^ 4 + (-729 / 1073741824) * z ^ 6)
  + (500 + (-1500) * z ^ 2)

lemma hasDeriv_LC0 (z : ℝ) : HasDerivAt LC0 (LC1 z) z := by
  refine ((dE (-9681 / 262144) (0) (-4881 / 131072) (0) (-81 / 262144) (0) (0) (0) (0) (0)
    (-125) (0) (250) (0) (-125) (0) (0) (0) (0) (0) z).congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [LC0]; ring
  · simp only [LC1]; ring

lemma hasDeriv_LC1 (z : ℝ) : HasDerivAt LC1 (LC2 z) z := by
  refine ((dE (0) (-1278579 / 16777216) (0) (-25011 / 8388608) (0) (-243 / 16777216) (0) (0) (0) (0)
    (0) (500) (0) (-500) (0) (0) (0) (0) (0) (0) z).congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [LC1]; ring
  · simp only [LC2]; ring

def LD0 (z : ℝ) : ℝ := limE z * ((-2))
  + (0)

def LD1 (z : ℝ) : ℝ := limE z * ((-3 / 32) * z)
  + (0)

def LD2 (z : ℝ) : ℝ := limE z * ((-3 / 32) + (-9 / 2048) * z ^ 2)
  + (0)

lemma hasDeriv_LD0 (z : ℝ) : HasDerivAt LD0 (LD1 z) z := by
  refine ((dE (-2) (0) (0) (0) (0) (0) (0) (0) (0) (0)
    (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) z).congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [LD0]; ring
  · simp only [LD1]; ring

lemma hasDeriv_LD1 (z : ℝ) : HasDerivAt LD1 (LD2 z) z := by
  refine ((dE (0) (-3 / 32) (0) (0) (0) (0) (0) (0) (0) (0)
    (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) z).congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [LD1]; ring
  · simp only [LD2]; ring

/-! ## 2. The linearized Einstein tensor at Minkowski space -/

/-- The symmetric matrices that occur. -/
def bm (A B C D : ℝ) : Mat4 := !![A, B, 0, 0; B, C, 0, 0; 0, 0, D, 0; 0, 0, 0, D]

/-- Second derivatives `∂₀∂₀ = u`, `∂₀∂₁ = v`, `∂₁∂₁ = w`, all others zero. -/
def js (u v w : Mat4) : Jet2 := fun c d a b =>
  if c = 0 ∧ d = 0 then u a b else if (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0) then v a b else if c = 1 ∧ d = 1 then w a b else 0

def eta : Fin 4 → ℝ := ![-1, 1, 1, 1]

lemma mink_inv : mink⁻¹ = mink := by
  refine Matrix.inv_eq_right_inv ?_
  rw [mink, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; fin_cases i <;> simp

lemma mink_lorentzian : IsLorentzian mink := minkowski_lorentzian

lemma mink_apply (a b : Fin 4) : mink a b = if a = b then eta a else 0 := Matrix.diagonal_apply ..

lemma jetDChr_mink (s : Jet2) (e a b c : Fin 4) :
    jetDChr mink 0 s e a b c = 1 / 2 * (eta a * (s e b a c + s e c a b - s e a b c)) := by
  simp only [jetDChr, mink_inv, mink_apply, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, neg_zero, zero_add]
  simp

lemma jetRic_mink (s : Jet2) (b c : Fin 4) :
    jetRic mink 0 s b c = 1 / 2 * ∑ a, eta a * (s a b a c + s a c a b - s a a b c)
      - 1 / 2 * ∑ a, eta a * (s c b a a + s c a a b - s c a b a) := by
  have h : ∀ a b c, jetChr mink 0 a b c = 0 := fun a b c => by simp [jetChr]
  simp only [jetRic, jetDChr_mink, h, Finset.mul_sum]
  simp

lemma einOfRic_mink (R : Fin 4 → Fin 4 → ℝ) (a b : Fin 4) :
    einOfRic mink R a b = (8 * Real.pi)⁻¹ * (eta a * eta b * (R a b - 1 / 2 * (∑ i, eta i * R i i) * mink a b)) := by
  simp only [einOfRic, mink_inv, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  congr 1
  have h : ∑ i, ∑ j, mink i j * R i j = ∑ i, eta i * R i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mink_apply]
  rw [h]
  simp only [mink_apply]
  simp

/-- The energy tensor of `η` plus a plane perturbation, to first order. -/
lemma jetT_js (A0 B0 C0 D0 A1 B1 C1 D1 A2 B2 C2 D2 : ℝ) :
    jetT mink 0 (js (bm A0 B0 C0 D0) (bm A1 B1 C1 D1) (bm A2 B2 C2 D2)) = (8 * Real.pi)⁻¹ •
      bm (-D2) D1 (-D0) (-A2 / 2 + B1 - C0 / 2 - D0 / 2 + D2 / 2) := by
  ext a b
  rw [jetT, einOfRic_mink, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [jetRic_mink, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> simp [js, bm, eta, mink_apply] <;> ring

/-! ## 3. The energy tensor of the limit -/

lemma limf_eq (z : ℝ) : limf z = bm (LA0 z) (LB0 z) (LC0 z) (LD0 z) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [limf, bm, LA0, LB0, LC0, LD0, limk] <;> ring

lemma hasDeriv_limf (z : ℝ) (a b : Fin 4) :
    HasDerivAt (fun y => limf y a b) (bm (LA1 z) (LB1 z) (LC1 z) (LD1 z) a b) z := by
  simp only [limf_eq]
  fin_cases a <;> fin_cases b <;>
    first
    | exact hasDeriv_LA0 z
    | exact hasDeriv_LB0 z
    | exact hasDeriv_LC0 z
    | exact hasDeriv_LD0 z
    | exact hasDerivAt_const z 0

lemma hasDeriv_limf1 (z : ℝ) (a b : Fin 4) :
    HasDerivAt (fun y => bm (LA1 y) (LB1 y) (LC1 y) (LD1 y) a b) (bm (LA2 z) (LB2 z) (LC2 z) (LD2 z) a b) z := by
  fin_cases a <;> fin_cases b <;>
    first
    | exact hasDeriv_LA1 z
    | exact hasDeriv_LB1 z
    | exact hasDeriv_LC1 z
    | exact hasDeriv_LD1 z
    | exact hasDerivAt_const z 0

lemma bm_smul (c A B C D : ℝ) (a b : Fin 4) : c * bm A B C D a b = bm (c * A) (c * B) (c * C) (c * D) a b := by
  fin_cases a <;> fin_cases b <;> simp [bm]

lemma limQ_eq (z : ℝ) : limQ z = js (bm (9 / 16 * LA0 z) (9 / 16 * LB0 z) (9 / 16 * LC0 z) (9 / 16 * LD0 z))
    (bm (15 * LA1 z) (15 * LB1 z) (15 * LC1 z) (15 * LD1 z))
    (bm (400 * LA2 z) (400 * LB2 z) (400 * LC2 z) (400 * LD2 z)) := by
  funext c d a b
  have h1 : ∀ y, deriv (fun y => limf y a b) y = bm (LA1 y) (LB1 y) (LC1 y) (LD1 y) a b := fun y => (hasDeriv_limf y a b).deriv
  have h2 : deriv (fun y => limf y a b) = fun y => bm (LA1 y) (LB1 y) (LC1 y) (LD1 y) a b := funext h1
  simp only [limQ, js, h2, (hasDeriv_limf1 z a b).deriv, ← bm_smul, ← limf_eq]

/-- The energy tensor of the limit. -/
theorem jetT_limQ (z : ℝ) : jetT mink 0 (limQ z) = limT z := by
  rw [limQ_eq, jetT_js]
  have h : (8 * Real.pi)⁻¹ = 5 / Real.pi * (1 / 40) := by
    have := Real.pi_ne_zero; field_simp; norm_num
  rw [h, mul_smul, limT]
  congr 1
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul, bm_smul]
  fin_cases a <;> fin_cases b <;>
    simp [bm, limP, LA2, LB1, LC0, LD0, LD1, LD2] <;> ring

/-! ## 4. The inequalities -/

lemma bm_posDef {A B C D : ℝ} (hA : 0 < A) (hB : 0 < A * C - B ^ 2) (hD : 0 < D) : (bm A B C D).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext a b; fin_cases a <;> fin_cases b <;> simp [bm], fun x hx => ?_⟩
  have h1 : star x ⬝ᵥ bm A B C D *ᵥ x = A * x 0 ^ 2 + 2 * B * x 0 * x 1 + C * x 1 ^ 2 + D * (x 2 ^ 2 + x 3 ^ 2) := by
    simp [bm, dotProduct, mulVec, Fin.sum_univ_four]; ring
  rw [h1]
  have h2 : A * (A * x 0 ^ 2 + 2 * B * x 0 * x 1 + C * x 1 ^ 2 + D * (x 2 ^ 2 + x 3 ^ 2))
      = (A * x 0 + B * x 1) ^ 2 + (A * C - B ^ 2) * x 1 ^ 2 + A * D * (x 2 ^ 2 + x 3 ^ 2) := by ring
  refine pos_of_mul_pos_right (a := A) ?_ hA.le
  rw [h2]
  by_contra hcon
  have k1 := sq_nonneg (A * x 0 + B * x 1)
  have k2 := mul_nonneg hB.le (sq_nonneg (x 1))
  have k3 := mul_nonneg (mul_pos hA hD).le (add_nonneg (sq_nonneg (x 2)) (sq_nonneg (x 3)))
  have e1 : x 1 = 0 := by
    have : (A * C - B ^ 2) * x 1 ^ 2 = 0 := by linarith
    simpa [hB.ne'] using this
  have e23 : x 2 ^ 2 + x 3 ^ 2 = 0 := by
    have : A * D * (x 2 ^ 2 + x 3 ^ 2) = 0 := by linarith
    simpa [(mul_pos hA hD).ne'] using this
  have e2 : x 2 = 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  have e3 : x 3 = 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  have e0 : x 0 = 0 := by
    have : (A * x 0 + B * x 1) ^ 2 = 0 := by linarith
    simpa [e1, hA.ne'] using this
  exact hx (funext fun a => by fin_cases a <;> assumption)

/-- Bounds for the exponential. -/
lemma limE_bounds {z : ℝ} (hz : z ∈ Set.Icc (-1:ℝ) 1) :
    1 + 3 / 128 * (1 + z ^ 2) + (3 / 128 * (1 + z ^ 2)) ^ 2 / 2 ≤ limE z ∧
    limE z ≤ 1 + 3 / 128 * (1 + z ^ 2) + (3 / 128 * (1 + z ^ 2)) ^ 2 / 2 + 1 / 40000 := by
  have hu : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  have hu0 := sq_nonneg z
  set y := 3 / 128 * (1 + z ^ 2) with hy
  have h0 : 0 ≤ y := by positivity
  have h1 : y ≤ 3 / 64 := by rw [hy]; linarith
  refine ⟨Real.quadratic_le_exp_of_nonneg h0, ?_⟩
  have h2 := Real.exp_bound' h0 (by linarith) (n := 3) (by norm_num)
  have h3 : y ^ 3 ≤ (3 / 64) ^ 3 := pow_le_pow_left₀ h0 h1 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
  norm_num at h2 h3
  show Real.exp y ≤ _
  linarith

lemma exp_bounds : 1098 / 1000 ≤ Real.exp (3 / 32) ∧ Real.exp (3 / 32) ≤ 1099 / 1000 := by
  constructor
  · have := Real.quadratic_le_exp_of_nonneg (x := 3 / 32) (by norm_num)
    norm_num at this ⊢; linarith
  · have h2 := Real.exp_bound' (x := 3 / 32) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
    norm_num at h2 ⊢; linarith

/-- The number density of the limit in units `5/π`. -/
def limN (z : ℝ) : ℝ := limE z * (15 / 16 + 45 / 1024 * z ^ 2) - 9 / 320 * limE z - 2 * limP z

lemma lim_bounds {z : ℝ} (hz : z ∈ Set.Icc (-1:ℝ) 1) :
    1 / 5 ≤ limP z ∧ 47 / 100 ≤ limN z ∧ limN z ≤ 51 / 100 := by
  obtain ⟨h1, h2⟩ := limE_bounds hz
  have hu : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  have hu0 := sq_nonneg z
  set e := limE z with he
  have a4 : z ^ 4 = (z ^ 2) ^ 2 := by ring
  have a6 : z ^ 6 = (z ^ 2) ^ 3 := by ring
  have a8 : z ^ 8 = (z ^ 2) ^ 4 := by ring
  simp only [limN, limP, ← he, a4, a6, a8]
  generalize z ^ 2 = u at *
  have p2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 := ⟨by positivity, pow_le_one₀ hu0 hu⟩
  have p3 : 0 ≤ u ^ 3 ∧ u ^ 3 ≤ 1 := ⟨by positivity, pow_le_one₀ hu0 hu⟩
  have p4 : 0 ≤ u ^ 4 ∧ u ^ 4 ≤ 1 := ⟨by positivity, pow_le_one₀ hu0 hu⟩
  have p5 : 0 ≤ u ^ 5 ∧ u ^ 5 ≤ 1 := ⟨by positivity, pow_le_one₀ hu0 hu⟩
  have p6 : 0 ≤ u ^ 6 ∧ u ^ 6 ≤ 1 := ⟨by positivity, pow_le_one₀ hu0 hu⟩
  have q2 : u ^ 2 ≤ u := pow_le_of_le_one hu0 hu (by norm_num)
  have q3 : u ^ 3 ≤ u := pow_le_of_le_one hu0 hu (by norm_num)
  have q4 : u ^ 4 ≤ u := pow_le_of_le_one hu0 hu (by norm_num)
  have q5 : u ^ 5 ≤ u := pow_le_of_le_one hu0 hu (by norm_num)
  have q6 : u ^ 6 ≤ u := pow_le_of_le_one hu0 hu (by norm_num)
  have hA : 0 ≤ -(729 / 335544320 * u ^ 4 + 3051 / 5242880 * u ^ 3 + 919035 / 33554432 * u ^ 2 - 84357 / 5242880 * u
      - 76227879 / 335544320) := by linarith [p2.2, p3.2, p4.2]
  have hC : 0 ≤ (15 / 16 + 45 / 1024 * u) - 9 / 320 - 2 * (729 / 335544320 * u ^ 4 + 3051 / 5242880 * u ^ 3
      + 919035 / 33554432 * u ^ 2 - 84357 / 5242880 * u - 76227879 / 335544320) := by linarith
  have k1 := mul_le_mul_of_nonneg_right h2 hA
  have k2 := mul_le_mul_of_nonneg_right h1 hC
  have k3 := mul_le_mul_of_nonneg_right h2 hC
  ring_nf at k1 k2 k3 ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith [p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, p6.1, p6.2, q2, q3, q4, q5, q6]

/-- **Package 2a.** The limit is a strict subsolution for dust, on the whole closed interval. -/
theorem limitStatement : LimitStatement := by
  intro z hz
  refine ⟨jetT_limQ z, ?_⟩
  obtain ⟨hP, hN1, hN2⟩ := lim_bounds hz
  obtain ⟨hE1, -⟩ := limE_bounds hz
  obtain ⟨hq1, hq2⟩ := exp_bounds
  have hu : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  have hu0 := sq_nonneg z
  have hE : 102 / 100 ≤ limE z := by nlinarith
  have hpi := Real.pi_pos
  set c : ℝ := 5 / Real.pi with hc
  have hc0 : 0 < c := by positivity
  set F := Real.exp (3 / 64) with hF
  have hF2 : F ^ 2 = Real.exp (3 / 32) := by rw [hF, ← Real.exp_nat_mul]; norm_num
  have hj : limj z = c • ![9 / 16 * F, -(27 / 1280) * z * F, 0, 0] := by
    ext a; fin_cases a <;> simp [limj, hc] <;> field_simp <;> ring
  have hT : limT z = c • bm (limE z * (15 / 16 + 45 / 1024 * z ^ 2)) (-(9 / 256) * limE z * z) (9 / 320 * limE z) (limP z) := rfl
  have htr : gtr mink (limT z) = -(c * limN z) := by
    rw [hT, gtr_smul]
    simp [gtr, mink_apply, eta, bm, Fin.sum_univ_four, limN]; ring
  have hcN : 0 < c * limN z := by have : 0 < limN z := by linarith
                                  positivity
  have hip : ip mink (limj z) (limj z) = -(c ^ 2 * (F ^ 2 * ((9 / 16) ^ 2 - (27 / 1280) ^ 2 * z ^ 2))) := by
    rw [hj, ip_smul_left, ip_smul_right, ip_eq_sum]
    simp [mink_apply, eta, Fin.sum_univ_four]; ring
  have hlen : (c * limN z) ^ 2 < c ^ 2 * (F ^ 2 * ((9 / 16) ^ 2 - (27 / 1280) ^ 2 * z ^ 2)) := by
    rw [mul_pow, hF2]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have : limN z ^ 2 ≤ (51 / 100) ^ 2 := pow_le_pow_left₀ (by linarith) hN2 2
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hip]; have := sq_nonneg (c * limN z); linarith
  · show gtr mink (limT z) < 0
    rw [htr]; linarith
  · have hA : Law.dust.A mink (limT z) (limj z) = c • bm
        (limE z * (15 / 16 + 45 / 1024 * z ^ 2) - (9 / 16 * F) ^ 2 / limN z)
        (-(9 / 256) * limE z * z - (9 / 16 * F) * (-(27 / 1280) * z * F) / limN z)
        (9 / 320 * limE z - (-(27 / 1280) * z * F) ^ 2 / limN z) (limP z) := by
      have h1 : Law.dust.κ (gtr mink (limT z)) = (c * limN z)⁻¹ := by
        rw [htr]; simp only [Law.κ, Law.w, Law.dust]; field_simp; ring
      have h2 : Law.dust.p (gtr mink (limT z)) = 0 := rfl
      have hN0 : limN z ≠ 0 := by intro h; rw [h] at hN1; norm_num at hN1
      rw [Law.A, h1, h2, zero_smul, sub_zero, hT, hj, dyad_smul]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [bm] <;> field_simp <;> ring
    rw [hA]
    refine (bm_posDef ?_ ?_ (by linarith)).smul hc0
    · rw [sub_pos, div_lt_iff₀ (by linarith), mul_pow, hF2]
      nlinarith [mul_nonneg (sub_nonneg.2 hE) hu0, mul_nonneg (sub_nonneg.2 hE) (sub_nonneg.2 hN1)]
    · have hN0 : 0 < limN z := by linarith
      have h1 : (limE z * (15 / 16 + 45 / 1024 * z ^ 2) - (9 / 16 * F) ^ 2 / limN z)
          * (9 / 320 * limE z - (-(27 / 1280) * z * F) ^ 2 / limN z)
          - (-(9 / 256) * limE z * z - (9 / 16 * F) * (-(27 / 1280) * z * F) / limN z) ^ 2
          = limE z / limN z * (27 / 1024 * (limN z * limE z) - F ^ 2 * ((15 / 16 + 45 / 1024 * z ^ 2) * (27 / 1280) ^ 2 * z ^ 2
            + 9 / 320 * (9 / 16) ^ 2 - 2 * (9 / 256) * (9 / 16) * (27 / 1280) * z ^ 2)) := by
        field_simp; ring
      rw [h1]
      refine mul_pos (div_pos (by linarith) hN0) ?_
      rw [hF2]
      have k1 : 47 / 100 * (102 / 100) ≤ limN z * limE z := mul_le_mul hN1 hE (by norm_num) hN0.le
      have k2 : (15 / 16 + 45 / 1024 * z ^ 2) * (27 / 1280) ^ 2 * z ^ 2 + 9 / 320 * (9 / 16) ^ 2
          - 2 * (9 / 256) * (9 / 16) * (27 / 1280) * z ^ 2 ≤ 95 / 10000 := by nlinarith
      have k3 : 0 < Real.exp (3 / 32) := Real.exp_pos _
      nlinarith [mul_le_mul_of_nonneg_left k2 k3.le]
  · show -gtr mink (limT z) < tlen mink (limj z)
    rw [htr, neg_neg, tlen, hip, neg_neg]
    exact Real.lt_sqrt_of_sq_lt hlen

end Strict

/-- **Package 2a.** The limit is a strict subsolution for dust, on the whole closed interval. -/
theorem limitStatement : LimitStatement := Strict.limitStatement

end Data
end Flexibility
