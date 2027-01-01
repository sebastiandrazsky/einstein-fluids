import Flex.DataStatement

/-!
# The background metric in the mixing region (first half of `Data.MetricStatement`)

With `t = x⁰ > 0`, `z = x¹/σ(t)`: `ψ = t P(t,z)`, `α(ψ) = A(t) E(t,z)`, `A(t) = α(4t/3)`. Every entry of `g₀ - η` is `A(t)` times a
function of `(t,z)` that is smooth for `|t| < 1`, `|z| < 2`, also for `t ≤ 0`. Result: `metricForm_bG`.
-/

open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Data

/-! ## The functions of `(t, z)` -/

/-- `A(t) = α(4t/3)`. -/
def mA (t : ℝ) : ℝ := al (4 / 3 * t)
def mP (t z : ℝ) : ℝ := (4 + t * (1 + z ^ 2) / 8) / 3
def mE (t z : ℝ) : ℝ := Real.exp ((1 + z ^ 2) / (32 * mP t z))
def mq (z : ℝ) : ℝ := 3 * (1 + z ^ 2) / 160
def mN (t z : ℝ) : ℝ := 1 - mA t * mE t z
def mB (t z : ℝ) : ℝ := -(mE t z * mq z / mP t z ^ 2) / mN t z
def mY (t z : ℝ) : ℝ := mA t * mB t z ^ 2 * dW (mA t * mB t z) ^ 2 * dY (mA t * mB t z)
def mR (t z : ℝ) : ℝ := mY t z - mE t z - mA t * mE t z * mY t z
def mX (t z : ℝ) : ℝ := mY t z + dW (mA t * mB t z) *
  (-(mE t z * mq z ^ 2 * (1 / mP t z ^ 4 - 2 * t / mP t z ^ 3)) / mN t z - mA t * (mE t z * mq z / mP t z ^ 2) ^ 2 / mN t z ^ 2
    - 5 / 4 * (mE t z * mq z / mP t z ^ 2) / mN t z)
/-- `κ = A · mk`, `r² - 1 = A · mr`. -/
def mk (p : ℝ × ℝ) : ℝ := 2 * mX p.1 p.2 + mA p.1 * mX p.1 p.2 ^ 2
def mr (p : ℝ × ℝ) : ℝ := 2 * mR p.1 p.2 + mA p.1 * mR p.1 p.2 ^ 2

/-- The strip on which the functions are smooth. -/
def strip : Set (ℝ × ℝ) := Set.Ioo (-1) 1 ×ˢ Set.Ioo (-2) 2

lemma isOpen_strip : IsOpen strip := isOpen_Ioo.prod isOpen_Ioo

lemma mA_nonpos {t : ℝ} (ht : t ≤ 0) : mA t = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
lemma mA_pos {t : ℝ} (ht : 0 < t) : 0 < mA t := expNegInvGlue.pos_of_pos (by linarith)
lemma mA_nonneg (t : ℝ) : 0 ≤ mA t := expNegInvGlue.nonneg _
lemma mA_contDiff : ContDiff ℝ ∞ mA := expNegInvGlue.contDiff.comp (contDiff_const.mul contDiff_id)

lemma mP_pos {p : ℝ × ℝ} (hp : p ∈ strip) : 0 < mP p.1 p.2 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  have h5 : p.2 ^ 2 < 4 := by nlinarith
  have h6 : -5 < p.1 * (1 + p.2 ^ 2) := by nlinarith [sq_nonneg p.2]
  unfold mP; linarith

lemma al_in {t z : ℝ} (ht : 0 < t) (hP : 0 < mP t z) : al (t * mP t z) = mA t * mE t z := by
  have h1 : 0 < t * mP t z := mul_pos ht hP
  have h2 : 0 < 4 / 3 * t := by linarith
  simp only [al, mA, mE, expNegInvGlue, not_le.2 h1, not_le.2 h2, ite_false]
  rw [← Real.exp_add]
  congr 1
  have h3 : (32 * mP t z) ≠ 0 := by positivity
  have h4 := hP.ne'
  have h5 := ht.ne'
  field_simp
  unfold mP; ring

lemma mN_pos {p : ℝ × ℝ} (hp : p ∈ strip) : 0 < mN p.1 p.2 := by
  unfold mN
  rcases le_or_gt p.1 0 with h | h
  · rw [mA_nonpos h]; norm_num
  · rw [← al_in h (mP_pos hp)]
    have h1 : 0 < p.1 * mP p.1 p.2 := mul_pos h (mP_pos hp)
    simp only [al, expNegInvGlue, not_le.2 h1, ite_false]
    have : Real.exp (-(p.1 * mP p.1 p.2)⁻¹) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_lt_zero.2 (inv_pos.2 h1))
    linarith

/-! ## Smoothness -/

lemma mP_smooth : ContDiff ℝ ∞ fun p : ℝ × ℝ => mP p.1 p.2 := by unfold mP; fun_prop
lemma mq_smooth : ContDiff ℝ ∞ fun p : ℝ × ℝ => mq p.2 := by unfold mq; fun_prop
lemma mA_smooth : ContDiff ℝ ∞ fun p : ℝ × ℝ => mA p.1 := mA_contDiff.comp contDiff_fst

lemma mE_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => mE p.1 p.2) strip := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (1 + p.2 ^ 2) / (32 * mP p.1 p.2)) strip :=
    ContDiffOn.div (ContDiff.contDiffOn (by fun_prop)) (contDiff_const.mul mP_smooth).contDiffOn
      fun p hp => (mul_pos (by norm_num) (mP_pos hp)).ne'
  exact h1.exp

lemma mN_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => mN p.1 p.2) strip :=
  contDiffOn_const.sub (mA_smooth.contDiffOn.mul mE_smooth)

lemma mEq_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => mE p.1 p.2 * mq p.2 / mP p.1 p.2 ^ 2) strip :=
  (mE_smooth.mul mq_smooth.contDiffOn).div (mP_smooth.pow 2).contDiffOn fun _ hp => (pow_pos (mP_pos hp) 2).ne'

lemma mB_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => mB p.1 p.2) strip :=
  mEq_smooth.neg.div mN_smooth fun _ hp => (mN_pos hp).ne'

lemma mAB_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => mA p.1 * mB p.1 p.2) strip := mA_smooth.contDiffOn.mul mB_smooth

section
variable (hY : ContDiff ℝ ∞ dY) (hW : ContDiff ℝ ∞ dW)
include hY hW

lemma mY_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => mY p.1 p.2) strip :=
  ((mA_smooth.contDiffOn.mul (mB_smooth.pow 2)).mul ((hW.comp_contDiffOn mAB_smooth).pow 2)).mul (hY.comp_contDiffOn mAB_smooth)

lemma mR_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => mR p.1 p.2) strip :=
  ((mY_smooth hY hW).sub mE_smooth).sub ((mA_smooth.contDiffOn.mul mE_smooth).mul (mY_smooth hY hW))

lemma mX_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => mX p.1 p.2) strip := by
  have hP4 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => 1 / mP p.1 p.2 ^ 4 - 2 * p.1 / mP p.1 p.2 ^ 3) strip :=
    (contDiffOn_const.div (mP_smooth.pow 4).contDiffOn fun _ hp => (pow_pos (mP_pos hp) 4).ne').sub
      (ContDiffOn.div (ContDiff.contDiffOn (by fun_prop)) (mP_smooth.pow 3).contDiffOn fun _ hp => (pow_pos (mP_pos hp) 3).ne')
  have h1 := ((mE_smooth.mul (mq_smooth.pow 2).contDiffOn).mul hP4).neg.div mN_smooth fun _ hp => (mN_pos hp).ne'
  have h2 := (mA_smooth.contDiffOn.mul (mEq_smooth.pow 2)).div (mN_smooth.pow 2) fun _ hp => (pow_pos (mN_pos hp) 2).ne'
  have h3 := ((contDiffOn_const (c := (5 / 4 : ℝ))).mul mEq_smooth).div mN_smooth fun _ hp => (mN_pos hp).ne'
  exact (mY_smooth hY hW).add ((hW.comp_contDiffOn mAB_smooth).mul ((h1.sub h2).sub h3))

lemma mk_smooth : ContDiffOn ℝ ∞ mk strip :=
  (contDiffOn_const.mul (mX_smooth hY hW)).add (mA_smooth.contDiffOn.mul ((mX_smooth hY hW).pow 2))

lemma mr_smooth : ContDiffOn ℝ ∞ mr strip :=
  (contDiffOn_const.mul (mR_smooth hY hW)).add (mA_smooth.contDiffOn.mul ((mR_smooth hY hW).pow 2))
end

/-! ## The identities -/

/-- `y - 1 = s² (y'/s)² y`. -/
lemma dY_eq (h0 : dY 0 = 1) (s : ℝ) : dY s = 1 + s ^ 2 * dW s ^ 2 * dY s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [h0]
  · have h1 : s ^ 2 * dW s ^ 2 = dV s ^ 2 := by unfold dW; rw [ite_eq_right hs]; field_simp
    have hc := (Real.cosh_pos (dEta s)).ne'
    have h2 : dV s ^ 2 * dY s = Real.sinh (dEta s) ^ 2 := by
      unfold dV dY; rw [Real.tanh_eq_sinh_div_cosh]; field_simp
    rw [h1, h2]; unfold dY; rw [Real.cosh_sq]; ring

/-- The value of `S` in the mixing region, as a function of `(t, z)`. -/
def mS (t z : ℝ) : ℝ := sig t * (1 + z ^ 2) / 2

lemma psi_in (t z : ℝ) : psi t (mS t z) = t * mP t z := by unfold psi mS mP sig; ring

section
variable {t z : ℝ} (ht : 0 < t) (hP : 0 < mP t z)
include ht hP

lemma dal_in : dal (psi t (mS t z)) * (3 * mS t z / 4) = mA t * (mE t z * mq z / mP t z ^ 2) := by
  rw [psi_in, dal, al_in ht hP]
  have h1 := ht.ne'
  have h2 := hP.ne'
  unfold mS mq sig
  field_simp
  ring

lemma ddal_in : ddal (psi t (mS t z)) * (3 * mS t z / 4) ^ 2
    = mA t * (mE t z * mq z ^ 2 * (1 / mP t z ^ 4 - 2 * t / mP t z ^ 3)) := by
  rw [psi_in, ddal, al_in ht hP]
  have h1 := ht.ne'
  have h2 := hP.ne'
  unfold mS mq sig
  field_simp
  ring

lemma arg_in : arg t (mS t z) = mA t * mB t z := by
  have h1 := dal_in ht hP
  have h2 : 1 - al (psi t (mS t z)) = mN t z := by rw [psi_in, al_in ht hP, mN]
  unfold arg; rw [h2, neg_mul, h1, mB]; ring

variable (h0 : dY 0 = 1)
include h0

lemma dYarg_in : dY (arg t (mS t z)) = 1 + mA t * mY t z := by
  rw [arg_in ht hP]
  have h1 := dY_eq h0 (mA t * mB t z)
  rw [mY]; linear_combination h1

lemma rad_in : rad t (mS t z) = 1 + mA t * mR t z := by
  unfold rad; rw [dYarg_in ht hP h0, psi_in, al_in ht hP, mR]; ring

lemma str_in : str t (mS t z) = 1 + mA t * mX t z := by
  have h1 := dal_in ht hP
  have h2 := ddal_in ht hP
  have h3 : 1 - al (psi t (mS t z)) = mN t z := by rw [psi_in, al_in ht hP, mN]
  unfold str
  rw [dYarg_in ht hP h0, arg_in ht hP, h3, mX]
  generalize dal (psi t (mS t z)) = a at *
  generalize ddal (psi t (mS t z)) = b at *
  generalize 3 * mS t z / 4 = Q at *
  generalize mE t z * mq z / mP t z ^ 2 = u at *
  generalize mE t z * mq z ^ 2 * (1 / mP t z ^ 4 - 2 * t / mP t z ^ 3) = w at *
  simp only [div_eq_mul_inv, ← inv_pow]
  generalize (mN t z)⁻¹ = N at *
  generalize dW (mA t * mB t z) = W
  linear_combination (-(W * N)) * h2 - W * N ^ 2 * (a * Q + mA t * u) * h1 - 5 / 4 * W * N * h1

lemma kap_in : kap t (mS t z) = mA t * mk (t, z) := by
  unfold kap mk; rw [str_in ht hP h0]; ring

lemma rad2_in : rad t (mS t z) ^ 2 - 1 = mA t * mr (t, z) := by
  unfold mr; rw [rad_in ht hP h0]; ring
end

/-! ## The form of the metric in the mixing region -/

lemma wedge_zet {x : Pt 4} (hx : x ∈ wedge) : 0 < sig (x 0) ∧ |zet x| < 1 ∧ x 1 = zet x * sig (x 0) := by
  have h1 : 0 < sig (x 0) := by have := hx.1; unfold sig; positivity
  refine ⟨h1, ?_, ?_⟩
  · unfold zet; rw [abs_div, abs_of_pos h1, div_lt_one h1]; exact hx.2
  · unfold zet; field_simp

lemma bS_in {x : Pt 4} (hx : x ∈ wedge) : bS x = mS (x 0) (zet x) := by
  obtain ⟨h1, _, h3⟩ := wedge_zet hx
  unfold bS; rw [ite_eq_left hx, mS, h3]; field_simp; ring

lemma mem_strip {x : Pt 4} (hx : x ∈ wedge) (h1 : x 0 < 1) : (x 0, zet x) ∈ strip := by
  have h2 := abs_lt.1 (wedge_zet hx).2.1
  have h3 := hx.1
  exact ⟨⟨by linarith, h1⟩, by linarith, by linarith⟩

/-- The function `f` of `MetricForm`. -/
def mF (p : ℝ × ℝ) : Mat4 :=
  !![16 / 9 * mk p - 3 / 500 * (1 - p.2 ^ 2) ^ 2 * (3 - p.2 ^ 2), 20 / 9 * mk p * ((3 * p.2 - p.2 ^ 3) / 2), 0, 0;
     20 / 9 * mk p * ((3 * p.2 - p.2 ^ 3) / 2), 25 / 9 * mk p - 125 * (1 - p.2 ^ 2) ^ 2, 0, 0;
     0, 0, mr p, 0; 0, 0, 0, mr p]

lemma mF_smooth (hY : ContDiff ℝ ∞ dY) (hW : ContDiff ℝ ∞ dW) : ContDiffOn ℝ ∞ mF strip := by
  have h1 := mk_smooth hY hW
  have h2 := mr_smooth hY hW
  have h3 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => 3 / 500 * (1 - p.2 ^ 2) ^ 2 * (3 - p.2 ^ 2)) strip :=
    ContDiff.contDiffOn (by fun_prop)
  have h4 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (3 * p.2 - p.2 ^ 3) / 2) strip := ContDiff.contDiffOn (by fun_prop)
  have h5 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => 125 * (1 - p.2 ^ 2) ^ 2) strip := ContDiff.contDiffOn (by fun_prop)
  refine contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => ?_
  fin_cases a <;> fin_cases b
  · exact (contDiffOn_const.mul h1).sub h3
  · exact (contDiffOn_const.mul h1).mul h4
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact (contDiffOn_const.mul h1).mul h4
  · exact (contDiffOn_const.mul h1).sub h5
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact h2
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact h2

lemma mF_zero (z : ℝ) : mF (0, z) = limf z := by
  have hA : mA 0 = 0 := mA_nonpos le_rfl
  have hP : mP 0 z = 4 / 3 := by unfold mP; ring
  have hE : mE 0 z = limE z := by unfold mE limE; rw [hP]; congr 1; ring
  have hW : dW 0 = 1 / 2 := by simp [dW]
  have hN : mN 0 z = 1 := by unfold mN; rw [hA]; ring
  have hY : mY 0 z = 0 := by unfold mY; rw [hA]; ring
  have hk : mk (0, z) = limk z := by
    simp only [mk, mX, hA, hY, hN, hE, hP, zero_mul, hW, limk, mq]; ring
  have hr : mr (0, z) = -2 * limE z := by
    simp only [mr, mR, hA, hY, hE]; ring
  simp only [mF, hk, hr, limf]

lemma bG_in (h0 : dY 0 = 1) {x : Pt 4} (hx : x ∈ wedge) (h1 : x 0 < 1) : bG x = mink + mA (x 0) • mF (x 0, zet x) := by
  have hP := mP_pos (mem_strip hx h1)
  have hk := kap_in hx.1 hP h0
  have hr := rad2_in hx.1 hP h0
  simp only at hk hr
  have hO : bO x = (3 * zet x - zet x ^ 3) / 2 := by unfold bO; rw [ite_eq_left hx]
  have hC : bC x = (1 - zet x ^ 2) ^ 2 * mA (x 0) := by unfold bC; rw [ite_eq_left hx]; rfl
  unfold bG
  rw [bS_in hx, hk, hO, hC, blk, mink, mF]
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> first | ring1 | linear_combination hr

theorem metricForm_bG (h : DustStatement) : MetricForm bG :=
  ⟨1, one_pos, mF, mF_smooth h.1 h.2.1, fun _ hx h1 => bG_in h.2.2.1 hx h1, fun z _ => mF_zero z⟩

lemma zet_smooth : ContDiffOn ℝ ∞ zet wedge := by
  have h1 : ContDiff ℝ ∞ fun x : Pt 4 => x 1 := contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1
  have h2 : ContDiff ℝ ∞ fun x : Pt 4 => sig (x 0) := ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).pow 2).div_const _
  exact h1.contDiffOn.div h2.contDiffOn fun x hx => (wedge_zet hx).1.ne'

/-- In the mixing region the background metric is smooth. -/
theorem bG_smooth_in (h : DustStatement) {b : ℝ} (hb : b ≤ 1) : ContDiffOn ℝ ∞ bG (slab b ∩ wedge) := by
  have h3 : ∀ x ∈ slab b ∩ wedge, x 0 < 1 := fun x hx => (lt_of_abs_lt hx.1.1).trans_le hb
  have h0 : ContDiffOn ℝ ∞ (fun x : Pt 4 => x 0) (slab b ∩ wedge) := (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contDiffOn
  have h4 : ContDiffOn ℝ ∞ (fun x : Pt 4 => (x 0, zet x)) (slab b ∩ wedge) := h0.prodMk (zet_smooth.mono Set.inter_subset_right)
  have h5 : ContDiffOn ℝ ∞ (fun x : Pt 4 => mink + mA (x 0) • mF (x 0, zet x)) (slab b ∩ wedge) :=
    contDiffOn_const.add ((mA_contDiff.comp_contDiffOn h0).smul
      ((mF_smooth h.1 h.2.1).comp h4 fun x hx => mem_strip hx.2 (h3 x hx)))
  exact h5.congr fun x hx => bG_in h.2.2.1 hx.2 (h3 x hx)

end Data
end Flexibility
