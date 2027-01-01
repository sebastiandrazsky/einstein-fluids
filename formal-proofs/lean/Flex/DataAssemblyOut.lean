import Flex.DataAssemblyCone

/-!
# Package 5 (Assembly), part 2: the fluid outside the mixing region

Density `rho`, velocity `vel` (with a smooth formal velocity in the vacuum between the clouds), and the background metric `bG` near the
points outside the closed mixing region: there it is a dust metric or Minkowski space.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Data
open Shock Loc
namespace Asm

/-! ## 1. Velocity -/

/-- A smooth step from `-1` (for `z ≤ -1`) to `1` (for `z ≥ 1`). -/
def stp (z : ℝ) : ℝ := 2 * Real.smoothTransition ((z + 1) / 2) - 1

lemma stp_contDiff : ContDiff ℝ ∞ stp :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const

lemma stp_one {z : ℝ} (h : 1 ≤ z) : stp z = 1 := by
  rw [stp, Real.smoothTransition.one_of_one_le (by linarith)]; norm_num

lemma stp_neg {z : ℝ} (h : z ≤ -1) : stp z = -1 := by
  rw [stp, Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num

lemma stp_abs (z : ℝ) : |stp z| ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg ((z + 1) / 2)
  have h2 := Real.smoothTransition.le_one ((z + 1) / 2)
  rw [stp, abs_le]; constructor <;> linarith

lemma sgn_pos {x : ℝ} (h : 0 < x) : sgn x = 1 := by simp [sgn, sign_pos h]
lemma sgn_neg {x : ℝ} (h : x < 0) : sgn x = -1 := by simp [sgn, sign_neg h]
lemma sgn_zero : sgn 0 = 0 := by simp [sgn]

lemma sgn_abs (x : ℝ) : |sgn x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [sgn_neg h]
  · simp [h, sgn_zero]
  · simp [sgn_pos h]

lemma measurable_sgn : Measurable sgn := by
  have h : sgn = fun x => if 0 < x then 1 else if x < 0 then -1 else 0 := by
    ext x
    rcases lt_trichotomy x 0 with h | h | h
    · simp [sgn_neg h, h, h.not_gt]
    · simp [h, sgn_zero]
    · simp [sgn_pos h, h]
  rw [h]
  exact Measurable.ite measurableSet_Ioi measurable_const (Measurable.ite measurableSet_Iio measurable_const measurable_const)

/-- The component `u¹` outside the mixing region: `∓4/3` in the clouds. In the vacuum it has no physical meaning. -/
def velW (x : Pt 4) : ℝ := if x 0 < 0 then -(4 / 3) * stp (-(5 * x 1) / (4 * x 0)) else -(4 / 3) * sgn (x 1)
/-- The velocity outside the mixing region. -/
def vel (x : Pt 4) : Vec4 := ![√(1 + velW x ^ 2), velW x, 0, 0]

lemma velW_abs (x : Pt 4) : |velW x| ≤ 4 / 3 := by
  have h43 : |-(4 / 3 : ℝ)| = 4 / 3 := by norm_num [abs_of_neg]
  unfold velW
  split_ifs
  · rw [abs_mul, h43]; have := stp_abs (-(5 * x 1) / (4 * x 0)); linarith
  · rw [abs_mul, h43]; have := sgn_abs (x 1); linarith

/-- In the clouds the velocity is `∓4/5`. -/
lemma velW_cloud {x : Pt 4} (h : 0 < 5 * |x 1| + 4 * x 0) : velW x = -(4 / 3) * sgn (x 1) := by
  unfold velW
  split_ifs with h0
  · have h4 : 4 * x 0 < 0 := by linarith
    rcases lt_trichotomy (x 1) 0 with h1 | h1 | h1
    · rw [abs_of_neg h1] at h
      rw [sgn_neg h1, stp_neg]
      rw [div_le_iff_of_neg h4]; linarith
    · rw [h1, abs_zero] at h; linarith
    · rw [abs_of_pos h1] at h
      rw [sgn_pos h1, stp_one]
      rw [le_div_iff_of_neg h4]; linarith
  · rfl

lemma vel_cloud {x : Pt 4} (h : 0 < 5 * |x 1| + 4 * x 0) (h1 : x 1 ≠ 0) : vel x = dustU (sgn (x 1)) := by
  have h2 : √(1 + (-(4 / 3) * sgn (x 1)) ^ 2) = 5 / 3 := by
    have h3 : sgn (x 1) ^ 2 = 1 := by
      rcases lt_or_gt_of_ne h1 with h1 | h1
      · rw [sgn_neg h1]; norm_num
      · rw [sgn_pos h1]; norm_num
    rw [show 1 + (-(4 / 3) * sgn (x 1)) ^ 2 = (5 / 3) ^ 2 by rw [mul_pow, h3]; norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [vel, dustU, velW_cloud h, h2]

lemma vel_zero_pos (x : Pt 4) : 0 < vel x 0 := by
  show 0 < √(1 + velW x ^ 2)
  positivity

lemma ip_mink_vel (x : Pt 4) : ip mink (vel x) (vel x) = -1 := by
  rw [ip_mink]
  have h : √(1 + velW x ^ 2) ^ 2 = 1 + velW x ^ 2 := Real.sq_sqrt (by positivity)
  simp only [vel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h]
  ring

lemma vel_norm (x : Pt 4) : ‖vel x‖ ≤ 2 := by
  have h1 := velW_abs x
  have h2 : velW x ^ 2 ≤ (4 / 3) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 : √(1 + velW x ^ 2) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun k => ?_
  fin_cases k
  · show ‖√(1 + velW x ^ 2)‖ ≤ 2
    rwa [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · show |velW x| ≤ 2
    linarith
  · show ‖(0:ℝ)‖ ≤ 2; norm_num
  · show ‖(0:ℝ)‖ ≤ 2; norm_num

lemma measurable_vel : Measurable vel := by
  have h1 : Measurable velW := by
    refine Measurable.ite (measurableSet_lt (measurable_pi_apply 0) measurable_const) ?_ ?_
    · exact (stp_contDiff.continuous.measurable.comp (((measurable_pi_apply 1).const_mul 5).neg.div
        ((measurable_pi_apply 0).const_mul 4))).const_mul _
    · exact (measurable_sgn.comp (measurable_pi_apply 1)).const_mul _
  refine measurable_pi_iff.2 fun k => ?_
  fin_cases k
  · exact ((h1.pow_const 2).const_add 1).sqrt
  · exact h1
  · exact measurable_const
  · exact measurable_const

lemma contDiff_coord (k : Fin 4) : ContDiff ℝ ∞ fun x : Pt 4 => x k := by fun_prop

/-- Outside the closed mixing region `x¹ ≠ 0` for `x⁰ ≥ 0`. -/
lemma ne_zero_of_notMem {x : Pt 4} (hx : x ∉ wedgeC) (h0 : 0 ≤ x 0) : x 1 ≠ 0 := fun h => hx ⟨h0, by
  rw [h, abs_zero, sig]; positivity⟩

lemma velW_smooth {x : Pt 4} (hx : x ∉ wedgeC) : ContDiffAt ℝ ∞ velW x := by
  rcases lt_or_ge (x 0) 0 with h0 | h0
  · have h1 : velW =ᶠ[𝓝 x] fun y => -(4 / 3) * stp (-(5 * y 1) / (4 * y 0)) := by
      filter_upwards [(isOpen_lt (continuous_apply 0) continuous_const).mem_nhds h0] with y hy
      rw [velW, ite_eq_left hy]
    refine ContDiffAt.congr_of_eventuallyEq ?_ h1
    refine contDiffAt_const.mul (stp_contDiff.contDiffAt.comp x (ContDiffAt.div ?_ ?_ ?_))
    · exact (contDiffAt_const.mul (contDiffAt_apply ..)).neg
    · exact contDiffAt_const.mul (contDiffAt_apply ..)
    · exact mul_ne_zero (by norm_num) h0.ne
  · have h1 := ne_zero_of_notMem hx h0
    have h2 : 0 < 5 * |x 1| + 4 * x 0 := by have := abs_pos.2 h1; linarith
    have h3 : ∀ᶠ y : Pt 4 in 𝓝 x, 0 < 5 * |y 1| + 4 * y 0 := (isOpen_lt continuous_const
      ((continuous_const.mul (continuous_apply 1).abs).add (continuous_const.mul (continuous_apply 0)))).mem_nhds h2
    have h4 : ∀ᶠ y : Pt 4 in 𝓝 x, sgn (y 1) = sgn (x 1) := by
      rcases lt_or_gt_of_ne h1 with h1 | h1
      · filter_upwards [(isOpen_lt (continuous_apply 1) continuous_const).mem_nhds h1] with y hy
        rw [sgn_neg h1, sgn_neg hy]
      · filter_upwards [(isOpen_lt continuous_const (continuous_apply 1)).mem_nhds h1] with y hy
        rw [sgn_pos h1, sgn_pos hy]
    refine (contDiffAt_const (c := -(4 / 3) * sgn (x 1))).congr_of_eventuallyEq ?_
    filter_upwards [h3, h4] with y h5 h6
    rw [velW_cloud h5, h6]

lemma vel_smooth {x : Pt 4} (hx : x ∉ wedgeC) : ContDiffAt ℝ ∞ vel x := by
  have h := velW_smooth hx
  refine contDiffAt_pi.2 fun k => ?_
  fin_cases k
  · exact (contDiffAt_const.add (h.pow 2)).sqrt (by positivity)
  · exact h
  · exact contDiffAt_const
  · exact contDiffAt_const

/-! ## 2. The metric outside the mixing region -/

attribute [local irreducible] str rad mas psi

lemma blk_smooth {a b c r : Pt 4 → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (hr : ContDiff ℝ ∞ r) : ContDiff ℝ ∞ fun x => blk (a x) (b x) (c x) (r x) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [blk] <;> fun_prop

lemma dustG_flat (hD : DustStatement) {e : ℝ} {x : Pt 4} (h : psi (x 0) (e * x 1) ≤ 0) : dustG e x = mink := by
  obtain ⟨h1, h2⟩ := hD.2.2.2.2.2.2.1 _ _ h
  have h3 : kap (x 0) (e * x 1) = 0 := by rw [kap, h1]; norm_num
  rw [dustG, h2, h3]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blk, mink]

/-- Outside the mixing region the background is the exact dust metric of one of the two clouds. -/
lemma bG_dust {x : Pt 4} (hx : x ∉ wedge) (h1 : x 1 ≠ 0) : bG x = dustG (sgn (x 1)) x := by
  rcases lt_or_gt_of_ne h1 with h1 | h1
  · rw [sgn_neg h1]; exact bG_left hx h1
  · rw [sgn_pos h1]; exact bG_right hx h1

lemma sgn_mul {s : ℝ} (h : s ≠ 0) : sgn s * s = |s| ∧ (sgn s = 1 ∨ sgn s = -1) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [sgn_neg h, abs_of_neg h]; exact ⟨by ring, Or.inr rfl⟩
  · rw [sgn_pos h, abs_of_pos h]; exact ⟨by ring, Or.inl rfl⟩

/-- Between the clouds the background is Minkowski space. -/
lemma bG_flat (hD : DustStatement) {x : Pt 4} (h : 5 * |x 1| + 4 * x 0 ≤ 0) : bG x = mink := by
  have h0 : x 0 ≤ 0 := by have := abs_nonneg (x 1); linarith
  have hx : x ∉ wedge := fun hw => absurd hw.1 (not_lt.2 h0)
  have hp : psi (x 0) |x 1| ≤ 0 := by rw [psi]; linarith
  by_cases h1 : x 1 = 0
  · obtain ⟨h2, h3⟩ := hD.2.2.2.2.2.2.1 _ _ hp
    have h4 : kap (x 0) |x 1| = 0 := by rw [kap, h2]; norm_num
    simp only [bG, bS, bO, bC, ite_eq_right hx, h3, h4]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blk, mink]
  · rw [bG_dust hx h1]
    exact dustG_flat hD (by rw [(sgn_mul h1).1]; exact hp)

/-- Near a point outside the closed mixing region the background is a dust metric or Minkowski space. -/
lemma bG_local (hD : DustStatement) {x : Pt 4} (hx : x ∉ wedgeC) :
    (x 1 ≠ 0 ∧ bG =ᶠ[𝓝 x] dustG (sgn (x 1)) ∧ ∀ᶠ y : Pt 4 in 𝓝 x, |y 1| = sgn (x 1) * y 1) ∨
      (x 1 = 0 ∧ x 0 < 0 ∧ bG =ᶠ[𝓝 x] (fun _ => mink) ∧ ∀ᶠ y : Pt 4 in 𝓝 x, psi (y 0) |y 1| < 0) := by
  have h0 : ∀ᶠ y in 𝓝 x, y ∉ wedge := by
    filter_upwards [isClosed_wedgeC.isOpen_compl.mem_nhds hx] with y hy using fun h => hy (wedge_subset h)
  by_cases h1 : x 1 = 0
  · have h2 : x 0 < 0 := by
      by_contra h2
      exact ne_zero_of_notMem hx (not_lt.1 h2) h1
    have h3 : ∀ᶠ y : Pt 4 in 𝓝 x, 5 * |y 1| + 4 * y 0 < 0 := (isOpen_lt
      ((continuous_const.mul (continuous_apply 1).abs).add (continuous_const.mul (continuous_apply 0))) continuous_const).mem_nhds
        (show 5 * |x 1| + 4 * x 0 < 0 by rw [h1, abs_zero]; linarith)
    refine Or.inr ⟨h1, h2, ?_, ?_⟩
    · filter_upwards [h3] with y hy using bG_flat hD hy.le
    · filter_upwards [h3] with y hy; rw [psi]; linarith
  · refine Or.inl ⟨h1, ?_⟩
    rcases lt_or_gt_of_ne h1 with h2 | h2
    · have h3 : ∀ᶠ y : Pt 4 in 𝓝 x, y 1 < 0 := (isOpen_lt (continuous_apply 1) continuous_const).mem_nhds h2
      rw [sgn_neg h2]
      exact ⟨by filter_upwards [h0, h3] with y a1 a2 using bG_left a1 a2,
        by filter_upwards [h3] with y a2; rw [abs_of_neg a2]; ring⟩
    · have h3 : ∀ᶠ y : Pt 4 in 𝓝 x, 0 < y 1 := (isOpen_lt continuous_const (continuous_apply 1)).mem_nhds h2
      rw [sgn_pos h2]
      exact ⟨by filter_upwards [h0, h3] with y a1 a2 using bG_right a1 a2,
        by filter_upwards [h3] with y a2; rw [abs_of_pos a2]; ring⟩

lemma dustG_smooth (hD : DustStatement) (e : ℝ) : ContDiff ℝ ∞ (dustG e) := by
  obtain ⟨-, -, -, hs, hr, -⟩ := hD
  have hq : ContDiff ℝ ∞ fun x : Pt 4 => (x 0, e * x 1) :=
    (contDiff_coord 0).prodMk (contDiff_const.mul (contDiff_coord 1))
  have h1 : ContDiff ℝ ∞ fun x : Pt 4 => str (x 0) (e * x 1) := hs.comp hq
  have h2 : ContDiff ℝ ∞ fun x : Pt 4 => rad (x 0) (e * x 1) := hr.comp hq
  have h3 : ContDiff ℝ ∞ fun x : Pt 4 => kap (x 0) (e * x 1) := (h1.pow 2).sub contDiff_const
  exact blk_smooth (contDiff_const.mul h3) (contDiff_const.mul (contDiff_const.mul h3)) (contDiff_const.mul h3) h2

lemma bG_smooth (hD : DustStatement) {x : Pt 4} (hx : x ∉ wedgeC) : ContDiffAt ℝ ∞ bG x := by
  rcases bG_local hD hx with ⟨-, h, -⟩ | ⟨-, -, h, -⟩
  · exact (dustG_smooth hD _).contDiffAt.congr_of_eventuallyEq h
  · exact contDiffAt_const.congr_of_eventuallyEq h

/-! ## 3. The density -/

/-- The density outside the mixing region. -/
def rho (x : Pt 4) : ℝ := dustRho (x 0) |x 1|

lemma mas_flat {p : ℝ} (h : p ≤ 0) : mas p = 0 := by
  have h1 : al p = 0 := expNegInvGlue.zero_of_nonpos h
  simp [mas, ddal, dal, h1]

lemma rho_flat {x : Pt 4} (h : 5 * |x 1| + 4 * x 0 ≤ 0) : rho x = 0 := by
  rw [rho, dustRho, mas_flat (by rw [psi]; linarith), zero_div]

lemma rho_smooth (hD : DustStatement) {x : Pt 4} (hx : x ∉ wedgeC) (hs : 0 < str (x 0) |x 1|) (hr : 0 < rad (x 0) |x 1|) :
    ContDiffAt ℝ ∞ rho x := by
  rcases bG_local hD hx with ⟨-, -, h⟩ | ⟨-, -, -, h⟩
  · obtain ⟨-, -, -, hs', hr', hm, -⟩ := hD
    set e := sgn (x 1)
    have hq : ContDiff ℝ ∞ fun x : Pt 4 => (x 0, e * x 1) :=
      (contDiff_coord 0).prodMk (contDiff_const.mul (contDiff_coord 1))
    have h1 : ContDiff ℝ ∞ fun x : Pt 4 => str (x 0) (e * x 1) := hs'.comp hq
    have h2 : ContDiff ℝ ∞ fun x : Pt 4 => rad (x 0) (e * x 1) := hr'.comp hq
    have h3 : ContDiff ℝ ∞ fun x : Pt 4 => mas (psi (x 0) (e * x 1)) := by
      have hp : ContDiff ℝ ∞ fun x : Pt 4 => psi (x 0) (e * x 1) := by simp only [psi]; fun_prop
      exact hm.comp hp
    have h4 : rho =ᶠ[𝓝 x] fun x => mas (psi (x 0) (e * x 1)) / (rad (x 0) (e * x 1) ^ 2 * str (x 0) (e * x 1)) := by
      filter_upwards [h] with y hy; rw [rho, dustRho, hy]
    have h5 := h.self_of_nhds
    rw [h5] at hs hr
    exact (h3.contDiffAt.div ((h2.pow 2).mul h1).contDiffAt (by positivity)).congr_of_eventuallyEq h4
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h] with y hy; rw [rho, dustRho, mas_flat hy.le, zero_div]

lemma continuous_parts (hD : DustStatement) : (Continuous fun x : Pt 4 => str (x 0) |x 1|) ∧
    (Continuous fun x : Pt 4 => rad (x 0) |x 1|) ∧ Continuous fun x : Pt 4 => mas (psi (x 0) |x 1|) := by
  obtain ⟨-, -, -, hs, hr, hm, -⟩ := hD
  have hq : Continuous fun x : Pt 4 => (x 0, |x 1|) := (continuous_apply 0).prodMk (continuous_apply 1).abs
  have hp : Continuous fun x : Pt 4 => psi (x 0) |x 1| := by simp only [psi]; fun_prop
  exact ⟨hs.continuous.comp hq, hr.continuous.comp hq, hm.continuous.comp hp⟩

lemma measurable_rho (hD : DustStatement) : Measurable rho := by
  obtain ⟨h1, h2, h3⟩ := continuous_parts hD
  exact h3.measurable.div ((h2.measurable.pow_const 2).mul h1.measurable)

lemma rho_bdd (hD : DustStatement) {x : Pt 4} (hs : 0 < str (x 0) |x 1|) (hr : 0 < rad (x 0) |x 1|) :
    ∃ r > 0, ∀ y ∈ Metric.ball x r, |rho y| ≤ |rho x| + 1 := by
  obtain ⟨h1, h2, h3⟩ := continuous_parts hD
  have h4 : ContinuousAt rho x := h3.continuousAt.div ((h2.pow 2).mul h1).continuousAt (by positivity)
  obtain ⟨r, hr, h5⟩ := Metric.eventually_nhds_iff_ball.1
    (h4.abs.eventually (gt_mem_nhds (show |rho x| < |rho x| + 1 by linarith)))
  exact ⟨r, hr, fun y hy => (h5 y hy).le⟩

lemma rho_pos {x : Pt 4} (hm : 0 < mas (psi (x 0) |x 1|)) (hs : 0 < str (x 0) |x 1|) (hr : 0 < rad (x 0) |x 1|) :
    0 < rho x := by
  rw [rho, dustRho]; positivity

/-! ## 4. The exact dust solution outside the mixing region -/

lemma cloud_ne_zero {x : Pt 4} (hx : x ∉ wedge) (h : 0 < 5 * |x 1| + 4 * x 0) : x 1 ≠ 0 := fun h1 => by
  rw [h1, abs_zero] at h
  have h0 : 0 < x 0 := by linarith
  exact hx ⟨h0, by rw [h1, abs_zero, sig]; positivity⟩

lemma vel_unit (hD : DustStatement) {x : Pt 4} (hx : x ∉ wedge) (hs : 0 < str (x 0) |x 1|) (hr : 0 < rad (x 0) |x 1|) :
    ip (bG x) (vel x) (vel x) = -1 := by
  rcases le_or_gt (5 * |x 1| + 4 * x 0) 0 with h | h
  · rw [bG_flat hD h]; exact ip_mink_vel x
  · have h1 := cloud_ne_zero hx h
    obtain ⟨h2, h3⟩ := sgn_mul h1
    rw [bG_dust hx h1, vel_cloud h h1]
    exact (hD.2.2.2.2.2.2.2 _ h3 x (by rwa [h2]) (by rwa [h2])).2.1

lemma lorentz_out (hD : DustStatement) {x : Pt 4} (hx : x ∉ wedge) (h1 : x 1 ≠ 0) (hs : 0 < str (x 0) |x 1|)
    (hr : 0 < rad (x 0) |x 1|) : IsLorentzian (bG x) := by
  obtain ⟨h2, h3⟩ := sgn_mul h1
  rw [bG_dust hx h1]
  exact (hD.2.2.2.2.2.2.2 _ h3 x (by rwa [h2]) (by rwa [h2])).1

/-- **Einstein's equations outside the closed mixing region**: cold gas or vacuum. -/
lemma energy_out (hD : DustStatement) {x : Pt 4} (hx : x ∉ wedgeC) (hs : 0 < str (x 0) |x 1|) (hr : 0 < rad (x 0) |x 1|) :
    energy std bG x = fluidT (bG x) (rho x) 0 (vel x) := by
  have hpi := Real.pi_ne_zero
  have hxw : x ∉ wedge := fun h => hx (wedge_subset h)
  rcases bG_local hD hx with ⟨h1, h, -⟩ | ⟨h1, h0, h, -⟩
  · obtain ⟨h2, h3⟩ := sgn_mul h1
    have h4 := (hD.2.2.2.2.2.2.2 _ h3 x (by rwa [h2]) (by rwa [h2])).2.2
    rw [(energy_congr std h).1, energy, h4, h2, smul_smul, fluidT, zero_smul, add_zero, add_zero]
    have h5 : (8 * Real.pi)⁻¹ * (8 * Real.pi * dustRho (x 0) |x 1|) = rho x := by rw [rho]; field_simp
    rw [h5]
    rcases le_or_gt (5 * |x 1| + 4 * x 0) 0 with h6 | h6
    · rw [rho_flat h6, zero_smul, zero_smul]
    · rw [vel_cloud h6 h1]
  · rw [(energy_congr std h).1, energy, einstein_const, rho_flat (by rw [h1, abs_zero]; linarith), fluidT]
    simp

lemma det_blk (a b c r : ℝ) : (blk a b c r).det = ((-1 + a) * (1 + c) - b ^ 2) * r ^ 4 := by
  simp [blk, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

lemma blk_symm (a b c r : ℝ) : (blk a b c r).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blk]

/-- Outside the mixing region the background current is the current of the dust. -/
lemma dens_out {x : Pt 4} (hx : x ∉ wedge) (hs : 0 < str (x 0) |x 1|) (hr : 0 < rad (x 0) |x 1|)
    (a : Fin 4) : √|(bG x).det| * (rho x • vel x) a = bj x a := by
  have hb : bj x = mas (psi (x 0) |x 1|) • dustU (sgn (x 1)) := by rw [bj, ite_eq_right hx]
  rcases le_or_gt (5 * |x 1| + 4 * x 0) 0 with h | h
  · rw [rho_flat h, hb, mas_flat (by rw [psi]; linarith)]; simp
  · have h1 := cloud_ne_zero hx h
    obtain ⟨h2, h3⟩ := sgn_mul h1
    have h4 : (bG x).det = -(str (x 0) |x 1| ^ 2 * rad (x 0) |x 1| ^ 4) := by
      rw [bG_dust hx h1, dustG, det_blk, h2, kap]
      rcases h3 with h3 | h3 <;> rw [h3] <;> ring
    have h5 : √|(bG x).det| = str (x 0) |x 1| * rad (x 0) |x 1| ^ 2 := by
      rw [h4, abs_neg, abs_of_pos (by positivity),
        show str (x 0) |x 1| ^ 2 * rad (x 0) |x 1| ^ 4 = (str (x 0) |x 1| * rad (x 0) |x 1| ^ 2) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    rw [h5, hb, vel_cloud h h1, rho, dustRho]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp

end Asm
end Data
end Flexibility
