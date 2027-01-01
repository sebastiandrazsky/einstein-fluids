import Flex.DataMetricEntry

/-!
# `Data.MetricStatement`

The entries of the background metric are of the kind treated in `DataMetricEntry`; for small `b` the metric is near Minkowski space;
the boundary of the mixing region has measure zero. Result: `metricStatement : Data.MetricStatement`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Data

/-! ## 1. `C^{1,1}` on the slab -/

/-- `x ↦ (x⁰, x¹)`. -/
def tx : Pt 4 →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).prod (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1)

lemma tx_apply (x : Pt 4) : tx x = (x 0, x 1) := rfl

lemma kap_contDiff (h : DustStatement) : ContDiff ℝ ∞ fun q : ℝ × ℝ => kap q.1 q.2 :=
  (h.2.2.2.1.pow 2).sub contDiff_const

lemma psi_nonpos {t S : ℝ} (h : 5 * S + 4 * t ≤ 0) : psi t S ≤ 0 := by unfold psi; linarith

/-- The entries with `κ`. -/
lemma entry_kap (h : DustStatement) (c : ℝ) {w ρ : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (h1 : HasDerivAt w 0 1) (h2 : HasDerivAt w 0 (-1))
    (hρ : ContDiff ℝ ∞ ρ) : Entry (fun q => c * kap q.1 q.2) (fun q => c * mk q) w ρ where
  hU := contDiff_const.mul (kap_contDiff h)
  hU0 t S hS := by
    have h3 := (h.2.2.2.2.2.2.1 t S (psi_nonpos hS)).1
    simp only [kap, h3]; ring
  hu := contDiffOn_const.mul (mk_smooth h.1 h.2.1)
  hUu t z ht hz := by simp only [kap_in ht (mP_pos hz) h.2.2.1]; ring
  hw := hw
  hw1 := h1
  hw2 := h2
  hρ := hρ

/-- The entry `r² - 1`. -/
lemma entry_rad (h : DustStatement) : Entry (fun q => rad q.1 q.2 ^ 2 - 1) mr (fun _ => 1) (fun _ => 0) where
  hU := (h.2.2.2.2.1.pow 2).sub contDiff_const
  hU0 t S hS := by
    have h3 := (h.2.2.2.2.2.2.1 t S (psi_nonpos hS)).2
    simp only [h3]; ring
  hu := mr_smooth h.1 h.2.1
  hUu t z ht hz := rad2_in ht (mP_pos hz) h.2.2.1
  hw := contDiff_const
  hw1 := hasDerivAt_const _ _
  hw2 := hasDerivAt_const _ _
  hρ := contDiff_const

/-- `(3z - z³)/2`. -/
def odd3 (z : ℝ) : ℝ := (3 * z - z ^ 3) / 2

lemma odd3_deriv (z : ℝ) : HasDerivAt odd3 ((3 - 3 * z ^ 2) / 2) z := by
  refine ((((hasDerivAt_id z).const_mul 3).sub (hasDerivAt_pow 3 z)).div_const 2).congr_deriv ?_
  norm_num

lemma sgn_cases (x : ℝ) : sgn x = 0 ∨ sgn x = 1 ∨ sgn x = -1 := by
  unfold sgn
  rcases SignType.trichotomy (SignType.sign x) with h | h | h <;> rw [h] <;> simp

lemma odd3_sgn (x : ℝ) : odd3 (sgn x) = sgn x := by
  unfold odd3; rcases sgn_cases x with h | h | h <;> rw [h] <;> norm_num

lemma bG_entries (x : Pt 4) :
    bG x 0 0 = -1 + Gg (fun q => 16 / 9 * kap q.1 q.2) (fun _ => 1) (fun z => -(3 / 500) * (3 - z ^ 2)) (tx x) ∧
    bG x 0 1 = 0 + Gg (fun q => 20 / 9 * kap q.1 q.2) odd3 (fun _ => 0) (tx x) ∧
    bG x 1 0 = 0 + Gg (fun q => 20 / 9 * kap q.1 q.2) odd3 (fun _ => 0) (tx x) ∧
    bG x 1 1 = 1 + Gg (fun q => 25 / 9 * kap q.1 q.2) (fun _ => 1) (fun _ => -125) (tx x) ∧
    bG x 2 2 = 1 + Gg (fun q => rad q.1 q.2 ^ 2 - 1) (fun _ => 1) (fun _ => 0) (tx x) ∧
    bG x 3 3 = 1 + Gg (fun q => rad q.1 q.2 ^ 2 - 1) (fun _ => 1) (fun _ => 0) (tx x) := by
  have e00 : bG x 0 0 = -1 + (16 / 9 * kap (x 0) (bS x) - 3 / 500 * bC x * (3 - zet x ^ 2)) := rfl
  have e01 : bG x 0 1 = 20 / 9 * kap (x 0) (bS x) * bO x := rfl
  have e10 : bG x 1 0 = 20 / 9 * kap (x 0) (bS x) * bO x := rfl
  have e11 : bG x 1 1 = 1 + (25 / 9 * kap (x 0) (bS x) - 125 * bC x) := rfl
  have e22 : bG x 2 2 = rad (x 0) (bS x) ^ 2 := rfl
  have e33 : bG x 3 3 = rad (x 0) (bS x) ^ 2 := rfl
  rw [e00, e01, e10, e11, e22, e33, tx_apply]
  by_cases hx : x ∈ wedge
  · have h1 : (x 0, x 1) ∈ wd := hx
    simp only [Gg, ite_eq_left h1, Gin, bS, bO, bC, ite_eq_left hx, odd3, zet, mA]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · have h1 : (x 0, x 1) ∉ wd := hx
    simp only [Gg, ite_eq_right h1, bS, bO, bC, ite_eq_right hx, odd3_sgn]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem bG_c11 (h : DustStatement) {b : ℝ} (hb : b ≤ 1 / 2) (a c : Fin 4) : C11On (fun x => bG x a c) (slab b) := by
  have hM : IsOpen {p : ℝ × ℝ | |p.1| < 1 / 2} := isOpen_lt continuous_fst.abs continuous_const
  have hs : slab b ⊆ tx ⁻¹' {p : ℝ × ℝ | |p.1| < 1 / 2} := fun x hx => show |x 0| < 1 / 2 from hx.1.trans_le hb
  have key : ∀ {U u : ℝ × ℝ → ℝ} {w ρ : ℝ → ℝ}, Entry U u w ρ → ∀ k : ℝ, C11On (fun x => k + Gg U w ρ (tx x)) (slab b) :=
    fun H k => (((Gg_c11 H).comp_clm hM tx).mono hs).const_add k
  have c0 : ∀ v : ℝ, HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 v := fun v => hasDerivAt_const v 1
  have o1 : HasDerivAt odd3 0 1 := (odd3_deriv 1).congr_deriv (by norm_num)
  have o2 : HasDerivAt odd3 0 (-1) := (odd3_deriv (-1)).congr_deriv (by norm_num)
  have o3 : ContDiff ℝ ∞ odd3 := by unfold odd3; fun_prop
  have k00 := key (entry_kap h (16 / 9) contDiff_const (c0 1) (c0 (-1)) (ρ := fun z => -(3 / 500) * (3 - z ^ 2)) (by fun_prop)) (-1)
  have k01 := key (entry_kap h (20 / 9) o3 o1 o2 (ρ := fun _ => 0) contDiff_const) 0
  have k11 := key (entry_kap h (25 / 9) contDiff_const (c0 1) (c0 (-1)) (ρ := fun _ => -125) contDiff_const) 1
  have k22 := key (entry_rad h) 1
  have kz : C11On (fun _ : Pt 4 => (0:ℝ)) (slab b) := C11On.const 0 _
  fin_cases a <;> fin_cases c
  · exact (funext fun x => (bG_entries x).1) ▸ k00
  · exact (funext fun x => (bG_entries x).2.1) ▸ k01
  · exact kz
  · exact kz
  · exact (funext fun x => (bG_entries x).2.2.1) ▸ k01
  · exact (funext fun x => (bG_entries x).2.2.2.1) ▸ k11
  · exact kz
  · exact kz
  · exact kz
  · exact kz
  · exact (funext fun x => (bG_entries x).2.2.2.2.1) ▸ k22
  · exact kz
  · exact kz
  · exact kz
  · exact kz
  · exact (funext fun x => (bG_entries x).2.2.2.2.2) ▸ k22

/-! ## 2. Near Minkowski space -/

/-- A block metric with small entries is Lorentzian. -/
lemma blk_lorentzian {a b c r : ℝ} (ha : |a| ≤ 1 / 100) (hc : |c| ≤ 1 / 100) (hr : 0 < r) : IsLorentzian (blk a b c r) := by
  have ha' := abs_le.1 ha
  have hc' := abs_le.1 hc
  have h1 : ∀ v : Vec4, ip (blk a b c r) ![1, 0, 0, 0] v = (-1 + a) * v 0 + b * v 1 := fun v => by
    rw [ip_eq_sum]; simp [Fin.sum_univ_four, blk]
  have h2 : ∀ v : Vec4, ip (blk a b c r) v v = (-1 + a) * v 0 ^ 2 + 2 * b * v 0 * v 1 + (1 + c) * v 1 ^ 2 + r ^ 2 * (v 2 ^ 2 + v 3 ^ 2) :=
    fun v => by rw [ip_eq_sum]; simp [Fin.sum_univ_four, blk]; ring
  refine ⟨?_, ![1, 0, 0, 0], ?_, fun v hv hv0 => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · rw [h1]; simp; linarith
  · rw [h1] at hv
    have h3 : ip (blk a b c r) v v = (1 - a) * v 0 ^ 2 + (1 + c) * v 1 ^ 2 + r ^ 2 * (v 2 ^ 2 + v 3 ^ 2) := by
      rw [h2]; linear_combination (2 * v 0) * hv
    rw [h3]
    have p1 : 0 < 1 - a := by linarith
    have p2 : 0 < 1 + c := by linarith
    by_contra hneg
    have q1 : 0 ≤ (1 - a) * v 0 ^ 2 := by positivity
    have q2 : 0 ≤ (1 + c) * v 1 ^ 2 := by positivity
    have q3 : 0 ≤ r ^ 2 * v 2 ^ 2 := by positivity
    have q4 : 0 ≤ r ^ 2 * v 3 ^ 2 := by positivity
    have hr2 : r ^ 2 ≠ 0 := by positivity
    have r1 : (1 - a) * v 0 ^ 2 = 0 := by linarith
    have r2 : (1 + c) * v 1 ^ 2 = 0 := by linarith
    have r3 : r ^ 2 * v 2 ^ 2 = 0 := by linarith
    have r4 : r ^ 2 * v 3 ^ 2 = 0 := by linarith
    refine hv0 (funext fun i => ?_)
    fin_cases i
    · simpa [p1.ne'] using r1
    · simpa [p2.ne'] using r2
    · simpa [hr2] using r3
    · simpa [hr2] using r4

/-- Near the contact point `X`, `r` are near 1 and `A` is small. -/
lemma near_contact (h : DustStatement) {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, ∀ t S : ℝ, |t| < δ → |S| < δ → |str t S - 1| < e ∧ |rad t S - 1| < e ∧ mA t < e := by
  have h0 := h.2.2.2.2.2.2.1 0 0 (by unfold psi; norm_num)
  have c1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), |str q.1 q.2 - 1| < e := by
    have h1 : Continuous fun q : ℝ × ℝ => |str q.1 q.2 - 1| := (h.2.2.2.1.continuous.sub continuous_const).abs
    refine h1.continuousAt.eventually (gt_mem_nhds ?_)
    simpa [h0.1] using he
  have c2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), |rad q.1 q.2 - 1| < e := by
    have h1 : Continuous fun q : ℝ × ℝ => |rad q.1 q.2 - 1| := (h.2.2.2.2.1.continuous.sub continuous_const).abs
    refine h1.continuousAt.eventually (gt_mem_nhds ?_)
    simpa [h0.2] using he
  have c3 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), mA q.1 < e := by
    refine mA_smooth.continuous.continuousAt.eventually (gt_mem_nhds ?_)
    show mA 0 < e
    rw [mA_nonpos le_rfl]; exact he
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (c1.and (c2.and c3))
  refine ⟨δ, hδ, fun t S ht hS => ?_⟩
  exact h2 (y := (t, S)) (by simpa [Prod.dist_eq] using ⟨ht, hS⟩)

lemma bO_le (x : Pt 4) : |bO x| ≤ 1 := by
  unfold bO
  by_cases hx : x ∈ wedge
  · rw [ite_eq_left hx]
    have h1 := abs_lt.1 (wedge_zet hx).2.1
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (sq_nonneg (zet x - 1)) (by linarith : 0 ≤ zet x + 2),
      mul_nonneg (sq_nonneg (zet x + 1)) (by linarith : 0 ≤ 2 - zet x)]
  · rw [ite_eq_right hx]
    rcases sgn_cases (x 1) with h | h | h <;> rw [h] <;> norm_num

lemma bC_le (x : Pt 4) : 0 ≤ bC x ∧ bC x ≤ mA (x 0) ∧ 0 ≤ bC x * (3 - zet x ^ 2) ∧ bC x * (3 - zet x ^ 2) ≤ 3 * mA (x 0) := by
  have h0 := mA_nonneg (x 0)
  unfold bC
  by_cases hx : x ∈ wedge
  · rw [ite_eq_left hx]
    have h1 := abs_lt.1 (wedge_zet hx).2.1
    have h2 : zet x ^ 2 ≤ 1 := by nlinarith
    have h3 : (1 - zet x ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (zet x)]
    have h4 : 0 ≤ (1 - zet x ^ 2) ^ 2 * mA (x 0) := by positivity
    have h5 : (1 - zet x ^ 2) ^ 2 * mA (x 0) ≤ mA (x 0) := by nlinarith
    refine ⟨h4, h5, mul_nonneg h4 (by linarith), ?_⟩
    show (1 - zet x ^ 2) ^ 2 * mA (x 0) * (3 - zet x ^ 2) ≤ _
    nlinarith [mul_nonneg h4 (sq_nonneg (zet x))]
  · rw [ite_eq_right hx]
    exact ⟨le_rfl, h0, by simp, by simpa using h0⟩

/-- In a small slab `S` is small. -/
lemma bS_le {b : ℝ} (hb1 : b ≤ 1) {x : Pt 4} (hx : x ∈ slab b) : |bS x| < 6 * b := by
  have h1 := abs_lt.1 hx.1
  by_cases hw : x ∈ wedge
  · have h2 := wedge_zet hw
    have h3 : zet x ^ 2 ≤ 1 := by have := abs_lt.1 h2.2.1; nlinarith
    have h4 : 0 < x 0 := hw.1
    have h5 : sig (x 0) ≤ b := by unfold sig; nlinarith
    rw [bS_in hw, mS, abs_of_nonneg (by have := h2.1; positivity)]
    have h6 : sig (x 0) * (1 + zet x ^ 2) ≤ sig (x 0) * 2 := mul_le_mul_of_nonneg_left (by linarith) h2.1.le
    linarith
  · have h2 : bS x = |x 1| := by unfold bS; rw [ite_eq_right hw]
    rw [h2, abs_abs]; linarith [hx.2]

lemma mink_entries {a b c r : ℝ} (ha : |a| ≤ 1 / 100) (hb : |b| ≤ 1 / 100) (hc : |c| ≤ 1 / 100) (hr : |r ^ 2 - 1| ≤ 1 / 100) :
    MLe (blk a b c r - mink) (1 / 100) := by
  intro i j
  have h0 : |(0:ℝ)| ≤ 1 / 100 := by norm_num
  fin_cases i <;> fin_cases j <;> simp [blk, mink] <;> norm_num at * <;> assumption

theorem bG_near (h : DustStatement) : ∃ b₀ > 0, b₀ ≤ 1 / 2 ∧ ∀ b ≤ b₀, ∀ x ∈ slab b,
    IsLorentzian (bG x) ∧ MLe (bG x - mink) (1 / 100) ∧ 1 / 2 < str (x 0) (bS x) ∧ 1 / 2 < rad (x 0) (bS x) := by
  obtain ⟨δ, hδ, h1⟩ := near_contact h (e := 1 / 100000) (by norm_num)
  refine ⟨min (δ / 6) (1 / 2), by positivity, min_le_right _ _, fun b hb x hx => ?_⟩
  have hb1 : b ≤ δ / 6 := hb.trans (min_le_left _ _)
  have hb2 : b ≤ 1 / 2 := hb.trans (min_le_right _ _)
  obtain ⟨h2, h3, h4⟩ := h1 (x 0) (bS x) (by have := hx.1; have : 0 ≤ |x 0| := abs_nonneg _; linarith [hx.1])
    ((bS_le (by linarith) hx).trans_le (by linarith))
  obtain ⟨c1, c2, c3, c4⟩ := bC_le x
  have hO := bO_le x
  generalize hX : str (x 0) (bS x) = X at *
  generalize hR : rad (x 0) (bS x) = R at *
  have h2' := abs_lt.1 h2
  have h3' := abs_lt.1 h3
  have k1 : |kap (x 0) (bS x)| ≤ 1 / 30000 := by
    unfold kap; rw [hX, abs_le]; constructor <;> nlinarith
  have k1' := abs_le.1 k1
  have k2 : |R ^ 2 - 1| ≤ 1 / 100 := by rw [abs_le]; constructor <;> nlinarith
  have a0 : |16 / 9 * kap (x 0) (bS x) - 3 / 500 * bC x * (3 - zet x ^ 2)| ≤ 1 / 100 := by
    rw [mul_assoc (3 / 500 : ℝ), abs_le]; constructor <;> linarith
  have a1 : |20 / 9 * kap (x 0) (bS x) * bO x| ≤ 1 / 100 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 20 / 9)]
    have := mul_le_mul k1 hO (abs_nonneg _) (by norm_num)
    linarith
  have a2 : |25 / 9 * kap (x 0) (bS x) - 125 * bC x| ≤ 1 / 100 := by
    rw [abs_le]; constructor <;> linarith
  have hbG : bG x = blk (16 / 9 * kap (x 0) (bS x) - 3 / 500 * bC x * (3 - zet x ^ 2)) (20 / 9 * kap (x 0) (bS x) * bO x)
    (25 / 9 * kap (x 0) (bS x) - 125 * bC x) R := by rw [← hR]; rfl
  rw [hbG]
  exact ⟨blk_lorentzian a0 a2 (by linarith), mink_entries a0 a1 a2 k2, by linarith, by linarith⟩

/-! ## 3. The boundary of the mixing region -/

lemma edge_null : volume (wedgeC \ wedge) = 0 := by
  have hc : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : Pt 4 => x i := fun i => contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i
  have hd : ∀ (i : Fin 4) (x : Pt 4), HasFDerivAt (fun x : Pt 4 => x i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x :=
    fun i x => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt
  have n0 : ∀ᵐ x : Pt 4, x ∈ Set.univ → x 0 ≠ 0 := by
    refine Shock.level_null (m := 4) (F := fun x => x 0) (hc 0) isOpen_univ convex_univ (v := std 0) fun x _ => ?_
    rw [(hd 0 x).fderiv]; simp [std]
  have n1 : ∀ e : ℝ, ∀ᵐ x : Pt 4, x ∈ Set.univ → x 1 - e * (x 0 ^ 2 / 20) ≠ 0 := fun e => by
    refine Shock.level_null (m := 4) (F := fun x => x 1 - e * (x 0 ^ 2 / 20)) ((hc 1).sub (contDiff_const.mul (((hc 0).pow 2).div_const 20)))
      isOpen_univ convex_univ (v := std 1) fun x _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => e * (t ^ 2 / 20)) (e * (2 * x 0 / 20)) (x 0) := by
      simpa using ((hasDerivAt_pow 2 (x 0)).div_const 20).const_mul e
    have h0 := h1.comp_hasFDerivAt x (hd 0 x)
    have h2 : HasFDerivAt (fun x : Pt 4 => x 1 - e * (x 0 ^ 2 / 20)) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1
      - (e * (2 * x 0 / 20)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
      (hd 1 x).sub h0
    rw [h2.fderiv]; simp [std]
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [n0, n1 1, n1 (-1)] with x h1 h2 h3 hx
  have h1 := h1 (Set.mem_univ x)
  have h2 := h2 (Set.mem_univ x)
  have h3 := h3 (Set.mem_univ x)
  refine hx.2 ⟨lt_of_le_of_ne hx.1.1 (Ne.symm h1), lt_of_le_of_ne hx.1.2 fun h4 => ?_⟩
  unfold sig at h4
  rcases abs_choice (x 1) with h5 | h5 <;> rw [h5] at h4
  · exact h2 (by linarith)
  · exact h3 (by linarith)

/-- **Package 3.** -/
theorem metricStatement : MetricStatement := fun h => by
  obtain ⟨b₀, h1, h2, h3⟩ := bG_near h
  exact ⟨metricForm_bG h, b₀, h1, fun b hb => ⟨bG_c11 h (hb.2.trans h2), bG_smooth_in h ((hb.2.trans h2).trans (by norm_num)),
    h3 b hb.2, edge_null⟩⟩

end Data
end Flexibility
