import Flex.DataStrictLimit
import Flex.DataStrictForm

/-!
# Package 2 (Strict), part 3: strictness for small times, for all isentropes `0 < K ≤ 1`

`strictStatement : StrictStatement`. All conditions are strict inequalities between functions of `(t, z)` and of `ϑ = K n^{1/3}`
that are continuous up to `t = 0`, `ϑ = 0`. They hold there by `limitStatement`, hence nearby, and uniformly because
`[-1, 1]` is compact.
-/

open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Data
namespace Strict

/-! ## 1. The conditions in scaled form -/

/-- Density and stress tensor in units of `δ`; `ϑ = K n^{1/3} = 3p/n`. -/
def nuS (G S : Mat4) : ℝ := -gtr G S
def stS (G S : Mat4) (J : Vec4) (ϑ : ℝ) : Mat4 :=
  S - (nuS G S * ϑ / 3) • G⁻¹ - ((1 + 4 * ϑ / 3) / nuS G S) • dyad J

/-- All conditions of the package, in scaled form, with the bound `M`. -/
structure Good (M : ℝ) (G S : Mat4) (J : Vec4) (ϑ : ℝ) : Prop where
  lor : G.IsSymm → IsLorentzian G
  timelike : ip G J J < 0
  nu_pos : 0 < nuS G S
  posDef : (stS G S J ϑ).IsSymm → (stS G S J ϑ).PosDef
  flow : nuS G S < tlen G J
  g_le : MLe G M
  inv_le : MLe G⁻¹ M
  J_le : VLe J (M * nuS G S)
  cone : MLe (stS G S J ϑ) (M * gtr G (stS G S J ϑ))
  nu_le : nuS G S ≤ M

/-- If the limit is strict for dust, the conditions hold near the limit, with one constant `M`. -/
theorem good_eventually {S₀ : Mat4} {J₀ : Vec4} (h : Law.dust.StrictAt mink S₀ J₀) :
    ∃ M ≥ 1, ∀ᶠ z : (Mat4 × Mat4 × Vec4) × ℝ in 𝓝 ((mink, S₀, J₀), 0), Good M z.1.1 z.1.2.1 z.1.2.2 z.2 := by
  have hL := mink_lorentzian
  have hd := hL.isUnit_det.ne_zero
  have hν : 0 < nuS mink S₀ := by have : gtr mink S₀ < 0 := h.mem
                                  unfold nuS; linarith
  have hst : stS mink S₀ J₀ 0 = Law.dust.A mink S₀ J₀ := by
    have h1 : Law.dust.κ (gtr mink S₀) = (nuS mink S₀)⁻¹ := by
      simp only [Law.κ, Law.w, Law.dust, nuS, add_zero]
      have : gtr mink S₀ ≠ 0 := by unfold nuS at hν; intro h; rw [h] at hν; simp at hν
      field_simp
    have h2 : Law.dust.p (gtr mink S₀) = 0 := rfl
    rw [Law.A, h1, h2, stS]; simp
  have htr : 0 < gtr mink (stS mink S₀ J₀ 0) := by
    rw [hst]; exact (trace_stress_pos_iff Law.dust hL h.timelike h.mem).2 h.flow
  set T₀ := gtr mink (stS mink S₀ J₀ 0) with hT₀
  set ν₀ := nuS mink S₀ with hν₀
  -- the limits
  have tG : Tendsto (fun z : (Mat4 × Mat4 × Vec4) × ℝ => z.1.1) (𝓝 ((mink, S₀, J₀), 0)) (𝓝 mink) :=
    (continuous_fst.comp continuous_fst).tendsto _
  have tS : Tendsto (fun z : (Mat4 × Mat4 × Vec4) × ℝ => z.1.2.1) (𝓝 ((mink, S₀, J₀), 0)) (𝓝 S₀) :=
    (continuous_fst.comp (continuous_snd.comp continuous_fst)).tendsto _
  have tJ : Tendsto (fun z : (Mat4 × Mat4 × Vec4) × ℝ => z.1.2.2) (𝓝 ((mink, S₀, J₀), 0)) (𝓝 J₀) :=
    (continuous_snd.comp (continuous_snd.comp continuous_fst)).tendsto _
  have tϑ : Tendsto (fun z : (Mat4 × Mat4 × Vec4) × ℝ => z.2) (𝓝 ((mink, S₀, J₀), 0)) (𝓝 0) := continuous_snd.tendsto _
  have tI := tendsto_matInv tG hd
  have tν : Tendsto (fun z : (Mat4 × Mat4 × Vec4) × ℝ => nuS z.1.1 z.1.2.1) (𝓝 ((mink, S₀, J₀), 0)) (𝓝 ν₀) :=
    (tendsto_gtr tG tS).neg
  have tip := tendsto_ip tG tJ tJ
  have tlen' : Tendsto (fun z : (Mat4 × Mat4 × Vec4) × ℝ => tlen z.1.1 z.1.2.2) (𝓝 ((mink, S₀, J₀), 0)) (𝓝 (tlen mink J₀)) :=
    tip.neg.sqrt
  have tst : Tendsto (fun z : (Mat4 × Mat4 × Vec4) × ℝ => stS z.1.1 z.1.2.1 z.1.2.2 z.2) (𝓝 ((mink, S₀, J₀), 0))
      (𝓝 (stS mink S₀ J₀ 0)) := by
    unfold stS
    exact (tS.sub (((tν.mul tϑ).div_const 3).smul tI)).sub
      (((tendsto_const_nhds.add ((tϑ.const_mul 4).div_const 3)).div tν hν.ne').smul (tendsto_dyad tJ))
  have ttr := tendsto_gtr tG tst
  -- the constant
  set M : ℝ := 1 + ∑ a, ∑ b, |mink a b| + ∑ a, ∑ b, |mink⁻¹ a b| + ∑ a, |J₀ a| / ν₀ + ∑ a, ∑ b, |stS mink S₀ J₀ 0 a b| / T₀ + ν₀
    with hM
  have s1 : ∀ (A : Mat4) (a b : Fin 4), |A a b| ≤ ∑ a, ∑ b, |A a b| := fun A a b =>
    (Finset.single_le_sum (f := fun b => |A a b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, |A a b|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))
  have p1 : ∀ A : Mat4, 0 ≤ ∑ a, ∑ b, |A a b| := fun A => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have p2 : 0 ≤ ∑ a, |J₀ a| / ν₀ := Finset.sum_nonneg fun _ _ => by positivity
  have p3 : 0 ≤ ∑ a, ∑ b, |stS mink S₀ J₀ 0 a b| / T₀ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have q1 := p1 mink
  have q2 := p1 mink⁻¹
  have b1 : ∀ a b, |mink a b| < M := fun a b => by have := s1 mink a b; linarith
  have b2 : ∀ a b, |mink⁻¹ a b| < M := fun a b => by have := s1 mink⁻¹ a b; linarith
  have b3 : ∀ a, |J₀ a| < M * ν₀ := fun a => by
    rw [← div_lt_iff₀ hν]
    have := Finset.single_le_sum (f := fun a => |J₀ a| / ν₀) (fun _ _ => by positivity) (Finset.mem_univ a)
    linarith
  have b4 : ∀ a b, |stS mink S₀ J₀ 0 a b| < M * T₀ := fun a b => by
    rw [← div_lt_iff₀ htr]
    have h1 := Finset.single_le_sum (f := fun b => |stS mink S₀ J₀ 0 a b| / T₀) (fun _ _ => by positivity) (Finset.mem_univ b)
    have h2 := Finset.single_le_sum (f := fun a => ∑ b, |stS mink S₀ J₀ 0 a b| / T₀)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a)
    linarith
  have b5 : ν₀ < M := by linarith
  refine ⟨M, by linarith, ?_⟩
  have hpd : (stS mink S₀ J₀ 0).PosDef := by rw [hst]; exact h.posDef
  have hfl : ν₀ < tlen mink J₀ := h.flow
  filter_upwards [tG.eventually (D2_lorentzian_eventually hL), tip.eventually (gt_mem_nhds h.timelike),
    tν.eventually (lt_mem_nhds hν), tst.eventually (G4c_posDef_eventually hpd), tν.eventually_lt tlen' hfl,
    eventually_all.2 fun a => eventually_all.2 fun b => (tendsto_entry tG a b).abs.eventually (gt_mem_nhds (b1 a b)),
    eventually_all.2 fun a => eventually_all.2 fun b => (tendsto_entry tI a b).abs.eventually (gt_mem_nhds (b2 a b)),
    eventually_all.2 fun a => (tendsto_coord tJ a).abs.eventually_lt (tν.const_mul M) (b3 a),
    eventually_all.2 fun a => eventually_all.2 fun b => (tendsto_entry tst a b).abs.eventually_lt (ttr.const_mul M) (b4 a b),
    tν.eventually (gt_mem_nhds b5)] with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h1, h2, h3, h4, h5, fun a b => (h6 a b).le, fun a b => (h7 a b).le, fun a => (h8 a).le, fun a b => (h9 a b).le, h10.le⟩

/-! ## 2. Back to the true scale -/

lemma nuS_smul (G S : Mat4) (δ : ℝ) : gtr G (δ • S) = -(δ * nuS G S) := by rw [gtr_smul, nuS]; ring

/-- The conditions in scaled form give the conditions for the isentrope `s = K`. -/
theorem strict_of_good {M : ℝ} (hM : 1 ≤ M) {G S : Mat4} {J : Vec4} {K δ : ℝ} (hK : K ∈ Set.Ioc (0:ℝ) 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hG : G.IsSymm) (hS : S.IsSymm) (hϑ : K * (δ * nuS G S) ^ (1 / 3 : ℝ) ≤ 1)
    (h : Good M G S J (K * (δ * nuS G S) ^ (1 / 3 : ℝ))) :
    (isen K hK.1.le).StrictAt G (δ • S) (δ • J) ∧ (isen K hK.1.le).Cl (3 * M) G (δ • S) (δ • J) ∧
      (isen K hK.1.le).w (gtr G (δ • S)) ≤ 3 * M ∧ (isen K hK.1.le).n (gtr G (δ • S)) ≤ 3 * M := by
  set ν := nuS G S with hν
  have hν0 : 0 < ν := h.nu_pos
  set m := δ * ν with hm
  have hm0 : 0 < m := mul_pos hδ hν0
  set ϑ := K * m ^ (1 / 3 : ℝ) with hϑd
  have hϑ0 : 0 ≤ ϑ := mul_nonneg hK.1.le (Real.rpow_nonneg hm0.le _)
  have ht : gtr G (δ • S) = -m := nuS_smul G S δ
  have hpow : K * m ^ (4 / 3 : ℝ) = m * ϑ := by
    have : m ^ (4 / 3 : ℝ) = m * m ^ (1 / 3 : ℝ) := by
      rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hm0, Real.rpow_one]
    rw [this, hϑd]; ring
  have hn : (isen K hK.1.le).n (-m) = m := neg_neg m
  have hp : (isen K hK.1.le).p (-m) = m * ϑ / 3 := by
    show K * (- -m) ^ (4 / 3 : ℝ) / 3 = _
    rw [neg_neg, hpow]
  have hw : (isen K hK.1.le).w (-m) = m * (1 + 4 * ϑ / 3) := by
    show (- -m + K * (- -m) ^ (4 / 3 : ℝ)) + K * (- -m) ^ (4 / 3 : ℝ) / 3 = _
    rw [neg_neg, hpow]; ring
  have hA : (isen K hK.1.le).A G (δ • S) (δ • J) = δ • stS G S J ϑ := by
    have hκ : (isen K hK.1.le).κ (-m) * δ ^ 2 = δ * ((1 + 4 * ϑ / 3) / ν) := by
      rw [Law.κ, hw, hn, hm]; field_simp
    rw [Law.A, ht, hp, dyad_smul, smul_smul, hκ, stS, ← hν, hm, smul_sub, smul_sub, smul_smul, smul_smul]
    congr 3; ring
  have hL := h.lor hG
  have hsym : (stS G S J ϑ).IsSymm := (hS.sub ((inv_isSymm hG).smul _)).sub ((dyad_isSymm J).smul _)
  have hlen : tlen G (δ • J) = δ * tlen G J := by
    rw [tlen, tlen, ip_smul_left, ip_smul_right, show -(δ * (δ * ip G J J)) = δ ^ 2 * -ip G J J by ring,
      Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
  have hms : m ≤ M := (mul_le_of_le_one_left hν0.le hδ1).trans h.nu_le
  have hgtr0 : 0 ≤ gtr G (stS G S J ϑ) := by
    have h1 := (abs_nonneg _).trans (h.cone 0 0)
    exact nonneg_of_mul_nonneg_right h1 (by linarith)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨h.g_le.mono (by linarith), h.inv_le.mono (by linarith), ?_, ?_⟩, ?_, ?_⟩
  · rw [ip_smul_left, ip_smul_right]
    exact mul_neg_of_pos_of_neg hδ (mul_neg_of_pos_of_neg hδ h.timelike)
  · show gtr G (δ • S) < 0
    rw [ht]; linarith
  · rw [hA]; exact (h.posDef hsym).smul hδ
  · rw [ht, hn, hlen]; exact mul_lt_mul_of_pos_left h.flow hδ
  · intro a
    rw [ht, hn, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hδ]
    calc δ * |J a| ≤ δ * (M * ν) := mul_le_mul_of_nonneg_left (h.J_le a) hδ.le
      _ = M * m := by rw [hm]; ring
      _ ≤ 3 * M * m := mul_le_mul_of_nonneg_right (by linarith) hm0.le
  · intro a b
    rw [hA, gtr_smul, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hδ]
    calc δ * |stS G S J ϑ a b| ≤ δ * (M * gtr G (stS G S J ϑ)) := mul_le_mul_of_nonneg_left (h.cone a b) hδ.le
      _ ≤ δ * (3 * M * gtr G (stS G S J ϑ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hgtr0) hδ.le
      _ = 3 * M * (δ * gtr G (stS G S J ϑ)) := by ring
  · rw [ht, hw]
    calc m * (1 + 4 * ϑ / 3) ≤ m * 3 := mul_le_mul_of_nonneg_left (by linarith) hm0.le
      _ ≤ 3 * M := by linarith
  · rw [ht, hn]; linarith

/-! ## 3. The theorem -/

/-- The conclusion of the package at one point, with the bound `K₀`. -/
def Concl (g : Pt 4 → Mat4) (j : Pt 4 → Vec4) (K₀ : ℝ) (x : Pt 4) : Prop :=
  ∀ (K : ℝ) (hK : K ∈ Set.Ioc (0:ℝ) 1), IsLorentzian (g x) ∧
    (isen K hK.1.le).StrictAt (g x) (energy std g x) (undens g j x) ∧ SCl std (isen K hK.1.le) K₀ g (undens g j) x ∧
    (isen K hK.1.le).w (trT std g x) ≤ K₀ ∧ (isen K hK.1.le).n (trT std g x) ≤ K₀

lemma Concl.mono {g : Pt 4 → Mat4} {j : Pt 4 → Vec4} {K₀ K₁ : ℝ} {x : Pt 4} (h : Concl g j K₀ x) (h0 : 1 ≤ K₀) (h1 : K₀ ≤ K₁) :
    Concl g j K₁ x := fun K hK => by
  obtain ⟨a, b, c, d, e⟩ := h K hK
  exact ⟨a, b, Law.Cl.mono c h0 h1 (Law.n_pos _ _ b.mem).le, d.trans h1, e.trans h1⟩

/-- Energy tensor and current in units of `δ`, as functions of `(t, z)`. -/
def SS (f : ℝ × ℝ → Mat4) (q : ℝ × ℝ) : Mat4 := jetT (GG f q) (PP f q) (QQ f q)
def HH (f : ℝ × ℝ → Mat4) (h : ℝ × ℝ → Vec4) (q : ℝ × ℝ) : Vec4 := (√|(GG f q).det|)⁻¹ • h q

lemma tendsto_SS {f : ℝ × ℝ → Mat4} {l : Filter (ℝ × ℝ)} {Q : Jet2} {T : Mat4}
    (h : Tendsto (fun q => (GG f q, PP f q, QQ f q)) l (𝓝 (mink, 0, Q))) (hT : jetT mink 0 Q = T) : Tendsto (SS f) l (𝓝 T) := by
  subst hT
  have hd : (mink, (0 : Jet1), Q).1.det ≠ 0 := mink_lorentzian.isUnit_det.ne_zero
  have h1 := (jetT_continuousAt hd).tendsto
  generalize hF : (fun z : Mat4 × Jet1 × Jet2 => jetT z.1 z.2.1 z.2.2) = F at h1
  have h3 : SS f = F ∘ fun q => (GG f q, PP f q, QQ f q) := by rw [← hF]; rfl
  rw [h3]
  exact h1.comp h

/-- The conclusion near one point `(0, z₀)` of the closed interval. -/
theorem concl_near {g : Pt 4 → Mat4} {j : Pt 4 → Vec4} {f : ℝ × ℝ → Mat4} {h : ℝ × ℝ → Vec4} {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁)
    (hτ₂ : 0 < τ₂) (hf : ContDiffOn ℝ ∞ f (strip τ₁)) (hg : ∀ x ∈ wedge, x 0 < τ₁ → g x = GG f (phi x))
    (hf0 : ∀ z ∈ Set.Ioo (-2:ℝ) 2, f (0, z) = limf z) (hh : ContinuousOn h (Set.Ico 0 τ₂ ×ˢ Set.Icc (-1) 1))
    (hj : ∀ x ∈ wedge, x 0 < τ₂ → j x = dl (x 0) • h (phi x)) (hh0 : ∀ z ∈ Set.Icc (-1:ℝ) 1, h (0, z) = limj z)
    (hs : ∀ x ∈ wedge, (g x).IsSymm) {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Icc (-1:ℝ) 1) :
    ∃ K₀ ≥ 1, ∀ᶠ q in 𝓝 ((0:ℝ), z₀), ∀ x ∈ wedge, phi x = q → Concl g j K₀ x := by
  have hz2 : z₀ ∈ Set.Ioo (-2:ℝ) 2 := ⟨by linarith [hz₀.1], by linarith [hz₀.2]⟩
  obtain ⟨hl1, hl2⟩ := limitStatement z₀ hz₀
  obtain ⟨M, hM, hgood⟩ := good_eventually hl2
  have hd := mink_lorentzian.isUnit_det.ne_zero
  set W : Set (ℝ × ℝ) := Set.Ico 0 τ₂ ×ˢ Set.Icc (-1) 1 with hW
  have hmW : ((0:ℝ), z₀) ∈ W := ⟨⟨le_rfl, hτ₂⟩, hz₀⟩
  -- the limits
  have t0 := (tendsto_jet hτ₁ hf hf0 hz2).mono_left (nhdsWithin_le_nhds (s := W))
  have tG : Tendsto (GG f) (𝓝[W] (0, z₀)) (𝓝 mink) := (continuous_fst.tendsto _).comp t0
  have tS : Tendsto (SS f) (𝓝[W] (0, z₀)) (𝓝 (limT z₀)) := tendsto_SS t0 hl1
  have tH : Tendsto (HH f h) (𝓝[W] (0, z₀)) (𝓝 (limj z₀)) := by
    have h1 : Tendsto h (𝓝[W] (0, z₀)) (𝓝 (limj z₀)) := by rw [← hh0 z₀ hz₀]; exact hh _ hmW
    have hdet : mink.det = -1 := by simp [mink, Matrix.det_diagonal, Fin.prod_univ_four]
    have h2 := ((tendsto_det tG).abs.sqrt.inv₀ (Real.sqrt_pos.2 (abs_pos.2 hd)).ne').smul h1
    rw [hdet, abs_neg, abs_one, Real.sqrt_one, inv_one, one_smul] at h2
    exact h2
  have tδ : Tendsto (fun q : ℝ × ℝ => dl q.1) (𝓝[W] (0, z₀)) (𝓝 0) :=
    tendsto_dl.comp ((continuous_fst.tendsto ((0:ℝ), z₀)).mono_left nhdsWithin_le_nhds)
  have tν : Tendsto (fun q => nuS (GG f q) (SS f q)) (𝓝[W] (0, z₀)) (𝓝 (nuS mink (limT z₀))) := (tendsto_gtr tG tS).neg
  have tϑ : Tendsto (fun q => (dl q.1 * nuS (GG f q) (SS f q)) ^ (1 / 3 : ℝ)) (𝓝[W] (0, z₀)) (𝓝 0) := by
    have h1 := (tδ.mul tν).rpow_const (p := (1 / 3 : ℝ)) (Or.inr (by norm_num))
    rwa [zero_mul, Real.zero_rpow (by norm_num)] at h1
  -- the neighbourhood
  rw [nhds_prod_eq] at hgood
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 hgood
  obtain ⟨r, hr, hb'⟩ := Metric.eventually_nhds_iff.1 hb
  have e1 := (tG.prodMk_nhds (tS.prodMk_nhds tH)).eventually ha
  have e2 := tϑ.eventually (gt_mem_nhds (lt_min hr one_pos))
  have e3 := tδ.eventually (gt_mem_nhds one_pos)
  have e4 : ∀ᶠ q : ℝ × ℝ in 𝓝 ((0:ℝ), z₀), q.1 < τ₁ ∧ q.1 < τ₂ :=
    ((continuous_fst.tendsto ((0:ℝ), z₀)).eventually (gt_mem_nhds hτ₁)).and
      ((continuous_fst.tendsto ((0:ℝ), z₀)).eventually (gt_mem_nhds hτ₂))
  refine ⟨3 * M, by linarith, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.1 (e1.and (e2.and e3)), e4] with q hq hq4 x hx hxq K hK
  subst hxq
  have ht0 : 0 < x 0 := hx.1
  have hqW : phi x ∈ W := ⟨⟨ht0.le, hq4.2⟩, ⟨(zet_mem hx).1.le, (zet_mem hx).2.le⟩⟩
  obtain ⟨k1, k2, k3⟩ := hq hqW
  have hgx := hg x hx hq4.1
  have hδ := dl_pos ht0
  have hG : (GG f (phi x)).IsSymm := hgx ▸ hs x hx
  -- the scaled conditions
  have hn0 : 0 < nuS (GG f (phi x)) (SS f (phi x)) := (hab k1 (hb' (by simpa using hr : dist (0:ℝ) 0 < r))).nu_pos
  set ρ := (dl (x 0) * nuS (GG f (phi x)) (SS f (phi x))) ^ (1 / 3 : ℝ) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (mul_pos hδ hn0).le _
  have hρ1 : ρ < min r 1 := k2
  have hKρ : K * ρ ≤ ρ := mul_le_of_le_one_left hρ0 hK.2
  have hKρ0 : 0 ≤ K * ρ := mul_nonneg hK.1.le hρ0
  have hgd : Good M (GG f (phi x)) (SS f (phi x)) (HH f h (phi x)) (K * ρ) := by
    refine hab k1 (hb' ?_)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hKρ0]
    exact (hKρ.trans_lt hρ1).trans_le (min_le_left _ _)
  have hL : IsLorentzian (g x) := by rw [hgx]; exact hgd.lor hG
  have hdet := hL.isUnit_det.ne_zero
  have hE : energy std g x = dl (x 0) • SS f (phi x) := energy_form hf hg hx hq4.1 hdet
  have hJ : undens g j x = dl (x 0) • HH f h (phi x) := by
    rw [undens, hj x hx hq4.2, hgx, smul_comm]; rfl
  have hSs : (SS f (phi x)).IsSymm := by
    have h1 : (energy std g x).IsSymm := energy_isSymm std (contDiffAt_form hf hg hx hq4.1)
      (by filter_upwards [isOpen_wedge.mem_nhds hx] with y hy using hs y hy) hdet
    rw [hE] at h1
    ext a b
    have h2 := h1.apply a b
    simp only [Matrix.smul_apply, smul_eq_mul] at h2
    exact mul_left_cancel₀ hδ.ne' h2
  have hfin := strict_of_good hM hK hδ k3.le hG hSs (hKρ.trans (hρ1.le.trans (min_le_right _ _))) hgd
  refine ⟨hL, ?_⟩
  unfold SCl trT
  rw [hE, hJ, hgx]
  exact hfin

/-- **Package 2 (Strict).** -/
theorem strictStatement : StrictStatement := by
  refine ⟨limitStatement, fun g j hg hj hs => ?_⟩
  obtain ⟨τ₁, hτ₁, f, hf, hgf, hf0⟩ := hg
  obtain ⟨τ₂, hτ₂, h, hh, hjh, hh0⟩ := hj
  have key : ∃ τ > 0, ∃ K₀ ≥ 1, ∀ x ∈ wedge, x 0 < τ → zet x ∈ Set.Icc (-1:ℝ) 1 → Concl g j K₀ x := by
    refine (isCompact_Icc (a := (-1:ℝ)) (b := 1)).induction_on
      (p := fun s => ∃ τ > 0, ∃ K₀ ≥ 1, ∀ x ∈ wedge, x 0 < τ → zet x ∈ s → Concl g j K₀ x) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, 1, le_rfl, fun x _ _ hx => absurd hx (Set.notMem_empty _)⟩
    · rintro s t hst ⟨τ, h1, K₀, h2, h3⟩
      exact ⟨τ, h1, K₀, h2, fun x hx hxt hxs => h3 x hx hxt (hst hxs)⟩
    · rintro s t ⟨τ, h1, K₀, h2, h3⟩ ⟨τ', h1', K₀', h2', h3'⟩
      refine ⟨min τ τ', lt_min h1 h1', max K₀ K₀', h2.trans (le_max_left _ _), fun x hx hxt hxs => ?_⟩
      rcases hxs with hxs | hxs
      · exact (h3 x hx (hxt.trans_le (min_le_left _ _)) hxs).mono h2 (le_max_left _ _)
      · exact (h3' x hx (hxt.trans_le (min_le_right _ _)) hxs).mono h2' (le_max_right _ _)
    · intro z₀ hz₀
      obtain ⟨K₀, h2, h3⟩ := concl_near hτ₁ hτ₂ hf hgf hf0 hh hjh hh0 hs hz₀
      rw [nhds_prod_eq] at h3
      obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 h3
      obtain ⟨τ, hτ, ha'⟩ := Metric.eventually_nhds_iff.1 ha
      refine ⟨{z | pb z}, mem_nhdsWithin_of_mem_nhds hb, τ, hτ, K₀, h2, fun x hx hxt hxs => ?_⟩
      refine hab (ha' ?_) hxs x hx rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hxt
  obtain ⟨τ, hτ, K₀, hK₀, h1⟩ := key
  exact ⟨τ, hτ, K₀, hK₀, fun K hK x hx hxt => h1 x hx hxt ⟨(zet_mem hx).1.le, (zet_mem hx).2.le⟩ K hK⟩

/-! ## 4. The hypotheses can be satisfied -/

lemma contDiff_limE : ContDiff ℝ ∞ limE := by unfold limE; fun_prop

/-- The limit itself, `η + α(4t/3) limf(z)`, has the form `MetricForm`. -/
theorem metricForm_lim : MetricForm fun x => mink + al (4 / 3 * x 0) • limf (zet x) := by
  have hE := contDiff_limE
  have h : ContDiff ℝ ∞ limf := by
    refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
    fin_cases a <;> fin_cases b <;> simp [limf, limk] <;> fun_prop
  exact ⟨1, one_pos, fun q => limf q.2, (h.comp contDiff_snd).contDiffOn, fun x _ _ => rfl, fun z _ => rfl⟩

/-- The same for the current. -/
theorem currentForm_lim : CurrentForm fun x => (al (4 / 3 * x 0) / x 0 ^ 4) • limj (zet x) := by
  have h : Continuous limj := by
    refine continuous_pi fun a => ?_
    fin_cases a <;> simp [limj] <;> fun_prop
  exact ⟨1, one_pos, fun q => limj q.2, (h.comp continuous_snd).continuousOn, fun x _ _ => rfl, fun z _ => rfl⟩

end Strict

/-- **Package 2 (Strict).** Every field of the form `MetricForm`, `CurrentForm` is a strict subsolution for all the isentropes
`0 < K ≤ 1`, for small times, with bounds that are uniform up to the boundary. -/
theorem strictStatement : StrictStatement := Strict.strictStatement

end Data
end Flexibility
