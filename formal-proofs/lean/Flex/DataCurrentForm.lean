import Flex.DataCurrentTools

/-!
# Package 4 (Current), part 2: `CurrentForm bj`

`bj = α(4t/3) t⁻⁴ h(t, x¹/σ)` in the mixing region with `h` continuous on `[0, 1/2) × [-1, 1]` and `h(0, z) = limj z`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Flexibility
namespace Data
namespace Cur

/-- `ψ` on the boundary of the mixing region. -/
def ps (t : ℝ) : ℝ := psi t (sig t)

lemma ps_eq (t : ℝ) : ps t = t * (16 + t) / 12 := by simp only [ps, psi, sig]; ring

lemma ps_pos {t : ℝ} (ht : 0 < t) : 0 < ps t := by rw [ps_eq]; positivity

lemma ps_inv (t : ℝ) : (ps t)⁻¹ = 12 / (t * (16 + t)) := by rw [ps_eq, inv_div]

/-- `α(ψ)/α(4t/3)`. -/
def Er (t : ℝ) : ℝ := Real.exp (3 / (4 * (16 + t)))

lemma al_ps {t : ℝ} (ht : 0 < t) : al (ps t) = al (4 / 3 * t) * Er t := by
  rw [al_eq (ps_pos ht), al_eq (by positivity), Er, ← Real.exp_add, ps_inv t]
  congr 1
  field_simp
  ring

def H0 (t : ℝ) : ℝ := 20 / (8 * Real.pi) *
  (2 * (1 - al (ps t)) * (12 / (16 + t)) ^ 2 * Er t + t ^ 2 * (Iq (ps t) / al (4 / 3 * t)))
def H1 (t : ℝ) : ℝ := (2 * (1 - al (ps t)) * ((12 / (16 + t)) ^ 4 - 2 * t * (12 / (16 + t)) ^ 3)
  - (12 / (16 + t)) ^ 4 * al (ps t)) * Er t / (8 * Real.pi)

lemma Mas_form {t : ℝ} (ht : 0 < t) : Mas (ps t) = al (4 / 3 * t) / t ^ 4 * H0 t * sig t := by
  have hA : al (4 / 3 * t) ≠ 0 := (al_pos (by positivity)).ne'
  have hpi := Real.pi_ne_zero
  have h16 : (16:ℝ) + t ≠ 0 := by positivity
  rw [Mas_eq, H0, dal, ps_inv t]
  nth_rewrite 2 [al_ps ht]
  generalize al (ps t) = B
  generalize Iq (ps t) = I
  generalize al (4 / 3 * t) = A at hA ⊢
  simp only [sig]
  field_simp

lemma mas_form {t : ℝ} (ht : 0 < t) : mas (ps t) = al (4 / 3 * t) / t ^ 4 * H1 t := by
  have hpi := Real.pi_ne_zero
  have h16 : (16:ℝ) + t ≠ 0 := by positivity
  have h1 : mas (ps t) = al (ps t) * (2 * (1 - al (ps t)) * ((ps t)⁻¹ ^ 4 - 2 * (ps t)⁻¹ ^ 3) - (ps t)⁻¹ ^ 4 * al (ps t))
      / (8 * Real.pi) := by simp only [mas, ddal, dal]; ring
  rw [h1, H1, ps_inv t]
  nth_rewrite 1 [al_ps ht]
  generalize al (ps t) = B
  field_simp

/-! ## Continuity -/

lemma ps_cont : Continuous ps := by unfold ps psi sig; fun_prop

lemma frac_cont : ContinuousOn (fun t : ℝ => 12 / (16 + t)) (Set.Ico 0 (1 / 2)) :=
  continuousOn_const.div (by fun_prop) fun t ht => by have := ht.1; positivity

lemma Er_cont : ContinuousOn Er (Set.Ico 0 (1 / 2)) :=
  Real.continuous_exp.comp_continuousOn (continuousOn_const.div (by fun_prop) fun t ht => by have := ht.1; positivity)

lemma ratio_cont : ContinuousOn (fun t : ℝ => t ^ 2 * (Iq (ps t) / al (4 / 3 * t))) (Set.Ico 0 (1 / 2)) := by
  intro t ht
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    have h1 : ContinuousWithinAt (fun t => t ^ 2 * (720 * ps t * Er t)) (Set.Ico 0 (1 / 2)) 0 :=
      ((continuousOn_id.pow 2).mul ((continuousOn_const.mul ps_cont.continuousOn).mul Er_cont)) 0 ht
    have h2 : Tendsto (fun t => t ^ 2 * (720 * ps t * Er t)) (𝓝[Set.Ico 0 (1 / 2)] 0) (𝓝 0) := by
      have := h1.tendsto; simpa using this
    have h5 : (fun t : ℝ => t ^ 2 * (Iq (ps t) / al (4 / 3 * t))) 0 = 0 := by simp
    unfold ContinuousWithinAt
    rw [h5]
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards with s
      exact mul_nonneg (sq_nonneg _) (div_nonneg (Iq_nonneg _) (al_nonneg _))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rcases hs.1.eq_or_lt with h3 | h3
      · rw [← h3]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hA : 0 < al (4 / 3 * s) := al_pos (by positivity)
        have h4 : ps s ≤ 1 := by rw [ps_eq]; nlinarith [hs.2]
        rw [div_le_iff₀ hA]
        calc _ ≤ 720 * ps s * al (ps s) := Iq_le (ps_pos h3).le h4
          _ = _ := by rw [al_ps h3]; ring
  · refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_id.pow 2).mul (((Iq_contDiff.continuous.comp ps_cont).continuousAt).div
      ((al_contDiff.continuous.comp (continuous_const.mul continuous_id)).continuousAt) ?_)
    exact (al_pos (by simpa using h0)).ne'

lemma H0_cont : ContinuousOn H0 (Set.Ico 0 (1 / 2)) :=
  continuousOn_const.mul ((((continuousOn_const.mul (continuousOn_const.sub
    (al_contDiff.continuous.comp ps_cont).continuousOn)).mul (frac_cont.pow 2)).mul Er_cont).add ratio_cont)

lemma H1_cont : ContinuousOn H1 (Set.Ico 0 (1 / 2)) := by
  have ha : ContinuousOn (fun t => al (ps t)) (Set.Ico 0 (1 / 2)) := (al_contDiff.continuous.comp ps_cont).continuousOn
  exact ((((continuousOn_const.mul (continuousOn_const.sub ha)).mul ((frac_cont.pow 4).sub
    ((continuousOn_const.mul continuousOn_id).mul (frac_cont.pow 3)))).sub ((frac_cont.pow 4).mul ha)).mul Er_cont).div_const _

/-- The factor `h`. -/
def hcur (q : ℝ × ℝ) : Vec4 := ![H0 q.1, (q.1 * H0 q.1 / 10 - (q.1 / 2 + 4) / 3 * H1 q.1) * q.2, 0, 0]

theorem currentForm_bj : CurrentForm bj := by
  refine ⟨1 / 2, by norm_num, hcur, ?_, ?_, ?_⟩
  · have hm : Set.MapsTo Prod.fst (Set.Ico (0:ℝ) (1 / 2) ×ˢ Set.Icc (-1:ℝ) 1) (Set.Ico 0 (1 / 2)) := fun q hq => hq.1
    have c0 := H0_cont.comp continuousOn_fst hm
    have c1 := H1_cont.comp continuousOn_fst hm
    refine continuousOn_pi.2 fun a => ?_
    fin_cases a
    · exact c0
    · exact (((continuousOn_fst.mul c0).div_const 10).sub
        ((((continuousOn_fst.div_const 2).add continuousOn_const).div_const 3).mul c1)).mul continuousOn_snd
    · exact continuousOn_const
    · exact continuousOn_const
  · intro x hx _
    have ht : 0 < x 0 := hx.1
    have hs : 0 < sig (x 0) := by unfold sig; positivity
    have h1 := Mas_form ht
    have h2 := mas_form ht
    simp only [ps] at h1 h2
    rw [bj, ite_eq_left hx, h1, h2]
    funext a
    fin_cases a
    · simp [hcur]; field_simp
    · simp [hcur, sig]; field_simp; ring
    · simp [hcur]
    · simp [hcur]
  · intro z _
    have h0 : ps 0 = 0 := by simp [ps_eq]
    have hE : Er 0 = Real.exp (3 / 64) := by simp only [Er]; norm_num
    have e0 : H0 0 = 45 / (16 * Real.pi) * Real.exp (3 / 64) := by
      simp only [H0, h0, hE, al_zero le_rfl]; field_simp; ring
    have e1 : H1 0 = 81 / (1024 * Real.pi) * Real.exp (3 / 64) := by
      simp only [H1, h0, hE, al_zero le_rfl]; field_simp; norm_num
    funext a
    fin_cases a
    · simp [hcur, limj, e0]
    · simp [hcur, limj, e1]; field_simp; ring
    · simp [hcur, limj]
    · simp [hcur, limj]

end Cur
end Data
end Flexibility
