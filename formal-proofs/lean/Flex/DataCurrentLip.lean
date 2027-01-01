import Flex.DataCurrentForm

/-!
# Package 4 (Current), part 3: the Lipschitz stream function

`Ψ = G(t) x` for `|x| ≤ σ(t)`, `Ψ = ± Mas(ψ(t, |x|))` outside. It is Lipschitz on a box around the contact point, and
`bj = (∂_x Ψ, -∂_t Ψ)` off the two curves `x = ± σ(t)`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff NNReal
noncomputable section
namespace Flexibility
namespace Data
namespace Cur

/-! ## 1. A gluing lemma -/

/-- A function that is `C`-Lipschitz on two closed parts of a convex set is `C`-Lipschitz on the set. -/
lemma lip_glue {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K A B : Set E} (hK : Convex ℝ K) (hA : IsClosed A)
    (hB : IsClosed B) (hcov : K ⊆ A ∪ B) {f : E → ℝ} {C : ℝ≥0} (h1 : LipschitzOnWith C f (K ∩ A))
    (h2 : LipschitzOnWith C f (K ∩ B)) : LipschitzOnWith C f K := by
  have key : ∀ x ∈ K, ∀ y ∈ K, x ∈ A → y ∈ B → dist (f x) (f y) ≤ C * dist x y := by
    intro x hx y hy hxA hyB
    have hseg : segment ℝ x y ⊆ K := hK.segment_subset hx hy
    have hc : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
    obtain ⟨z, hz, hzA, hzB⟩ := isPreconnected_closed_iff.1 hc A B hA hB (hseg.trans hcov)
      ⟨x, left_mem_segment ℝ x y, hxA⟩ ⟨y, right_mem_segment ℝ x y, hyB⟩
    have hzK := hseg hz
    calc dist (f x) (f y) ≤ dist (f x) (f z) + dist (f z) (f y) := dist_triangle _ _ _
      _ ≤ C * dist x z + C * dist z y := add_le_add (h1.dist_le_mul x ⟨hx, hxA⟩ z ⟨hzK, hzA⟩)
          (h2.dist_le_mul z ⟨hzK, hzB⟩ y ⟨hy, hyB⟩)
      _ = C * dist x y := by rw [← mul_add, dist_add_dist_of_mem_segment hz]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rcases hcov hx with hxA | hxB <;> rcases hcov hy with hyA | hyB
  · exact h1.dist_le_mul x ⟨hx, hxA⟩ y ⟨hy, hyA⟩
  · exact key x hx y hy hxA hyB
  · rw [dist_comm, dist_comm x y]; exact key y hy x hx hyA hxB
  · exact h2.dist_le_mul x ⟨hx, hxB⟩ y ⟨hy, hyB⟩

lemma lip_congr {E : Type} [PseudoEMetricSpace E] {S T : Set E} {f F : E → ℝ} {C D : ℝ≥0} (h : LipschitzOnWith C F T)
    (hCD : C ≤ D) (hS : S ⊆ T) (he : ∀ q ∈ S, f q = F q) : LipschitzOnWith D f S := fun x hx y hy => by
  rw [he x hx, he y hy]; exact (h.weaken hCD) (hS hx) (hS hy)

/-! ## 2. The slope `G` of the stream function in the mixing region -/

def Gc (t : ℝ) : ℝ := Mas (ps t) / sig t
def dGc (t : ℝ) : ℝ := mas (ps t) * ((t / 2 + 4) / 3) / sig t - 2 / t * (Mas (ps t) / sig t)

lemma ps_abs {t : ℝ} (ht : |t| ≤ 1 / 2) : |ps t| ≤ 2 * |t| ∧ |ps t| ≤ 1 := by
  have h1 := abs_le.1 ht
  have h2 : |ps t| ≤ 2 * |t| := by
    rw [ps_eq, abs_div, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 16 + t by linarith), abs_of_pos (show (0:ℝ) < 12 by norm_num),
      div_le_iff₀ (by norm_num)]
    nlinarith [abs_nonneg t]
  exact ⟨h2, by linarith⟩

lemma ps_pow {t : ℝ} (ht : |t| ≤ 1 / 2) : ps t ^ 2 ≤ 4 * t ^ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (ps_abs ht).1 2
  rw [sq_abs, mul_pow, sq_abs] at h
  linarith

lemma Gc_bound {t : ℝ} (ht : |t| ≤ 1 / 2) : |Gc t| ≤ 320000000 * t ^ 2 := by
  rcases eq_or_ne t 0 with rfl | h0
  · simp [Gc, sig]
  have h1 := Mas_bound (ps_abs ht).2
  have h2 : ps t ^ 4 ≤ 16 * t ^ 4 := by
    calc ps t ^ 4 = (ps t ^ 2) ^ 2 := by ring
      _ ≤ (4 * t ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (ps_pow ht) 2
      _ = _ := by ring
  have h3 : 0 < sig t := by unfold sig; positivity
  rw [Gc, abs_div, abs_of_pos h3, div_le_iff₀ h3]
  calc _ ≤ 1000000 * ps t ^ 4 := h1
    _ ≤ 1000000 * (16 * t ^ 4) := by gcongr
    _ = _ := by unfold sig; ring

lemma dGc_bound {t : ℝ} (ht : |t| ≤ 1 / 2) : |dGc t| ≤ 1000000000 := by
  rcases eq_or_ne t 0 with rfl | h0
  · simp [dGc, sig]
  have h1 := mas_bound (ps_abs ht).2
  have h2 := ps_pow ht
  have h3 : 0 < sig t := by unfold sig; positivity
  have h4 := abs_le.1 ht
  have h5 : |mas (ps t) * ((t / 2 + 4) / 3) / sig t| ≤ 160000000 := by
    rw [abs_div, abs_of_pos h3, div_le_iff₀ h3, abs_mul]
    calc _ ≤ (1000000 * (4 * t ^ 2)) * 2 := by
            refine mul_le_mul (h1.trans (by gcongr)) ?_ (abs_nonneg _) (by positivity)
            rw [abs_le]; constructor <;> linarith
      _ = _ := by unfold sig; ring
  have h6 : |2 / t * (Mas (ps t) / sig t)| ≤ 320000000 := by
    have h7 := Gc_bound ht
    rw [Gc] at h7
    rw [abs_mul, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    have h8 : 0 < |t| := abs_pos.2 h0
    calc 2 / |t| * |Mas (ps t) / sig t| ≤ 2 / |t| * (320000000 * t ^ 2) := by gcongr
      _ = 640000000 * |t| := by rw [← sq_abs]; field_simp; norm_num
      _ ≤ _ := by linarith
  calc |dGc t| ≤ _ := abs_sub _ _
    _ ≤ 160000000 + 320000000 := add_le_add h5 h6
    _ ≤ _ := by norm_num

lemma ps_deriv (t : ℝ) : HasDerivAt ps ((t / 2 + 4) / 3) t := by
  have h : HasDerivAt (fun t : ℝ => t * (16 + t) / 12) ((1 * (16 + t) + t * 1) / 12) t :=
    (((hasDerivAt_id t).mul ((hasDerivAt_id t).const_add 16)).div_const 12)
  rw [show ps = fun t => t * (16 + t) / 12 from funext ps_eq]
  convert h using 1; ring

lemma sig_deriv (t : ℝ) : HasDerivAt sig (t / 10) t := by
  have h := (hasDerivAt_pow 2 t).div_const 20
  refine h.congr_deriv ?_
  norm_num; ring

lemma Gc_deriv {t : ℝ} (ht : |t| < 1 / 2) : HasDerivAt Gc (dGc t) t := by
  rcases eq_or_ne t 0 with rfl | h0
  · have h1 : dGc 0 = 0 := by simp [dGc, sig]
    have h2 : Gc 0 = 0 := by simp [Gc, sig]
    rw [h1, hasDerivAt_iff_tendsto_slope]
    have h3 : Tendsto (fun s : ℝ => 320000000 * |s|) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => 320000000 * |s| := by fun_prop
      have h4 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using h4
    refine squeeze_zero_norm' ?_ h3
    have h5 : ∀ᶠ s : ℝ in 𝓝[≠] 0, |s| < 1 / 2 :=
      nhdsWithin_le_nhds ((continuous_abs.tendsto (0:ℝ)).eventually (gt_mem_nhds (by simp)))
    filter_upwards [h5, self_mem_nhdsWithin] with s hs hs0
    have hs1 : 0 < |s| := abs_pos.2 hs0
    rw [slope_def_field, h2, sub_zero, sub_zero, Real.norm_eq_abs, abs_div, div_le_iff₀ hs1]
    calc _ ≤ _ := Gc_bound hs.le
      _ = _ := by rw [← sq_abs]; ring
  · have h3 : sig t ≠ 0 := by unfold sig; positivity
    have h := ((Mas_deriv (ps t)).comp t (ps_deriv t)).div (sig_deriv t) h3
    refine h.congr_deriv ?_
    simp only [dGc, Function.comp]
    simp only [sig] at h3 ⊢
    field_simp
    ring

lemma Gc_lip : LipschitzOnWith 1000000000 Gc (Set.Icc (-(2 / 5)) (2 / 5)) := by
  refine Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := dGc) (convex_Icc _ _) (fun t ht => ?_) fun t ht => ?_
  · exact (Gc_deriv (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).hasDerivWithinAt
  · rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    exact dGc_bound (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-! ## 3. The stream function -/

/-- The box around the contact point in the `(t, x)`-plane. -/
def box : Set (ℝ × ℝ) := Set.Icc (-(2 / 5)) (2 / 5) ×ˢ Set.Icc (-1) 1

lemma box_convex : Convex ℝ box := (convex_Icc _ _).prod (convex_Icc _ _)
lemma box_compact : IsCompact box := isCompact_Icc.prod isCompact_Icc

/-- The stream function. -/
def Ps (q : ℝ × ℝ) : ℝ := if |q.2| ≤ sig q.1 then Gc q.1 * q.2 else if 0 < q.2 then Mas (psi q.1 q.2) else -Mas (psi q.1 (-q.2))

lemma sig_nonneg (t : ℝ) : 0 ≤ sig t := by unfold sig; positivity

lemma Gc_sig (t : ℝ) : Gc t * sig t = Mas (psi t (sig t)) := by
  rcases eq_or_ne t 0 with rfl | h0
  · rw [Mas_zero (by simp [psi, sig])]; simp [sig]
  · exact div_mul_cancel₀ _ (by unfold sig; positivity)

lemma Ps_right {q : ℝ × ℝ} (h : sig q.1 ≤ q.2) : Ps q = Mas (psi q.1 q.2) := by
  have h0 := sig_nonneg q.1
  unfold Ps
  split_ifs with h1 h2
  · rw [abs_of_nonneg (h0.trans h)] at h1
    rw [le_antisymm h1 h, Gc_sig]
  · rfl
  · exact absurd (by rw [abs_of_nonneg (h0.trans h)]; linarith) h1

lemma Ps_left {q : ℝ × ℝ} (h : q.2 ≤ -sig q.1) : Ps q = -Mas (psi q.1 (-q.2)) := by
  have h0 := sig_nonneg q.1
  unfold Ps
  split_ifs with h1 h2
  · rw [abs_of_nonpos (by linarith)] at h1
    rw [show q.2 = -sig q.1 by linarith, neg_neg, ← Gc_sig, mul_neg]
  · linarith
  · rfl

lemma Ps_lip : ∃ C : ℝ≥0, LipschitzOnWith C Ps box := by
  have hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => Mas (psi q.1 q.2) := Mas_contDiff.comp (by unfold psi; fun_prop)
  have hF' : ContDiff ℝ ∞ fun q : ℝ × ℝ => -Mas (psi q.1 (-q.2)) := (Mas_contDiff.comp (by unfold psi; fun_prop)).neg
  obtain ⟨C₁, h1⟩ := (hF.contDiffOn (s := box)).exists_lipschitzOnWith (by simp) box_convex box_compact
  obtain ⟨C₃, h3⟩ := (hF'.contDiffOn (s := box)).exists_lipschitzOnWith (by simp) box_convex box_compact
  have h2 : LipschitzOnWith 2000000000 (fun q : ℝ × ℝ => Gc q.1 * q.2) box := by
    refine LipschitzOnWith.of_dist_le_mul fun q hq r hr => ?_
    have a1 := Gc_lip.dist_le_mul q.1 hq.1 r.1 hr.1
    have a2 : |Gc r.1| ≤ 1000000000 := by
      have hr1 : |r.1| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hr.1.1], by linarith [hr.1.2]⟩
      refine (Gc_bound hr1).trans ?_
      rw [← sq_abs]; nlinarith [abs_nonneg r.1]
    have a3 : |q.2| ≤ 1 := abs_le.2 hq.2
    have b1 : dist q.1 r.1 ≤ dist q r := by rw [Prod.dist_eq]; exact le_max_left _ _
    have b2 : dist q.2 r.2 ≤ dist q r := by rw [Prod.dist_eq]; exact le_max_right _ _
    rw [Real.dist_eq] at a1 b2 ⊢
    push_cast at a1 ⊢
    calc |Gc q.1 * q.2 - Gc r.1 * r.2| = |(Gc q.1 - Gc r.1) * q.2 + Gc r.1 * (q.2 - r.2)| := by ring_nf
      _ ≤ |Gc q.1 - Gc r.1| * |q.2| + |Gc r.1| * |q.2 - r.2| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (1000000000 * dist q r) * 1 + 1000000000 * dist q r :=
          add_le_add (mul_le_mul (a1.trans (by gcongr)) a3 (abs_nonneg _) (by positivity))
            (mul_le_mul a2 b2 (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  have cs : Continuous fun q : ℝ × ℝ => q.2 := continuous_snd
  set C : ℝ≥0 := max (max C₁ C₃) 2000000000
  have hc : Continuous fun q : ℝ × ℝ => sig q.1 := by unfold sig; fun_prop
  -- the right half
  have hr : LipschitzOnWith C Ps (box ∩ {q | 0 ≤ q.2}) := by
    refine lip_glue (A := {q : ℝ × ℝ | q.2 ≤ sig q.1}) (B := {q : ℝ × ℝ | sig q.1 ≤ q.2})
      (box_convex.inter (convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 0)) (isClosed_le cs hc)
      (isClosed_le hc cs) (fun q _ => le_total q.2 (sig q.1)) ?_ ?_
    · refine lip_congr h2 (le_max_right _ _) (fun q hq => hq.1.1) fun q hq => ?_
      have : |q.2| ≤ sig q.1 := by rw [abs_of_nonneg hq.1.2]; exact hq.2
      simp only [Ps, ite_eq_left this]
    · exact lip_congr h1 ((le_max_left _ _).trans (le_max_left _ _)) (fun q hq => hq.1.1) fun q hq => Ps_right hq.2
  have hl : LipschitzOnWith C Ps (box ∩ {q | q.2 ≤ 0}) := by
    refine lip_glue (A := {q : ℝ × ℝ | -sig q.1 ≤ q.2}) (B := {q : ℝ × ℝ | q.2 ≤ -sig q.1})
      (box_convex.inter (convex_halfSpace_le (LinearMap.snd ℝ ℝ ℝ).isLinear 0)) (isClosed_le hc.neg cs)
      (isClosed_le cs hc.neg) (fun q _ => le_total (-sig q.1) q.2) ?_ ?_
    · refine lip_congr h2 (le_max_right _ _) (fun q hq => hq.1.1) fun q hq => ?_
      have h4 : -sig q.1 ≤ q.2 := hq.2
      have : |q.2| ≤ sig q.1 := by rw [abs_of_nonpos hq.1.2]; linarith
      simp only [Ps, ite_eq_left this]
    · exact lip_congr h3 ((le_max_right _ _).trans (le_max_left _ _)) (fun q hq => hq.1.1) fun q hq => Ps_left hq.2
  exact ⟨C, lip_glue (A := {q : ℝ × ℝ | 0 ≤ q.2}) (B := {q : ℝ × ℝ | q.2 ≤ 0}) box_convex (isClosed_le continuous_const cs)
    (isClosed_le cs continuous_const) (fun q _ => le_total 0 q.2) hr hl⟩

/-- The stream function on `ℝ⁴`, extended to a Lipschitz function on the whole space. -/
lemma exists_stream : ∃ (C : ℝ≥0) (g : Pt 4 → ℝ), LipschitzWith C g ∧ ∀ x : Pt 4, (x 0, x 1) ∈ box → g x = Ps (x 0, x 1) := by
  obtain ⟨C, hC⟩ := Ps_lip
  obtain ⟨g, hg, hg1⟩ := hC.extend_real
  have hp : LipschitzWith 1 fun x : Pt 4 => (x 0, x 1) := by
    have := (LipschitzWith.eval (α := fun _ : Fin 4 => ℝ) 0).prodMk (LipschitzWith.eval (α := fun _ : Fin 4 => ℝ) 1)
    simpa using this
  exact ⟨C * 1, g ∘ fun x : Pt 4 => (x 0, x 1), hg.comp hp, fun x hx => (hg1 hx).symm⟩

end Cur
end Data
end Flexibility
