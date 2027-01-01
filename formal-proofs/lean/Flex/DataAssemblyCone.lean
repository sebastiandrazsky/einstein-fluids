import Flex.DataStatement

/-!
# Package 5 (Assembly), part 1: light cones near Minkowski space and the domain of dependence in the slab

If all components of `g - η` are at most `1/50`, causal vectors satisfy `|v^k| ≤ 2 |v⁰|`. Then `x⁰` is a time coordinate, and
every point of `slab b` with `x⁰ > -b/2` is in the domain of dependence of the hypersurface `x⁰ = -b/2`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Data
open Shock Loc
namespace Asm

lemma ip_mink (v : Vec4) : ip mink v v = -v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  simp [ip_eq_sum, mink, Matrix.diagonal_apply, Fin.sum_univ_four]
  ring

lemma ip_near {A : Mat4} {e : ℝ} (h : MLe (A - mink) e) (v : Vec4) :
    |ip A v v - ip mink v v| ≤ 4 * e * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
  have he : 0 ≤ e := (abs_nonneg _).trans (h 0 0)
  have h1 : ip A v v - ip mink v v = ∑ a, ∑ b, (A - mink) a b * (v a * v b) := by
    rw [ip_eq_sum, ip_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [Matrix.sub_apply]; ring
  have h2 : ∀ a b, |(A - mink) a b * (v a * v b)| ≤ e * ((v a ^ 2 + v b ^ 2) / 2) := fun a b => by
    rw [abs_mul]
    refine mul_le_mul (h a b) ?_ (abs_nonneg _) he
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (v a - v b), sq_nonneg (v a + v b)]
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => h2 a b)).trans ?_
  simp only [Fin.sum_univ_four]
  linarith

/-- **The light cones near Minkowski space.** -/
lemma cone_near {A : Mat4} (h : MLe (A - mink) (1 / 50)) {v : Vec4} (hv : ip A v v ≤ 0) (k : Fin 4) : |v k| ≤ 2 * |v 0| := by
  have h1 := abs_le.1 (ip_near h v)
  rw [ip_mink] at h1
  have h2 : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 ≤ 4 * v 0 ^ 2 := by nlinarith [h1.1, sq_nonneg (v 0)]
  have h3 : v k ^ 2 ≤ (2 * v 0) ^ 2 := by
    have := sq_nonneg (v 0); have := sq_nonneg (v 1); have := sq_nonneg (v 2); have := sq_nonneg (v 3)
    fin_cases k <;> simp <;> nlinarith
  have h4 := sq_le_sq.1 h3
  rwa [abs_mul, abs_two] at h4

lemma time_near {A : Mat4} (h : MLe (A - mink) (1 / 50)) {v : Vec4} (h0 : v 0 = 0) (hv : v ≠ 0) : 0 < ip A v v := by
  by_contra hcon
  refine hv (funext fun k => ?_)
  have := cone_near h (not_lt.1 hcon) k
  rw [h0, abs_zero, mul_zero] at this
  exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))

lemma continuous_sig : Continuous sig := by unfold sig; fun_prop

lemma isOpen_slab (b : ℝ) : IsOpen (slab b) :=
  (isOpen_lt (continuous_apply 0).abs continuous_const).inter
    (isOpen_lt ((continuous_apply 1).abs.add (continuous_const.mul (continuous_apply 0))) continuous_const)

lemma isOpen_wedge : IsOpen wedge :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt (continuous_apply 1).abs (continuous_sig.comp (continuous_apply 0)))

lemma isClosed_wedgeC : IsClosed wedgeC :=
  (isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le (continuous_apply 1).abs (continuous_sig.comp (continuous_apply 0)))

/-- **The domain of dependence in the slab.** -/
theorem slab_domain {b : ℝ} (hb : 0 < b) {g : Pt 4 → Mat4}
    (hcone : ∀ x ∈ slab b, ∀ v : Vec4, ip (g x) v v ≤ 0 → ∀ k, |v k| ≤ 2 * |v 0|) {p : Pt 4} (hp : p ∈ slab b)
    (h1 : -(b / 2) < p 0) : InDomainOfDependence (slab b) g {y | y ∈ slab b ∧ y 0 = -(b / 2)} p := by
  intro a c γ hac hc hγ hend
  by_contra hno
  push Not at hno
  have hcont : ContinuousOn γ (Set.Ioc a c) := fun s hs => by
    obtain ⟨-, v, hv, -⟩ := hγ s hs
    exact hv.continuousWithinAt
  have hcoord : ∀ k, ContinuousOn (fun s => γ s k) (Set.Ioc a c) := fun k => (continuous_apply k).comp_continuousOn hcont
  have hcI : c ∈ Set.Ioc a c := ⟨hac, le_rfl⟩
  have hIcc : ∀ {s}, s ∈ Set.Ioc a c → Set.Icc s c ⊆ Set.Ioc a c := fun {s} hs t ht => ⟨hs.1.trans_le ht.1, ht.2⟩
  -- the curve stays above the initial surface
  have hT : ∀ s ∈ Set.Ioc a c, -(b / 2) < γ s 0 := fun s hs => by
    by_contra hcon
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc hs.2 ((hcoord 0).mono (hIcc hs))
      (show -(b / 2) ∈ Set.Icc (γ s 0) (γ c 0) from ⟨not_lt.1 hcon, by rw [hc]; exact h1.le⟩)
    exact hno t (hIcc hs ht) ⟨(hγ t (hIcc hs ht)).1, ht'⟩
  -- monotone combinations
  have hmono : ∀ e : ℝ, |e| = 1 → ∀ k, MonotoneOn (fun t => 2 * γ t 0 + e * γ t k) (Set.Ioc a c) := fun e he k => by
    have hd : ∀ t ∈ Set.Ioo a c, ∃ v : Vec4, HasDerivAt (fun t => 2 * γ t 0 + e * γ t k) (2 * v 0 + e * v k) t ∧
        0 ≤ 2 * v 0 + e * v k := fun t ht => by
      have htI : t ∈ Set.Ioc a c := ⟨ht.1, ht.2.le⟩
      obtain ⟨hs, v, hv, hv1, hv2⟩ := hγ t htI
      have hv' := hasDerivAt_pi.1 (hv.hasDerivAt (Ioc_mem_nhds ht.1 ht.2))
      refine ⟨v, ((hv' 0).const_mul 2).add ((hv' k).const_mul e), ?_⟩
      have h4 := hcone _ hs v hv1 k
      rw [abs_of_pos hv2] at h4
      have h5 : |e * v k| = |v k| := by rw [abs_mul, he, one_mul]
      have := neg_abs_le (e * v k)
      linarith
    refine monotoneOn_of_deriv_nonneg (convex_Ioc a c) ?_ ?_ ?_
    · exact (continuousOn_const.mul (hcoord 0)).add (continuousOn_const.mul (hcoord k))
    · rw [interior_Ioc]
      intro t ht
      obtain ⟨v, hv, -⟩ := hd t ht
      exact hv.differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro t ht
      obtain ⟨v, hv, hv0⟩ := hd t ht
      rw [hv.deriv]; exact hv0
  have hup : ∀ s ∈ Set.Ioc a c, ∀ e : ℝ, |e| = 1 → ∀ k, 2 * γ s 0 + e * γ s k ≤ 2 * p 0 + e * p k := fun s hs e he k => by
    have := hmono e he k hs hcI hs.2
    simpa only [hc] using this
  -- the limit at `a`
  have hlim : ∀ e : ℝ, |e| = 1 → ∀ k, ∃ l, Tendsto (fun t => 2 * γ t 0 + e * γ t k) (𝓝[>] a) (𝓝 l) := fun e he k => by
    have hm : MonotoneOn (fun t => 2 * γ t 0 + e * γ t k) (Set.Ioo a c) := (hmono e he k).mono Set.Ioo_subset_Ioc_self
    refine ⟨_, hm.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hac) ⟨-(2 * b) - (2 * p 0 + -e * p k), ?_⟩⟩
    rintro _ ⟨t, ht, rfl⟩
    have htI : t ∈ Set.Ioc a c := ⟨ht.1, ht.2.le⟩
    have k1 := hT t htI
    have k2 := hup t htI (-e) (by rw [abs_neg, he]) k
    show -(2 * b) - (2 * p 0 + -e * p k) ≤ 2 * γ t 0 + e * γ t k
    linarith
  choose l₁ hl₁ using hlim 1 (by simp)
  choose l₂ hl₂ using hlim (-1) (by simp)
  set y : Pt 4 := fun k => (l₁ k - l₂ k) / 2 with hy
  have hl : Tendsto γ (𝓝[>] a) (𝓝 y) := tendsto_pi_nhds.2 fun k =>
    (((hl₁ k).sub (hl₂ k)).div_const 2).congr fun t => by ring
  have hlk := fun k => tendsto_pi_nhds.1 hl k
  have hev : ∀ᶠ t in 𝓝[>] a, t ∈ Set.Ioc a c := by
    filter_upwards [Ioo_mem_nhdsGT hac] with t ht using ⟨ht.1, ht.2.le⟩
  have y0 : -(b / 2) ≤ y 0 := ge_of_tendsto (hlk 0) (hev.mono fun t ht => (hT t ht).le)
  have y1 : ∀ e : ℝ, |e| = 1 → ∀ k, 2 * y 0 + e * y k ≤ 2 * p 0 + e * p k := fun e he k =>
    le_of_tendsto (((hlk 0).const_mul 2).add ((hlk k).const_mul e)) (hev.mono fun t ht => hup t ht e he k)
  obtain ⟨p1, p2⟩ := hp
  have p1' := abs_lt.1 p1
  have z0 := y1 1 (by simp) 0
  have z1 := y1 1 (by simp) 1
  have z2 := y1 (-1) (by simp) 1
  have q1 := le_abs_self (p 1)
  have q2 := neg_abs_le (p 1)
  have p2' : |p 1| + 2 * p 0 < 4 * b := p2
  refine hend ⟨y, ⟨?_, ?_⟩, hl⟩
  · exact abs_lt.2 ⟨by linarith, by linarith⟩
  · show |y 1| + 2 * y 0 < 4 * b
    have : |y 1| < 4 * b - 2 * y 0 := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith

end Asm
end Data
end Flexibility
