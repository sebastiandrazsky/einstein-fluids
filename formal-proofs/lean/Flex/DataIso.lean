import Flex.DataCov
import Flex.DataAssemblySol

/-!
# The futures are not isometric, not even locally

`StreamsMeet.no_local_isometry`: let `K ≠ K'`. No `C²` map `Ψ` from an open set `A` that meets the mixing region of the solution with the
entropy `K` into the solution with the entropy `K'` satisfies `Ψ^*g_{K'} = g_K`. `Ψ` need not be injective, and nothing is assumed about the
fluid. So no open piece of the mixing region of one solution occurs in the other one, and the solutions are different space-times, not
one space-time in different coordinates.

Proof. Density and pressure are determined by the Einstein tensor (`fluidT_inj`), which is a tensor (`Cov.einstein_pull`); `n = ε - 3p`, and
`(ε - n) n^{-4/3}` is `K` in one mixing region, `K'` in the other one, while `p = 0` in the clouds and in the vacuum.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Data
open Shock Loc
namespace Iso
open Cov

lemma fderiv_mulVec {Ψ : Pt 4 → Pt 4} {x : Pt 4} (h : DifferentiableAt ℝ Ψ x) (v : Vec4) : fderiv ℝ Ψ x v = dM Ψ x *ᵥ v := by
  ext c
  have h1 : fderiv ℝ Ψ x v c = fderiv ℝ (fun y => Ψ y c) x v := by
    rw [fderiv_apply h]; rfl
  rw [h1, Loc.fderiv_eq_sum]
  show ∑ a, v a * pd std a (fun y => Ψ y c) x = ∑ a, dM Ψ x c a * v a
  exact Finset.sum_congr rfl fun a _ => by rw [mul_comm]; rfl

/-- A `C²` map with invertible derivative is open at `x`. -/
lemma image_mem {Ψ : Pt 4 → Pt 4} {A : Set (Pt 4)} (hA : IsOpen A) (hΨ : ContDiffOn ℝ 2 Ψ A) {x : Pt 4} (hx : x ∈ A)
    (hd : (dM Ψ x).det ≠ 0) : Ψ '' A ∈ 𝓝 (Ψ x) := by
  have h1 := hΨ.contDiffAt (hA.mem_nhds hx)
  have h2 := h1.hasStrictFDerivAt (by norm_num)
  have h3 : (fderiv ℝ Ψ x).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun w => ⟨(dM Ψ x)⁻¹ *ᵥ w, ?_⟩
    show fderiv ℝ Ψ x _ = w
    rw [fderiv_mulVec (h1.differentiableAt (by norm_num)), Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd),
      Matrix.one_mulVec]
  rw [← h2.map_nhds_eq_of_surj h3]
  exact image_mem_map (hA.mem_nhds hx)

/-- The boundary of the mixing region has no interior points. -/
lemma exists_off_edge {O : Set (Pt 4)} {y : Pt 4} (hO : O ∈ 𝓝 y) : ∃ z ∈ O, z ∈ wedge ∨ z ∉ wedgeC := by
  by_cases hy : y ∈ wedge ∨ y ∉ wedgeC
  · exact ⟨y, mem_of_mem_nhds hO, hy⟩
  push Not at hy
  obtain ⟨h1, h2, h3⟩ := hy
  have h4 : sig (y 0) ≤ |y 1| := by
    by_contra hc
    rw [not_le] at hc
    rcases h2.eq_or_lt with h0 | h0
    · rw [← h0] at hc
      have : sig 0 = 0 := by simp [sig]
      rw [this] at hc
      exact absurd (abs_nonneg _) (not_le.2 hc)
    · exact h1 ⟨h0, hc⟩
  set e : ℝ := if 0 ≤ y 1 then 1 else -1 with he
  have h5 : ∀ s : ℝ, 0 < s → |y 1 + s * e| = |y 1| + s := fun s hs => by
    rw [he]; split_ifs with h
    · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]; ring
    · rw [not_le] at h; rw [abs_of_neg h, abs_of_neg (by linarith)]; ring
  have hc : Continuous fun s : ℝ => y + Pi.single (1 : Fin 4) (s * e) := by
    refine continuous_const.add (continuous_pi fun i => ?_)
    by_cases hi : i = 1
    · subst hi; simpa only [Pi.single_eq_same] using continuous_mul_const e
    · simpa [Pi.single_apply, hi] using continuous_const
  have h6 : (fun s : ℝ => y + Pi.single (1 : Fin 4) (s * e)) ⁻¹' O ∈ 𝓝 (0:ℝ) := hc.continuousAt.preimage_mem_nhds (by simpa using hO)
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 h6
  refine ⟨_, hrO (show r / 2 ∈ Metric.ball (0:ℝ) r from ?_), Or.inr fun hw => ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  · have h7 := hw.2
    simp only [Pi.add_apply, Pi.single_apply, ite_true, show (0 : Fin 4) = 1 ↔ False by decide, ite_false, add_zero] at h7
    rw [h5 _ (by linarith)] at h7
    linarith

lemma dyad_mulVec (W : Mat4) (v : Vec4) : dyad (W *ᵥ v) = W * dyad v * Wᵀ := by
  ext a b
  simp only [dyad_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

lemma pull_ip (Ψ : Pt 4 → Pt 4) (g : Pt 4 → Mat4) (x : Pt 4) (v w : Vec4) :
    ip (pull Ψ g x) v w = ip (g (Ψ x)) (dM Ψ x *ᵥ v) (dM Ψ x *ᵥ w) := by
  unfold pull
  rw [ip, ip, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma pull_inv {Ψ : Pt 4 → Pt 4} (g : Pt 4 → Mat4) (x : Pt 4) :
    (pull Ψ g x)⁻¹ = (dM Ψ x)⁻¹ * (g (Ψ x))⁻¹ * ((dM Ψ x)⁻¹)ᵀ := by
  rw [pull, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

/-- The state of the gas as a function of `ε` and `p`. -/
lemma state {ε p n s : ℝ} (h : coldGas.At ε p n s) (hp : 0 < p) : n = ε - 3 * p ∧ s = (ε - n) * n ^ (-(4 / 3) : ℝ) := by
  rcases h with ⟨-, h1, h2⟩ | ⟨-, h1, -⟩
  · have h3 : p = (ε - n) / 3 := h1
    exact ⟨by linarith, h2⟩
  · exact absurd h1 hp.ne'

end Iso
open Iso Cov

/-- Outside the closed mixing region the pressure is zero. -/
lemma StreamsMeet.p_zero {b : ℝ} {g : ℝ → Pt 4 → Mat4} {f : ℝ → Fluid} (h : StreamsMeet b g f) {K : ℝ} (hK : K ∈ Set.Ioc (0:ℝ) 1)
    {x : Pt 4} (hx : x ∈ slab b) (hw : x ∉ wedgeC) : (f K).p x = 0 := by
  rcases le_or_gt (5 * |x 1| + 4 * x 0) 0 with h1 | h1
  · exact (h.gap K hK x hx h1).2.2.1
  · exact (h.clouds K hK x hx hw h1).2.2.1

/-- **The futures are not isometric, not even locally.** -/
theorem StreamsMeet.no_local_isometry {b : ℝ} {g : ℝ → Pt 4 → Mat4} {f : ℝ → Fluid} (h : StreamsMeet b g f) {K K' : ℝ}
    (hK : K ∈ Set.Ioc (0:ℝ) 1) (hK' : K' ∈ Set.Ioc (0:ℝ) 1) (hne : K ≠ K') {A : Set (Pt 4)} (hA : IsOpen A) (hAb : A ⊆ slab b)
    (hAw : (A ∩ wedge).Nonempty) {Ψ : Pt 4 → Pt 4} (hΨ : ContDiffOn ℝ 2 Ψ A) (hm : ∀ x ∈ A, Ψ x ∈ slab b) :
    ¬∀ x ∈ A, pull Ψ (g K') x = g K x := by
  intro hp
  have hS := h.sol K hK
  have hS' := h.sol K' hK'
  have hdet : ∀ x ∈ A, (dM Ψ x).det ≠ 0 := fun x hx h0 => by
    have h1 := (hS.lorentz x (hAb hx)).isUnit_det.ne_zero
    rw [← hp x hx, pullG_det, h0] at h1
    simp at h1
  obtain ⟨x₀, hx₀, hx₀w⟩ := hAw
  -- the set where both metrics are `C²`
  set W : Set (Pt 4) := A ∩ wedge with hW
  have hWo : IsOpen W := hA.inter Asm.isOpen_wedge
  have hWA : W ⊆ A := Set.inter_subset_left
  obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := exists_off_edge (image_mem hWo (hΨ.mono hWA) ⟨hx₀, hx₀w⟩ (hdet _ hx₀))
  set B : Set (Pt 4) := slab b ∩ (wedge ∪ wedgeCᶜ) with hB
  have hBo : IsOpen B := (Asm.isOpen_slab b).inter (Asm.isOpen_wedge.union Asm.isClosed_wedgeC.isOpen_compl)
  set A' : Set (Pt 4) := W ∩ Ψ ⁻¹' B with hA'
  have hA'o : IsOpen A' := (hΨ.mono hWA).continuousOn.isOpen_inter_preimage hWo hBo
  have hxA' : x ∈ A' := ⟨hx, hm x hx.1, hy⟩
  have hL : LMap A' B Ψ := ⟨hA'o, hBo, hΨ.mono fun z hz => hz.1.1, fun z hz => hz.2, fun z hz => hdet z hz.1.1⟩
  have g1 : ContDiffOn ℝ 2 (g K) A' := (h.inside K hK).1.mono fun z hz => ⟨hAb hz.1.1, hz.1.2⟩
  have g2 : ContDiffOn ℝ 2 (g K') B := by
    rintro z ⟨hz, hzw | hzw⟩
    · exact (((h.inside K' hK').1).contDiffAt (((Asm.isOpen_slab b).inter Asm.isOpen_wedge).mem_nhds ⟨hz, hzw⟩)).contDiffWithinAt
    · exact ((((h.smooth K' hK').1).contDiffAt (((Asm.isOpen_slab b).sdiff Asm.isClosed_wedgeC).mem_nhds ⟨hz, hzw⟩)).of_le
        (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt
  have hE := einstein_pull hL (fun z hz => ⟨(hS'.lorentz z hz.1).symm, (hS'.lorentz z hz.1).isUnit_det.ne_zero⟩) g2 g1
    (fun z hz => hp z hz.1.1) hxA'
  have hxb : x ∈ slab b := hAb hx.1
  have hyb : Ψ x ∈ slab b := hm x hx.1
  -- both energy tensors are those of the fluids
  have E := energy_of_einstein (h.einstein_eq K hK x hxb (Or.inl hx.2))
  have E' := energy_of_einstein (h.einstein_eq K' hK' (Ψ x) hyb hy)
  have hcon : pull Ψ (g K') =ᶠ[𝓝 x] g K := by filter_upwards [hA.mem_nhds hx.1] with z hz using hp z hz
  have h1 : energy std (pull Ψ (g K')) x = energy std (g K) x := (energy_congr std hcon).1
  set V := (dM Ψ x)⁻¹ with hV
  have h2 : energy std (pull Ψ (g K')) x = fluidT (g K x) ((f K').ε (Ψ x)) ((f K').p (Ψ x)) (V *ᵥ (f K').u (Ψ x)) := by
    have h3 : energy std (pull Ψ (g K')) x = V * energy std (g K') (Ψ x) * Vᵀ := by
      rw [energy, hE, energy, Matrix.mul_smul, Matrix.smul_mul]
    rw [h3, E', fluidT, fluidT, ← hp x hx.1, pull_inv, Iso.dyad_mulVec, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [h1, E] at h2
  have hu' : ip (g K x) (V *ᵥ (f K').u (Ψ x)) (V *ᵥ (f K').u (Ψ x)) = -1 := by
    rw [← hp x hx.1, pull_ip, Matrix.mulVec_mulVec, hL.mul_inv hxA', Matrix.one_mulVec]
    exact hS'.unit _ hyb
  obtain ⟨e1, e2⟩ := fluidT_inj (hS.lorentz x hxb) (hS.unit x hxb) hu' h2
  -- the entropy
  obtain ⟨-, p1, s1⟩ := h.hot K hK x ⟨hxb, hx.2⟩
  have p2 : 0 < (f K').p (Ψ x) := by rw [← e2]; exact p1
  have hyw : Ψ x ∈ wedge := hy.resolve_right fun hc => p2.ne' (h.p_zero hK' hyb hc)
  obtain ⟨-, -, s2⟩ := h.hot K' hK' (Ψ x) ⟨hyb, hyw⟩
  obtain ⟨n1, t1⟩ := state (hS.law x hxb) p1
  obtain ⟨n2, t2⟩ := state (hS'.law _ hyb) p2
  refine hne ?_
  rw [← s1, ← s2, t1, t2, n1, n2, e1, e2]

/-- **Near the contact**: no neighbourhood of the contact points in one solution is isometric to an open subset of
another one. `A` is a neighbourhood of a point with `x⁰ = x¹ = 0`. -/
theorem StreamsMeet.no_isometry_near_contact {b : ℝ} {g : ℝ → Pt 4 → Mat4} {f : ℝ → Fluid} (h : StreamsMeet b g f) {K K' : ℝ}
    (hK : K ∈ Set.Ioc (0:ℝ) 1) (hK' : K' ∈ Set.Ioc (0:ℝ) 1) (hne : K ≠ K') {A : Set (Pt 4)} (hA : IsOpen A) (hAb : A ⊆ slab b)
    {q : Pt 4} (hq : q ∈ A) (hq0 : q 0 = 0) (hq1 : q 1 = 0) {Ψ : Pt 4 → Pt 4} (hΨ : ContDiffOn ℝ 2 Ψ A) (hm : ∀ x ∈ A, Ψ x ∈ slab b) :
    ¬∀ x ∈ A, pull Ψ (g K') x = g K x := by
  refine h.no_local_isometry hK hK' hne hA hAb ?_ hΨ hm
  have hc : Continuous fun s : ℝ => q + Pi.single (0 : Fin 4) s := by
    refine continuous_const.add (continuous_pi fun i => ?_)
    by_cases hi : i = 0
    · subst hi; simpa only [Pi.single_eq_same] using continuous_id'
    · simpa [Pi.single_apply, hi] using continuous_const
  have h6 : (fun s : ℝ => q + Pi.single (0 : Fin 4) s) ⁻¹' A ∈ 𝓝 (0:ℝ) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hA.mem_nhds hq)
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 h6
  refine ⟨_, hrO (show r / 2 ∈ Metric.ball (0:ℝ) r from ?_), ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  · simp [hq0, hr]
  · simp [hq0, hq1, sig, hr]

/-- In particular the solutions as a whole are not isometric. -/
theorem StreamsMeet.not_isometric {b : ℝ} (hb : 0 < b) {g : ℝ → Pt 4 → Mat4} {f : ℝ → Fluid} (h : StreamsMeet b g f) {K K' : ℝ}
    (hK : K ∈ Set.Ioc (0:ℝ) 1) (hK' : K' ∈ Set.Ioc (0:ℝ) 1) (hne : K ≠ K') :
    ¬∃ Ψ : Pt 4 → Pt 4, ContDiffOn ℝ 2 Ψ (slab b) ∧ Set.BijOn Ψ (slab b) (slab b) ∧ ∀ x ∈ slab b, pull Ψ (g K') x = g K x := by
  rintro ⟨Ψ, h1, h2, h3⟩
  exact h.no_local_isometry hK hK' hne (Asm.isOpen_slab b) subset_rfl (wedge_nonempty hb) h1 h2.mapsTo h3

end Data
end Flexibility
