import Flex.BoundaryFar

/-!
# Boundary step, part 1d: the class of states, and the decomposition used in one stage

`L.Cl M g T J`: `|g|, |g⁻¹| ≤ M`, `|J| ≤ M n(t)`, `|A| ≤ M tr A`. These are the hypotheses of the bounds up to the
boundary. The class does not contain a lower bound for `n` or `w`.
-/

open Matrix MeasureTheory Filter
open scoped ContDiff Matrix.Norms.Elementwise Topology
noncomputable section
namespace Flexibility

/-- **The class of states with bound `M`**, at one point. -/
structure Law.Cl (L : Law) (M : ℝ) (g T : Mat4) (J : Vec4) : Prop where
  g_le : MLe g M
  inv_le : MLe g⁻¹ M
  J_le : VLe J (M * L.n (gtr g T))
  cone : MLe (L.A g T J) (M * gtr g (L.A g T J))

lemma Law.Cl.tr_nonneg {L : Law} {M : ℝ} {g T : Mat4} {J : Vec4} (h : L.Cl M g T J) (hM : 1 ≤ M) :
    0 ≤ gtr g (L.A g T J) := by
  have h1 := (abs_nonneg _).trans (h.cone 0 0)
  exact nonneg_of_mul_nonneg_right h1 (by linarith)

lemma Law.Cl.mono {L : Law} {M M' : ℝ} {g T : Mat4} {J : Vec4} (h : L.Cl M g T J) (hM : 1 ≤ M) (hMM : M ≤ M')
    (hn : 0 ≤ L.n (gtr g T)) : L.Cl M' g T J :=
  ⟨h.g_le.mono hMM, h.inv_le.mono hMM, h.J_le.mono (mul_le_mul_of_nonneg_right hMM hn),
    h.cone.mono (mul_le_mul_of_nonneg_right hMM (h.tr_nonneg hM))⟩

/-- Near a fluid the state is in the class with a bound that depends on the values only. -/
theorem cl_near (L : Law) {g T : Mat4} {J : Vec4} (hg : IsLorentzian g) {M τ e : ℝ} (hM : 1 ≤ M) (hτ : 0 < τ)
    (hMτ : 8 * M * τ ≤ 1) (hv : L.Val M g J (gtr g T)) (he : 16 * M * e ≤ τ) (hE : MLe (L.resid τ g T J) e) :
    L.Cl (3 * M ^ 4) g T J := by
  have hM0 : 0 < M := by linarith
  have hn := L.n_pos _ hv.mem
  have hτ1 : τ ≤ 1 := by nlinarith
  have hM4 : M ≤ M ^ 4 := by simpa using pow_le_pow_right₀ hM (show 1 ≤ 4 by norm_num)
  have hM2 : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have hM41 : 1 ≤ M ^ 4 := one_le_pow₀ hM
  have h3 : M ≤ 3 * M ^ 4 := by linarith
  have he0 : 0 ≤ e := (abs_nonneg _).trans (hE 0 0)
  have he1 : e ≤ τ := by nlinarith
  have htr : |gtr g (L.resid τ g T J)| ≤ τ := (hv.g_le.gtr hE).trans (by linarith)
  have hz := (G3_z_bounds L hg hM hτ hτ1 hv htr).2
  set n := L.n (gtr g T) with hndef
  have hni : (n ^ 2)⁻¹ ≤ M ^ 2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 hn.le) (inv_le_of_inv_le₀ hM0 hv.n_ge) 2
  have hA : L.A g T J = L.resid τ g T J + τ • (g⁻¹ + (n ^ 2)⁻¹ • dyad J) := by
    rw [Law.resid]; abel
  have hD : MLe (g⁻¹ + (n ^ 2)⁻¹ • dyad J) (2 * M ^ 4) := by
    refine (hv.inv_le.add (hv.J_le.dyad.smul _)).mono ?_
    rw [abs_of_pos (inv_pos.2 (by positivity))]
    have : (n ^ 2)⁻¹ * (M * M) ≤ M ^ 2 * (M * M) := mul_le_mul_of_nonneg_right hni (by positivity)
    calc M + (n ^ 2)⁻¹ * (M * M) ≤ M ^ 4 + M ^ 2 * (M * M) := add_le_add hM4 this
      _ = 2 * M ^ 4 := by ring
  have htrA : τ ≤ gtr g (L.A g T J) := by
    rw [hA, gtr_add, gtr_smul, gtr_add, gtr_smul, gtr_dyad, gtr_inv hg]
    have h1 : (n ^ 2)⁻¹ * ip g J J = -(-ip g J J / n ^ 2 - 1) - 1 := by field_simp; ring
    rw [h1]
    set z := -ip g J J / n ^ 2 - 1
    have h2 := (abs_le.1 htr).1
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    nlinarith
  refine ⟨hv.g_le.mono h3, hv.inv_le.mono h3, fun a => ?_, ?_⟩
  · have h1 : 1 ≤ M * n := by
      calc (1:ℝ) = M * M⁻¹ := (mul_inv_cancel₀ hM0.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hv.n_ge hM0.le
    calc |J a| ≤ M := hv.J_le a
      _ ≤ M * (M * n) := le_mul_of_one_le_right hM0.le h1
      _ = M ^ 2 * n := by ring
      _ ≤ 3 * M ^ 4 * n := mul_le_mul_of_nonneg_right (by linarith) hn.le
  · have h1 : MLe (L.A g T J) (3 * M ^ 4 * τ) := by
      rw [hA]
      refine (hE.add (hD.smul τ)).mono ?_
      rw [abs_of_pos hτ]
      nlinarith
    exact h1.mono (mul_le_mul_of_nonneg_left htrA (by positivity))

variable {m : ℕ} (P : Fin 4 → Pt m)

/-- The class for the state `(g,J)` at `x`. -/
def SCl (L : Law) (M : ℝ) (g : Pt m → Mat4) (J : Pt m → Vec4) (x : Pt m) : Prop :=
  L.Cl M (g x) (energy P g x) (J x)

/-- On compact sets a strict subsolution is in a class, `n, w` are bounded and bounded below, and `resid τ'` is positive
semidefinite with at least half of the trace of `A` for small `τ'`. -/
theorem cl_compact {L : Law} {Ω : Set (Pt m)} (hΩ : IsOpen Ω) {g : Pt m → Mat4} {J : Pt m → Vec4}
    (h : StrictSub P L Ω g J) {S : Set (Pt m)} (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    ∃ M τ₀ : ℝ, 1 ≤ M ∧ 0 < τ₀ ∧ ∀ x ∈ S, SCl P L M g J x ∧ L.Val M (g x) (J x) (trT P g x) ∧
      ∀ τ', 0 < τ' → τ' < τ₀ → τ' ≤ stw P L g x ∧ (L.resid τ' (g x) (energy P g x) (J x)).PosSemidef ∧
        gtr (g x) (stA P L g J x) / 2 ≤ gtr (g x) (L.resid τ' (g x) (energy P g x) (J x)) := by
  obtain ⟨sA, -, sn, sw, -⟩ := G4c_smooth P hΩ h
  obtain ⟨Mv, τv, v1, v2, hval⟩ := compact_values P hΩ h hS hSΩ
  have hMv0 : 0 < Mv := by linarith
  obtain ⟨B, b1, hB⟩ := G4c_bound hS (F := fun (i : Fin 4 × Fin 4) x => stA P L g J x i.1 i.2)
    fun i => (contDiffOn_entry sA i.1 i.2).continuousOn.mono hSΩ
  have htrp : ∀ x ∈ Ω, 0 < gtr (g x) (stA P L g J x) := fun x hx =>
    (trace_stress_pos_iff L (h.lorentz x hx) (h.strict x hx).timelike (h.strict x hx).mem).2 (h.strict x hx).flow
  obtain ⟨c, c0, hc⟩ := exists_pos_lower hS ((contDiffOn_gtr h.smooth_g sA).continuousOn.mono hSΩ)
    fun x hx => htrp x (hSΩ hx)
  have hB0 : 0 < B := by linarith
  set M : ℝ := Mv ^ 2 + B / c with hM
  have hMv2 : Mv ≤ Mv ^ 2 := by nlinarith
  have hBc : 0 < B / c := by positivity
  have hM1 : Mv ≤ M := by linarith
  have hMi : M⁻¹ ≤ Mv⁻¹ := inv_anti₀ hMv0 hM1
  refine ⟨M, min τv (min (c / 8) Mv⁻¹), by linarith, by positivity, fun x hx => ?_⟩
  have hxΩ := hSΩ hx
  obtain ⟨hv, hv'⟩ := hval x hx
  have hn := L.n_pos _ hv.mem
  refine ⟨⟨hv.g_le.mono hM1, hv.inv_le.mono hM1, fun a => ?_, fun a b => ?_⟩,
    ⟨hv.g_le.mono hM1, hv.inv_le.mono hM1, hv.J_le.mono hM1, hv.mem, hMi.trans hv.n_ge, hv.n_le.trans hM1,
      hMi.trans hv.w_ge, hv.w_le.trans hM1⟩, fun τ' h1 h2 => ⟨?_, (hv' τ' h1 (h2.trans_le (min_le_left _ _))).1, ?_⟩⟩
  · have h3 : 1 ≤ Mv * L.n (trT P g x) := by
      calc (1:ℝ) = Mv * Mv⁻¹ := (mul_inv_cancel₀ hMv0.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hv.n_ge hMv0.le
    calc |J x a| ≤ Mv := hv.J_le a
      _ ≤ Mv * (Mv * L.n (trT P g x)) := le_mul_of_one_le_right hMv0.le h3
      _ = Mv ^ 2 * L.n (trT P g x) := by ring
      _ ≤ M * L.n (trT P g x) := mul_le_mul_of_nonneg_right (by linarith) hn.le
  · have h3 := hB x hx (a, b)
    have h4 := hc x hx
    calc |stA P L g J x a b| ≤ B := h3
      _ = B / c * c := by field_simp
      _ ≤ B / c * gtr (g x) (stA P L g J x) := mul_le_mul_of_nonneg_left h4 hBc.le
      _ ≤ M * gtr (g x) (stA P L g J x) := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg Mv]) (htrp x hxΩ).le
  · exact (h2.le.trans ((min_le_right _ _).trans (min_le_right _ _))).trans hv.w_ge
  · have h3 : τ' ≤ c / 8 := h2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h4 : c ≤ gtr (g x) (stA P L g J x) := hc x hx
    have hjj := (h.strict x hxΩ).timelike
    have h5 : gtr (g x) (L.resid τ' (g x) (energy P g x) (J x)) = gtr (g x) (stA P L g J x)
        - τ' * (4 + ((L.n (gtr (g x) (energy P g x))) ^ 2)⁻¹ * ip (g x) (J x) (J x)) := by
      rw [Law.resid, gtr_sub, gtr_smul, gtr_add, gtr_smul, gtr_dyad, gtr_inv (h.lorentz x hxΩ)]
      simp only [Fintype.card_fin, Nat.cast_ofNat]; rfl
    have h6 : ((L.n (gtr (g x) (energy P g x))) ^ 2)⁻¹ * ip (g x) (J x) (J x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hjj.le
    have h7 := mul_nonpos_of_nonneg_of_nonpos h1.le h6
    rw [h5]
    linarith

lemma card_idx12' : Fintype.card Idx12 = 12 := by decide

/-- **The decomposition used in one stage, in units.** `L₀ ⊆ interior S₀`, `S₀ ⊆ S₁ ⊆ U ⊆ Ω`; the change is supported in
`S₂ ⊆ U`. The terms are indexed by the pieces of a fine partition (overlap `≤ 3^m`) and in every piece by the twelve terms
near a fluid and the 44 local terms. For a state of the class `M₁` at `x` the values are admissible with the bound
`K(M₁)` in the units `n(x), w(x)`. On `L₀` only the terms near a fluid are active, and they are `≤ K(M) √τ`. -/
theorem decomposition_scaled : ∃ (om : ℝ → ℝ → ℝ) (K : ℝ → ℝ), IsConst K ∧
    (∀ M τ, 1 ≤ M → 0 < τ → 0 < om M τ) ∧ ∀ (L : Law) (Ω U : Set (Pt m)) (g : Pt m → Mat4) (J : Pt m → Vec4)
    (L₀ S₀ S₁ : Set (Pt m)) (M τ : ℝ), IsOpen Ω → StrictSub P L Ω g J → IsCompact L₀ → IsCompact S₀ → IsCompact S₁ →
    L₀ ⊆ interior S₀ → S₀ ⊆ S₁ → S₁ ⊆ U → IsOpen U → U ⊆ Ω → 1 ≤ M → 0 < τ → K M * √τ ≤ 1 →
    (∀ x ∈ S₀, L.Val M (g x) (J x) (trT P g x) ∧ MLe (L.resid τ (g x) (energy P g x) (J x)) (om M τ)) →
    ∃ (N : ℕ) (S₂ : Set (Pt m)) (M' τ₀ : ℝ) (νl σl : Fin N → ℝ), IsCompact S₂ ∧ S₁ ⊆ S₂ ∧ S₂ ⊆ U ∧ 1 ≤ M' ∧ 0 < τ₀ ∧
      (∀ i, 0 < νl i ∧ 0 < σl i) ∧ (∀ x ∈ S₂, SCl P L M' g J x ∧ L.Val M' (g x) (J x) (trT P g x)) ∧
      ∀ τ', 0 < τ' → τ' < τ₀ → ∃ (θ : Pt m → ℝ) (f : Fin N × (Idx12 ⊕ Fin 44) → Pt m → Vec4)
        (C : Fin N × (Idx12 ⊕ Fin 44) → Pt m → ℝ),
        (∀ l, ContDiffOn ℝ ∞ (f l) Ω ∧ ContDiffOn ℝ ∞ (C l) Ω ∧ tsupport (C l) ⊆ S₂) ∧
        (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧ (∀ x ∈ S₁, θ x = 1) ∧
        (∀ l, ∀ x ∈ tsupport (C l), stn P L g x ≤ 2 * νl l.1 ∧ νl l.1 ≤ 2 * stn P L g x ∧ stw P L g x ≤ 2 * σl l.1 ∧
          σl l.1 ≤ 2 * stw P L g x) ∧
        (∀ (x : Pt m) (s : Finset (Fin N × (Idx12 ⊕ Fin 44))), (∀ l ∈ s, x ∈ tsupport (C l)) →
          s.card ≤ 3 ^ m * 56) ∧
        (∀ x ∈ S₂, L.bfun τ' (trT P g x) • ∑ l, C l x • dyad (f l x)
            = θ x • L.resid τ' (g x) (energy P g x) (J x) ∧
          (∀ M₁, 1 ≤ M₁ → SCl P L M₁ g J x → HAdmN (K M₁) (stn P L g x) (stw P L g x) (g x) (J x)
            (L.bfun τ' (trT P g x)) (fun l => x ∈ tsupport (C l)) (fun l => f l x) (fun l => C l x)) ∧
          τ' ≤ stw P L g x ∧ (L.resid τ' (g x) (energy P g x) (J x)).PosSemidef ∧
          gtr (g x) (stA P L g J x) / 2 ≤ gtr (g x) (L.resid τ' (g x) (energy P g x) (J x))) ∧
        (∀ x ∈ S₀, SCl P L (K M) g J x) ∧
        ∀ x ∈ L₀, ∀ l, x ∈ tsupport (C l) →
          |ip (g x) ((stn P L g x)⁻¹ • J x) (f l x)| + √((stn P L g x ^ 2)⁻¹ * C l x) ≤ K M * √τ := by
  classical
  obtain ⟨om, K₁, hK₁, hom, hnd⟩ := near_scaled
  have hK₁0 : ∀ M, 0 < K₁ M := fun M => by have := hK₁.2 M; linarith
  refine ⟨fun M τ => min (om M τ) (τ / (16 * M)), fun M => 200 * (max M 1) ^ 4 * K₁ M, ⟨fun M M' h => ?_, fun M => ?_⟩,
    fun M τ hM hτ => ?_, ?_⟩
  · have h1 := hK₁.1 h
    have h2 := max_le_max_right (1:ℝ) h
    have h3 : (0:ℝ) ≤ max M 1 := by positivity
    show 200 * (max M 1) ^ 4 * K₁ M ≤ 200 * (max M' 1) ^ 4 * K₁ M'
    exact mul_le_mul (by gcongr) h1 (hK₁0 M).le (by positivity)
  · have h1 := hK₁.2 M
    have h2 : (1:ℝ) ≤ (max M 1) ^ 4 := one_le_pow₀ (le_max_right _ _)
    show 1 ≤ 200 * (max M 1) ^ 4 * K₁ M
    exact one_le_mul_of_one_le_of_one_le (by linarith) h1
  · have : 0 < M := by linarith
    exact lt_min (hom M τ hM hτ) (by positivity)
  intro L Ω U g J L₀ S₀ S₁ M τ hΩ h hL₀ hS₀ hS₁ h01 h02 h03 hU hUΩ hM hτ hsmall hnear
  have hM0 : 0 < M := by linarith
  have hMmax : max M 1 = M := max_eq_left hM
  have hKge : ∀ M₁, 1 ≤ M₁ → 200 * M₁ ^ 4 ≤ 200 * (max M₁ 1) ^ 4 * K₁ M₁ := fun M₁ h1 => by
    rw [max_eq_left h1]; exact le_mul_of_one_le_right (by positivity) (hK₁.2 _)
  have hM4 : (1:ℝ) ≤ M ^ 4 := one_le_pow₀ hM
  have hMM4 : M ≤ M ^ 4 := by simpa using pow_le_pow_right₀ hM (show 1 ≤ 4 by norm_num)
  have hsq0 := Real.sqrt_nonneg τ
  have hKM : M * K₁ M ≤ 200 * (max M 1) ^ 4 * K₁ M := by
    rw [hMmax]; exact mul_le_mul_of_nonneg_right (by linarith) (hK₁0 M).le
  have hsm₁ : K₁ M * √τ ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hsq0) hsmall
    exact (le_mul_of_one_le_left (hK₁0 M).le hM).trans hKM
  have hsm₂ : 200 * M ^ 4 * √τ ≤ 1 := (mul_le_mul_of_nonneg_right (hKge M hM) hsq0).trans hsmall
  have hsqle : √τ ≤ 1 := by nlinarith
  have hMτ : 8 * M * τ ≤ 1 := by
    have h1 : τ = √τ * √τ := (Real.mul_self_sqrt hτ.le).symm
    have h2 : 8 * M * √τ ≤ 1 := by nlinarith
    calc 8 * M * τ = (8 * M * √τ) * √τ := by rw [mul_assoc (8 * M), ← h1]
      _ ≤ 1 * 1 := mul_le_mul h2 hsqle hsq0 zero_le_one
      _ = 1 := one_mul 1
  have hdet : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (h.lorentz x hx).isUnit_det.ne_zero
  have hE := contDiffOn_energy P hΩ h.smooth_g hdet
  -- cutoff functions
  obtain ⟨θ, t1, t2, t3, t4, V₁, -, t6, t7⟩ := exists_cutoff hS₁ hU h03
  obtain ⟨ζ, z1, z2, z3, z4, V₀, z5, z6, z7⟩ := exists_cutoff hL₀ (isOpen_interior (s := S₀)) h01
  obtain ⟨ξ, x1, x2, x3, x4, V₂, -, x6, x7⟩ := exists_cutoff z3 (isOpen_interior (s := S₀)) z4
  set S₂ := tsupport θ with hS₂
  have hS₂Ω : S₂ ⊆ Ω := t4.trans hUΩ
  have hS₁θ : S₁ ⊆ S₂ := fun x hx => subset_tsupport _ (by simp [t7 x (t6 hx)])
  obtain ⟨N, χ, ff, cc, νl, σl, τf, f1, c1, c2, c3, c4, c5, c6, c7, hfar⟩ := far_scaled P hΩ h t3 hS₂Ω
  obtain ⟨Mv, τv, v1, v2, hval⟩ := cl_compact P hΩ h t3 hS₂Ω
  refine ⟨N, S₂, Mv, min (τ / 2) (min τf τv), νl, σl, t3, hS₁θ, t4, v1, by positivity, c6,
    fun x hx => ⟨(hval x hx).1, (hval x hx).2.1⟩, fun τ' hτ' hτ'0 => ?_⟩
  have q1 : τ' ≤ τ / 2 := (hτ'0.trans_le (min_le_left _ _)).le
  have q2 : τ' < τf := hτ'0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have q3 : τ' < τv := hτ'0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hU₀ : interior S₀ ⊆ Ω := interior_subset.trans (h02.trans (h03.trans hUΩ))
  obtain ⟨fn, Cn, n1, n2⟩ := hnd L m (interior S₀) g (energy P g) J M τ τ' isOpen_interior (h.smooth_g.mono hU₀)
    (hE.1.mono hU₀) (h.smooth_J.mono hU₀)
    (fun x hx => ⟨h.lorentz x (hU₀ hx), (h.strict x (hU₀ hx)).timelike, energy_isSymm P
      (((h.smooth_g.contDiffAt (hΩ.mem_nhds (hU₀ hx)))).of_le (WithTop.coe_le_coe.2 le_top))
      (by filter_upwards [hΩ.mem_nhds (hU₀ hx)] with y hy using (h.lorentz y hy).symm) (hdet x (hU₀ hx))⟩)
    hM hτ hsm₁ (fun x hx => ⟨(hnear x (interior_subset hx)).1, (hnear x (interior_subset hx)).2.mono (min_le_left _ _)⟩)
    hτ' q1
  -- the terms
  let R : Pt m → Mat4 := fun x => L.resid τ' (g x) (energy P g x) (J x)
  let β : Pt m → ℝ := fun x => L.bfun τ' (trT P g x)
  obtain ⟨sR, sβ⟩ := (G4b_smooth P hΩ h).2.2 τ'
  let f : Fin N × (Idx12 ⊕ Fin 44) → Pt m → Vec4 := fun l => Sum.elim (fun k x => ξ x • fn k x) (fun k _ => ff l.1 k) l.2
  let C : Fin N × (Idx12 ⊕ Fin 44) → Pt m → ℝ := fun l x => χ l.1 x * (θ x *
    Sum.elim (fun k => ζ x * Cn k x) (fun k => (1 - ζ x) * (cc l.1 k (R x) / β x)) l.2)
  have hsχ : ∀ l, tsupport (C l) ⊆ tsupport (χ l.1) := fun l => closure_mono fun y hy => left_ne_zero_of_mul hy
  have hsθ : ∀ l, tsupport (C l) ⊆ S₂ := fun l => closure_mono fun y hy =>
    left_ne_zero_of_mul (right_ne_zero_of_mul hy)
  have hsζ : ∀ i k, tsupport (C (i, Sum.inl k)) ⊆ tsupport ζ := fun i k => closure_mono fun y hy =>
    left_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hy))
  have hξ : ∀ x ∈ tsupport ζ, ξ x = 1 := fun x hx => x7 x (x6 hx)
  have hnpos : ∀ x ∈ Ω, 0 < stn P L g x := fun x hx => L.n_pos _ (h.strict x hx).mem
  have hwpos : ∀ x ∈ Ω, 0 < stw P L g x := fun x hx => L.w_pos (h.strict x hx).mem
  have hβ0 : ∀ x ∈ Ω, 0 < β x := fun x hx => div_pos (add_pos (hwpos x hx) hτ') (pow_pos (hnpos x hx) 2)
  -- the identity in one piece
  have hid1 : ∀ i, ∀ x ∈ S₂, β x • ∑ k, C (i, k) x • dyad (f (i, k) x) = χ i x • θ x • R x := by
    intro i x hx
    by_cases hχ : x ∈ tsupport (χ i)
    · have h1 := ((hfar i x hx hχ).2.2 τ' hτ' q2).1
      have h2 : ζ x • R x = β x • ∑ k, (ζ x * Cn k x) • dyad (ξ x • fn k x) := by
        by_cases h3 : x ∈ tsupport ζ
        · have h4 := (n2 x (z4 h3)).1
          show ζ x • L.resid τ' (g x) (energy P g x) (J x) = _
          rw [h4, hξ x h3]
          simp only [one_smul, mul_smul, ← Finset.smul_sum]
          rw [smul_comm]
          rfl
        · have h5 : ζ x = 0 := image_eq_zero_of_notMem_tsupport h3
          simp [h5]
      have h6 : (1 - ζ x) • R x = β x • ∑ k, ((1 - ζ x) * (cc i k (R x) / β x)) • dyad (ff i k) := by
        conv_lhs => rw [show R x = ∑ k, cc i k (R x) • dyad (ff i k) from h1]
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul, smul_smul]; congr 1
        have := (hβ0 x (hS₂Ω hx)).ne'
        field_simp
      have h7 : R x = ζ x • R x + (1 - ζ x) • R x := by rw [← add_smul]; simp
      rw [Fintype.sum_sum_type]
      simp only [f, C, Sum.elim_inl, Sum.elim_inr]
      simp only [mul_smul (χ i x), mul_smul (θ x), ← Finset.smul_sum]
      rw [← smul_add, ← smul_add, smul_comm (β x) (χ i x), smul_comm (β x) (θ x), smul_add (β x), ← h2, ← h6, ← h7]
    · have h1 : χ i x = 0 := image_eq_zero_of_notMem_tsupport hχ
      simp [C, h1]
  have hid : ∀ x ∈ S₂, β x • ∑ l, C l x • dyad (f l x) = θ x • R x := fun x hx => by
    rw [Fintype.sum_prod_type, Finset.smul_sum, Finset.sum_congr rfl fun i _ => hid1 i x hx, ← Finset.sum_smul,
      c3 x hx, one_smul]
  have hC0 : ∀ l, ∀ x ∈ S₂, 0 ≤ C l x := by
    rintro ⟨i, k⟩ x hx
    by_cases hχ : x ∈ tsupport (χ i)
    · refine mul_nonneg (c2 i x) (mul_nonneg (t2 x).1 ?_)
      rcases k with k | k
      · by_cases h1 : x ∈ tsupport ζ
        · exact mul_nonneg (z2 x).1 ((n2 x (z4 h1)).2 k).1
        · simp [image_eq_zero_of_notMem_tsupport h1]
      · exact mul_nonneg (by linarith [(z2 x).2])
          (div_nonneg (((hfar i x hx hχ).2.2 τ' hτ' q2).2 k) (hβ0 x (hS₂Ω hx)).le)
    · simp [C, image_eq_zero_of_notMem_tsupport hχ]
  have hS₀S₂ : S₀ ⊆ S₂ := h02.trans hS₁θ
  refine ⟨θ, f, C, ?_, t2, fun x hx => t7 x (t6 hx), fun l x hx => (hfar l.1 x (hsθ l hx) (hsχ l hx)).1, ?_,
    fun x hx => ⟨hid x hx, fun M₁ hM₁ hcl => ?_, (hval x hx).2.2 τ' hτ' q3⟩, fun x hx => ?_, fun x hx => ?_⟩
  · rintro ⟨i, k | k⟩
    · refine ⟨(contDiff_cutoff_smul isOpen_interior x1 x4 (n1 k).1).contDiffOn, ?_, hsθ _⟩
      have h1 := (contDiff_cutoff_smul isOpen_interior z1 z4 (n1 k).2)
      exact ((c1 i).mul (t1.mul h1)).contDiffOn
    · refine ⟨contDiffOn_const, ?_, hsθ _⟩
      exact (c1 i).contDiffOn.mul (t1.contDiffOn.mul ((contDiffOn_const.sub z1.contDiffOn).mul
        (((c5 i k).comp_contDiffOn sR).div sβ fun x hx => (hβ0 x hx).ne')))
  · -- the number of active terms
    intro x s hs
    have h1 : s ⊆ (s.image Prod.fst) ×ˢ (Finset.univ : Finset (Idx12 ⊕ Fin 44)) := fun l hl =>
      Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hl, Finset.mem_univ _⟩
    have h2 : (s.image Prod.fst).card ≤ 3 ^ m := c4 x _ fun i hi => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hi
      exact hsχ l (hs l hl)
    calc s.card ≤ _ := Finset.card_le_card h1
      _ = (s.image Prod.fst).card * 56 := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_sum, card_idx12', Fintype.card_fin]
      _ ≤ _ := Nat.mul_le_mul_right _ h2
  · -- admissible values in units
    have hxΩ := hS₂Ω hx
    have hn := hnpos x hxΩ
    have hw := hwpos x hxΩ
    have hM₁0 : 0 < M₁ := by linarith
    have hM14 : (1:ℝ) ≤ M₁ ^ 4 := one_le_pow₀ hM₁
    have hM12 : M₁ ^ 2 ≤ M₁ ^ 4 := pow_le_pow_right₀ hM₁ (by norm_num)
    have hM11 : M₁ ≤ M₁ ^ 4 := by simpa using pow_le_pow_right₀ hM₁ (show 1 ≤ 4 by norm_num)
    obtain ⟨-, -, hv⟩ := hval x hx
    obtain ⟨r1, -, r3⟩ := hv τ' hτ' q3
    set B := 200 * (max M₁ 1) ^ 4 * K₁ M₁ with hB
    have hB0 : 200 * M₁ ^ 4 ≤ B := hKge M₁ hM₁
    have hB1 : M₁ ≤ B := by linarith
    have hB2 : 2 ≤ B := by linarith
    have hB3 : 200 * M₁ ≤ B := by linarith
    have hB4 : 4 * M₁ ^ 2 ≤ B := by linarith
    have hBi : B⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hB2
    have hb : stn P L g x ^ 2 * (stw P L g x)⁻¹ * β x = 1 + τ' / stw P L g x := by
      show L.n (trT P g x) ^ 2 * (L.w (trT P g x))⁻¹ * ((L.w (trT P g x) + τ') / L.n (trT P g x) ^ 2) = 1 + τ' / L.w (trT P g x)
      have h1 : L.n (trT P g x) ≠ 0 := hn.ne'
      have h2 : L.w (trT P g x) ≠ 0 := hw.ne'
      field_simp
    have hb2 : τ' / stw P L g x ≤ 1 := (div_le_one hw).2 r1
    have hb3 : 0 ≤ τ' / stw P L g x := by positivity
    have hn2 : 0 < (stn P L g x ^ 2)⁻¹ := by positivity
    refine ⟨h.lorentz x hxΩ, hcl.g_le.mono hB1, hcl.inv_le.mono hB1, fun a => ?_, ?_, ?_, ?_, ?_,
      fun l => mul_nonneg hn2.le (hC0 l x hx),
      fun l hl => by simp only [image_eq_zero_of_notMem_tsupport hl, mul_zero], ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hn), inv_mul_le_iff₀ hn, mul_comm]
      exact (hcl.J_le a).trans (mul_le_mul_of_nonneg_right hB1 hn.le)
    · rintro ⟨i, k | k⟩ hl
      · have h1 := hsζ i k hl
        simp only [f, Sum.elim_inl, hξ x h1, one_smul]
        exact (((n2 x (z4 h1)).2 k).2.2.2 M₁ hM₁ hcl.inv_le hcl.J_le).mono hB4
      · exact (c7 i k).mono (by linarith)
    · rintro ⟨i, k | k⟩ hl
      · have h1 := hsζ i k hl
        simp only [f, Sum.elim_inl, hξ x h1, one_smul]
        exact hBi.trans ((n2 x (z4 h1)).2 k).2.2.1
      · exact (inv_anti₀ (by positivity) hB3).trans ((hfar i x hx (hsχ _ hl)).2.1 k M₁ hM₁ hcl.cone)
    · show B⁻¹ ≤ stn P L g x ^ 2 * (stw P L g x)⁻¹ * β x
      rw [hb]; linarith
    · show stn P L g x ^ 2 * (stw P L g x)⁻¹ * β x ≤ B
      rw [hb]; linarith
    · -- the room
      have h1 := congrArg (gtr (g x)) (hid x hx)
      rw [gtr_smul, gtr_smul, gtr_sum_dyad] at h1
      have h2 := L.gtr_resid τ' (J x) (h.lorentz x hxΩ) (g := g x) (T := energy P g x) (h.strict x hxΩ).mem
      have h3 : 0 ≤ gtr (g x) (R x) := (div_nonneg (hcl.tr_nonneg hM₁) two_pos.le).trans r3
      have h2' : gtr (g x) (R x) = -(β x * ip (g x) (J x) (J x)) - (stw P L g x + 4 * τ') := h2
      set Sf := ∑ l, C l x * ip (g x) (f l x) (f l x) with hSf
      have hβ := hβ0 x hxΩ
      have h4 : β x * stn P L g x ^ 2 = stw P L g x + τ' := by
        show (L.w (trT P g x) + τ') / L.n (trT P g x) ^ 2 * L.n (trT P g x) ^ 2 = _
        exact div_mul_cancel₀ _ (pow_pos hn 2).ne'
      have h5 : β x * stn P L g x ^ 2 ≤ β x * (-ip (g x) (J x) (J x) - Sf) := by
        have h6 : θ x * gtr (g x) (R x) ≤ gtr (g x) (R x) := mul_le_of_le_one_left h3 (t2 x).2
        rw [mul_sub, h1, h4]; linarith
      have h7 : stn P L g x ^ 2 ≤ -ip (g x) (J x) (J x) - Sf := le_of_mul_le_mul_left h5 hβ
      have h8 : -ip (g x) ((stn P L g x)⁻¹ • J x) ((stn P L g x)⁻¹ • J x)
          - ∑ l, (stn P L g x ^ 2)⁻¹ * C l x * ip (g x) (f l x) (f l x)
          = (stn P L g x ^ 2)⁻¹ * (-ip (g x) (J x) (J x) - Sf) := by
        rw [ip_smul_left, ip_smul_right, mul_sub, hSf, Finset.mul_sum]
        have : ∀ l, (stn P L g x ^ 2)⁻¹ * C l x * ip (g x) (f l x) (f l x)
            = (stn P L g x ^ 2)⁻¹ * (C l x * ip (g x) (f l x) (f l x)) := fun l => mul_assoc _ _ _
        simp only [this]
        congr 1
        rw [← inv_pow]; ring
      rw [h8]
      calc B⁻¹ ≤ 1 := by linarith
        _ = (stn P L g x ^ 2)⁻¹ * stn P L g x ^ 2 := (inv_mul_cancel₀ (pow_pos hn 2).ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h7 hn2.le
  · -- the class near a fluid
    obtain ⟨hv, hn⟩ := hnear x hx
    have hxΩ := hS₂Ω (hS₀S₂ hx)
    have h1 := cl_near L (h.lorentz x hxΩ) hM hτ hMτ hv (e := τ / (16 * M)) (le_of_eq (by field_simp))
      (hn.mono (min_le_right _ _))
    exact h1.mono (by linarith) (by have := hKge M hM; linarith) (hnpos x hxΩ).le
  · -- the small terms on `L₀`
    rintro ⟨i, k | k⟩ hl
    · have h1 := hsζ i k hl
      have hxi := h01 hx
      have hx2 := hS₀S₂ (interior_subset hxi)
      have hxΩ := hS₂Ω hx2
      have hn := hnpos x hxΩ
      have hv := (hnear x (interior_subset hxi)).1
      have h2 := ((n2 x hxi).2 k).2.1
      have hCn := ((n2 x hxi).2 k).1
      have hχ1 : χ i x ≤ 1 := by
        rw [← c3 x hx2]; exact Finset.single_le_sum (f := fun i => χ i x) (fun i _ => c2 i x) (Finset.mem_univ i)
      have h3 : C (i, Sum.inl k) x ≤ Cn k x := by
        show χ i x * (θ x * (ζ x * Cn k x)) ≤ Cn k x
        have e1 : ζ x * Cn k x ≤ Cn k x := mul_le_of_le_one_left hCn (z2 x).2
        have e2 : 0 ≤ ζ x * Cn k x := mul_nonneg (z2 x).1 hCn
        have e3 : θ x * (ζ x * Cn k x) ≤ ζ x * Cn k x := mul_le_of_le_one_left e2 (t2 x).2
        have e4 : 0 ≤ θ x * (ζ x * Cn k x) := mul_nonneg (t2 x).1 e2
        exact ((mul_le_of_le_one_left e4 hχ1).trans e3).trans e1
      have hni : (stn P L g x)⁻¹ ≤ M := inv_le_of_inv_le₀ hM0 hv.n_ge
      have h4 : |ip (g x) ((stn P L g x)⁻¹ • J x) (f (i, Sum.inl k) x)| + √((stn P L g x ^ 2)⁻¹ * C (i, Sum.inl k) x)
          = (stn P L g x)⁻¹ * (|ip (g x) (J x) (fn k x)| + √(C (i, Sum.inl k) x)) := by
        have e1 : f (i, Sum.inl k) x = fn k x := by simp only [f, Sum.elim_inl, hξ x h1, one_smul]
        rw [e1, ip_smul_left, abs_mul, abs_of_pos (inv_pos.2 hn), ← inv_pow,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.2 hn).le, mul_add]
      rw [h4]
      calc _ ≤ M * (K₁ M * √τ) :=
            mul_le_mul hni ((add_le_add_right (Real.sqrt_le_sqrt h3) _).trans h2) (by positivity) hM0.le
        _ = M * K₁ M * √τ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hKM hsq0
    · exfalso
      refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hl
      filter_upwards [z5.mem_nhds (z6 hx)] with y hy
      simp [C, z7 y hy]

end Flexibility
