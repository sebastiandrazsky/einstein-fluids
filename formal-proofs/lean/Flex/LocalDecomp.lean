import Flex.LocalNear
import Flex.LocalFar

/-!
# Locality of one stage, part 4: the decomposition G5 for a finite family of states

`decomposition_family` is `decomposition` (G5) for finitely many states at the same time, with common sets, cutoff
functions and bounds. If the states coincide on the open set `V`, so do the terms.
-/

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology
noncomputable section
namespace Flexibility
namespace Loc

variable {m : ℕ} (P : Fin 4 → Pt m)

/-- The vectors of G5: near the fluid (with a cutoff `ξ`) and far from it. -/
def vecs {N : ℕ} (ξ : Pt m → ℝ) (fn : Idx12 → Pt m → Vec4) (ff : Fin N → Vec4) : Idx12 ⊕ Fin N → Pt m → Vec4 :=
  Sum.elim (fun l x => ξ x • fn l x) (fun i _ => ff i)

/-- The coefficients of G5. -/
def coefs {N : ℕ} (θ ζ : Pt m → ℝ) (Cn : Idx12 → Pt m → ℝ) (Cf : Fin N → Pt m → ℝ) : Idx12 ⊕ Fin N → Pt m → ℝ :=
  Sum.elim (fun l x => θ x * (ζ x * Cn l x)) (fun i x => θ x * ((1 - ζ x) * Cf i x))

/-- What G5 says about the terms `C_l f_l f_l` of one state. -/
def DecompEst (L : Law) (Ω : Set (Pt m)) (g : Pt m → Mat4) (J : Pt m → Vec4) (L₀ S₁ S₂ : Set (Pt m))
    (KM M' τ τ' : ℝ) {N : ℕ} (θ : Pt m → ℝ) (f : Idx12 ⊕ Fin N → Pt m → Vec4) (C : Idx12 ⊕ Fin N → Pt m → ℝ) : Prop :=
  (∀ l, ContDiffOn ℝ ∞ (f l) Ω ∧ ContDiffOn ℝ ∞ (C l) Ω ∧ tsupport (C l) ⊆ S₂) ∧
  (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧ (∀ x ∈ S₁, θ x = 1) ∧
  (∀ x ∈ S₂, L.bfun τ' (trT P g x) • ∑ l, C l x • dyad (f l x)
      = θ x • L.resid τ' (g x) (energy P g x) (J x) ∧
    AdmN M' (g x) (J x) (L.bfun τ' (trT P g x)) (fun l => x ∈ tsupport (C l)) (fun l => f l x)
      (fun l => C l x) ∧
    (L.resid τ' (g x) (energy P g x) (J x)).PosSemidef ∧
    0 ≤ gtr (g x) (L.resid τ' (g x) (energy P g x) (J x))) ∧
  ∀ x ∈ L₀, (∀ l, x ∈ tsupport (C l) → ∃ i, l = Sum.inl i) ∧
    AdmN KM (g x) (J x) (L.bfun τ' (trT P g x)) (fun l => x ∈ tsupport (C l)) (fun l => f l x)
      (fun l => C l x) ∧
    ∀ l, x ∈ tsupport (C l) → |ip (g x) (J x) (f l x)| + √(C l x) ≤ KM * √τ

/-- G5 for one state, when the cutoff functions, the terms near the fluid and those far from it are given. The proof
is the second part of the proof of `decomposition`. -/
theorem decomp_core {L : Law} {om : ℝ → ℝ → ℝ} {K₁ : ℝ → ℝ} (hK₁ : IsConst K₁) {Ω : Set (Pt m)} {g : Pt m → Mat4}
    {J : Pt m → Vec4} (h : StrictSub P L Ω g J) {L₀ S₀ S₁ : Set (Pt m)} {M τ : ℝ} (h01 : L₀ ⊆ interior S₀)
    (h02 : S₀ ⊆ S₁) (hM : 1 ≤ M)
    (hnear : ∀ x ∈ S₀, L.Val M (g x) (J x) (trT P g x) ∧ MLe (L.resid τ (g x) (energy P g x) (J x)) (om M τ))
    {θ ζ ξ : Pt m → ℝ} {V₀ V₁ V₂ : Set (Pt m)}
    (t1 : ContDiff ℝ ∞ θ) (t2 : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (t6 : S₁ ⊆ V₁) (t7 : ∀ x ∈ V₁, θ x = 1)
    (z1 : ContDiff ℝ ∞ ζ) (z2 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) (z4 : tsupport ζ ⊆ interior S₀)
    (z5 : IsOpen V₀) (z6 : L₀ ⊆ V₀) (z7 : ∀ x ∈ V₀, ζ x = 1)
    (x1 : ContDiff ℝ ∞ ξ) (x4 : tsupport ξ ⊆ interior S₀) (x6 : tsupport ζ ⊆ V₂) (x7 : ∀ x ∈ V₂, ξ x = 1)
    {N : ℕ} {S₂ S₂' : Set (Pt m)} (hS₂ : S₂ = S₂' ∪ tsupport θ) (hS₂Ω : S₂ ⊆ Ω) (hS₁θ : S₁ ⊆ tsupport θ)
    {ff : Fin N → Vec4} {Mf Mv τv τ' : ℝ} (f3 : 1 ≤ Mf) (v1 : 1 ≤ Mv)
    (hval : ∀ x ∈ S₂, L.Val Mv (g x) (J x) (trT P g x) ∧
      ∀ τ', 0 < τ' → τ' < τv → (L.resid τ' (g x) (energy P g x) (J x)).PosSemidef ∧
        0 ≤ gtr (g x) (L.resid τ' (g x) (energy P g x) (J x)))
    (hτ' : 0 < τ') (q3 : τ' < τv) (q4 : τ' ≤ 1) (hU : interior S₀ ⊆ Ω)
    {fn : Idx12 → Pt m → Vec4} {Cn : Idx12 → Pt m → ℝ}
    (n1 : ∀ l, ContDiffOn ℝ ∞ (fn l) (interior S₀) ∧ ContDiffOn ℝ ∞ (Cn l) (interior S₀))
    (n2 : ∀ x ∈ interior S₀, L.resid τ' (g x) (energy P g x) (J x)
          = L.bfun τ' (gtr (g x) (energy P g x)) • ∑ l, Cn l x • dyad (fn l x) ∧
        ∀ l, 0 ≤ Cn l x ∧ VLe (fn l x) (K₁ M) ∧ (K₁ M)⁻¹ ≤ ip (g x) (fn l x) (fn l x) ∧
          |ip (g x) (J x) (fn l x)| + √(Cn l x) ≤ K₁ M * √τ)
    {Cf : Fin N → Pt m → ℝ} (c1 : ∀ l, ContDiffOn ℝ ∞ (Cf l) Ω) (c2 : ∀ l, tsupport (Cf l) ⊆ S₂')
    (c3 : ∀ x l, 0 ≤ Cf l x)
    (c4 : ∀ x ∈ S₂', ∀ l, x ∈ tsupport (Cf l) → VLe (ff l) Mf ∧ Mf⁻¹ ≤ ip (g x) (ff l) (ff l))
    (c5 : ∀ x ∈ tsupport θ, L.resid τ' (g x) (energy P g x) (J x)
      = L.bfun τ' (trT P g x) • ∑ l, Cf l x • dyad (ff l)) :
    DecompEst P L Ω g J L₀ S₁ S₂ (K₁ M + 2 * M ^ 3) (K₁ M + Mf + 2 * Mv ^ 3) τ τ' θ (vecs ξ fn ff) (coefs θ ζ Cn Cf) := by
  have hK₁0 : ∀ M, 0 < K₁ M := fun M => by have := hK₁.2 M; linarith
  have hsq0 := Real.sqrt_nonneg τ
  have hMv0 : 0 < Mv := by linarith
  have hMv3 : (1:ℝ) ≤ Mv ^ 3 := one_le_pow₀ v1
  have hM3 : (1:ℝ) ≤ M ^ 3 := one_le_pow₀ hM
  subst hS₂
  set S₂ := S₂' ∪ tsupport θ with hS₂
  let f : Idx12 ⊕ Fin N → Pt m → Vec4 := Sum.elim (fun l x => ξ x • fn l x) (fun i _ => ff i)
  let C : Idx12 ⊕ Fin N → Pt m → ℝ :=
    Sum.elim (fun l x => θ x * (ζ x * Cn l x)) (fun i x => θ x * ((1 - ζ x) * Cf i x))
  change DecompEst P L Ω g J L₀ S₁ S₂ (K₁ M + 2 * M ^ 3) (K₁ M + Mf + 2 * Mv ^ 3) τ τ' θ f C
  have hinl : ∀ l x, x ∈ tsupport (C (Sum.inl l)) → x ∈ tsupport ζ := fun l x hx => by
    have h1 : tsupport (C (Sum.inl l)) ⊆ tsupport ζ := by
      refine closure_mono fun y hy => ?_
      simp only [C, Sum.elim_inl, Function.mem_support, ne_eq, mul_eq_zero, not_or] at hy
      exact hy.2.1
    exact h1 hx
  have hinr : ∀ i x, x ∈ tsupport (C (Sum.inr i)) → x ∈ tsupport (Cf i) := fun i x hx => by
    have h1 : tsupport (C (Sum.inr i)) ⊆ tsupport (Cf i) := by
      refine closure_mono fun y hy => ?_
      simp only [C, Sum.elim_inr, Function.mem_support, ne_eq, mul_eq_zero, not_or] at hy
      exact hy.2.2
    exact h1 hx
  have hsuppθ : ∀ l, tsupport (C l) ⊆ tsupport θ := by
    rintro (l | i)
    all_goals
      refine closure_mono fun y hy => ?_
      simp only [C, Sum.elim_inl, Sum.elim_inr, Function.mem_support, ne_eq, mul_eq_zero, not_or] at hy
      exact hy.1
  have hξ : ∀ x ∈ tsupport ζ, ξ x = 1 := fun x hx => x7 x (x6 hx)
  have hζ0 : ∀ x, x ∉ interior S₀ → ζ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h1 => hx (z4 h1)
  -- values at a point: weight, bounds
  have hb : ∀ (B : ℝ) (x : Pt m), 1 ≤ B → L.Val B (g x) (J x) (trT P g x) →
      (B ^ 3)⁻¹ ≤ L.bfun τ' (trT P g x) ∧ L.bfun τ' (trT P g x) ≤ 2 * B ^ 3 ∧
      (B ^ 3)⁻¹ ≤ (L.w (trT P g x) + 4 * τ') / L.bfun τ' (trT P g x) := by
    intro B x hB hv
    have hB0 : 0 < B := by linarith
    have hn : 0 < L.n (trT P g x) := L.n_pos _ hv.mem
    have hw : 0 < L.w (trT P g x) := L.w_pos hv.mem
    have hw1 := hv.w_ge
    have hw2 := hv.w_le
    have hn1 := hv.n_ge
    have hn2 := hv.n_le
    have hn3 : L.n (trT P g x) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hn.le hn2 2
    have hn4 : B⁻¹ ^ 2 ≤ L.n (trT P g x) ^ 2 := pow_le_pow_left₀ (by positivity) hn1 2
    refine ⟨?_, ?_, ?_⟩
    · rw [Law.bfun, le_div_iff₀ (by positivity)]
      calc (B ^ 3)⁻¹ * L.n (trT P g x) ^ 2 ≤ (B ^ 3)⁻¹ * B ^ 2 := by gcongr
        _ = B⁻¹ := by field_simp
        _ ≤ _ := by linarith
    · rw [Law.bfun, div_le_iff₀ (by positivity)]
      calc L.w (trT P g x) + τ' ≤ 2 * B := by linarith
        _ = 2 * B ^ 3 * B⁻¹ ^ 2 := by field_simp
        _ ≤ _ := by gcongr
    · have h1 : (L.w (trT P g x) + 4 * τ') / L.bfun τ' (trT P g x)
          = L.n (trT P g x) ^ 2 * ((L.w (trT P g x) + 4 * τ') / (L.w (trT P g x) + τ')) := by
        unfold Law.bfun; field_simp
      have h2 : 1 ≤ (L.w (trT P g x) + 4 * τ') / (L.w (trT P g x) + τ') := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h3 : (B ^ 3)⁻¹ ≤ B⁻¹ ^ 2 := by
        rw [← inv_pow]
        exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hB) (by norm_num)
      rw [h1]
      nlinarith [sq_nonneg (L.n (trT P g x))]
  -- the identity
  have hid : ∀ x ∈ Ω, L.bfun τ' (trT P g x) • ∑ l, C l x • dyad (f l x)
      = θ x • L.resid τ' (g x) (energy P g x) (J x) := by
    intro x hx
    by_cases hθ : x ∈ tsupport θ
    · have h1 := c5 x hθ
      have h2 : (ζ x) • L.resid τ' (g x) (energy P g x) (J x)
          = L.bfun τ' (trT P g x) • ∑ l, (ζ x * Cn l x) • dyad (ξ x • fn l x) := by
        by_cases h3 : x ∈ tsupport ζ
        · have h4 := (n2 x (z4 h3)).1
          rw [h4, hξ x h3]
          simp only [one_smul, mul_smul, ← Finset.smul_sum]
          rw [smul_comm]
          rfl
        · have h5 : ζ x = 0 := image_eq_zero_of_notMem_tsupport h3
          simp [h5]
      have h6 : (1 - ζ x) • L.resid τ' (g x) (energy P g x) (J x)
          = L.bfun τ' (trT P g x) • ∑ i, ((1 - ζ x) * Cf i x) • dyad (ff i) := by
        rw [h1]; simp only [mul_smul, ← Finset.smul_sum]; rw [smul_comm]
      have h7 : L.resid τ' (g x) (energy P g x) (J x) = (ζ x) • L.resid τ' (g x) (energy P g x) (J x)
          + (1 - ζ x) • L.resid τ' (g x) (energy P g x) (J x) := by rw [← add_smul]; simp
      rw [Fintype.sum_sum_type]
      simp only [f, C, Sum.elim_inl, Sum.elim_inr]
      simp only [mul_smul (θ x), ← Finset.smul_sum]
      rw [← smul_add, smul_comm, smul_add, ← h2, ← h6, ← h7]
    · have h1 : θ x = 0 := image_eq_zero_of_notMem_tsupport hθ
      have h2 : ∀ l, C l x = 0 := fun l => image_eq_zero_of_notMem_tsupport fun h3 => hθ (hsuppθ l h3)
      simp [h1, h2]
  have hC0 : ∀ l x, x ∈ Ω → 0 ≤ C l x := by
    rintro (l | i) x hx
    · by_cases h1 : x ∈ interior S₀
      · exact mul_nonneg (t2 x).1 (mul_nonneg (z2 x).1 ((n2 x h1).2 l).1)
      · simp [C, hζ0 x h1]
    · exact mul_nonneg (t2 x).1 (mul_nonneg (by linarith [(z2 x).2]) (c3 x i))
  -- the room
  have hroom : ∀ (B : ℝ), ∀ x ∈ Ω, 1 ≤ B → L.Val B (g x) (J x) (trT P g x) →
      0 ≤ gtr (g x) (L.resid τ' (g x) (energy P g x) (J x)) →
      (B ^ 3)⁻¹ ≤ -ip (g x) (J x) (J x) - ∑ l, C l x * ip (g x) (f l x) (f l x) := by
    intro B x hx hB hv htr
    obtain ⟨b1, -, b3⟩ := hb B x hB hv
    have hB0 : 0 < B := by linarith
    have hb0 : 0 < L.bfun τ' (trT P g x) := (by positivity : (0:ℝ) < (B ^ 3)⁻¹).trans_le b1
    have h1 := congrArg (gtr (g x)) (hid x hx)
    rw [gtr_smul, gtr_smul, gtr_sum_dyad] at h1
    have h2 := L.gtr_resid τ' (J x) (h.lorentz x hx) (g := g x) (T := energy P g x) hv.mem
    rw [h2] at h1 htr
    set Sf := ∑ l, C l x * ip (g x) (f l x) (f l x)
    set κ := L.bfun τ' (gtr (g x) (energy P g x)) with hκ
    set W := L.w (gtr (g x) (energy P g x)) + 4 * τ' with hW
    have hκ' : L.bfun τ' (trT P g x) = κ := rfl
    have hW' : L.w (trT P g x) + 4 * τ' = W := rfl
    rw [hκ'] at h1 hb0 b3
    rw [hW'] at b3
    have h3 : W / κ ≤ -ip (g x) (J x) (J x) := by rw [div_le_iff₀ hb0]; linarith
    have h4 : Sf = θ x * (-ip (g x) (J x) (J x) - W / κ) := by
      have h5 : κ * Sf = κ * (θ x * (-ip (g x) (J x) (J x) - W / κ)) := by
        rw [h1]; field_simp
      exact mul_left_cancel₀ hb0.ne' h5
    rw [h4]
    have h6 := (t2 x).2
    have h7 := (t2 x).1
    nlinarith
  refine ⟨?_, t2, fun x hx => t7 x (t6 hx), fun x hx => ⟨hid x (hS₂Ω hx), ?_, ?_⟩, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · rintro (l | i)
    · refine ⟨(contDiff_cutoff_smul isOpen_interior x1 x4 (n1 l).1).contDiffOn, ?_,
        (hsuppθ _).trans Set.subset_union_right⟩
      have h1 := (contDiff_cutoff_smul isOpen_interior z1 z4 (n1 l).2)
      exact (t1.mul h1).contDiffOn
    · refine ⟨contDiffOn_const, ?_, (hsuppθ _).trans Set.subset_union_right⟩
      exact t1.contDiffOn.mul ((contDiffOn_const.sub z1.contDiffOn).mul (c1 i))
  · -- admissible on `S₂`
    have hxΩ := hS₂Ω hx
    obtain ⟨hv, hv'⟩ := hval x hx
    obtain ⟨b1, b2, -⟩ := hb Mv x v1 hv
    have hr := hroom Mv x hxΩ v1 hv (hv' τ' hτ' q3).2
    set B := K₁ M + Mf + 2 * Mv ^ 3 with hB
    have hB1 : K₁ M ≤ B := by linarith
    have hB2 : Mf ≤ B := by have := hK₁0 M; linarith
    have hB3 : 2 * Mv ^ 3 ≤ B := by have := hK₁0 M; linarith
    have hB4 : Mv ≤ B := by nlinarith [mul_self_nonneg (Mv - 1)]
    have hB5 : B⁻¹ ≤ (Mv ^ 3)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    refine ⟨h.lorentz x hxΩ, hv.g_le.mono hB4, hv.inv_le.mono hB4, hv.J_le.mono hB4, ?_, ?_, hB5.trans b1, b2.trans hB3,
      fun l => hC0 l x hxΩ, fun l hl => image_eq_zero_of_notMem_tsupport hl, hB5.trans hr⟩
    · rintro (l | i) hl
      · have h1 := hinl l x hl
        simp only [f, Sum.elim_inl, hξ x h1, one_smul]
        exact ((n2 x (z4 h1)).2 l).2.1.mono hB1
      · exact (c4 x (c2 i (hinr i x hl)) i (hinr i x hl)).1.mono hB2
    · rintro (l | i) hl
      · have h1 := hinl l x hl
        simp only [f, Sum.elim_inl, hξ x h1, one_smul]
        exact (inv_anti₀ (hK₁0 M) hB1).trans ((n2 x (z4 h1)).2 l).2.2.1
      · exact (inv_anti₀ (by linarith) hB2).trans (c4 x (c2 i (hinr i x hl)) i (hinr i x hl)).2
  · exact (hval x hx).2 τ' hτ' q3
  · -- only the twelve terms near `L₀`
    rintro (l | i) hl
    · exact ⟨l, rfl⟩
    · exfalso
      refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hl
      filter_upwards [z5.mem_nhds (z6 hx)] with y hy
      simp [C, z7 y hy]
  · -- admissible on `L₀`, with the constant `K(M)`
    have hxi := h01 hx
    have hx0 := interior_subset hxi
    have hxΩ := hU hxi
    obtain ⟨hv, -⟩ := hnear x hx0
    obtain ⟨b1, b2, -⟩ := hb M x hM hv
    have hx2 : x ∈ S₂ := Or.inr (hS₁θ (h02 hx0))
    have hr := hroom M x hxΩ hM hv ((hval x hx2).2 τ' hτ' q3).2
    set B := K₁ M + 2 * M ^ 3 with hB
    have hB1 : K₁ M ≤ B := by linarith
    have hB3 : 2 * M ^ 3 ≤ B := by have := hK₁0 M; linarith
    have hB4 : M ≤ B := by nlinarith [mul_self_nonneg (M - 1)]
    have hB5 : B⁻¹ ≤ (M ^ 3)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have hno : ∀ i, x ∉ tsupport (C (Sum.inr i)) := fun i => by
      refine notMem_tsupport_iff_eventuallyEq.2 ?_
      filter_upwards [z5.mem_nhds (z6 hx)] with y hy
      simp [C, z7 y hy]
    refine ⟨h.lorentz x hxΩ, hv.g_le.mono hB4, hv.inv_le.mono hB4, hv.J_le.mono hB4, ?_, ?_, hB5.trans b1, b2.trans hB3,
      fun l => hC0 l x hxΩ, fun l hl => image_eq_zero_of_notMem_tsupport hl, hB5.trans hr⟩
    · rintro (l | i) hl
      · have h1 := hinl l x hl
        simp only [f, Sum.elim_inl, hξ x h1, one_smul]
        exact ((n2 x (z4 h1)).2 l).2.1.mono hB1
      · exact absurd hl (hno i)
    · rintro (l | i) hl
      · have h1 := hinl l x hl
        simp only [f, Sum.elim_inl, hξ x h1, one_smul]
        exact (inv_anti₀ (hK₁0 M) hB1).trans ((n2 x (z4 h1)).2 l).2.2.1
      · exact absurd hl (hno i)
  · rintro (l | i) hl
    · have h1 := hinl l x hl
      have h2 := ((n2 x (h01 hx)).2 l).2.2.2
      have h3 : C (Sum.inl l) x = Cn l x := by
        have h4 : x ∈ S₁ := h02 (interior_subset (h01 hx))
        simp [C, t7 x (t6 h4), z7 x (z6 hx)]
      rw [h3]
      simp only [f, Sum.elim_inl, hξ x h1, one_smul]
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ hsq0)
      have : (0:ℝ) ≤ 2 * M ^ 3 := by positivity
      linarith
    · exfalso
      refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hl
      filter_upwards [z5.mem_nhds (z6 hx)] with y hy
      simp [C, z7 y hy]


/-- **G5 for a finite family of states.** The number of terms, the compact set `S₂`, the bound `M'` and `τ₀` are common
to all states. On an open set `V ⊆ Ω` on which the states coincide the terms coincide. -/
theorem decomposition_family (L : Law) : ∃ (om : ℝ → ℝ → ℝ) (K : ℝ → ℝ), IsConst K ∧
    (∀ M τ, 1 ≤ M → 0 < τ → 0 < om M τ) ∧ ∀ {o : Type} [Fintype o] (Ω V : Set (Pt m)) (g : o → Pt m → Mat4)
    (J : o → Pt m → Vec4) (L₀ S₀ S₁ : Set (Pt m)) (M τ : ℝ), IsOpen Ω → IsOpen V → V ⊆ Ω →
    (∀ i, StrictSub P L Ω (g i) (J i)) → (∀ i j, Same V (g i) (g j) (J i) (J j)) →
    IsCompact L₀ → IsCompact S₀ → IsCompact S₁ →
    L₀ ⊆ interior S₀ → S₀ ⊆ S₁ → S₁ ⊆ Ω → 1 ≤ M → 0 < τ → K M * √τ ≤ 1 →
    (∀ i, ∀ x ∈ S₀, L.Val M (g i x) (J i x) (trT P (g i) x) ∧
      MLe (L.resid τ (g i x) (energy P (g i) x) (J i x)) (om M τ)) →
    ∃ (N : ℕ) (S₂ : Set (Pt m)) (M' τ₀ : ℝ), IsCompact S₂ ∧ S₁ ⊆ S₂ ∧ S₂ ⊆ Ω ∧ 1 ≤ M' ∧ 0 < τ₀ ∧
      ∀ τ', 0 < τ' → τ' < τ₀ → ∃ (θ : Pt m → ℝ) (f : o → Idx12 ⊕ Fin N → Pt m → Vec4)
        (C : o → Idx12 ⊕ Fin N → Pt m → ℝ),
        (∀ i, DecompEst P L Ω (g i) (J i) L₀ S₁ S₂ (K M) M' τ τ' θ (f i) (C i)) ∧
        ∀ i j l, SameTerm V (f i l) (f j l) (C i l) (C j l) := by
  obtain ⟨om, K₁, F, Q, hK₁, hom, hnd⟩ := near_decomp_form L
  have hK₁0 : ∀ M, 0 < K₁ M := fun M => by have := hK₁.2 M; linarith
  refine ⟨om, fun M => K₁ M + 2 * (max M 1) ^ 3, ⟨fun M M' h => ?_, fun M => ?_⟩, hom, ?_⟩
  · have h1 := hK₁.1 h
    have h2 := max_le_max_right (1:ℝ) h
    have h3 : (0:ℝ) ≤ max M 1 := by positivity
    show K₁ M + 2 * (max M 1) ^ 3 ≤ K₁ M' + 2 * (max M' 1) ^ 3
    gcongr
  · have h1 := hK₁.2 M
    have : (0:ℝ) ≤ 2 * (max M 1) ^ 3 := by positivity
    linarith
  intro o _ Ω V g J L₀ S₀ S₁ M τ hΩ hV hVΩ h hs hL₀ hS₀ hS₁ h01 h02 h03 hM hτ hsmall hnear
  have hMmax : max M 1 = M := max_eq_left hM
  simp only [hMmax] at hsmall ⊢
  have hM3 : (1:ℝ) ≤ M ^ 3 := one_le_pow₀ hM
  have hsq0 := Real.sqrt_nonneg τ
  have hsm₁ : K₁ M * √τ ≤ 1 := by nlinarith
  have hτ1 : τ ≤ 1 := by
    have h1 : √τ ≤ 1 := by nlinarith [hK₁.2 M]
    calc τ = √τ ^ 2 := (Real.sq_sqrt hτ.le).symm
      _ ≤ 1 := pow_le_one₀ hsq0 h1
  -- cutoff functions
  obtain ⟨θ, t1, t2, t3, t4, V₁, -, t6, t7⟩ := exists_cutoff hS₁ hΩ h03
  obtain ⟨ζ, z1, z2, z3, z4, V₀, z5, z6, z7⟩ := exists_cutoff hL₀ (isOpen_interior (s := S₀)) h01
  obtain ⟨ξ, x1, x2, x3, x4, V₂, -, x6, x7⟩ := exists_cutoff z3 (isOpen_interior (s := S₀)) z4
  obtain ⟨N, S₂', ff, Mf, τf, f1, f2, f3, f4, hfar⟩ := far_decomp_family P hΩ hV h hs t3 t4
  have hS₂c : IsCompact (S₂' ∪ tsupport θ) := f1.union t3
  have hS₂Ω : S₂' ∪ tsupport θ ⊆ Ω := Set.union_subset f2 t4
  have hS₁θ : S₁ ⊆ tsupport θ := fun x hx => subset_tsupport _ (by simp [t7 x (t6 hx)])
  choose Mv' τv' v1' v2' hval' using fun i => compact_values P hΩ (h i) hS₂c hS₂Ω
  obtain ⟨Mv, v1, hMv⟩ := exists_upper Mv'
  obtain ⟨τv, v2, hτv⟩ := exists_lower' τv' v2'
  refine ⟨N, S₂' ∪ tsupport θ, K₁ M + Mf + 2 * Mv ^ 3, min (τ / 2) (min τf τv), hS₂c,
    hS₁θ.trans Set.subset_union_right, hS₂Ω, ?_, ?_, fun τ' hτ' hτ'0 => ?_⟩
  · have := hK₁.2 M
    have : (0:ℝ) ≤ Mv ^ 3 := by positivity
    linarith
  · positivity
  have q1 : τ' ≤ τ / 2 := (hτ'0.trans_le (min_le_left _ _)).le
  have q2 : τ' < τf := hτ'0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have q3 : τ' < τv := hτ'0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have q4 : τ' ≤ 1 := by linarith
  have hU : interior S₀ ⊆ Ω := interior_subset.trans (h02.trans h03)
  have hdet : ∀ i, ∀ x ∈ Ω, (g i x).det ≠ 0 := fun i x hx => ((h i).lorentz x hx).isUnit_det.ne_zero
  have hn := fun i => hnd m (interior S₀) (g i) (energy P (g i)) (J i) M τ τ' isOpen_interior ((h i).smooth_g.mono hU)
    ((contDiffOn_energy P hΩ (h i).smooth_g (hdet i)).1.mono hU) ((h i).smooth_J.mono hU)
    (fun x hx => ⟨(h i).lorentz x (hU hx), ((h i).strict x (hU hx)).timelike, energy_isSymm P
      ((((h i).smooth_g.contDiffAt (hΩ.mem_nhds (hU hx)))).of_le (WithTop.coe_le_coe.2 le_top))
      (by filter_upwards [hΩ.mem_nhds (hU hx)] with y hy using ((h i).lorentz y hy).symm) (hdet i x (hU hx))⟩)
    hM hτ hsm₁ (fun x hx => hnear i x (interior_subset hx)) hτ' q1
  obtain ⟨Cf, hCf, hsame⟩ := hfar τ' hτ' q2
  refine ⟨θ, fun i => vecs ξ (fun l x => F (g i x) (energy P (g i) x) (J i x) l) (ff i),
    fun i => coefs θ ζ (fun l x => Q τ τ' (g i x) (energy P (g i) x) (J i x) l) (Cf i), fun i => ?_, fun i j l => ?_⟩
  · obtain ⟨c1, c2, c3, c4, c5⟩ := hCf i
    refine decomp_core P hK₁ (h i) h01 h02 hM (hnear i) t1 t2 t6 t7 z1 z2 z4 z5 z6 z7 x1 x4 x6 x7 rfl hS₂Ω hS₁θ f3 v1
      (τv := τv) (fun x hx => ⟨val_mono (hval' i x hx).1 (v1' i) (hMv i), fun τ₁ a1 a2 =>
        (hval' i x hx).2 τ₁ a1 (a2.trans_le (hτv i))⟩) hτ' q3 q4 hU (hn i).1 (hn i).2 c1 c2 c3 c4 c5
  · rcases l with l | l
    · intro x hx
      obtain ⟨e1, -⟩ := (hs i j).energy P hV hx
      simp only [coefs, vecs, Sum.elim_inl, (hs i j x hx).1, (hs i j x hx).2, e1, implies_true, and_self]
    · intro x hx
      obtain ⟨e1, e2⟩ := hsame i j l x hx
      refine ⟨by simp only [coefs, Sum.elim_inr, e1], fun h' => ?_⟩
      have h1 : tsupport (coefs θ ζ (fun l x => Q τ τ' (g i x) (energy P (g i) x) (J i x) l) (Cf i) (Sum.inr l))
          ⊆ tsupport (Cf i l) := by
        refine closure_mono fun y hy => ?_
        simp only [coefs, Sum.elim_inr, Function.mem_support, ne_eq, mul_eq_zero, not_or] at hy
        exact hy.2.2
      exact e2 (h1 h')

end Loc
end Flexibility
