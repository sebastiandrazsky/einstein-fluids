import Flex.Term
import Flex.LocalPatch

/-!
# Locality of one stage, part 1: one term and finitely many terms, for a finite family of states

`one_term_family` and `many_terms_family` are `one_term` (F3) and `many_terms` (F4) for finitely many states at the
same time. If the states and the terms coincide on an open set `V ⊆ Ω`, so do the new ones. The patches are common to
all states; a patch that meets `V` gets one phase for all of them.

The proofs for one state are those of `Term.lean`, cut into the first step, one more patch (term), and the end
(`one_start, one_insert, one_end`, `many_start, many_insert, many_end`).
-/

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Loc

variable {m : ℕ} (P : Fin 4 → Pt m)

/-! ## One term -/

/-- The number of patches in `s` that act at `x`. -/
def cntP {N : ℕ} (χ : Fin N → Pt m → ℝ) (C : Pt m → ℝ) (s : Finset (Fin N)) (x : Pt m) : ℕ := by
  classical
  exact (s.filter fun i => x ∈ tsupport (fun y => χ i y * C y)).card

/-- The statement of `term_chain` (F3b) for the function `G`. -/
def TermChain (K₀ G : ℝ → ℝ) : Prop :=
    ∀ {m : ℕ} (P : Fin 4 → Pt m) (x : Pt m) (g g₁ g₂ : Pt m → Mat4) (J J₁ J₂ : Pt m → Vec4) (f k : Vec4)
    (M₁ b c₀ c c₁ e η s ψ : ℝ), 1 ≤ M₁ → Adm M₁ (g₁ x) (J₁ x) f b c → 0 ≤ c₁ → c₁ ≤ c → 0 ≤ c₀ →
    IsLorentzian (g₂ x) → 0 < e → G M₁ * e ≤ 1 → 0 ≤ η → η ≤ e → 0 ≤ s → 0 ≤ ψ →
    |ip (g x) (J x) f| + √(c₀ + c) ≤ ψ →
    MLe (g₁ x - g x) e → StepErr P g J g₁ J₁ b (c₀ • dyad f) x e → StepSize P g J g₁ J₁ x s →
    |k ⬝ᵥ J₁ x| + |k ⬝ᵥ f| ≤ e → MLe (g₂ x - g₁ x) η →
    StepErr P g₁ J₁ g₂ J₂ b (c₁ • dyad f) x (K₀ M₁ * (|k ⬝ᵥ J₁ x| + |k ⬝ᵥ f|) + η) →
    StepSize P g₁ J₁ g₂ J₂ x (K₀ M₁ * (|ip (g₁ x) (J₁ x) f| + √c₁) + η) →
    (∀ v, VLe v 1 → |v ⬝ᵥ J₂ x| ≤ K₀ M₁ * (|v ⬝ᵥ J₁ x| + |v ⬝ᵥ f| + |k ⬝ᵥ J₁ x| + |k ⬝ᵥ f|) + η) →
      Adm (G M₁) (g₂ x) (J₂ x) f b (c - c₁) ∧ MLe (g₂ x - g x) (G M₁ * e) ∧
      StepErr P g J g₂ J₂ b ((c₀ + c₁) • dyad f) x (G M₁ * e) ∧ StepSize P g J g₂ J₂ x (G M₁ * (ψ + s + e)) ∧
      ∀ v, VLe v 1 → |v ⬝ᵥ J₂ x| + |v ⬝ᵥ f| ≤ G M₁ * (|v ⬝ᵥ J₁ x| + |v ⬝ᵥ f| + e)

/-- Everything that is fixed while the patches of one term are done, for one state. -/
structure OneCtx (K₀ G : ℝ → ℝ) (M η Mt E ζ ηp : ℝ) (Ω : Set (Pt m)) (g : Pt m → Mat4) (J f : Pt m → Vec4)
    (b C : Pt m → ℝ) {N : ℕ} (χ : Fin N → Pt m → ℝ) (ℓ : Fin N → Pt m →L[ℝ] ℝ) : Prop where
  hK₀ : IsConst K₀
  hG : IsConst G
  hG' : ∀ M, M ≤ G M
  hGK : ∀ M, K₀ M ≤ G M
  hch : TermChain K₀ G
  hMt : Mt = G^[3 ^ m] M
  hE : E = 2 * G Mt
  hζ : ζ = min η 1 / E ^ (3 ^ m + 1)
  hηp : ηp = ζ / (N + 1)
  hM : 1 ≤ M
  hη : 0 < η
  hΩ : IsOpen Ω
  hg : ContDiffOn ℝ ∞ g Ω
  hJ : ContDiffOn ℝ ∞ J Ω
  hf : ContDiffOn ℝ ∞ f Ω
  hb : ContDiffOn ℝ ∞ b Ω
  hC : ContDiffOn ℝ ∞ C Ω
  hlor : ∀ x ∈ Ω, IsLorentzian (g x)
  hS : IsCompact (tsupport C)
  hSΩ : tsupport C ⊆ Ω
  hadm : ∀ x ∈ tsupport C, Adm M (g x) (J x) (f x) (b x) (C x)
  c1 : ∀ i, ContDiff ℝ ∞ (χ i)
  c2 : ∀ i x, 0 ≤ χ i x
  c3 : ∀ x, ∑ i, χ i x ≤ 1
  c4 : ∀ x ∈ tsupport C, ∑ i, χ i x = 1
  c5 : ∀ (x : Pt m) (s : Finset (Fin N)), (∀ i ∈ s, x ∈ tsupport (χ i)) → s.card ≤ 3 ^ m
  c6 : ∀ i, ‖kvec P (ℓ i)‖ = 1
  c7 : ∀ i, ∀ x ∈ tsupport (χ i), x ∈ tsupport C → |kvec P (ℓ i) ⬝ᵥ J x| + |kvec P (ℓ i) ⬝ᵥ f x| ≤ ζ

section one
variable {K₀ G : ℝ → ℝ} {M η Mt E ζ ηp : ℝ} {Ω : Set (Pt m)} {g : Pt m → Mat4} {J f : Pt m → Vec4}
    {b C : Pt m → ℝ} {N : ℕ} {χ : Fin N → Pt m → ℝ} {ℓ : Fin N → Pt m →L[ℝ] ℝ}

/-- No patch is done. -/
theorem one_start (ctx : OneCtx P K₀ G M η Mt E ζ ηp Ω g J f b C χ ℓ) :
    Move P Ω (tsupport C) (((∅ : Finset (Fin N)).card : ℝ) * ηp) g J g J ∧
      ∀ x ∈ tsupport C, PatchInv P g J f b C χ ℓ G M E ζ ∅ g J x (cntP χ C ∅ x) := by
  classical
  obtain ⟨hK₀, hG, hG', hGK, hch, hMtd, hEd, hζd, hηpd, hM, hη, hΩ, hg, hJ, hf, hb, hC, hlor, hS, hSΩ, hadm, c1, c2, c3, c4,
    c5, c6, c7⟩ := ctx
  have hMt := hMtd
  have hE := hEd
  have hζ := hζd
  have hηp := hηpd
  obtain ⟨d, hd⟩ : ∃ d, d = 3 ^ m := ⟨_, rfl⟩
  rw [← hd] at hMt hζ c5
  set S := tsupport C with hSdef
  have hMt1 : 1 ≤ Mt := by rw [hMt]; exact hM.trans ((iterate_isConst hG hG' d).2.1 M)
  have hGMt := hG.2 Mt
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hEp : ∀ n : ℕ, 0 < E ^ n := fun n => pow_pos hE0 n
  have hζ0 : 0 < ζ := by rw [hζ]; exact div_pos (lt_min hη one_pos) (hEp _)
  have hsmall : ∀ ν ≤ d + 1, E ^ ν * ζ ≤ min η 1 := fun ν hν => by
    calc E ^ ν * ζ ≤ E ^ (d + 1) * ζ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE1 hν) hζ0.le
      _ = min η 1 := by rw [hζ]; field_simp
  have hN0 : (0:ℝ) < N + 1 := by positivity
  have hηp0 : 0 < ηp := by rw [hηp]; exact div_pos hζ0 hN0
  have hηp1 : ηp ≤ ζ := hηp.trans_le <| div_le_self hζ0.le (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])
  have hC0 : ∀ x ∈ S, 0 ≤ C x := fun x hx => (hadm x hx).c_nonneg
  let cnt : Finset (Fin N) → Pt m → ℕ := cntP χ C
  have hcnt : ∀ s x, cnt s x ≤ d := fun s x => c5 x _ fun i hi => by
    have := (Finset.mem_filter.1 hi).2
    exact tsupport_mul_subset_left this
  refine ⟨Move.refl P (by simp) hg hJ hlor, fun x hx => ?_⟩
  have h0 : cnt ∅ x = 0 := by simp [cnt, cntP]
  change PatchInv P g J f b C χ ℓ G M E ζ ∅ g J x (cnt ∅ x)
  rw [h0]
  refine ⟨fun a a' => by simpa using hζ0.le, ⟨fun a a' => ?_, ?_, ?_⟩, fun i hi => ?_, fun M₁ h1 h2 h3 => ⟨?_, ?_⟩⟩
  · simp only [Finset.sum_empty, zero_smul, smul_zero, sub_zero, sub_self, Matrix.zero_apply, abs_zero]
    positivity
  · have : gtr (g x) (0 : Mat4) = 0 := by simp [gtr]
    simp only [Finset.sum_empty, zero_smul, this, add_zero, sub_self, abs_zero]; positivity
  · simp only [sub_self, abs_zero]; positivity
  · simpa using c7 i x hi hx
  · simpa using h3
  · refine ⟨fun a => ?_, fun c d' a a' => ?_⟩
    · simp only [sub_self, Pi.zero_apply, abs_zero, sizeConst, zero_mul, zero_add]; positivity
    · simp only [sub_self, abs_zero, sizeConst, zero_mul, zero_add]; positivity

/-- One more patch. The hypotheses of E4 hold, and with the estimates of E4 the invariant is preserved. -/
theorem one_insert (ctx : OneCtx P K₀ G M η Mt E ζ ηp Ω g J f b C χ ℓ) {s : Finset (Fin N)} {i : Fin N} (his : i ∉ s)
    {g₁ : Pt m → Mat4} {J₁ : Pt m → Vec4} (hm : Move P Ω (tsupport C) ((s.card : ℝ) * ηp) g J g₁ J₁)
    (hinv : ∀ x ∈ tsupport C, PatchInv P g J f b C χ ℓ G M E ζ s g₁ J₁ x (cntP χ C s x)) :
    (∀ x ∈ tsupport (fun y => χ i y * C y), Adm Mt (g₁ x) (J₁ x) (f x) (b x) (χ i x * C x)) ∧
    (∀ x ∈ tsupport (fun y => χ i y * C y),
      K₀ Mt * (|kvec P (ℓ i) ⬝ᵥ J₁ x| + |kvec P (ℓ i) ⬝ᵥ f x|) ≤ 1) ∧
    ∀ (g₂ : Pt m → Mat4) (J₂ : Pt m → Vec4), Move P Ω (tsupport fun y => χ i y * C y) ηp g₁ J₁ g₂ J₂ →
      PatchEst P K₀ ηp g₁ J₁ f b (fun y => χ i y * C y) (ℓ i) g₂ J₂ →
      Move P Ω (tsupport C) (((insert i s).card : ℝ) * ηp) g J g₂ J₂ ∧
      ∀ x ∈ tsupport C, PatchInv P g J f b C χ ℓ G M E ζ (insert i s) g₂ J₂ x (cntP χ C (insert i s) x) := by
  classical
  obtain ⟨hK₀, hG, hG', hGK, hch, hMtd, hEd, hζd, hηpd, hM, hη, hΩ, hg, hJ, hf, hb, hC, hlor, hS, hSΩ, hadm, c1, c2, c3, c4,
    c5, c6, c7⟩ := ctx
  have hMt := hMtd
  have hE := hEd
  have hζ := hζd
  have hηp := hηpd
  obtain ⟨d, hd⟩ : ∃ d, d = 3 ^ m := ⟨_, rfl⟩
  rw [← hd] at hMt hζ c5
  set S := tsupport C with hSdef
  have hMt1 : 1 ≤ Mt := by rw [hMt]; exact hM.trans ((iterate_isConst hG hG' d).2.1 M)
  have hGMt := hG.2 Mt
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hEp : ∀ n : ℕ, 0 < E ^ n := fun n => pow_pos hE0 n
  have hζ0 : 0 < ζ := by rw [hζ]; exact div_pos (lt_min hη one_pos) (hEp _)
  have hsmall : ∀ ν ≤ d + 1, E ^ ν * ζ ≤ min η 1 := fun ν hν => by
    calc E ^ ν * ζ ≤ E ^ (d + 1) * ζ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE1 hν) hζ0.le
      _ = min η 1 := by rw [hζ]; field_simp
  have hN0 : (0:ℝ) < N + 1 := by positivity
  have hηp0 : 0 < ηp := by rw [hηp]; exact div_pos hζ0 hN0
  have hηp1 : ηp ≤ ζ := hηp.trans_le <| div_le_self hζ0.le (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])
  have hC0 : ∀ x ∈ S, 0 ≤ C x := fun x hx => (hadm x hx).c_nonneg
  let cnt : Finset (Fin N) → Pt m → ℕ := cntP χ C
  have hcnt : ∀ s x, cnt s x ≤ d := fun s x => c5 x _ fun i hi => by
    have := (Finset.mem_filter.1 hi).2
    exact tsupport_mul_subset_left this
  set Ci : Pt m → ℝ := fun y => χ i y * C y with hCi
  have hsub1 : tsupport Ci ⊆ tsupport (χ i) := tsupport_mul_subset_left
  have hsub2 : tsupport Ci ⊆ S := tsupport_mul_subset_right
  have hcount : ∀ x, x ∈ tsupport Ci → cnt (insert i s) x = cnt s x + 1 := fun x hx => by
    simp only [cnt, cntP]
    rw [Finset.filter_insert, ite_eq_left hx, Finset.card_insert_of_notMem]
    simp [his]
  have hcount' : ∀ x, x ∉ tsupport Ci → cnt (insert i s) x = cnt s x := fun x hx => by
    simp only [cnt, cntP]
    rw [Finset.filter_insert, ite_eq_right hx]
  have hlt : ∀ x, x ∈ tsupport Ci → cnt s x + 1 ≤ d := fun x hx => by
    rw [← hcount x hx]; exact hcnt _ _
  have hrem : ∀ x ∈ S, χ i x * C x ≤ C x - ∑ i ∈ s, χ i x * C x := fun x hx => by
    have h1 : ∑ i' ∈ insert i s, χ i' x ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun i' => c2 i' x).trans (c3 x)
    rw [Finset.sum_insert his] at h1
    rw [← Finset.sum_mul]
    nlinarith [hC0 x hx]
  -- the bound on the patch
  have hadm₁ : ∀ x ∈ tsupport Ci, Adm Mt (g₁ x) (J₁ x) (f x) (b x) (C x - ∑ i ∈ s, χ i x * C x) := fun x hx => by
    have h1 := ((hinv x (hsub2 hx)).adm M hM le_rfl (hadm x (hsub2 hx))).1
    exact h1.mono (hM.trans ((iterate_isConst hG hG' _).2.1 M))
      (((iterate_isConst hG hG' _).2.2 d (hcnt s x) M).trans_eq hMt.symm)
  have hadm₂ : ∀ x ∈ tsupport Ci, Adm Mt (g₁ x) (J₁ x) (f x) (b x) (Ci x) := fun x hx =>
    (hadm₁ x hx).of_le hMt1 (mul_nonneg (c2 i x) (hC0 x (hsub2 hx))) (hrem x (hsub2 hx))
  have hphase : ∀ x ∈ tsupport Ci,
      K₀ Mt * (|kvec P (ℓ i) ⬝ᵥ J₁ x| + |kvec P (ℓ i) ⬝ᵥ f x|) ≤ 1 := fun x hx => by
    have h1 := (hinv x (hsub2 hx)).phase i (hsub1 hx)
    have h2 : K₀ Mt ≤ E := by have := hGK Mt; linarith
    have h3 : 0 ≤ K₀ Mt := by have := hK₀.2 Mt; linarith
    calc _ ≤ E * (E ^ cnt s x * ζ) := mul_le_mul h2 h1 (by positivity) hE0.le
      _ = E ^ (cnt s x + 1) * ζ := by ring
      _ ≤ min η 1 := hsmall _ (by have := hlt x hx; omega)
      _ ≤ 1 := min_le_right _ _
  refine ⟨hadm₂, hphase, fun g₂ J₂ hm₂ hst => ⟨?_, fun x hx => ?_⟩⟩
  · have h1 := (hm.trans P hm₂ hΩ hg).mono P (Set.union_subset subset_rfl hsub2) (e' := (insert i s).card * ηp)
      (by rw [Finset.card_insert_of_notMem his]; push_cast; linarith)
    exact h1
  · have hI := hinv x hx
    change PatchInv P g J f b C χ ℓ G M E ζ (insert i s) g₂ J₂ x (cnt (insert i s) x)
    by_cases hxi : x ∈ tsupport Ci
    · -- a point of the patch
      rw [hcount x hxi]
      set ν := cnt s x with hν
      have hνd := hlt x hxi
      have hxΩ := hSΩ hx
      have he0 : 0 < E ^ ν * ζ := mul_pos (hEp _) hζ0
      have hηe : ηp ≤ E ^ ν * ζ := hηp1.trans (le_mul_of_one_le_left hζ0.le (one_le_pow₀ hE1))
      have hG2 : ∀ M₁, M₁ ≤ M → G (G^[ν] M₁) ≤ G Mt := fun M₁ h =>
        hG.1 (((iterate_isConst hG hG' ν).1 h).trans (((iterate_isConst hG hG' ν).2.2 d (by omega) M).trans_eq hMt.symm))
      have hesucc : ∀ M₁, M₁ ≤ M → G (G^[ν] M₁) * (2 * (E ^ ν * ζ)) ≤ E ^ (ν + 1) * ζ := fun M₁ h => by
        calc _ ≤ G Mt * (2 * (E ^ ν * ζ)) := mul_le_mul_of_nonneg_right (hG2 M₁ h) (by positivity)
          _ = E ^ (ν + 1) * ζ := by rw [hE]; ring
      have hG0 : ∀ y, 0 < G y := fun y => by have := hG.2 y; linarith
      have hesucc' : ∀ M₁, M₁ ≤ M → G (G^[ν] M₁) * (E ^ ν * ζ) ≤ E ^ (ν + 1) * ζ := fun M₁ h =>
        le_trans (mul_le_mul_of_nonneg_left (by linarith) (hG0 _).le) (hesucc M₁ h)
      have hsum : ∑ i' ∈ insert i s, χ i' x * C x = ∑ i' ∈ s, χ i' x * C x + χ i x * C x := by
        rw [Finset.sum_insert his, add_comm]
      have hS0 : 0 ≤ ∑ i' ∈ s, χ i' x * C x :=
        Finset.sum_nonneg fun i' _ => mul_nonneg (c2 i' x) (hC0 x hx)
      -- everything for a bound `M₁ ≤ M` of the initial values
      have main : ∀ M₁, 1 ≤ M₁ → M₁ ≤ M → Adm M₁ (g x) (J x) (f x) (b x) (C x) → _ := fun M₁ h1 h2 h3 =>
        have hMν : 1 ≤ G^[ν] M₁ := h1.trans ((iterate_isConst hG hG' ν).2.1 M₁)
        have hA := hI.adm M₁ h1 h2 h3
        have hA' := hA.1.of_le hMν (mul_nonneg (c2 i x) (hC0 x hx)) (hrem x hx)
        have hst' := hst x hxi _ hMν hA'
        hch P x g g₁ g₂ J J₁ J₂ (f x) (kvec P (ℓ i)) (G^[ν] M₁) (b x) (∑ i' ∈ s, χ i' x * C x)
          (C x - ∑ i' ∈ s, χ i' x * C x) (χ i x * C x) (E ^ ν * ζ) ηp
          (sizeConst G ν M₁ * (|ip (g x) (J x) (f x)| + √(C x)) + E ^ ν * ζ)
          (|ip (g x) (J x) (f x)| + √(C x)) hMν hA.1 (mul_nonneg (c2 i x) (hC0 x hx)) (hrem x hx) hS0
          (hm₂.lorentz x hxΩ) he0
          ((hesucc' M₁ h2).trans ((hsmall _ (by omega)).trans (min_le_right _ _))) hηp0.le hηe
          (add_nonneg (mul_nonneg ((sizeConst_props hG hG' ν).1 M₁) (by positivity)) he0.le) (by positivity)
          (by rw [add_sub_cancel]) hI.close hI.err hA.2 (hI.phase i (hsub1 hxi)) (hm₂.close x hxΩ).1
          hst'.1 hst'.2.1 hst'.2.2
      obtain ⟨-, r2, r3, -, r5⟩ := main M hM le_rfl (hadm x hx)
      refine ⟨r2.mono (hesucc' M le_rfl), ?_, fun i' hi' => ?_, fun M₁ h1 h2 h3 => ?_⟩
      · rw [hsum]
        have h4 := hesucc' M le_rfl
        exact ⟨r3.tensor.mono h4, r3.norm.trans h4, r3.trace.trans h4⟩
      · have h4 : VLe (kvec P (ℓ i')) 1 := (vLe_iff zero_le_one).2 (c6 i').le
        refine (r5 _ h4).trans (le_trans ?_ (hesucc M le_rfl))
        have h5 := hI.phase i' hi'
        exact mul_le_mul_of_nonneg_left (by linarith) (hG0 _).le
      · obtain ⟨t1, -, -, t4, -⟩ := main M₁ h1 h2 h3
        rw [Function.iterate_succ_apply', hsum]
        refine ⟨by rw [← sub_sub]; exact t1, ?_⟩
        have h6 : G (G^[ν] M₁) * ((|ip (g x) (J x) (f x)| + √(C x))
            + (sizeConst G ν M₁ * (|ip (g x) (J x) (f x)| + √(C x)) + E ^ ν * ζ) + E ^ ν * ζ)
            ≤ sizeConst G (ν + 1) M₁ * (|ip (g x) (J x) (f x)| + √(C x)) + E ^ (ν + 1) * ζ := by
          have h7 := hesucc M₁ h2
          simp only [sizeConst]
          linarith [h7]
        exact ⟨t4.cur.mono h6, fun c d' a a' => (t4.d2 c d' a a').trans h6⟩
    · -- a point outside the patch: nothing changes
      rw [hcount' x hxi]
      obtain ⟨o1, o2, -, o4, o5, o6⟩ := hm₂.off_all P (isClosed_tsupport _) hxi
      have h0 : χ i x * C x = 0 := image_eq_zero_of_notMem_tsupport (f := Ci) hxi
      have hsum : ∑ i' ∈ insert i s, χ i' x * C x = ∑ i' ∈ s, χ i' x * C x := by
        rw [Finset.sum_insert his, h0, zero_add]
      have o4' : ∀ c d' a a', pd P c (pd P d' fun y => g₂ y a a') x = pd P c (pd P d' fun y => g₁ y a a') x :=
        fun c d' a a' => congrFun (congrFun (congrFun (congrFun o4 c) d') a) a'
      refine ⟨by rw [o1]; exact hI.close, ?_, fun i' hi' => by rw [o2]; exact hI.phase i' hi',
        fun M₁ h1 h2 h3 => ?_⟩
      · rw [hsum]
        refine ⟨?_, ?_, ?_⟩
        · rw [o2, o5]; exact hI.err.tensor
        · rw [o1, o2]; exact hI.err.norm
        · rw [o6]; exact hI.err.trace
      · rw [hsum, o1, o2]
        refine ⟨(hI.adm M₁ h1 h2 h3).1, ⟨by rw [o2]; exact (hI.adm M₁ h1 h2 h3).2.cur, fun c d' a a' => ?_⟩⟩
        rw [o4']; exact (hI.adm M₁ h1 h2 h3).2.d2 c d' a a'

/-- The estimates of `one_term` (F3). -/
def TermEst (K : ℝ → ℝ) (η : ℝ) (g : Pt m → Mat4) (J f : Pt m → Vec4) (b C : Pt m → ℝ) (g' : Pt m → Mat4)
    (J' : Pt m → Vec4) : Prop :=
  ∀ x ∈ tsupport C, StepErr P g J g' J' (b x) (C x • dyad (f x)) x η ∧
    ∀ M₁, 1 ≤ M₁ → Adm M₁ (g x) (J x) (f x) (b x) (C x) →
      StepSize P g J g' J' x (K M₁ * (|ip (g x) (J x) (f x)| + √(C x)) + η)

/-- All patches are done. -/
theorem one_end (ctx : OneCtx P K₀ G M η Mt E ζ ηp Ω g J f b C χ ℓ) {g₁ : Pt m → Mat4} {J₁ : Pt m → Vec4}
    (hm : Move P Ω (tsupport C) (((Finset.univ : Finset (Fin N)).card : ℝ) * ηp) g J g₁ J₁)
    (hinv : ∀ x ∈ tsupport C, PatchInv P g J f b C χ ℓ G M E ζ Finset.univ g₁ J₁ x (cntP χ C Finset.univ x)) :
    Move P Ω (tsupport C) η g J g₁ J₁ ∧ TermEst P (fun M => 1 + sizeConst G (3 ^ m) M) η g J f b C g₁ J₁ := by
  classical
  obtain ⟨hK₀, hG, hG', hGK, hch, hMtd, hEd, hζd, hηpd, hM, hη, hΩ, hg, hJ, hf, hb, hC, hlor, hS, hSΩ, hadm, c1, c2, c3, c4,
    c5, c6, c7⟩ := ctx
  have hMt := hMtd
  have hE := hEd
  have hζ := hζd
  have hηp := hηpd
  obtain ⟨d, hd⟩ : ∃ d, d = 3 ^ m := ⟨_, rfl⟩
  rw [← hd] at hMt hζ c5
  set S := tsupport C with hSdef
  have hMt1 : 1 ≤ Mt := by rw [hMt]; exact hM.trans ((iterate_isConst hG hG' d).2.1 M)
  have hGMt := hG.2 Mt
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hEp : ∀ n : ℕ, 0 < E ^ n := fun n => pow_pos hE0 n
  have hζ0 : 0 < ζ := by rw [hζ]; exact div_pos (lt_min hη one_pos) (hEp _)
  have hsmall : ∀ ν ≤ d + 1, E ^ ν * ζ ≤ min η 1 := fun ν hν => by
    calc E ^ ν * ζ ≤ E ^ (d + 1) * ζ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE1 hν) hζ0.le
      _ = min η 1 := by rw [hζ]; field_simp
  have hN0 : (0:ℝ) < N + 1 := by positivity
  have hηp0 : 0 < ηp := by rw [hηp]; exact div_pos hζ0 hN0
  have hηp1 : ηp ≤ ζ := hηp.trans_le <| div_le_self hζ0.le (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])
  have hC0 : ∀ x ∈ S, 0 ≤ C x := fun x hx => (hadm x hx).c_nonneg
  let cnt : Finset (Fin N) → Pt m → ℕ := cntP χ C
  have hcnt : ∀ s x, cnt s x ≤ d := fun s x => c5 x _ fun i hi => by
    have := (Finset.mem_filter.1 hi).2
    exact tsupport_mul_subset_left this
  refine ⟨hm.mono P subset_rfl ?_, fun x hx => ?_⟩
  · have h1 := (hsmall 0 (Nat.zero_le _)).trans (min_le_left _ _)
    have h2 : ((Finset.univ : Finset (Fin N)).card : ℝ) * ηp ≤ ζ := by
      rw [Finset.card_univ, Fintype.card_fin, hηp, mul_div_assoc', div_le_iff₀ hN0]
      nlinarith
    linarith
  · have hI : PatchInv P g J f b C χ ℓ G M E ζ Finset.univ g₁ J₁ x (cnt Finset.univ x) := hinv x hx
    have h1 : E ^ cnt Finset.univ x * ζ ≤ η := (hsmall _ (by have := hcnt Finset.univ x; omega)).trans (min_le_left _ _)
    have h2 : ∑ i, χ i x * C x = C x := by rw [← Finset.sum_mul, c4 x hx, one_mul]
    have h3 := hI.err
    rw [h2] at h3
    refine ⟨⟨h3.tensor.mono h1, h3.norm.trans h1, h3.trace.trans h1⟩, fun M₁ hM₁ hA => ?_⟩
    obtain ⟨M₂, m1, m2, m3, m4⟩ : ∃ M₂, 1 ≤ M₂ ∧ M₂ ≤ M ∧ M₂ ≤ M₁ ∧ Adm M₂ (g x) (J x) (f x) (b x) (C x) := by
      rcases le_total M₁ M with h | h
      · exact ⟨M₁, hM₁, h, le_rfl, hA⟩
      · exact ⟨M, hM, le_rfl, h, hadm x hx⟩
    have h4 := (hI.adm M₂ m1 m2 m4).2
    have h5 : sizeConst G (cnt Finset.univ x) M₂ ≤ 1 + sizeConst G d M₁ := by
      have h6 := (sizeConst_props hG hG' _).2.2 d (hcnt Finset.univ x) M₂
      have h7 := (sizeConst_props hG hG' d).2.1 m3
      linarith
    have h8 : sizeConst G (cnt Finset.univ x) M₂ * (|ip (g x) (J x) (f x)| + √(C x)) + E ^ cnt Finset.univ x * ζ
        ≤ (1 + sizeConst G d M₁) * (|ip (g x) (J x) (f x)| + √(C x)) + η :=
      add_le_add (mul_le_mul_of_nonneg_right h5 (by positivity)) h1
    rw [hd] at h8
    exact ⟨h4.cur.mono h8, fun c d' a a' => (h4.d2 c d' a a').trans h8⟩


end one

/-! ### The patches for a family -/

/-- Finitely many positive numbers have a common positive lower bound. -/
lemma exists_lower {ι : Type*} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i) : ∃ r₀ > 0, ∀ i, r₀ ≤ r i := by
  have h0 : 0 ≤ ∑ i, (r i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hr i)).le
  refine ⟨(1 + ∑ i, (r i)⁻¹)⁻¹, by positivity, fun i => inv_le_of_inv_le₀ (hr i) ?_⟩
  have := Finset.single_le_sum (f := fun i => (r i)⁻¹) (fun i _ => (inv_pos.2 (hr i)).le) (Finset.mem_univ i)
  linarith

lemma unif_cont {S : Set (Pt m)} (hS : IsCompact S) {J : Pt m → Vec4} (hJ : ContinuousOn J S) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ < δ → ‖J x - J y‖ ≤ ζ := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 (hS.uniformContinuousOn_of_continuous hJ) ζ hζ
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  rw [← dist_eq_norm] at hxy ⊢
  exact (h x hx y hy hxy).le

lemma phase_dot {k J J₀ : Vec4} {ζ : ℝ} (hζ : 0 < ζ) (hk : ‖k‖ = 1) (h0 : k ⬝ᵥ J₀ = 0) (h : ‖J - J₀‖ ≤ ζ / 8) :
    |k ⬝ᵥ J| ≤ ζ / 2 := by
  have h1 : k ⬝ᵥ J = k ⬝ᵥ (J - J₀) := by rw [dotProduct_sub, h0, sub_zero]
  rw [h1]
  have h2 := VLe.dot ((vLe_iff zero_le_one).2 hk.le) ((vLe_iff (by positivity)).2 h)
  linarith

/-- **F3a for a family.** The patches are the same for all states. If a patch meets `V` at a point where the terms are
active, all states have the same phase there. -/
theorem exists_patches_family (hP : Dirs P) {o : Type} [Fintype o] {S : o → Set (Pt m)} (hS : ∀ i, IsCompact (S i))
    {J f : o → Pt m → Vec4} (hJ : ∀ i, ContinuousOn (J i) (S i)) (hf : ∀ i, ContinuousOn (f i) (S i)) {V : Set (Pt m)}
    (hV : ∀ i j, ∀ x ∈ V, x ∈ S i → x ∈ S j ∧ J i x = J j x ∧ f i x = f j x) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ (N : ℕ) (χ : Fin N → Pt m → ℝ) (ℓ : o → Fin N → Pt m →L[ℝ] ℝ), (∀ i, ContDiff ℝ ∞ (χ i)) ∧
      (∀ i x, 0 ≤ χ i x) ∧ (∀ x, ∑ i, χ i x ≤ 1) ∧ (∀ i, ∀ x ∈ S i, ∑ j, χ j x = 1) ∧
      (∀ (x : Pt m) (s : Finset (Fin N)), (∀ i ∈ s, x ∈ tsupport (χ i)) → s.card ≤ 3 ^ m) ∧
      (∀ i j, ‖kvec P (ℓ i j)‖ = 1) ∧
      (∀ i j, ∀ x ∈ tsupport (χ j), x ∈ S i → |kvec P (ℓ i j) ⬝ᵥ J i x| + |kvec P (ℓ i j) ⬝ᵥ f i x| ≤ ζ) ∧
      ∀ i i' j, ℓ i j = ℓ i' j ∨ ∀ x ∈ V, x ∈ tsupport (χ j) → x ∉ S i ∧ x ∉ S i' := by
  choose δ₁ hδ₁ h1 using fun i => unif_cont (hS i) (hJ i) (show 0 < ζ / 8 by positivity)
  choose δ₂ hδ₂ h2 using fun i => unif_cont (hS i) (hf i) (show 0 < ζ / 8 by positivity)
  obtain ⟨δ, hδ, hδ'⟩ := exists_lower (fun i => min (δ₁ i) (δ₂ i)) fun i => lt_min (hδ₁ i) (hδ₂ i)
  obtain ⟨N, χ, c1, c2, c3, c4, c5, c6⟩ := exists_grid m (half_pos hδ) (isCompact_iUnion hS)
  have hsmall : ∀ i, ∀ x ∈ tsupport (χ i), ∀ y ∈ tsupport (χ i), ‖x - y‖ < δ := fun i x hx y hy =>
    (c3 i x hx y hy).trans_lt (half_lt_self hδ)
  -- the phase of the values at `y` serves for all points of the patch
  have hy : ∀ (i : o) (j : Fin N) (y : Pt m) (ℓ : Pt m →L[ℝ] ℝ), y ∈ tsupport (χ j) → y ∈ S i → ‖kvec P ℓ‖ = 1 →
      kvec P ℓ ⬝ᵥ J i y = 0 → kvec P ℓ ⬝ᵥ f i y = 0 →
      ∀ x ∈ tsupport (χ j), x ∈ S i → |kvec P ℓ ⬝ᵥ J i x| + |kvec P ℓ ⬝ᵥ f i x| ≤ ζ := by
    intro i j y ℓ hy hyS l1 l2 l3 x hx hxS
    have h3 := hsmall j x hx y hy
    have h4 := phase_dot hζ l1 l2 (h1 i x hxS y hyS (h3.trans_le ((hδ' i).trans (min_le_left _ _))))
    have h5 := phase_dot hζ l1 l3 (h2 i x hxS y hyS (h3.trans_le ((hδ' i).trans (min_le_right _ _))))
    linarith
  have hphase : ∀ j, ∃ ℓ : o → Pt m →L[ℝ] ℝ, (∀ i, ‖kvec P (ℓ i)‖ = 1 ∧
      ∀ x ∈ tsupport (χ j), x ∈ S i → |kvec P (ℓ i) ⬝ᵥ J i x| + |kvec P (ℓ i) ⬝ᵥ f i x| ≤ ζ) ∧
      ∀ i i', ℓ i = ℓ i' ∨ ∀ x ∈ V, x ∈ tsupport (χ j) → x ∉ S i ∧ x ∉ S i' := fun j => by
    by_cases hne : ∃ y ∈ V, y ∈ tsupport (χ j) ∧ ∃ i, y ∈ S i
    · obtain ⟨y, hyV, hyχ, i₀, hyS⟩ := hne
      obtain ⟨ℓ, l1, l2, l3⟩ := Dirs.exists_phase P hP (J i₀ y) (f i₀ y)
      refine ⟨fun _ => ℓ, fun i => ⟨l1, ?_⟩, fun _ _ => Or.inl rfl⟩
      obtain ⟨e1, e2, e3⟩ := hV i₀ i y hyV hyS
      exact hy i j y ℓ hyχ e1 l1 (e2 ▸ l2) (e3 ▸ l3)
    · have h3 : ∀ i, ∃ ℓ : Pt m →L[ℝ] ℝ, ‖kvec P ℓ‖ = 1 ∧
          ∀ x ∈ tsupport (χ j), x ∈ S i → |kvec P ℓ ⬝ᵥ J i x| + |kvec P ℓ ⬝ᵥ f i x| ≤ ζ := fun i => by
        by_cases hi : ∃ y ∈ tsupport (χ j), y ∈ S i
        · obtain ⟨y, hyχ, hyS⟩ := hi
          obtain ⟨ℓ, l1, l2, l3⟩ := Dirs.exists_phase P hP (J i y) (f i y)
          exact ⟨ℓ, l1, hy i j y ℓ hyχ hyS l1 l2 l3⟩
        · obtain ⟨ℓ, l1, -, -⟩ := Dirs.exists_phase P hP 0 0
          exact ⟨ℓ, l1, fun x hx hxS => absurd ⟨x, hx, hxS⟩ hi⟩
      choose ℓ l1 l2 using h3
      exact ⟨ℓ, fun i => ⟨l1 i, l2 i⟩, fun i i' => Or.inr fun x hx hxχ =>
        ⟨fun h => hne ⟨x, hx, hxχ, i, h⟩, fun h => hne ⟨x, hx, hxχ, i', h⟩⟩⟩
  choose ℓ l1 l2 using hphase
  exact ⟨N, χ, fun i j => ℓ j i, c1, c2, c4, fun i x hx => c5 x (Set.mem_iUnion.2 ⟨i, hx⟩), c6,
    fun i j => (l1 j i).1, fun i j => (l1 j i).2, fun i i' j => l2 j i i'⟩

lemma tsupport_mul_left' {χ C : Pt m → ℝ} : tsupport (fun y => χ y * C y) ⊆ tsupport χ := tsupport_mul_subset_left
lemma tsupport_mul_right' {χ C : Pt m → ℝ} : tsupport (fun y => χ y * C y) ⊆ tsupport C := tsupport_mul_subset_right

/-- **F3 for a finite family of states.** `one_term` for the states `(g i, J i)` with the terms `C i f i f i`; if they
coincide on the open set `V ⊆ Ω`, the new states do. -/
theorem one_term_family (hP : Dirs P) : ∃ K : ℝ → ℝ, IsConst K ∧ ∀ {o : Type} [Fintype o] (M : ℝ) (Ω V : Set (Pt m))
    (g : o → Pt m → Mat4) (J f : o → Pt m → Vec4) (b C : o → Pt m → ℝ), 1 ≤ M → IsOpen Ω → IsOpen V → V ⊆ Ω →
    (∀ i, ContDiffOn ℝ ∞ (g i) Ω) → (∀ i, ContDiffOn ℝ ∞ (J i) Ω) → (∀ i, ContDiffOn ℝ ∞ (f i) Ω) →
    (∀ i, ContDiffOn ℝ ∞ (b i) Ω) → (∀ i, ContDiffOn ℝ ∞ (C i) Ω) → (∀ i, ∀ x ∈ Ω, IsLorentzian (g i x)) →
    (∀ i, IsCompact (tsupport (C i))) → (∀ i, tsupport (C i) ⊆ Ω) →
    (∀ i, ∀ x ∈ tsupport (C i), Adm M (g i x) (J i x) (f i x) (b i x) (C i x)) →
    (∀ i j, Same V (g i) (g j) (J i) (J j)) → (∀ i j, ∀ x ∈ V, b i x = b j x) →
    (∀ i j, SameTerm V (f i) (f j) (C i) (C j)) →
    ∀ η : ℝ, 0 < η → ∃ (g' : o → Pt m → Mat4) (J' : o → Pt m → Vec4),
      (∀ i, Move P Ω (tsupport (C i)) η (g i) (J i) (g' i) (J' i) ∧
        TermEst P K η (g i) (J i) (f i) (b i) (C i) (g' i) (J' i)) ∧
      ∀ i j, Same V (g' i) (g' j) (J' i) (J' j) := by
  classical
  obtain ⟨K₀, hK₀, hE4⟩ := patch_family P
  obtain ⟨G, hG, hG', hGK, hch⟩ := term_chain hK₀
  refine ⟨fun M => 1 + sizeConst G (3 ^ m) M, ⟨fun M M' h => ?_, fun M => ?_⟩, ?_⟩
  · have := (sizeConst_props hG hG' (3 ^ m)).2.1 h; simpa using this
  · have := (sizeConst_props hG hG' (3 ^ m)).1 M; linarith
  intro o _ M Ω V g J f b C hM hΩ hV hVΩ hg hJ hf hb hC hlor hS hSΩ hadm hs hbs hts η hη
  obtain ⟨Mt, hMt⟩ : ∃ Mt, Mt = G^[3 ^ m] M := ⟨_, rfl⟩
  have hMt1 : 1 ≤ Mt := by rw [hMt]; exact hM.trans ((iterate_isConst hG hG' _).2.1 M)
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * G Mt := ⟨_, rfl⟩
  have hE0 : 0 < E := by have := hG.2 Mt; linarith
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = min η 1 / E ^ (3 ^ m + 1) := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by rw [hζ]; exact div_pos (lt_min hη one_pos) (pow_pos hE0 _)
  have hsupp := fun i j x (hx : x ∈ V) => mem_tsupport_congr hV (fun x hx => (hts i j x hx).1) hx
  obtain ⟨N, χ, ℓ, c1, c2, c3, c4, c5, c6, c7, c8⟩ := exists_patches_family P hP hS
    (fun i => (hJ i).continuousOn.mono (hSΩ i)) (fun i => (hf i).continuousOn.mono (hSΩ i)) (V := V)
    (fun i j x hx hxi => ⟨(hsupp i j x hx).1 hxi, (hs i j x hx).2, (hts i j x hx).2 hxi⟩) hζ0
  obtain ⟨ηp, hηp⟩ : ∃ ηp, ηp = ζ / (N + 1) := ⟨_, rfl⟩
  have hηp0 : 0 < ηp := by rw [hηp]; positivity
  have ctx : ∀ i, OneCtx P K₀ G M η Mt E ζ ηp Ω (g i) (J i) (f i) (b i) (C i) χ (ℓ i) := fun i =>
    ⟨hK₀, hG, hG', hGK, hch, hMt, hE, hζ, hηp, hM, hη, hΩ, hg i, hJ i, hf i, hb i, hC i, hlor i, hS i, hSΩ i, hadm i,
      c1, c2, c3, c4 i, c5, c6 i, c7 i⟩
  have key : ∀ s : Finset (Fin N), ∃ (g₁ : o → Pt m → Mat4) (J₁ : o → Pt m → Vec4),
      (∀ i, Move P Ω (tsupport (C i)) (s.card * ηp) (g i) (J i) (g₁ i) (J₁ i) ∧
        ∀ x ∈ tsupport (C i), PatchInv P (g i) (J i) (f i) (b i) (C i) χ (ℓ i) G M E ζ s (g₁ i) (J₁ i) x
          (cntP χ (C i) s x)) ∧ ∀ i j, Same V (g₁ i) (g₁ j) (J₁ i) (J₁ j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨g, J, fun i => one_start P (ctx i), hs⟩
    | insert k s hks ih =>
      obtain ⟨g₁, J₁, h1, hs₁⟩ := ih
      choose a1 a2 a3 using fun i => one_insert P (ctx i) hks (h1 i).1 (h1 i).2
      obtain ⟨g₂, J₂, h2, hs₂⟩ := hE4 (o := o) Mt Ω V g₁ J₁ f b (fun i y => χ k y * C i y) (fun i => ℓ i k) hMt1 hΩ hV hVΩ
        (fun i => (h1 i).1.smooth_g) (fun i => (h1 i).1.smooth_J) hf hb (fun i => (c1 k).contDiffOn.mul (hC i))
        (fun i => (h1 i).1.lorentz) (fun i => (hS i).of_isClosed_subset (isClosed_tsupport _) tsupport_mul_right')
        (fun i => tsupport_mul_right'.trans (hSΩ i)) a1 (fun i => c6 i k) a2 hs₁ hbs
        (fun i j x hx => ⟨by simp only [(hts i j x hx).1], fun h => (hts i j x hx).2 (tsupport_mul_right' h)⟩)
        (fun i j => (c8 i j k).imp id fun h x hx => ⟨fun h' => (h x hx (tsupport_mul_left' h')).1 (tsupport_mul_right' h'),
          fun h' => (h x hx (tsupport_mul_left' h')).2 (tsupport_mul_right' h')⟩) ηp hηp0
      exact ⟨g₂, J₂, fun i => a3 i _ _ (h2 i).1 (h2 i).2, hs₂⟩
  obtain ⟨g₁, J₁, h1, hs₁⟩ := key Finset.univ
  exact ⟨g₁, J₁, fun i => one_end P (ctx i) (h1 i).1 (h1 i).2, hs₁⟩

/-! ## Finitely many terms -/

/-- The number of terms in `s` that are active at `x`. -/
def cntT {ι : Type} (C : ι → Pt m → ℝ) (s : Finset ι) (x : Pt m) : ℕ := by
  classical
  exact (s.filter fun l => x ∈ tsupport (C l)).card

/-- The statement of `terms_chain` (F4a) for the function `G`. -/
def TermsChain (K₁ G : ℝ → ℝ) : Prop :=
    ∀ {m : ℕ} (P : Fin 4 → Pt m) (ι : Type) [Fintype ι] [DecidableEq ι] (x : Pt m) (g g₁ g₂ : Pt m → Mat4)
    (J J₁ J₂ : Pt m → Vec4) (act : ι → Prop) (f : ι → Vec4) (c : ι → ℝ) (l₀ : ι) (R : Mat4) (M₁ b e η s ψ : ℝ),
    1 ≤ M₁ → AdmN M₁ (g₁ x) (J₁ x) b act f c → act l₀ → IsLorentzian (g₂ x) → 0 < e → G M₁ * e ≤ 1 → 0 ≤ η →
    η ≤ e → 0 ≤ s → 0 ≤ ψ → |ip (g x) (J x) (f l₀)| + √(c l₀) ≤ ψ →
    MLe (g₁ x - g x) e → StepErr P g J g₁ J₁ b R x e → StepSize P g J g₁ J₁ x s → MLe (g₂ x - g₁ x) η →
    StepErr P g₁ J₁ g₂ J₂ b (c l₀ • dyad (f l₀)) x η →
    StepSize P g₁ J₁ g₂ J₂ x (K₁ M₁ * (|ip (g₁ x) (J₁ x) (f l₀)| + √(c l₀)) + η) →
      AdmN (G M₁) (g₂ x) (J₂ x) b (fun l => act l ∧ l ≠ l₀) f (Function.update c l₀ 0) ∧
      MLe (g₂ x - g x) (G M₁ * e) ∧ StepErr P g J g₂ J₂ b (R + c l₀ • dyad (f l₀)) x (G M₁ * e) ∧
      StepSize P g J g₂ J₂ x (G M₁ * (ψ + s + e))

/-- Everything that is fixed while the terms are done, for one state. -/
structure ManyCtx (K₁ G : ℝ → ℝ) (M η Mt E ζ ηp : ℝ) {ι : Type} [Fintype ι] (Ω S : Set (Pt m)) (g : Pt m → Mat4)
    (J : Pt m → Vec4) (b : Pt m → ℝ) (f : ι → Pt m → Vec4) (C : ι → Pt m → ℝ) : Prop where
  hK₁ : IsConst K₁
  hG : IsConst G
  hG' : ∀ M, M ≤ G M
  hch : TermsChain K₁ G
  hMt : Mt = G^[Fintype.card ι] M
  hE : E = 2 * G Mt
  hζ : ζ = min η 1 / E ^ (Fintype.card ι + 1)
  hηp : ηp = ζ / (Fintype.card ι + 1)
  hM : 1 ≤ M
  hη : 0 < η
  hΩ : IsOpen Ω
  hS : IsCompact S
  hSΩ : S ⊆ Ω
  hg : ContDiffOn ℝ ∞ g Ω
  hJ : ContDiffOn ℝ ∞ J Ω
  hb : ContDiffOn ℝ ∞ b Ω
  hf : ∀ l, ContDiffOn ℝ ∞ (f l) Ω
  hC : ∀ l, ContDiffOn ℝ ∞ (C l) Ω
  hlor : ∀ x ∈ Ω, IsLorentzian (g x)
  hsupp : ∀ l, tsupport (C l) ⊆ S
  hadm : ∀ x ∈ S, AdmN M (g x) (J x) (b x) (fun l => x ∈ tsupport (C l)) (fun l => f l x) (fun l => C l x)

section many
variable {K₁ G : ℝ → ℝ} {M η Mt E ζ ηp : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {Ω S : Set (Pt m)} {g : Pt m → Mat4}
    {J : Pt m → Vec4} {b : Pt m → ℝ} {f : ι → Pt m → Vec4} {C : ι → Pt m → ℝ}

/-- No term is done. -/
theorem many_start (ctx : ManyCtx K₁ G M η Mt E ζ ηp Ω S g J b f C) :
    Move P Ω S (((∅ : Finset ι).card : ℝ) * ηp) g J g J ∧
      ∀ x ∈ S, TermInv P g J b f C G M (E ^ cntT C ∅ x * ζ) ∅ g J x (cntT C ∅ x) := by
  classical
  obtain ⟨hK₁, hG, hG', hch, hMtd, hEd, hζd, hηpd, hM, hη, hΩ, hS, hSΩ, hg, hJ, hb, hf, hC, hlor, hsupp, hadm⟩ := ctx
  have hMt := hMtd
  have hE := hEd
  have hζ := hζd
  have hηp := hηpd
  obtain ⟨d, hd⟩ : ∃ d, d = Fintype.card ι := ⟨_, rfl⟩
  rw [← hd] at hMt hζ hηp
  have hMt1 : 1 ≤ Mt := by rw [hMt]; exact hM.trans ((iterate_isConst hG hG' d).2.1 M)
  have hGMt := hG.2 Mt
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hEp : ∀ n : ℕ, 0 < E ^ n := fun n => pow_pos hE0 n
  have hG0 : ∀ y, 0 < G y := fun y => by have := hG.2 y; linarith
  have hζ0 : 0 < ζ := by rw [hζ]; exact div_pos (lt_min hη one_pos) (hEp _)
  have hsmall : ∀ ν ≤ d + 1, E ^ ν * ζ ≤ min η 1 := fun ν hν => by
    calc E ^ ν * ζ ≤ E ^ (d + 1) * ζ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE1 hν) hζ0.le
      _ = min η 1 := by rw [hζ]; field_simp
  have hN0 : (0:ℝ) < d + 1 := by positivity
  have hηp0 : 0 < ηp := by rw [hηp]; exact div_pos hζ0 hN0
  have hηp1 : ηp ≤ ζ := hηp.trans_le <| div_le_self hζ0.le (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])
  let cnt : Finset ι → Pt m → ℕ := cntT C
  have hcnt : ∀ s x, cnt s x ≤ d := fun s x => by rw [hd]; exact Finset.card_le_univ _
  refine ⟨Move.refl P (by simp) hg hJ hlor, fun x hx => ?_⟩
  have h0 : cnt ∅ x = 0 := by simp [cnt, cntT]
  change TermInv P g J b f C G M (E ^ cnt ∅ x * ζ) ∅ g J x (cnt ∅ x)
  rw [h0]
  refine ⟨fun a a' => by simpa using hζ0.le, ⟨fun a a' => ?_, ?_, ?_⟩, fun M₁ h1 h2 h3 => ⟨?_, fun ψ h4 h5 => ?_⟩⟩
  · simp only [Finset.sum_empty, smul_zero, sub_zero, sub_self, Matrix.zero_apply, abs_zero]
    positivity
  · have : gtr (g x) (0 : Mat4) = 0 := by simp [gtr]
    simp only [Finset.sum_empty, this, add_zero, sub_self, abs_zero]; positivity
  · simp only [sub_self, abs_zero]; positivity
  · simpa using h3
  · refine ⟨fun a => ?_, fun c d' a a' => ?_⟩
    · simp only [sub_self, Pi.zero_apply, abs_zero, sizeConst, zero_mul, zero_add]; positivity
    · simp only [sub_self, abs_zero, sizeConst, zero_mul, zero_add]; positivity

/-- One more term. -/
theorem many_insert (ctx : ManyCtx K₁ G M η Mt E ζ ηp Ω S g J b f C) {s : Finset ι} {l₀ : ι} (hls : l₀ ∉ s)
    {g₁ : Pt m → Mat4} {J₁ : Pt m → Vec4} (hm : Move P Ω S ((s.card : ℝ) * ηp) g J g₁ J₁)
    (hinv : ∀ x ∈ S, TermInv P g J b f C G M (E ^ cntT C s x * ζ) s g₁ J₁ x (cntT C s x)) :
    (∀ x ∈ tsupport (C l₀), Adm Mt (g₁ x) (J₁ x) (f l₀ x) (b x) (C l₀ x)) ∧
    ∀ (g₂ : Pt m → Mat4) (J₂ : Pt m → Vec4), Move P Ω (tsupport (C l₀)) ηp g₁ J₁ g₂ J₂ →
      TermEst P K₁ ηp g₁ J₁ (f l₀) b (C l₀) g₂ J₂ →
      Move P Ω S (((insert l₀ s).card : ℝ) * ηp) g J g₂ J₂ ∧
      ∀ x ∈ S, TermInv P g J b f C G M (E ^ cntT C (insert l₀ s) x * ζ) (insert l₀ s) g₂ J₂ x (cntT C (insert l₀ s) x) := by
  classical
  obtain ⟨hK₁, hG, hG', hch, hMtd, hEd, hζd, hηpd, hM, hη, hΩ, hS, hSΩ, hg, hJ, hb, hf, hC, hlor, hsupp, hadm⟩ := ctx
  have hMt := hMtd
  have hE := hEd
  have hζ := hζd
  have hηp := hηpd
  obtain ⟨d, hd⟩ : ∃ d, d = Fintype.card ι := ⟨_, rfl⟩
  rw [← hd] at hMt hζ hηp
  have hMt1 : 1 ≤ Mt := by rw [hMt]; exact hM.trans ((iterate_isConst hG hG' d).2.1 M)
  have hGMt := hG.2 Mt
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hEp : ∀ n : ℕ, 0 < E ^ n := fun n => pow_pos hE0 n
  have hG0 : ∀ y, 0 < G y := fun y => by have := hG.2 y; linarith
  have hζ0 : 0 < ζ := by rw [hζ]; exact div_pos (lt_min hη one_pos) (hEp _)
  have hsmall : ∀ ν ≤ d + 1, E ^ ν * ζ ≤ min η 1 := fun ν hν => by
    calc E ^ ν * ζ ≤ E ^ (d + 1) * ζ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE1 hν) hζ0.le
      _ = min η 1 := by rw [hζ]; field_simp
  have hN0 : (0:ℝ) < d + 1 := by positivity
  have hηp0 : 0 < ηp := by rw [hηp]; exact div_pos hζ0 hN0
  have hηp1 : ηp ≤ ζ := hηp.trans_le <| div_le_self hζ0.le (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])
  let cnt : Finset ι → Pt m → ℕ := cntT C
  have hcnt : ∀ s x, cnt s x ≤ d := fun s x => by rw [hd]; exact Finset.card_le_univ _
  have hcount : ∀ x, x ∈ tsupport (C l₀) → cnt (insert l₀ s) x = cnt s x + 1 := fun x hx => by
    simp only [cnt, cntT]
    rw [Finset.filter_insert, ite_eq_left hx, Finset.card_insert_of_notMem]
    simp [hls]
  have hcount' : ∀ x, x ∉ tsupport (C l₀) → cnt (insert l₀ s) x = cnt s x := fun x hx => by
    simp only [cnt, cntT]
    rw [Finset.filter_insert, ite_eq_right hx]
  have hlt : ∀ x, x ∈ tsupport (C l₀) → cnt s x + 1 ≤ d := fun x hx => by
    rw [← hcount x hx]; exact hcnt _ _
  have hadmN : ∀ x ∈ tsupport (C l₀), ∀ M₁, 1 ≤ M₁ → M₁ ≤ M →
      AdmN M₁ (g x) (J x) (b x) (fun l => x ∈ tsupport (C l)) (fun l => f l x) (fun l => C l x) →
      Adm (G^[cnt s x] M₁) (g₁ x) (J₁ x) (f l₀ x) (b x) (C l₀ x) := fun x hx M₁ h1 h2 h3 => by
    have h4 := (((hinv x (hsupp l₀ hx)).adm M₁ h1 h2 h3).1).adm (l := l₀)
      (h1.trans ((iterate_isConst hG hG' _).2.1 M₁)) ⟨hx, hls⟩
    simpa only [ite_eq_right hls] using h4
  refine ⟨fun x hx => (hadmN x hx M hM le_rfl (hadm x (hsupp l₀ hx))).mono
    (hM.trans ((iterate_isConst hG hG' _).2.1 M)) (((iterate_isConst hG hG' _).2.2 d (hcnt s x) M).trans_eq hMt.symm),
    fun g₂ J₂ hm₂ hst => ⟨?_, fun x hx => ?_⟩⟩
  · exact (hm.trans P hm₂ hΩ hg).mono P (Set.union_subset subset_rfl (hsupp l₀))
      (by rw [Finset.card_insert_of_notMem hls]; push_cast; linarith)
  · have hI := hinv x hx
    change TermInv P g J b f C G M (E ^ cnt (insert l₀ s) x * ζ) (insert l₀ s) g₂ J₂ x (cnt (insert l₀ s) x)
    by_cases hxi : x ∈ tsupport (C l₀)
    · rw [hcount x hxi]
      set ν := cnt s x with hν
      have hνd := hlt x hxi
      have hxΩ := hSΩ hx
      have he0 : 0 < E ^ ν * ζ := mul_pos (hEp _) hζ0
      have hηe : ηp ≤ E ^ ν * ζ := hηp1.trans (le_mul_of_one_le_left hζ0.le (one_le_pow₀ hE1))
      have hG2 : ∀ M₁, M₁ ≤ M → G (G^[ν] M₁) ≤ G Mt := fun M₁ h =>
        hG.1 (((iterate_isConst hG hG' ν).1 h).trans (((iterate_isConst hG hG' ν).2.2 d (by omega) M).trans_eq hMt.symm))
      have hesucc : ∀ M₁, M₁ ≤ M → G (G^[ν] M₁) * (2 * (E ^ ν * ζ)) ≤ E ^ (ν + 1) * ζ := fun M₁ h => by
        calc _ ≤ G Mt * (2 * (E ^ ν * ζ)) := mul_le_mul_of_nonneg_right (hG2 M₁ h) (by positivity)
          _ = E ^ (ν + 1) * ζ := by rw [hE]; ring
      have hesucc' : ∀ M₁, M₁ ≤ M → G (G^[ν] M₁) * (E ^ ν * ζ) ≤ E ^ (ν + 1) * ζ := fun M₁ h =>
        le_trans (mul_le_mul_of_nonneg_left (by linarith) (hG0 _).le) (hesucc M₁ h)
      have hsum : ∑ l ∈ insert l₀ s, C l x • dyad (f l x)
          = ∑ l ∈ s, C l x • dyad (f l x) + C l₀ x • dyad (f l₀ x) := by
        rw [Finset.sum_insert hls, add_comm]
      have hact : (fun l => x ∈ tsupport (C l) ∧ l ∉ insert l₀ s)
          = fun l => (x ∈ tsupport (C l) ∧ l ∉ s) ∧ l ≠ l₀ := by
        funext l; simp only [Finset.mem_insert, not_or, eq_iff_iff]; tauto
      have hupd : (fun l => if l ∈ insert l₀ s then 0 else C l x)
          = Function.update (fun l => if l ∈ s then 0 else C l x) l₀ 0 := by
        funext l
        by_cases h : l = l₀
        · subst h; simp
        · simp [Finset.mem_insert, h]
      have main : ∀ M₁ ψ, 1 ≤ M₁ → M₁ ≤ M →
          AdmN M₁ (g x) (J x) (b x) (fun l => x ∈ tsupport (C l)) (fun l => f l x) (fun l => C l x) → 0 ≤ ψ →
          (∀ l, x ∈ tsupport (C l) → |ip (g x) (J x) (f l x)| + √(C l x) ≤ ψ) →
          AdmN (G (G^[ν] M₁)) (g₂ x) (J₂ x) (b x) (fun l => (x ∈ tsupport (C l) ∧ l ∉ s) ∧ l ≠ l₀)
            (fun l => f l x) (Function.update (fun l => if l ∈ s then 0 else C l x) l₀ 0) ∧
          MLe (g₂ x - g x) (G (G^[ν] M₁) * (E ^ ν * ζ)) ∧
          StepErr P g J g₂ J₂ (b x) (∑ l ∈ s, C l x • dyad (f l x) + C l₀ x • dyad (f l₀ x)) x
            (G (G^[ν] M₁) * (E ^ ν * ζ)) ∧
          StepSize P g J g₂ J₂ x
            (G (G^[ν] M₁) * (ψ + (sizeConst G ν M₁ * ψ + E ^ ν * ζ) + E ^ ν * ζ)) := by
        intro M₁ ψ h1 h2 h3 h4 h5
        have hMν : 1 ≤ G^[ν] M₁ := h1.trans ((iterate_isConst hG hG' ν).2.1 M₁)
        have hA := hI.adm M₁ h1 h2 h3
        have hst' := hst x hxi
        have := hch P ι x g g₁ g₂ J J₁ J₂ (fun l => x ∈ tsupport (C l) ∧ l ∉ s) (fun l => f l x)
          (fun l => if l ∈ s then 0 else C l x) l₀ (∑ l ∈ s, C l x • dyad (f l x)) (G^[ν] M₁) (b x) (E ^ ν * ζ) ηp
          (sizeConst G ν M₁ * ψ + E ^ ν * ζ) ψ hMν hA.1 ⟨hxi, hls⟩ (hm₂.lorentz x hxΩ) he0
          ((hesucc' M₁ h2).trans ((hsmall _ (by omega)).trans (min_le_right _ _))) hηp0.le hηe
          (add_nonneg (mul_nonneg ((sizeConst_props hG hG' ν).1 M₁) h4) he0.le) h4
          (by simpa only [ite_eq_right hls] using h5 l₀ hxi) hI.close hI.err (hA.2 ψ h4 h5) (hm₂.close x hxΩ).1
          (by simpa only [ite_eq_right hls] using hst'.1)
          (by simpa only [ite_eq_right hls] using hst'.2 _ hMν (hadmN x hxi M₁ h1 h2 h3))
        simpa only [ite_eq_right hls] using this
      obtain ⟨ψ₀, hψ₀, hψ₁⟩ : ∃ ψ : ℝ, 0 ≤ ψ ∧ ∀ l, x ∈ tsupport (C l) →
          |ip (g x) (J x) (f l x)| + √(C l x) ≤ ψ :=
        ⟨20 * M ^ 3, by positivity, fun l hl => (hadm x hx).psi_le hM hl⟩
      obtain ⟨-, r2, r3, -⟩ := main M ψ₀ hM le_rfl (hadm x hx) hψ₀ hψ₁
      have h4 := hesucc' M le_rfl
      refine ⟨r2.mono h4, ?_, fun M₁ h1 h2 h3 => ?_⟩
      · rw [hsum]
        exact ⟨r3.tensor.mono h4, r3.norm.trans h4, r3.trace.trans h4⟩
      · rw [Function.iterate_succ_apply', hact, hupd]
        refine ⟨(main M₁ ψ₀ h1 h2 h3 hψ₀ hψ₁).1, fun ψ h5 h6 => ?_⟩
        have t4 := (main M₁ ψ h1 h2 h3 h5 h6).2.2.2
        have h8 : G (G^[ν] M₁) * (ψ + (sizeConst G ν M₁ * ψ + E ^ ν * ζ) + E ^ ν * ζ)
            ≤ sizeConst G (ν + 1) M₁ * ψ + E ^ (ν + 1) * ζ := by
          have h7 := hesucc M₁ h2
          simp only [sizeConst]
          linarith [h7]
        exact ⟨t4.cur.mono h8, fun c d' a a' => (t4.d2 c d' a a').trans h8⟩
    · rw [hcount' x hxi]
      obtain ⟨o1, o2, -, o4, o5, o6⟩ := hm₂.off_all P (isClosed_tsupport _) hxi
      have h0 : C l₀ x = 0 := image_eq_zero_of_notMem_tsupport hxi
      have hsum : ∑ l ∈ insert l₀ s, C l x • dyad (f l x) = ∑ l ∈ s, C l x • dyad (f l x) := by
        rw [Finset.sum_insert hls, h0, zero_smul, zero_add]
      have o4' : ∀ c d' a a', pd P c (pd P d' fun y => g₂ y a a') x = pd P c (pd P d' fun y => g₁ y a a') x :=
        fun c d' a a' => congrFun (congrFun (congrFun (congrFun o4 c) d') a) a'
      have hact : (fun l => x ∈ tsupport (C l) ∧ l ∉ insert l₀ s) = fun l => x ∈ tsupport (C l) ∧ l ∉ s := by
        funext l
        by_cases h : l = l₀
        · subst h; simp [hxi]
        · simp [Finset.mem_insert, h]
      have hupd : (fun l => if l ∈ insert l₀ s then 0 else C l x) = fun l => if l ∈ s then 0 else C l x := by
        funext l
        by_cases h : l = l₀
        · subst h; simp [h0]
        · simp [Finset.mem_insert, h]
      refine ⟨by rw [o1]; exact hI.close, ?_, fun M₁ h1 h2 h3 => ?_⟩
      · rw [hsum]
        refine ⟨?_, ?_, ?_⟩
        · rw [o2, o5]; exact hI.err.tensor
        · rw [o1, o2]; exact hI.err.norm
        · rw [o6]; exact hI.err.trace
      · rw [hact, hupd, o1, o2]
        obtain ⟨u1, u2⟩ := hI.adm M₁ h1 h2 h3
        refine ⟨u1, fun ψ h5 h6 => ⟨by rw [o2]; exact (u2 ψ h5 h6).cur, fun c d' a a' => ?_⟩⟩
        rw [o4']; exact (u2 ψ h5 h6).d2 c d' a a'

/-- The estimates of `many_terms` (F4). -/
def TermsEst (K : ℕ → ℝ → ℝ) (η : ℝ) (S : Set (Pt m)) (g : Pt m → Mat4) (J : Pt m → Vec4) (b : Pt m → ℝ)
    (f : ι → Pt m → Vec4) (C : ι → Pt m → ℝ) (g' : Pt m → Mat4) (J' : Pt m → Vec4) : Prop :=
  ∀ x ∈ S, StepErr P g J g' J' (b x) (∑ l, C l x • dyad (f l x)) x η ∧
    ∀ (M₁ ψ : ℝ) (n : ℕ), 1 ≤ M₁ → 0 ≤ ψ →
      AdmN M₁ (g x) (J x) (b x) (fun l => x ∈ tsupport (C l)) (fun l => f l x) (fun l => C l x) →
      (∀ s : Finset ι, (∀ l ∈ s, x ∈ tsupport (C l)) → s.card ≤ n) →
      (∀ l, x ∈ tsupport (C l) → |ip (g x) (J x) (f l x)| + √(C l x) ≤ ψ) →
      StepSize P g J g' J' x (K n M₁ * ψ + η)

/-- All terms are done. -/
theorem many_end (ctx : ManyCtx K₁ G M η Mt E ζ ηp Ω S g J b f C) {g₁ : Pt m → Mat4} {J₁ : Pt m → Vec4}
    (hm : Move P Ω S (((Finset.univ : Finset ι).card : ℝ) * ηp) g J g₁ J₁)
    (hinv : ∀ x ∈ S, TermInv P g J b f C G M (E ^ cntT C Finset.univ x * ζ) Finset.univ g₁ J₁ x (cntT C Finset.univ x)) :
    Move P Ω S η g J g₁ J₁ ∧ TermsEst P (fun n M => 1 + sizeConst G n M) η S g J b f C g₁ J₁ := by
  classical
  obtain ⟨hK₁, hG, hG', hch, hMtd, hEd, hζd, hηpd, hM, hη, hΩ, hS, hSΩ, hg, hJ, hb, hf, hC, hlor, hsupp, hadm⟩ := ctx
  have hMt := hMtd
  have hE := hEd
  have hζ := hζd
  have hηp := hηpd
  obtain ⟨d, hd⟩ : ∃ d, d = Fintype.card ι := ⟨_, rfl⟩
  rw [← hd] at hMt hζ hηp
  have hMt1 : 1 ≤ Mt := by rw [hMt]; exact hM.trans ((iterate_isConst hG hG' d).2.1 M)
  have hGMt := hG.2 Mt
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hEp : ∀ n : ℕ, 0 < E ^ n := fun n => pow_pos hE0 n
  have hG0 : ∀ y, 0 < G y := fun y => by have := hG.2 y; linarith
  have hζ0 : 0 < ζ := by rw [hζ]; exact div_pos (lt_min hη one_pos) (hEp _)
  have hsmall : ∀ ν ≤ d + 1, E ^ ν * ζ ≤ min η 1 := fun ν hν => by
    calc E ^ ν * ζ ≤ E ^ (d + 1) * ζ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE1 hν) hζ0.le
      _ = min η 1 := by rw [hζ]; field_simp
  have hN0 : (0:ℝ) < d + 1 := by positivity
  have hηp0 : 0 < ηp := by rw [hηp]; exact div_pos hζ0 hN0
  have hηp1 : ηp ≤ ζ := hηp.trans_le <| div_le_self hζ0.le (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])
  let cnt : Finset ι → Pt m → ℕ := cntT C
  have hcnt : ∀ s x, cnt s x ≤ d := fun s x => by rw [hd]; exact Finset.card_le_univ _
  refine ⟨hm.mono P subset_rfl ?_, fun x hx => ?_⟩
  · have h1 := (hsmall 0 (Nat.zero_le _)).trans (min_le_left _ _)
    have h2 : ((Finset.univ : Finset ι).card : ℝ) * ηp ≤ ζ := by
      rw [Finset.card_univ, ← hd, hηp, mul_div_assoc', div_le_iff₀ hN0]
      nlinarith
    linarith
  · have hI : TermInv P g J b f C G M (E ^ cnt Finset.univ x * ζ) Finset.univ g₁ J₁ x (cnt Finset.univ x) := hinv x hx
    have h1 : E ^ cnt Finset.univ x * ζ ≤ η :=
      (hsmall _ ((hcnt Finset.univ x).trans (Nat.le_succ _))).trans (min_le_left _ _)
    have h3 := hI.err
    refine ⟨⟨h3.tensor.mono h1, h3.norm.trans h1, h3.trace.trans h1⟩, fun M₁ ψ n hM₁ hψ hA hn hψ' => ?_⟩
    obtain ⟨M₂, m1, m2, m3, m4⟩ : ∃ M₂, 1 ≤ M₂ ∧ M₂ ≤ M ∧ M₂ ≤ M₁ ∧
        AdmN M₂ (g x) (J x) (b x) (fun l => x ∈ tsupport (C l)) (fun l => f l x) (fun l => C l x) := by
      rcases le_total M₁ M with h | h
      · exact ⟨M₁, hM₁, h, le_rfl, hA⟩
      · exact ⟨M, hM, le_rfl, h, hadm x hx⟩
    have h4 := (hI.adm M₂ m1 m2 m4).2 ψ hψ hψ'
    have hcn : cnt Finset.univ x ≤ n := hn _ fun l hl => (Finset.mem_filter.1 hl).2
    have h5 : sizeConst G (cnt Finset.univ x) M₂ ≤ 1 + sizeConst G n M₁ := by
      have h6 := (sizeConst_props hG hG' _).2.2 n hcn M₂
      have h7 := (sizeConst_props hG hG' n).2.1 m3
      linarith
    have h8 : sizeConst G (cnt Finset.univ x) M₂ * ψ + E ^ cnt Finset.univ x * ζ
        ≤ (1 + sizeConst G n M₁) * ψ + η := add_le_add (mul_le_mul_of_nonneg_right h5 hψ) h1
    exact ⟨h4.cur.mono h8, fun c d' a a' => (h4.d2 c d' a a').trans h8⟩


end many

/-- **F4 for a finite family of states.** -/
theorem many_terms_family (hP : Dirs P) : ∃ K : ℕ → ℝ → ℝ, (∀ n, IsConst (K n)) ∧ (∀ M, Monotone fun n => K n M) ∧
    ∀ {o : Type} [Fintype o] (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℝ) (Ω S V : Set (Pt m)) (g : o → Pt m → Mat4)
    (J : o → Pt m → Vec4) (b : o → Pt m → ℝ) (f : o → ι → Pt m → Vec4) (C : o → ι → Pt m → ℝ), 1 ≤ M → IsOpen Ω →
    IsCompact S → S ⊆ Ω → IsOpen V → V ⊆ Ω →
    (∀ i, ContDiffOn ℝ ∞ (g i) Ω) → (∀ i, ContDiffOn ℝ ∞ (J i) Ω) → (∀ i, ContDiffOn ℝ ∞ (b i) Ω) →
    (∀ i l, ContDiffOn ℝ ∞ (f i l) Ω) → (∀ i l, ContDiffOn ℝ ∞ (C i l) Ω) → (∀ i, ∀ x ∈ Ω, IsLorentzian (g i x)) →
    (∀ i l, tsupport (C i l) ⊆ S) →
    (∀ i, ∀ x ∈ S, AdmN M (g i x) (J i x) (b i x) (fun l => x ∈ tsupport (C i l)) (fun l => f i l x)
      (fun l => C i l x)) →
    (∀ i j, Same V (g i) (g j) (J i) (J j)) → (∀ i j, ∀ x ∈ V, b i x = b j x) →
    (∀ i j l, SameTerm V (f i l) (f j l) (C i l) (C j l)) →
    ∀ η : ℝ, 0 < η → ∃ (g' : o → Pt m → Mat4) (J' : o → Pt m → Vec4),
      (∀ i, Move P Ω S η (g i) (J i) (g' i) (J' i) ∧ TermsEst P K η S (g i) (J i) (b i) (f i) (C i) (g' i) (J' i)) ∧
      ∀ i j, Same V (g' i) (g' j) (J' i) (J' j) := by
  obtain ⟨K₁, hK₁, hF3⟩ := one_term_family P hP
  obtain ⟨G, hG, hG', hch⟩ := terms_chain hK₁
  refine ⟨fun n M => 1 + sizeConst G n M, fun n => ⟨fun M M' h => ?_, fun M => ?_⟩, fun M n n' h => ?_, ?_⟩
  · have := (sizeConst_props hG hG' n).2.1 h; simpa using this
  · have := (sizeConst_props hG hG' n).1 M; linarith
  · have := (sizeConst_props hG hG' n).2.2 n' h M; simpa using this
  intro o _ ι _ _ M Ω S V g J b f C hM hΩ hS hSΩ hV hVΩ hg hJ hb hf hC hlor hsupp hadm hs hbs hts η hη
  obtain ⟨Mt, hMt⟩ : ∃ Mt, Mt = G^[Fintype.card ι] M := ⟨_, rfl⟩
  have hMt1 : 1 ≤ Mt := by rw [hMt]; exact hM.trans ((iterate_isConst hG hG' _).2.1 M)
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * G Mt := ⟨_, rfl⟩
  have hE0 : 0 < E := by have := hG.2 Mt; linarith
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = min η 1 / E ^ (Fintype.card ι + 1) := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by rw [hζ]; exact div_pos (lt_min hη one_pos) (pow_pos hE0 _)
  obtain ⟨ηp, hηp⟩ : ∃ ηp, ηp = ζ / (Fintype.card ι + 1) := ⟨_, rfl⟩
  have hηp0 : 0 < ηp := by rw [hηp]; positivity
  have ctx : ∀ i, ManyCtx K₁ G M η Mt E ζ ηp Ω S (g i) (J i) (b i) (f i) (C i) := fun i =>
    ⟨hK₁, hG, hG', hch, hMt, hE, hζ, hηp, hM, hη, hΩ, hS, hSΩ, hg i, hJ i, hb i, hf i, hC i, hlor i, hsupp i, hadm i⟩
  have key : ∀ s : Finset ι, ∃ (g₁ : o → Pt m → Mat4) (J₁ : o → Pt m → Vec4),
      (∀ i, Move P Ω S (s.card * ηp) (g i) (J i) (g₁ i) (J₁ i) ∧
        ∀ x ∈ S, TermInv P (g i) (J i) (b i) (f i) (C i) G M (E ^ cntT (C i) s x * ζ) s (g₁ i) (J₁ i) x
          (cntT (C i) s x)) ∧ ∀ i j, Same V (g₁ i) (g₁ j) (J₁ i) (J₁ j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨g, J, fun i => many_start P (ctx i), hs⟩
    | insert l₀ s hls ih =>
      obtain ⟨g₁, J₁, h1, hs₁⟩ := ih
      choose a1 a3 using fun i => many_insert P (ctx i) hls (h1 i).1 (h1 i).2
      obtain ⟨g₂, J₂, h2, hs₂⟩ := hF3 (o := o) Mt Ω V g₁ J₁ (fun i => f i l₀) b (fun i => C i l₀) hMt1 hΩ hV hVΩ
        (fun i => (h1 i).1.smooth_g) (fun i => (h1 i).1.smooth_J) (fun i => hf i l₀) hb (fun i => hC i l₀)
        (fun i => (h1 i).1.lorentz) (fun i => hS.of_isClosed_subset (isClosed_tsupport _) (hsupp i l₀))
        (fun i => (hsupp i l₀).trans hSΩ) a1 hs₁ hbs (fun i j => hts i j l₀) ηp hηp0
      exact ⟨g₂, J₂, fun i => a3 i _ _ (h2 i).1 (h2 i).2, hs₂⟩
  obtain ⟨g₁, J₁, h1, hs₁⟩ := key Finset.univ
  exact ⟨g₁, J₁, fun i => many_end P (ctx i) (h1 i).1 (h1 i).2, hs₁⟩

end Loc
end Flexibility
