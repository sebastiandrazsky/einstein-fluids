import Flex.ShockPoint
import Flex.Oriented

/-!
# The theorem on shocks

`shock_family`: at a point `q` of a shock (`Behind`, `Ahead`) with the condition (W) for one entropy value `s₁` there are
infinitely many disjoint open sets `O_j` behind the shock, arbitrarily near to `q`, and for every sequence `A` of zeros and
ones a solution with the same gas on the same manifold that is changed exactly in the sets `O_j` with `A_j = 1`.
The sets are `O_j = {x | 0 < F x, F x + |x - q_j|² < δ_j}`, where `q_j` are points of the shock surface `F = 0`.

`shock_family_local` is the stronger form: for each `η₀` all members are put together from ONE changed solution `(g', f')`. The
member with the number `A` is `(g', f')` in the sets `O_j` with `A_j = 1` and `(g, f)` elsewhere. `shock_family` follows from it.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Shock

/-- The union of the sets `O_j` with `A_j = 1`. -/
def on (O : ℕ → Set (Pt 4)) (A : ℕ → Bool) : Set (Pt 4) := ⋃ j ∈ {j | A j = true}, O j

lemma mem_on {O : ℕ → Set (Pt 4)} {A : ℕ → Bool} {x : Pt 4} : x ∈ on O A ↔ ∃ j, A j = true ∧ x ∈ O j := by
  simp [on]

/-- **The member with the number `A`** of the family of solutions: a solution `(gA, fA)` with the same gas on `M`; it is
equal to `(g, f)` outside the sets `O_j` with `A_j = 1`; `|gA - g|, |∂(gA - g)| ≤ η₀` in `M`; and in the sets `O_j` with
`A_j = 1` the metric is `C²`, the velocity continuous, Einstein's equations hold at every point, the entropy per particle is
`s₁`, energy density, pressure and particle density are smaller than those of `f` by at least `κ`, and the velocity lies in
the same time cone as that of `f`. -/
structure Member (G : Gas) (M : Set (Pt 4)) (g : Pt 4 → Mat4) (f : Fluid) (O : ℕ → Set (Pt 4)) (s₁ κ η₀ : ℝ)
    (A : ℕ → Bool) (gA : Pt 4 → Mat4) (fA : Fluid) : Prop where
  sol : GasSolution G M gA fA
  off : ∀ x, (∀ j, A j = true → x ∉ O j) → gA x = g x ∧ fA.ε x = f.ε x ∧ fA.p x = f.p x ∧ fA.n x = f.n x ∧
    fA.s x = f.s x ∧ fA.u x = f.u x
  close : ∀ x ∈ M, C1Le std g gA x η₀
  smooth : ∀ j, A j = true → ContDiffOn ℝ 2 gA (O j) ∧ ContinuousOn fA.u (O j)
  inside : ∀ j, A j = true → ∀ x ∈ O j, energy std gA x = fluidT (gA x) (fA.ε x) (fA.p x) (fA.u x) ∧ fA.s x = s₁ ∧
    fA.ε x ≤ f.ε x - κ ∧ fA.p x ≤ f.p x - κ ∧ fA.n x ≤ f.n x - κ ∧ ip (gA x) (fA.u x) (f.u x) < 0

/-- **Different members are different solutions**: in one of the sets the energy densities differ by at least `κ` at every
point, and the metrics are different near every point. -/
theorem Member.differ {G : Gas} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {f : Fluid} {O : ℕ → Set (Pt 4)} {s₁ κ η₀ : ℝ}
    (hκ : 0 < κ) (hO : ∀ j, IsOpen (O j)) (hOM : ∀ j, O j ⊆ M) (hd : ∀ i j, i ≠ j → Disjoint (O i) (O j))
    (hE : ∀ j, ∀ x ∈ O j, energy std g x = fluidT (g x) (f.ε x) (f.p x) (f.u x)) {A A' : ℕ → Bool} (hA : A ≠ A')
    {gA gA' : Pt 4 → Mat4} {fA fA' : Fluid} (h : Member G M g f O s₁ κ η₀ A gA fA)
    (h' : Member G M g f O s₁ κ η₀ A' gA' fA') :
    ∃ j, ∀ x ∈ O j, κ ≤ |fA.ε x - fA'.ε x| ∧ ¬gA =ᶠ[𝓝 x] gA' := by
  -- one member is changed in `O_j`, the other one is not
  have key : ∀ {A A' : ℕ → Bool} {gA gA' : Pt 4 → Mat4} {fA fA' : Fluid}, Member G M g f O s₁ κ η₀ A gA fA →
      Member G M g f O s₁ κ η₀ A' gA' fA' → ∀ j, A j = true → A' j = false → ∀ x ∈ O j,
      fA.ε x ≤ fA'.ε x - κ ∧ ¬gA =ᶠ[𝓝 x] gA' := by
    intro A A' gA gA' fA fA' h h' j hj hj' x hx
    have hoff : ∀ y ∈ O j, ∀ i, A' i = true → y ∉ O i := fun y hy i hi hyi => by
      have hij : i ≠ j := by rintro rfl; rw [hi] at hj'; exact absurd hj' (by simp)
      exact Set.disjoint_left.1 (hd i j hij) hyi hy
    obtain ⟨o1, o2, -⟩ := h'.off x (hoff x hx)
    obtain ⟨i1, -, i2, -⟩ := h.inside j hj x hx
    have hε : fA.ε x ≤ fA'.ε x - κ := by rw [o2]; exact i2
    refine ⟨hε, fun hcon => ?_⟩
    have hx' : x ∈ M := hOM j hx
    have e1 : energy std gA x = energy std g x := by
      rw [(energy_congr std hcon).1]
      exact (energy_congr std (by filter_upwards [(hO j).mem_nhds hx] with y hy using (h'.off y (hoff y hy)).1)).1
    have e2 : gA x = g x := by rw [hcon.self_of_nhds, o1]
    rw [i1, hE j x hx, e2] at e1
    have hl := h.sol.lorentz x hx'
    have hu := h.sol.unit x hx'
    have h0 := h'.sol.unit x hx'
    obtain ⟨-, -, -, -, -, o6⟩ := h'.off x (hoff x hx)
    rw [e2] at hl hu
    rw [o1, o6] at h0
    have h3 := (fluidT_inj hl hu h0 e1).1
    rw [o2, ← h3] at hε
    linarith
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hA
  refine ⟨j, fun x hx => ?_⟩
  cases hAj : A j with
  | true =>
    have hAj' : A' j = false := by rw [hAj] at hj; simpa using hj.symm
    obtain ⟨h1, h2⟩ := key h h' j hAj hAj' x hx
    exact ⟨by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _), h2⟩
  | false =>
    have hAj' : A' j = true := by rw [hAj] at hj; simpa using hj.symm
    obtain ⟨h1, h2⟩ := key h' h j hAj' hAj x hx
    exact ⟨le_trans (by linarith) (le_abs_self _), fun h3 => h2 h3.symm⟩

/-- **Theorem (behind a shock with (W) there is a continuum of continuations), with the boundary step as a hypothesis.**
`(g, f)` is a solution with the gas `G` on the open set `M ⊆ ℝ⁴`, shocks allowed; `q ∈ M` is a point of a shock surface;
the condition (W) holds for the state `z(q)` behind the shock and one entropy value `s₁ < s(z(q))` that is not exceeded ahead
of the shock. Then in every neighbourhood of `q` there are disjoint nonempty open sets `O_0, O_1, …` behind the shock, and a
number `κ > 0`, such that for every `η₀ > 0` there is one changed metric `g'` and one changed fluid `f'` with: for each sequence
`A` of zeros and ones the pair that is `(g', f')` in the sets `O_j` with `A_j = 1` and `(g, f)` elsewhere is a solution with the
properties in `Member`; any two of these solutions are different. -/
theorem shock_family_local (BS : BoundaryStep) {G : Gas} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {f : Fluid} (hM : IsOpen M)
    (hS : GasSolution G M g f) {F : Pt 4 → ℝ} {U : Set (Pt 4)} {gb : Pt 4 → Mat4} {z : Pt 4 → ℝ × ℝ} {ub : Pt 4 → Vec4}
    {q : Pt 4} (hq : q ∈ M) (h : Behind G g f F U gb z ub q) {s₁ : ℝ} {z' : ℝ × ℝ} (hs : s₁ < G.s (z q))
    (hW : G.CondW (z q) s₁ z') (ha : Ahead f F U s₁) {N : Set (Pt 4)} (hN : N ∈ 𝓝 q) :
    ∃ (O : ℕ → Set (Pt 4)) (Q : Set (Pt 4)) (κ : ℝ), 0 < κ ∧ IsCompact Q ∧ Q ⊆ M ∩ N ∧
      (∀ j, IsOpen (O j) ∧ (O j).Nonempty ∧ O j ⊆ Q ∧ ∀ x ∈ O j, 0 < F x) ∧ (∀ i j, i ≠ j → Disjoint (O i) (O j)) ∧
      ∀ η₀ > 0, ∃ (g' : Pt 4 → Mat4) (f' : Fluid),
        (∀ A, Member G M g f O s₁ κ η₀ A (mix (on O A) g' g) (f'.mix (on O A) f)) ∧
        ∀ A A', A ≠ A' → ∃ j, ∀ x ∈ O j, κ ≤ |(f'.mix (on O A) f).ε x - (f'.mix (on O A') f).ε x| ∧
          ¬mix (on O A) g' g =ᶠ[𝓝 x] mix (on O A') g' g := by
  obtain ⟨L, ρ, c, κ, d, w₀, K, hL, hρ, hc, hκ, hd, hw₀, hloc⟩ := h.local_data hM hS hq hs hW hN
  obtain ⟨ca, hca, hae⟩ := ha
  set V := Metric.ball q ρ with hV
  -- the points and the sets
  set c' := min c ca with hc'
  have hc'0 : 0 < c' := lt_min hc hca
  obtain ⟨qs, δ, hqs, hδ, hdis⟩ := exists_points (by norm_num) h.smooth_F h.F_q h.cross
    (ρ := min (ρ / 4) (c' / 8)) (by positivity)
  set O : ℕ → Set (Pt 4) := fun j => lens F (qs j) (δ j) with hO
  set Q := Metric.closedBall q (ρ / 2) with hQ
  have hsqd : ∀ x, (∃ j, sqd (qs j) x < δ j) → x ∈ Q := by
    rintro x ⟨j, hj⟩
    have h1 := (norm_sq_le_sqd (qs j) x).trans_lt hj
    have h2 : ‖x - qs j‖ < √(δ j) := Real.lt_sqrt_of_sq_lt h1
    have h3 := (hδ j).2.trans (min_le_left _ _)
    have h4 := Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_left _ _) (hqs j).2)
    refine Metric.mem_closedBall.2 ?_
    calc dist x q ≤ dist x (qs j) + dist (qs j) q := dist_triangle _ _ _
      _ ≤ ρ / 4 + ρ / 4 := add_le_add (by rw [dist_eq_norm]; exact h2.le.trans h3) h4.le
      _ = ρ / 2 := by ring
  have hQV : Q ⊆ V := Metric.closedBall_subset_ball (by linarith)
  have hQc : IsCompact Q := isCompact_closedBall _ _
  have hOo : ∀ j, IsOpen (O j) := fun j => lens_isOpen h.smooth_F.continuous _ _
  have hOQ : ∀ j, O j ⊆ Q := fun j x hx => hsqd x ⟨j, lens_sqd hx⟩
  have hOF : ∀ j, ∀ x ∈ O j, 0 < F x := fun j x hx => hx.1
  have hOd : ∀ i j, i ≠ j → Disjoint (O i) (O j) := fun i j hij =>
    Set.disjoint_left.2 fun x hi hj => hdis i j hij x (lens_sqd hi) (lens_sqd hj)
  have hOne : ∀ j, (O j).Nonempty := fun j => by
    have hqV : qs j ∈ V := Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)) (hqs j).2
    have h1 := eventually_pos_ray h.smooth_F (hqs j).1 (hloc _ hqV).2.2.2.2.2.1
    have h2 : Tendsto (fun t : ℝ => F (qs j + t • ub q) + sqd (qs j) (qs j + t • ub q)) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Continuous fun t : ℝ => F (qs j + t • ub q) + sqd (qs j) (qs j + t • ub q) :=
        (h.smooth_F.continuous.comp (by fun_prop)).add ((sqd_contDiff _).continuous.comp (by fun_prop))
      have h4 := (h3.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [(hqs j).1, sqd_self] using h4
    obtain ⟨t, h5, h6⟩ := (h1.and (h2.eventually (gt_mem_nhds (hδ j).1))).exists
    exact ⟨_, h5, h6⟩
  set Ω := ⋃ j, O j with hΩ
  have hΩo : IsOpen Ω := isOpen_iUnion hOo
  have hΩQ : Ω ⊆ Q := Set.iUnion_subset hOQ
  have hside : ∀ x ∈ Ω, x ∈ h.side M := fun x hx => by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
    have h1 := hloc x (hQV (hΩQ hx))
    exact ⟨h1.1.1, hOF j x hj, h1.2.1⟩
  have hΩM : Ω ⊆ M := fun x hx => (hside x hx).1.2
  have hgg : ∀ x ∈ Ω, g x = gb x := fun x hx => h.eq_g x (hside x hx).1.1 (hside x hx).2.1
  set J₀ : Pt 4 → Vec4 := fun x => (z x).2 • ub x with hJ₀
  have hJJ : ∀ x ∈ U, 0 < F x → f.J x = J₀ x := fun x hx hF => by
    obtain ⟨-, e2, e3⟩ := h.eq_f x hx hF
    rw [Fluid.J, e2, e3]
  have hJΩ : ∀ x ∈ Ω, f.J x = J₀ x := fun x hx => hJJ x (hside x hx).1.1 (hside x hx).2.1
  -- the strict subsolution
  have hVU : V ⊆ U := fun x hx => (hloc x hx).1.1.1
  have hgV : ContDiffOn ℝ ∞ gb V := h.smooth_g.mono hVU
  have hJV : ContDiffOn ℝ ∞ J₀ V := (contDiff_snd.comp_contDiffOn (h.smooth_z.mono hVU)).smul (h.smooth_u.mono hVU)
  have hlV : ∀ x ∈ V, IsLorentzian (gb x) := fun x hx => (hloc x hx).2.2.2.1
  have hΩV := hΩQ.trans hQV
  have hdiv : ∀ x ∈ Ω, divDens std gb J₀ x = 0 := fun x hx => by
    have h1 := divDens_of_weak hΩo hΩM (g := g) (J := f.J) ((hgV.mono hΩV).congr hgg) ((hJV.mono hΩV).congr hJΩ)
      (fun x hx => (hS.lorentz x (hΩM hx)).isUnit_det.ne_zero) hS.particles x hx
    rw [← h1]
    unfold divDens
    refine Finset.sum_congr rfl fun a _ => pd_congr std ?_
    filter_upwards [hΩo.mem_nhds hx] with y hy
    simp only [dens, hgg y hy, hJΩ y hy]
  have hstrV : ∀ x ∈ V, L.StrictAt (gb x) (energy std gb x) (J₀ x) := fun x hx => (hloc x hx).2.2.2.2.1
  have hsub : StrictSub std L Ω gb J₀ := ⟨hgV.mono hΩV, hJV.mono hΩV, fun x hx => hlV x (hΩV hx), hdiv,
    fun x hx => hstrV x (hΩV hx)⟩
  -- the entropy flux
  have hflux : ∀ A : ℕ → Bool, WeakDivNonneg M ((on O A)ᶜ.indicator (excess g f s₁)) := fun A => by
    have hsV : ∀ x, (∃ j, sqd (qs j) x < δ j) → x ∈ V := fun x hx => hQV (hsqd x hx)
    refine lens_family (hS.excess_div hM s₁) h.smooth_F (c := c') hc'0.le (fun j => ?_) hdis ?_ ?_ ?_ {j | A j = true}
    · have h1 := (hδ j).2.trans (min_le_right _ _)
      push_cast; linarith
    · filter_upwards [level_null h.smooth_F Metric.isOpen_ball (convex_ball q ρ)
        fun x hx => (hloc x hx).2.2.2.2.2.1] with x hx _ hxj using hx (hsV x hxj)
    · filter_upwards [hae] with x hx _ hxj hF
      obtain ⟨h1, h2⟩ := hx (hVU (hsV x hxj)) hF
      exact flux_ahead h1 ((mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans h2)
    · refine Eventually.of_forall fun x hxM hxj hF => ?_
      have h1 := hloc x (hsV x hxj)
      have h2 := h.law_eq hS h1.1.1.1 hF hxM h1.2.1
      refine flux_behind (by rw [h2.2]; exact h1.2.2.1) ?_
      have hn := G.n_pos _ h1.2.1
      rw [hJJ x h1.1.1.1 hF, hJ₀]
      simp only
      rw [norm_smul, map_smul, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hn]
      have h3 := h1.2.2.2.2.2.2.1
      have h4 : c' * ‖ub x‖ ≤ c * ‖ub x‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left (h4.trans h3) hn.le]
  refine ⟨O, Q, κ, hκ, hQc, fun x hx => ⟨(hloc x (hQV hx)).1.1.2, (hloc x (hQV hx)).1.2⟩,
    fun j => ⟨hOo j, hOne j, hOQ j, hOF j⟩, hOd, fun η₀ hη₀ => ?_⟩
  -- the function `η`
  obtain ⟨r, hr, hr'⟩ := energy_bound Metric.isOpen_ball hQc hQV hgV fun x hx => (hlV x hx).isUnit_det.ne_zero
  have hqΩ : q ∈ Ωᶜ := fun hq' => by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hq'
    have := hOF j q hj; rw [h.F_q] at this; exact lt_irrefl _ this
  set η₁ : Pt 4 → ℝ := fun x => min (min η₀ (min d r)) (Metric.infDist x Ωᶜ ^ 2) with hη₁
  have hη₁c : ContinuousOn η₁ Ω := (continuous_const.min ((Metric.continuous_infDist_pt _).pow 2)).continuousOn
  have hη₁0 : ∀ x ∈ Ω, 0 < η₁ x := fun x hx => by
    have h1 : 0 < Metric.infDist x Ωᶜ :=
      (hΩo.isClosed_compl.notMem_iff_infDist_pos ⟨q, hqΩ⟩).1 fun h => h hx
    exact lt_min (lt_min hη₀ (lt_min hd hr)) (by positivity)
  obtain ⟨η, hηc, hη0, hor⟩ := orientation_of_close std hΩo hsub hη₁c hη₁0
  have hη1 : ∀ x ∈ Ω, η x ≤ η₀ ∧ η x ≤ d ∧ η x ≤ r ∧ η x ≤ Metric.infDist x Ωᶜ ^ 2 := fun x hx => by
    have h1 := (hη0 x hx).2
    have h2 := h1.trans (min_le_left _ _)
    exact ⟨h2.trans (min_le_left _ _), h2.trans ((min_le_right _ _).trans (min_le_left _ _)),
      h2.trans ((min_le_right _ _).trans (min_le_right _ _)), h1.trans (min_le_right _ _)⟩
  obtain ⟨g', u', B, K₂, C, hd2⟩ := BS L Ω Q V gb J₀ η hΩo hQc Metric.isOpen_ball hΩQ hQV hgV hJV hlV hstrV hdiv hηc
    fun x hx => (hη0 x hx).1
  have hcone := hor g' u' B C
  obtain ⟨M₁, hM₁⟩ := hr' K₂
  -- bounds for the new fluid
  set K₃ := max (max K |s₁|) (√((M₁ + K * M₁) / w₀)) with hK₃
  have hval := fun x (hx : x ∈ Ω) => (hloc x (hΩV hx)).2.2.2.2.2.2.2 (trT std g' x) ((C.close_t x hx).trans (hη1 x hx).2.1)
  have hle : ∀ x ∈ Ω, (lawFluid L g' u' s₁).Le x K₃ := fun x hx => by
    obtain ⟨-, -, -, v4, v5, v6, v7⟩ := hval x hx
    have k1 : K ≤ K₃ := (le_max_left _ _).trans (le_max_left _ _)
    have h1 := hM₁ x (hΩQ hx) g' (C.metric_C2.contDiffAt (hΩo.mem_nhds hx))
      ⟨fun a b => (C.close_g x hx a b).trans (hη1 x hx).2.2.1, fun c a b => (C.close_dg x hx c a b).trans (hη1 x hx).2.2.1⟩
      (hd2 x hx)
    exact ⟨v5.trans k1, v6.trans k1, v7.trans k1, (le_max_right _ _).trans (le_max_left _ _),
      (velocity_bound (energy_of_einstein (C.einstein_eq x hx)) hw₀ v4 h1.1 h1.2 v6).trans (le_max_right _ _)⟩
  -- gluing
  have hAΩ : ∀ A, on O A ⊆ Ω := fun A x hx => by
    obtain ⟨j, -, hj⟩ := mem_on.1 hx; exact Set.mem_iUnion.2 ⟨j, hj⟩
  have hAo : ∀ A, IsOpen (on O A) := fun A => isOpen_biUnion fun j _ => hOo j
  have hCA : ∀ A, Conclusion std L (on O A) g f.J η g' u' B := fun A =>
    (C.mono_set (hAΩ A)).congr_base (hAo A) (fun x hx => hgg x (hAΩ A hx)) fun x hx => hJΩ x (hAΩ A hx)
  have hBA : ∀ A, BdrySmall (on O A) η := fun A x hx y hy => by
    obtain ⟨j, hAj, hj⟩ := mem_on.1 hx
    have hyj : y ∉ O j := fun h => hy (mem_on.2 ⟨j, hAj, h⟩)
    obtain ⟨w, hw, hle⟩ := exists_escape hOo hOd hj hyj
    have h1 := (hη1 x (hAΩ A hx)).2.2.2
    have h2 : Metric.infDist x Ωᶜ ≤ ‖x - w‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hw
    exact h1.trans (pow_le_pow_left₀ Metric.infDist_nonneg (h2.trans hle) 2)
  have hglue := fun A => glue_solution hM hS (hAo A)
    (((hgV.mono hΩV).congr hgg).mono (hAΩ A) |>.of_le (by simp)) hL (hCA A) (hBA A) (K := K₂)
    (fun x hx c d a b => by rw [pd2_eq_of_eqOn hΩo hgg (hAΩ A hx)]; exact hd2 x (hAΩ A hx) c d a b)
    (fun x _ => ⟨K₃, 1, one_pos, fun y _ hy => hle y (hAΩ A hy)⟩) (hflux A)
  have hmem : ∀ A, Member G M g f O s₁ κ η₀ A (mix (on O A) g' g) ((lawFluid L g' u' s₁).mix (on O A) f) := fun A => by
    refine ⟨(hglue A).1, fun x hx => ?_, fun x _ => ?_, fun j hj => ?_, fun j hj x hx => ?_⟩
    · have h1 : x ∉ on O A := fun h1 => by obtain ⟨j, hj, hxj⟩ := mem_on.1 h1; exact hx j hj hxj
      simp only [Fluid.mix, mix_off h1, and_self]
    · by_cases hx : x ∈ on O A
      · have h1 := (hη1 x (hAΩ A hx)).1
        refine ⟨fun a b => ?_, fun c a b => ?_⟩
        · rw [mix_on hx, Matrix.sub_apply]; exact ((hCA A).close_g x hx a b).trans h1
        · rw [pd_eq_of_eqOn (hAo A) (fun y hy => mix_on hy) hx]; exact ((hCA A).close_dg x hx c a b).trans h1
      · refine ⟨fun a b => ?_, fun c a b => ?_⟩
        · rw [mix_off hx, sub_self, Matrix.zero_apply, abs_zero]; exact hη₀.le
        · rw [(hglue A).2.pd_off hx, sub_self, abs_zero]; exact hη₀.le
    · have h1 : O j ⊆ on O A := fun x hx => mem_on.2 ⟨j, hj, hx⟩
      exact ⟨((hCA A).metric_C2.mono h1).congr fun x hx => mix_on (h1 hx),
        ((hCA A).velocity_cont.mono h1).congr fun x hx => (Fluid.mix_on (h1 hx)).2.2.2.2⟩
    · have hxA : x ∈ on O A := mem_on.2 ⟨j, hj, hx⟩
      have hxΩ := hAΩ A hxA
      obtain ⟨a1, a2, a3, a4, a5⟩ := Fluid.mix_on (f' := lawFluid L g' u' s₁) (f := f) hxA
      obtain ⟨v1, v2, v3, -⟩ := hval x hxΩ
      have hsx := hside x hxΩ
      obtain ⟨e1, e2, e3⟩ := h.eq_f x hsx.1.1 hsx.2.1
      have e4 := (h.law_eq hS hsx.1.1 hsx.2.1 hsx.1.2 hsx.2.2).1
      rw [a1, a2, a3, a4, a5, e1, e2, e3, e4, mix_on hxA, (energy_congr std (mix_nhds (hAo A) hxA)).1]
      refine ⟨energy_of_einstein (C.einstein_eq x hxΩ), rfl, v1, v2, v3, ?_⟩
      have h2 := (hcone x hxΩ).2.1
      rw [hJ₀] at h2
      simp only [ip_smul_right] at h2
      exact (pos_iff_neg_of_mul_neg h2).1 (G.n_pos _ hsx.2.2)
  exact ⟨g', lawFluid L g' u' s₁, hmem, fun A A' hAA =>
    Member.differ hκ hOo (fun j => (Set.subset_iUnion O j).trans hΩM) hOd
      (fun j x hx => (h.energy_eq hM hS x (hside x (Set.mem_iUnion.2 ⟨j, hx⟩))).2) hAA (hmem A) (hmem A')⟩

/-- The same without the statement that all members come from one changed solution: for every `η₀ > 0` there is a family of
solutions `(g_A, f_A)`, one for each sequence `A` of zeros and ones, with the properties in `Member`; any two are different. -/
theorem shock_family (BS : BoundaryStep) {G : Gas} {M : Set (Pt 4)} {g : Pt 4 → Mat4} {f : Fluid} (hM : IsOpen M)
    (hS : GasSolution G M g f) {F : Pt 4 → ℝ} {U : Set (Pt 4)} {gb : Pt 4 → Mat4} {z : Pt 4 → ℝ × ℝ} {ub : Pt 4 → Vec4}
    {q : Pt 4} (hq : q ∈ M) (h : Behind G g f F U gb z ub q) {s₁ : ℝ} {z' : ℝ × ℝ} (hs : s₁ < G.s (z q))
    (hW : G.CondW (z q) s₁ z') (ha : Ahead f F U s₁) {N : Set (Pt 4)} (hN : N ∈ 𝓝 q) :
    ∃ (O : ℕ → Set (Pt 4)) (Q : Set (Pt 4)) (κ : ℝ), 0 < κ ∧ IsCompact Q ∧ Q ⊆ M ∩ N ∧
      (∀ j, IsOpen (O j) ∧ (O j).Nonempty ∧ O j ⊆ Q ∧ ∀ x ∈ O j, 0 < F x) ∧ (∀ i j, i ≠ j → Disjoint (O i) (O j)) ∧
      ∀ η₀ > 0, ∃ (gA : (ℕ → Bool) → Pt 4 → Mat4) (fA : (ℕ → Bool) → Fluid),
        (∀ A, Member G M g f O s₁ κ η₀ A (gA A) (fA A)) ∧
        ∀ A A', A ≠ A' → ∃ j, ∀ x ∈ O j, κ ≤ |(fA A).ε x - (fA A').ε x| ∧ ¬gA A =ᶠ[𝓝 x] gA A' := by
  obtain ⟨O, Q, κ, hκ, hQ, hQM, hO, hd, H⟩ := shock_family_local BS hM hS hq h hs hW ha hN
  refine ⟨O, Q, κ, hκ, hQ, hQM, hO, hd, fun η₀ hη₀ => ?_⟩
  obtain ⟨g', f', h1, h2⟩ := H η₀ hη₀
  exact ⟨fun A => mix (on O A) g' g, fun A => f'.mix (on O A) f, h1, h2⟩

end Shock
end Flexibility
