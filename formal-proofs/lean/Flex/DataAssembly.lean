import Flex.DataAssemblySol

/-!
# Package 5 (Assembly), part 4: the theorem from the packages 1 to 4

`assembly : AssemblyStatement`. The remaining fields of `StreamsMeet`: smoothness outside the mixing region, the clouds and the
vacuum, the direction of time, the domain of dependence, and the difference of two solutions with different entropies.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flexibility
namespace Data
open Shock Loc
namespace Asm

namespace Exact
variable {b K₀ C K : ℝ} {hK : K ∈ Set.Ioc (0:ℝ) 1} {g : Pt 4 → Mat4} {u : Pt 4 → Vec4}

/-- Outside the closed mixing region everything is `C^∞`. -/
lemma smooth_at (h : Back b K₀) (e : Exact b C K hK g u) {x : Pt 4} (hx : x ∈ slab b) (hw : x ∉ wedgeC) :
    ContDiffAt ℝ ∞ g x ∧ ContDiffAt ℝ ∞ (fl b K g u).ε x ∧ ContDiffAt ℝ ∞ (fl b K g u).p x ∧
    ContDiffAt ℝ ∞ (fl b K g u).n x ∧ ContDiffAt ℝ ∞ (fl b K g u).s x ∧ ContDiffAt ℝ ∞ (fl b K g u).u x := by
  have h1 : ∀ᶠ y in 𝓝 x, y ∉ mixR b := by
    filter_upwards [isClosed_wedgeC.isOpen_compl.mem_nhds hw] with y hy using fun hm => hy (wedge_subset hm.2)
  have h2 := h.out x hx fun hm => hw (wedge_subset hm)
  have h3 := rho_smooth h.dust hw h2.1 h2.2
  refine ⟨(bG_smooth h.dust hw).congr_of_eventuallyEq ?_, h3.congr_of_eventuallyEq ?_,
    (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_, h3.congr_of_eventuallyEq ?_,
    (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_, (vel_smooth hw).congr_of_eventuallyEq ?_⟩ <;>
    filter_upwards [h1] with y hy
  · exact e.off hy
  · exact (fl_out hy).1
  · exact (fl_out hy).2.1
  · exact (fl_out hy).2.2.1
  · exact (fl_out hy).2.2.2.1
  · exact (fl_out hy).2.2.2.2

/-- The gas moves into the future. -/
lemma forward (h : Back b K₀) (e : Exact b C K hK g u) {x : Pt 4} (hx : x ∈ slab b) : 0 < (fl b K g u).u x 0 := by
  by_cases hxm : x ∈ mixR b
  · obtain ⟨B, hF⟩ := e.fill
    obtain ⟨f1, f2, -⟩ := e.fut x hxm
    rw [(fl_in hxm).2.2.2.2]
    exact future_directed (e.lor hx) (fun v h0 hv => time_near (e.near h hx) h0 hv) (by rw [hF.unit x hxm]; norm_num)
      f1 f2 (h.J_pos x hxm)
  · rw [(fl_out hxm).2.2.2.2]; exact vel_zero_pos x

end Exact

/-- **Different entropies give different metrics**, near every point of the mixing region. -/
lemma metrics_differ {b K₀ C K K' : ℝ} {hK : K ∈ Set.Ioc (0:ℝ) 1} {hK' : K' ∈ Set.Ioc (0:ℝ) 1} {g g' : Pt 4 → Mat4}
    {u u' : Pt 4 → Vec4} (h : Back b K₀) (e : Exact b C K hK g u) (e' : Exact b C K' hK' g' u') (hne : K ≠ K') {x : Pt 4}
    (hx : x ∈ mixR b) : ¬g =ᶠ[𝓝 x] g' := by
  intro hcon
  have h0 : g x = g' x := hcon.self_of_nhds
  obtain ⟨h1, h2⟩ := energy_congr std hcon
  have hs := hx.1
  have E := energy_of_einstein (e.einstein_pt h hs (Or.inl hx.2))
  have E' := energy_of_einstein (e'.einstein_pt h hs (Or.inl hx.2))
  rw [← h1, ← h0, E] at E'
  have hu := e.unit h hs
  have hu' := e'.unit h hs
  rw [← h0] at hu'
  have h3 := (fluidT_inj (e.lor hs) hu hu' E').2
  rw [(fl_in hx).2.1, (fl_in hx).2.1, ← h2] at h3
  have h4 : 0 < (-trT std g x) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos (e.trace h hx).1 _
  refine hne (mul_right_cancel₀ h4.ne' ?_)
  linarith

end Asm
open Asm

/-- **Package 5 (Assembly).** -/
theorem assembly : AssemblyStatement := by
  intro hD hS hM hC
  obtain ⟨b, K₀, h⟩ := exists_back hD hS hM hC
  obtain ⟨C, hex⟩ := exists_exact h
  have hex' : ∀ K : ℝ, ∃ (g : Pt 4 → Mat4) (u : Pt 4 → Vec4), ∀ hK : K ∈ Set.Ioc (0:ℝ) 1, Exact b C K hK g u := fun K => by
    by_cases hK : K ∈ Set.Ioc (0:ℝ) 1
    · obtain ⟨g, u, e⟩ := hex K hK; exact ⟨g, u, fun _ => e⟩
    · exact ⟨bG, vel, fun h => absurd h hK⟩
  choose g u e using hex'
  have hcone : ∀ K ∈ Set.Ioc (0:ℝ) 1, ∀ x ∈ slab b, ∀ v : Vec4, ip (g K x) v v ≤ 0 → ∀ k, |v k| ≤ 2 * |v 0| :=
    fun K hK x hx v hv k => cone_near ((e K hK).near h hx) hv k
  refine ⟨b, h.b_pos, g, fun K => fl b K (g K) (u K), ⟨fun K hK => (e K hK).sol h, fun K hK K' hK' x hx => ?_,
    fun K hK => ?_, fun K hK => ?_, fun K hK x hx hw a c => (e K hK).einstein_pt h hx hw a c, fun K hK x _ hg => ?_,
    fun K hK x hx hw hc => ?_, fun K hK x hx => ?_, fun K hK => ⟨fun x hx v h0 hv => ?_, fun x hx => (e K hK).forward h hx⟩,
    fun K hK x hx hx0 => slab_domain h.b_pos (hcone K hK) hx hx0,
    fun K hK K' hK' hne x hx => metrics_differ h (e K hK) (e K' hK') hne hx⟩⟩
  · -- equal outside the mixing region
    have hx' : x ∉ mixR b := fun hm => hx hm.2
    obtain ⟨a1, a2, a3, a4, a5⟩ := fl_out (K := K) (g := g K) (u := u K) hx'
    obtain ⟨b1, b2, b3, b4, b5⟩ := fl_out (K := K') (g := g K') (u := u K') hx'
    rw [(e K hK).off hx', (e K' hK').off hx']
    exact ⟨rfl, a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm, a4.trans b4.symm, a5.trans b5.symm⟩
  · -- smooth
    have hs := fun x (hx : x ∈ slab b \ wedgeC) => (e K hK).smooth_at h hx.1 hx.2
    exact ⟨fun x hx => (hs x hx).1.contDiffWithinAt, fun x hx => (hs x hx).2.1.contDiffWithinAt,
      fun x hx => (hs x hx).2.2.1.contDiffWithinAt, fun x hx => (hs x hx).2.2.2.1.contDiffWithinAt,
      fun x hx => (hs x hx).2.2.2.2.1.contDiffWithinAt, fun x hx => (hs x hx).2.2.2.2.2.contDiffWithinAt⟩
  · -- inside
    obtain ⟨B, hF⟩ := (e K hK).fill
    exact ⟨hF.metric_C2, hF.velocity_cont.congr fun x hx => (fl_in hx).2.2.2.2⟩
  · -- the vacuum
    have hx' : x ∉ mixR b := fun hm => by
      have h1 : 0 < x 0 := hm.2.1
      have := abs_nonneg (x 1); linarith
    obtain ⟨a1, a2, a3, -, -⟩ := fl_out (K := K) (g := g K) (u := u K) hx'
    exact ⟨((e K hK).off hx').trans (bG_flat h.dust hg), a1.trans (rho_flat hg), a2, a3.trans (rho_flat hg)⟩
  · -- the clouds
    have hw' : x ∉ wedge := fun hm => hw (wedge_subset hm)
    have hx' : x ∉ mixR b := fun hm => hw' hm.2
    obtain ⟨a1, a2, a3, a4, a5⟩ := fl_out (K := K) (g := g K) (u := u K) hx'
    have h2 := h.out x hx hw'
    refine ⟨?_, a1.trans a3.symm, a2, a4, a5.trans (vel_cloud hc (cloud_ne_zero hw' hc))⟩
    rw [a3]; exact rho_pos (h.mas_pos x hx hc) h2.1 h2.2
  · -- the hot gas
    obtain ⟨-, a2, a3, a4, -⟩ := fl_in (K := K) (g := g K) (u := u K) hx
    have h1 := (e K hK).trace h hx
    have h2 : 0 < (-trT std (g K) x) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos h1.1 _
    have h3 := hK.1
    exact ⟨by rw [a3]; exact h1.1, by rw [a2]; positivity, a4⟩
  · -- the time coordinate
    exact time_near ((e K hK).near h hx) h0 hv

end Data
end Flexibility
