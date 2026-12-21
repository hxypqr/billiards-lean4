import Billiards.FacetFlight
import Billiards.FlatControl
import Billiards.Frame
import Mathlib.Analysis.Convex.Measure

/-!
# Physical trajectories from static frame charts

A neighborhood either describes physical position by a rigid motion of
the spatial coordinate, or folds that coordinate in a supporting plane.
Only the first column determines the physical velocity. No value of
the velocity at a contact is prescribed.
-/

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open Billiards.Development Billiards.Regular Billiards.Reflection

namespace Billiards.Polytope.Facet

variable {X E ι κ : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {n : ι → E} {c : ι → ℝ}
    {ν : Measure X} {ρ : Measure (E × Frame E)} {r : X → ℝ}
    (A : FlatAtlas κ ν ρ Frame.v r)
    {base dir : X → E}

/-- Static physical coordinates. At a contact the developed point only
has to lie in the patch. Its zero height follows from the fold formula. -/
structure FrameFold (Ω : Set E) (n : ι → E) (base dir : X → E) : Prop where
  regular : ∀ x, base x ∈ interior Ω → ∃ (i : κ) (Q : E ≃ₗᵢ[ℝ] E) (b : E),
    x ∈ (A.chart i).e.source ∧ dir x = Q (Frame.v ((A.chart i).e x).2) ∧
    ∀ᶠ y in 𝓝 x, base y = Q ((A.chart i).e y).1 + b
  contact : ∀ x, base x ∉ interior Ω →
    ∃ (i : κ) (Q : E ≃ₗᵢ[ℝ] E) (b : E) (j : ι) (p : E) (s : ℝ),
      x ∈ (A.chart i).e.source ∧ Patch Ω (n j) p s ∧
      Q ((A.chart i).e x).1 + b ∈ ball p s ∧
      ∀ᶠ y in 𝓝 x, base y = foldPoint (n j) p (Q ((A.chart i).e y).1 + b)

namespace FrameFold

/-- The chart used here need not be the patch chosen for the launch. -/
theorem developed (i : κ) (x : X) (hx : x ∈ (A.chart i).e.source)
    (Q : E ≃ₗᵢ[ℝ] E) (b : E) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Q ((A.chart i).e (A.launch.step t x)).1 + b =
      line (Q ((A.chart i).e x).1 + b) (Q (Frame.v ((A.chart i).e x).2)) t := by
  have h0 : flight A.velocity 0 ((A.chart i).e x) ∈ (A.chart i).e.target := by
    rw [A.flight_zero]
    exact (A.chart i).e.map_source hx
  filter_upwards [A.step_germ i x hx, ((A.line_continuous _).tendsto 0).eventually
    ((A.openTarget i).eventually_mem h0)] with t ht hs
  change Q ((A.chart i).e (A.step t x)).1 + b = _
  rw [← ht, A.coordinates _ _ _ hs]
  change Q (((A.chart i).e x).1 + t • Frame.v ((A.chart i).e x).2) + b = _
  rw [map_add, map_smul, line, add_right_comm]

theorem step_tendsto (x : X) : Tendsto (fun t => A.launch.step t x) (𝓝 0) (𝓝 x) := by
  have h0 : (0 : ℝ) ∈ {t : ℝ | |t| < A.launch.scale * r x} := by
    simpa using mul_pos A.launch.pos (A.launch.radius x)
  simpa only [A.launch.start] using ((A.launch.arc x).cont 0 h0).tendsto

variable {A} (H : FrameFold A Ω n base dir)

include H

theorem base_mem (x : X) : base x ∈ Ω := by
  by_cases h : base x ∈ interior Ω
  · exact interior_subset h
  obtain ⟨i, Q, b, j, p, s, _, P, hx, he⟩ := H.contact x h
  rw [he.self_of_nhds]
  exact foldPoint_mem P hx

/-- The projected physical velocity is the derivative on an open flight. -/
theorem interior_line (x : X) (hx : base x ∈ interior Ω) :
    ‖dir x‖ = 1 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), base (A.launch.step t x) = line (base x) (dir x) t ∧
      base (A.launch.step t x) ∈ interior Ω := by
  obtain ⟨i, Q, b, hi, hd, he⟩ := H.regular x hx
  refine ⟨by rw [hd, Q.norm_map, Frame.norm_v], ?_⟩
  have h0 : line (base x) (dir x) 0 ∈ interior Ω := by simpa [line] using hx
  have hl := (line_deriv (base x) (dir x) 0).continuousAt.tendsto
  filter_upwards [(step_tendsto A x).eventually he, developed A i x hi Q b,
    hl.eventually (isOpen_interior.eventually_mem h0)] with t ht hdev hm
  have hline : base (A.launch.step t x) = line (base x) (dir x) t := by
    rw [ht, hdev, he.self_of_nhds, hd]
  exact ⟨hline, hline.symm ▸ hm⟩

theorem derivative (x : X) (hx : base x ∈ interior Ω) :
    HasDerivAt (fun t => base (A.launch.step t x)) (dir x) 0 :=
  (line_deriv _ _ 0).congr_of_eventuallyEq
    ((H.interior_line x hx).2.mono fun _ ht => ht.1)

theorem straight (x : X) : StraightAt Ω n (fun t => base (A.launch.step t x)) := by
  by_cases hx : base x ∈ interior Ω
  · exact Or.inl ⟨base x, dir x, H.interior_line x hx⟩
  obtain ⟨i, Q, b, j, p, s, hi, P, hm, he⟩ := H.contact x hx
  let y := Q ((A.chart i).e x).1 + b
  let v := Q (Frame.v ((A.chart i).e x).2)
  refine Or.inr ⟨j, p, s, y, v, P, by simp [v, Frame.norm_v], ?_⟩
  have h0 : line y v 0 ∈ ball p s := by simpa [line, y] using hm
  have hl := (line_deriv y v 0).continuousAt.tendsto
  filter_upwards [(step_tendsto A x).eventually he, developed A i x hi Q b,
    hl.eventually (isOpen_ball.eventually_mem h0)] with t ht hdev hball
  exact ⟨hball, ht.trans (congrArg (foldPoint _ _) hdev)⟩

omit H

variable (P : Launch.Lift A.launch ν (phaseProbability Ω))

theorem facetLaw (H : FrameFold A Ω n base (fun x => (P.project x).2.val))
    {seam : Set X} (hs : ∀ x, x ∈ seam ↔ base x ∉ interior Ω) : FacetLaw P n seam :=
  law_of_straight P base hs H.derivative H.straight

private theorem fold_qmp {u p : E} (hu : ‖u‖ = 1) :
    Measure.QuasiMeasurePreserving (foldPoint u p) volume volume := by
  have hm : Measurable (foldPoint u p) :=
    (show LipschitzWith 1 (foldPoint u p) from LipschitzWith.of_dist_le_mul
      (fun x y => by simpa using foldPoint_dist hu p x y)).continuous.measurable
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs hz => ?_⟩
  rw [Measure.map_apply hm hs]
  apply measure_mono_null _ (measure_union_null hz ((reflect_preserving u p).preimage_null hz))
  intro y hy
  change foldPoint u p y ∈ s at hy
  rcases le_total (height u p y) 0 with h | h
  · exact Or.inl (by rwa [foldPoint_left h] at hy)
  · exact Or.inr (by rwa [foldPoint_right hu h] at hy)

variable {σ : Measure (Frame E)} {a : ℝ≥0∞}
    {B : FlatAtlas κ ν (a • volume.prod σ) Frame.v r}
    (J : FrameFold B Ω n base dir)

include J

private theorem formula (x : X) :
    ∃ (i : κ) (f : E → E), x ∈ (B.chart i).e.source ∧
      Measure.QuasiMeasurePreserving f volume volume ∧
      ∀ᶠ y in 𝓝 x, base y = f ((B.chart i).e y).1 := by
  by_cases hm : base x ∈ interior Ω
  · obtain ⟨i, Q, b, hx, _, he⟩ := J.regular x hm
    exact ⟨i, _, hx,
      ((measurePreserving_add_right volume b).comp Q.measurePreserving).quasiMeasurePreserving,
      he⟩
  obtain ⟨i, Q, b, j, p, s, hx, hP, _, he⟩ := J.contact x hm
  exact ⟨i, _, hx, (fold_qmp (p := p) hP.unit).comp
    ((measurePreserving_add_right volume b).comp Q.measurePreserving).quasiMeasurePreserving, he⟩

private theorem local_qmp (x : X) :
    ∃ (U : Set X) (f : X → E), IsOpen U ∧ x ∈ U ∧
      Measure.QuasiMeasurePreserving f (ν.restrict U) volume ∧
      ∀ y ∈ U, base y = f y := by
  obtain ⟨i, g, hi, hq, he⟩ := J.formula x
  obtain ⟨U, hu, ho, hx⟩ := _root_.mem_nhds_iff.mp
    (he.and ((B.openSource i).eventually_mem hi))
  let f := g ∘ Prod.fst ∘ (B.chart i).e
  have hm : Measurable f := hq.measurable.comp (measurable_fst.comp (B.chart i).law.measurable)
  refine ⟨U, f, ho, hx, ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs hz => ?_⟩,
    fun y hy => (hu hy).1⟩
  have hh : ((volume : Measure E).prod σ) (Prod.fst ⁻¹' (g ⁻¹' s)) = 0 :=
    Measure.quasiMeasurePreserving_fst.preimage_null (hq.preimage_null hz)
  have hh' : (a • (volume : Measure E).prod σ) (Prod.fst ⁻¹' (g ⁻¹' s)) = 0 :=
    Measure.smul_absolutelyContinuous hh
  have hv := (B.chart i).law.preimage_null (Measure.absolutelyContinuous_of_le
    (Measure.restrict_le_self (s := (B.chart i).e.target)) hh')
  rw [Measure.map_apply hm hs]
  exact Measure.absolutelyContinuous_of_le (Measure.restrict_mono (fun y hy => (hu hy).2) le_rfl) hv

variable [Countable κ] [BorelSpace X]

/-- Countable chart images allow countable localization even when the
phase space is not given a second-countability instance. -/
theorem base_qmp : Measure.QuasiMeasurePreserving base ν volume := by
  have hl : IsLindelof (univ : Set X) := by
    have he : (univ : Set X) = ⋃ i, (B.chart i).e.source := by
      apply Set.Subset.antisymm _ (subset_univ _)
      intro x _
      obtain ⟨i, hi⟩ := B.cover x
      exact mem_iUnion.mpr ⟨i, B.source i hi⟩
    rw [he]
    apply isLindelof_iUnion
    intro i
    rw [← (B.chart i).e.symm_image_target_eq_source]
    exact (HereditarilyLindelofSpace.isLindelof _).image_of_continuousOn (B.continuousInv i)
  choose U f ho hx hq he using J.local_qmp
  obtain ⟨s, hs, hc⟩ := hl.elim_countable_subcover U ho (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  have eq (V : Set E) : base ⁻¹' V = ⋃ i ∈ s, (f i ⁻¹' V) ∩ U i := by
    ext x
    constructor
    · intro ht
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hc (mem_univ x))
      exact mem_iUnion₂.mpr ⟨i, hi, by rwa [mem_preimage, ← he i x hxi], hxi⟩
    · intro ht
      obtain ⟨i, _, hi, hxi⟩ := mem_iUnion₂.mp ht
      rwa [mem_preimage, he i x hxi]
  have hm : Measurable base := by
    intro V hV
    rw [eq]
    exact MeasurableSet.biUnion hs fun i _ => ((hq i).measurable hV).inter (ho i).measurableSet
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun V hV hz => ?_⟩
  rw [Measure.map_apply hm hV, eq, measure_biUnion_null_iff hs]
  intro i _
  rw [← Measure.restrict_apply' (ho i).measurableSet]
  exact (hq i).preimage_null hz

/-- No assumption about contact measure is needed. The two halves of a
folded chart pull back null sets to null sets. -/
theorem seam_null (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i}) :
    ν {x | base x ∉ interior Ω} = 0 := by
  have hc : Convex ℝ Ω := by
    rw [hΩ, setOf_forall]
    exact convex_iInter fun i => convex_halfSpace_le ((innerₛₗ ℝ (n i)).isLinear) _
  apply measure_mono_null _ (J.base_qmp.preimage_null (hc.addHaar_frontier volume))
  intro x hx
  exact ⟨subset_closure (J.base_mem x), hx⟩

omit J

variable [Finite ι] [T2Space X] [NormalSpace X] [ν.WeaklyRegular] [SFinite σ]
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)] {T L : ℝ} [Fact (0 < T)]

/-- For a countable frame atlas with the product volume law, the local
motion, base measurability, null seam, and launch control in the polytope
criterion all follow from static chart data. -/
theorem criterion (P : Launch.Lift B.launch ν (phaseProbability Ω))
    (H : FrameFold B Ω n base (fun x => (P.project x).2.val))
    (hdim : 1 < Module.rank ℝ E) (hn : ∀ j, ‖n j‖ = 1)
    (hΩ : Ω = {x : E | ∀ j, ⟪n j, x⟫ ≤ c j})
    (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (hr : ∀ y, r y = infDist (base y) (skeleton Ω n c))
    (hp : ∀ y, base y ∈ interior Ω → (P.project y).1.val = base y)
    (hL : 0 ≤ L) {R : Fourier.Action T (Lp ℂ 2 ν)}
    (M : ∀ d : Koopman.Dynamics ν B.launch.flow,
      Smoothing (d.flow 0) (Cutoff.projection ν B.measurable_radius L) 0 R)
    (atlas : ∀ d, CoreAtlas n Ω P.folding (M d).core) :
    Criterion n Ω P.physical :=
  criterion_of_straight P hdim hn hΩ hne hb B.control base H.base_qmp.measurable hr
    (H.seam_null hΩ) (fun _ => Iff.rfl) (fun y hy => hp y (not_not.mp hy))
    H.derivative H.straight hL M atlas

end FrameFold

end Billiards.Polytope.Facet
