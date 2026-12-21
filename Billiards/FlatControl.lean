import Billiards.FlatLaunch
import Billiards.LocalFlight

/-!
# Liouville measure for the flow of a flat atlas

In a countable atlas, the safe part of the time step is measurable
because it is given on every patch by the same translation in coordinates.
Weighting the product of Euclidean volume and the fiber measure by any
common constant gives the required measure bound. Patches may overlap.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Billiards.Development.FlatAtlas

open Billiards.Regular

variable {X E V ι : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace V] [MeasurableSpace V]
    {μ : Measure X} {ρ : Measure (E × V)} {v : V → E} {r : X → ℝ}

section Local

variable (A : FlatAtlas ι μ ρ v r)

def safePatch (t : ℝ) (i : ι) : Set X := A.patch i ∩ {x | |t| < A.scale * r x}

omit [T2Space X] in
theorem measurable_safePatch (t : ℝ) (i : ι) : MeasurableSet (A.safePatch t i) :=
  (A.measurable_patch i).inter
    (measurableSet_lt measurable_const (measurable_const.mul A.measurable_radius))

theorem step_eq_path (t : ℝ) (i : ι) (x : X) (hx : x ∈ A.safePatch t i) :
    A.launch.step t x = A.path i x t :=
  A.step_path i x hx.1 t hx.2

theorem measurable_step [Countable ι] (t : ℝ) : Measurable (A.launch.step t) := by
  intro B hB
  have he : A.launch.step t ⁻¹' B = ({x | |t| < A.scale * r x}ᶜ ∩ B) ∪
      ⋃ i, A.safePatch t i ∩ (fun x => A.path i x t) ⁻¹' B := by
    ext x
    constructor
    · intro hx
      by_cases h : |t| < A.scale * r x
      · obtain ⟨i, hi⟩ := A.cover x
        have hp : x ∈ A.safePatch t i := ⟨hi, h⟩
        exact Or.inr (mem_iUnion.mpr ⟨i, hp, by
          rw [mem_preimage, ← A.step_eq_path t i x hp]
          exact hx⟩)
      · exact Or.inl ⟨h, by rwa [mem_preimage, A.away t x h] at hx⟩
    · rintro (⟨h, hx⟩ | h)
      · rw [mem_preimage, A.away t x h]
        exact hx
      · obtain ⟨i, hi, hx⟩ := mem_iUnion.mp h
        rw [mem_preimage, A.step_eq_path t i x hi]
        exact hx
  rw [he]
  have hs : MeasurableSet {x | |t| < A.scale * r x} :=
    measurableSet_lt measurable_const (measurable_const.mul A.measurable_radius)
  refine (hs.compl.inter hB).union (MeasurableSet.iUnion fun i =>
    (A.measurable_safePatch t i).inter ?_)
  exact ((A.chart i).inverse.comp ((flight A.velocity t).measurable.comp
    (A.chart i).law.measurable)) hB

end Local

variable {σ : Measure V} [SFinite σ] {a : ℝ≥0∞}
    (A : FlatAtlas ι μ (a • volume.prod σ) v r)

def branch (t : ℝ) (i : ι) : Branch μ (a • (volume : Measure E).prod σ) (A.launch.step t) where
  initial := A.chart i
  final := A.chart i
  domain := A.safePatch t i
  measurable := A.measurable_safePatch t i
  start := fun _ hx => A.source i hx.1
  finish := fun x hx => A.step_mem i x hx.1 t hx.2
  T := flight A.velocity t
  preserving := (flight_preserving A.velocity t σ).smul_measure a
  develop := fun x hx => A.step_chart i x hx.1 t hx.2

variable [Countable ι]

theorem control : A.launch.Control μ := by
  intro t B hB
  have hs : MeasurableSet {x | |t| < A.launch.scale * r x} :=
    measurableSet_lt measurable_const (measurable_const.mul A.measurable_radius)
  refine ⟨hs.inter (A.measurable_step t hB),
    Development.control hs (A.measurable_step t) (A.launch.short_injective t)
      (A.branch t) ?_ B hB⟩
  intro x hx
  obtain ⟨i, hi⟩ := A.cover x
  exact mem_iUnion.mpr ⟨i, hi, hx⟩

def localFlow : LocalFlow μ A.launch.flow r :=
  Launch.localFlow A.control A.measurable_radius

/-- Only local Euclidean geometry and a tube estimate enter this result. -/
theorem dynamics [BorelSpace X] [NormalSpace X] [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {C : ℝ} (h : QuadraticTubes μ r C) : Koopman.Dynamics μ A.launch.flow :=
  Launch.dynamics A.control A.measurable_radius h

end Billiards.Development.FlatAtlas
