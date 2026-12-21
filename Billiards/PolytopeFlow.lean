import Billiards.Main
import Billiards.LocalAnalysis
import Billiards.Skeleton
import Billiards.Itineraries

/-!
# The polytope criterion from a local flow

Pull the quadratic skeleton estimate through the folding map using the
almost-everywhere distance comparison. The resulting tube bound supplies
both the complete lifted dynamics and the finite collision itineraries.
-/

noncomputable section
open scoped RealInnerProductSpace
open MeasureTheory Metric Filter Set
open Billiards.Reflection Billiards.Polygon

namespace Billiards.Polytope

variable {E ι X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    [Finite ι] {n : ι → E} {c : ι → ℝ} {Ω : Set E}
    {ν : Measure X} {ψ : ℝ → X → X} {Φ : ℝ → Z Ω → Z Ω}
    {r : X → ℝ} {L : ℝ}

/-- Pull the physical tube estimate back to the double. In particular the
distance comparison may fail at every seam, provided these have zero mass. -/
theorem lifted_skeleton_tubes (hdim : 1 < Module.rank ℝ E) (hn : ∀ j, ‖n j‖ = 1)
    (hΩ : Ω = {x : E | ∀ j, ⟪n j, x⟫ ≤ c j})
    (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (P : Folding ν (phaseProbability Ω) ψ Φ)
    (hdist : ∀ᵐ x ∂ν, infDist (P.fold x).1.val (skeleton Ω n c) ≤ r x) :
    ∃ C, Regular.QuadraticTubes ν r C := by
  obtain ⟨C, hC, ht⟩ := phase_skeleton_tubes hdim hn hΩ hne hb
  refine ⟨C, hC, ?_⟩
  filter_upwards [ht] with h hh
  let B := {z : Z Ω | infDist z.1.val (skeleton Ω n c) ≤ h}
  have hB : MeasurableSet B :=
    measurableSet_le ((continuous_infDist_pt (skeleton Ω n c)).measurable.comp
      (measurable_subtype_coe.comp measurable_fst)) measurable_const
  calc
    ν {x | r x ≤ h} ≤ ν (P.fold ⁻¹' B) :=
      measure_mono_ae (hdist.mono fun _ hx hy => hx.trans hy)
    _ = phaseProbability Ω B := P.preserve.measure_preimage hB.nullMeasurableSet
    _ ≤ _ := hh

variable [TopologicalSpace X] [BorelSpace X] [NormalSpace X] [ν.WeaklyRegular]
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]

/-- The local unfolding law supplies every finite collision word. The
calculus and sheet hypotheses are formulated for a proof of the lifted
dynamics, which is supplied here by the regularity and continuity argument. -/
theorem criterion_of_local_flow (hdim : 1 < Module.rank ℝ E) (hn : ∀ j, ‖n j‖ = 1)
    (hΩ : Ω = {x : E | ∀ j, ⟪n j, x⟫ ≤ c j})
    (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (P : Folding ν (phaseProbability Ω) ψ Φ) (F : Regular.LocalFlow ν ψ r)
    (hm : ∀ t, Measurable (Φ t))
    (hdist : ∀ᵐ x ∂ν, infDist (P.fold x).1.val (skeleton Ω n c) ≤ r x)
    {A : Set X} (hA : ν A = 0)
    (hu : Itineraries.Unfolding F A (fun x => (P.fold x).2.val)
      (fun u i => mirror (n i) u))
    (ho : ∀ᵐ x ∂ν, x ∈ F.complete → Continuous fun t => ψ t x) (hL : 0 ≤ L)
    (hcalc : ∀ (D : Koopman.Dynamics ν ψ) (ω : ℝ),
      Calculus (D.flow ω) (Cutoff.projection ν F.radius L) ω)
    (hlocal : ∀ (D : Koopman.Dynamics ν ψ) (f : Lp ℂ 2 (phaseProbability Ω)),
      (hcalc D 0).Flat (Lp.compMeasurePreserving P.fold P.preserve f) →
        Nonempty (Sheet n Ω f)) :
    Criterion n Ω Φ := by
  letI : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).mp (zero_lt_one.trans hdim)
  letI := positionProbability_probability hne hb
  letI : IsProbabilityMeasure (phaseProbability Ω) := by
    unfold phaseProbability
    infer_instance
  letI : IsProbabilityMeasure ν := by
    constructor
    simpa using P.preserve.measure_preimage MeasurableSet.univ.nullMeasurableSet
  have hd : 1 < Module.finrank ℝ E := by
    rw [← Module.finrank_eq_rank] at hdim
    exact_mod_cast hdim
  obtain ⟨x, hx⟩ := skeleton_nonempty hΩ hd hn hb (hne.mono interior_subset)
  obtain ⟨ij, _⟩ := Set.mem_iUnion.mp hx
  letI : Nonempty ι := ⟨ij.val.1⟩
  obtain ⟨C, hc⟩ := lifted_skeleton_tubes hdim hn hΩ hne hb P hdist
  have hcollision := Itineraries.polytope_table_collisions (v := Prod.snd)
    P.preserve P.intertwine measurable_snd hm hc hA hu
  have D := F.dynamics_of_complete hc ho
  exact weakMixing_criterion hdim hn hΩ hne hb P (F.analysis hc hL ho (hcalc D))
    hm hcollision (hlocal D)

end Billiards.Polytope
