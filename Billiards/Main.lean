import Billiards.Interior
import Billiards.Invariants
import Billiards.Spectrum

/-!
# The polytope point spectrum and the five equivalent conditions

The conditional statement separates the local geometric inputs from the
global conclusions. The physical dynamics inherit strong continuity from
the lift, and the criterion is stated for the product probability measure.
-/

noncomputable section
open scoped RealInnerProductSpace
open MeasureTheory Filter Set
open Billiards.Reflection Billiards.Velocity Billiards.Polygon

namespace Billiards.Polytope

variable {E ι X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    [Finite ι] [Nonempty ι] {n : ι → E} {c : ι → ℝ} {Ω : Set E}

variable {ν : Measure X} {ψ : ℝ → X → X} {Φ : ℝ → Z Ω → Z Ω}
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]

/-- The spectral conclusion and the equivalences in the polytope theorem. -/
structure Criterion (n : ι → E) (Ω : Set E) (Φ : ℝ → Z Ω → Z Ω) : Prop where
  nonzero : ∀ ω, ω ≠ 0 → ∀ f : Lp ℂ 2 (phaseProbability Ω),
    Eigenfunction (phaseProbability Ω) Φ ω f → f = 0
  invariant : ∀ f : Z Ω → ℂ, MemLp f 2 (phaseProbability Ω) →
    ((∀ t, ∀ᵐ s ∂phaseProbability Ω, f (Φ t s) = f s) ↔
      ∃ a : ↥(Metric.sphere (0 : E) 1) → ℂ, MemLp a 2 (sphericalProbability E) ∧
        f =ᵐ[phaseProbability Ω] a ∘ Prod.snd ∧ ∀ g ∈ (reflectionGroup n).topologicalClosure,
          ∀ᵐ u ∂sphericalProbability E, a (g • u) = a u)
  mixing : WeaklyMixing (phaseProbability Ω) Φ ↔ ErgodicFlow (phaseProbability Ω) Φ
  transitive : ErgodicFlow (phaseProbability Ω) Φ ↔ SphereTransitive n
  full : ErgodicFlow (phaseProbability Ω) Φ ↔ (reflectionGroup n).topologicalClosure = ⊤
  graph : ErgodicFlow (phaseProbability Ω) Φ ↔
    Infinite (reflectionGroup n) ∧ (facetGraph n).Connected

omit [Finite ι] [Nonempty ι] in
theorem Criterion.weakMixing_iff (H : Criterion n Ω Φ) :
    WeaklyMixing (phaseProbability Ω) Φ ↔
    Infinite (reflectionGroup n) ∧ (facetGraph n).Connected :=
  H.mixing.trans H.graph

theorem criterion_of_factorization (hdim : 1 < Module.rank ℝ E) (hn : ∀ j, ‖n j‖ = 1)
    (hΩ : Ω = {x : E | ∀ j, ⟪n j, x⟫ ≤ c j})
    (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (P : Folding ν (phaseProbability Ω) ψ Φ) (A : ∀ ω : ℝ, DoubleAnalysis ν ψ ω)
    (hm : ∀ t, Measurable (Φ t))
    (hcollision : ∀ t, ∀ᵐ p ∂phaseProbability Ω,
      ∃ word : List ι, (Φ t p).2.val = bounce n p.2.val word)
    (hflat : VelocityFactorization n (phaseProbability Ω) Φ Prod.snd) :
    Criterion n Ω Φ := by
  letI : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).mp (zero_lt_one.trans hdim)
  letI := positionProbability_probability hne hb
  letI : IsProbabilityMeasure (phaseProbability Ω) := by
    unfold phaseProbability
    infer_instance
  have hv : MeasurePreserving Prod.snd (phaseProbability Ω) (sphericalProbability E) :=
    measurePreserving_snd
  have D := P.dynamics (A 0).dynamics hm
  obtain ⟨ht, hf, hg⟩ :=
    phase_ergodicity_criterion hdim hn hΩ hne hb hcollision hflat
  exact ⟨P.no_eigenfunctions A,
    fun _ h => invariant_iff hv (words_of_finite_collisions hcollision) hflat D.preserve h,
    P.mixing_iff A D, ht, hf, hg⟩

/-- Use weak equations on the interior and local unfolding data at each
facet. Global velocity factorization follows from these local inputs. -/
theorem weakMixing_criterion (hdim : 1 < Module.rank ℝ E) (hn : ∀ j, ‖n j‖ = 1)
    (hΩ : Ω = {x : E | ∀ j, ⟪n j, x⟫ ≤ c j})
    (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (P : Folding ν (phaseProbability Ω) ψ Φ) (A : ∀ ω : ℝ, DoubleAnalysis ν ψ ω)
    (hm : ∀ t, Measurable (Φ t))
    (hcollision : ∀ t, ∀ᵐ p ∂phaseProbability Ω,
      ∃ word : List ι, (Φ t p).2.val = bounce n p.2.val word)
    (hlocal : ∀ f : Lp ℂ 2 (phaseProbability Ω),
      (A 0).calculus.Flat (Lp.compMeasurePreserving P.fold P.preserve f) →
        Nonempty (Sheet n Ω f)) :
    Criterion n Ω Φ := by
  letI : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).mp (zero_lt_one.trans hdim)
  have hp := (P.dynamics (A 0).dynamics hm).preserve
  exact criterion_of_factorization hdim hn hΩ hne hb P A hm hcollision
    (factorization_of_charts P (A 0) hp hΩ hne hb hlocal)

end Billiards.Polytope
