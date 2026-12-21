import Billiards.Polytope
import Billiards.LocalConstancy
import Billiards.Spatial
import Billiards.PolygonFlow

/-!
# From spatial weak equations to angular factorization

The first sheet carries a weakly constant velocity-valued field. We descend
its angular class to the normalized phase space and use both sides of each
facet chart to deduce reflection invariance.
-/

open scoped RealInnerProductSpace InnerProductSpace Topology Pointwise
open MeasureTheory Measure Filter Set Function Metric
open Billiards.Reflection Billiards.Polygon

namespace Billiards.Polytope

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Set E} {n : ι → E} {c : ι → ℝ}

/-- The phase space on the interior of the physical sheet. -/
abbrev Z (Ω : Set E) := ↥(interior Ω) × ↥(Metric.sphere (0 : E) 1)

/-- Spatial test identities on the first sheet, together with the unfolded
neighborhood of each facet. The angular coefficient on the interior and its
invariance under the facet reflections will be derived from these data. -/
structure Sheet (n : ι → E) (Ω : Set E) (f : Z Ω → ℂ) where
  G : E × ↥(Metric.sphere (0 : E) 1) → ℂ
  physical : ∀ᵐ p ∂phaseProbability Ω, f p = G (p.1.val, p.2)
  measurable : Measurable G
  g : E → Lp ℂ 2 (sphericalProbability E)
  represents : ∀ᵐ x ∂volume, x ∈ interior Ω →
    ∀ᵐ v ∂sphericalProbability E, G (x, v) = g x v
  weak : LocalConstancy.WeakZero volume (interior Ω) g
  locallyIntegrable : LocallyIntegrableOn g (interior Ω) volume
  facet : ∀ j, Spatial.Unfolding volume (sphericalProbability E) G (interior Ω)
    (fun v => mirror (n j) • v)

/-- Normalizing position and restricting to the interior preserves the
ambient null sets needed in the sheet argument. -/
theorem phase_inclusion [Nontrivial E] (hne : (interior Ω).Nonempty)
    (hb : Bornology.IsBounded Ω) :
    Measure.QuasiMeasurePreserving (Prod.map Subtype.val id)
      (phaseProbability Ω) (volume.prod (sphericalProbability E)) := by
  letI := positionProbability_probability hne hb
  have hsub : (positionProbability Ω).map Subtype.val ≪ volume := by
    rw [positionProbability, Measure.map_smul,
      (MeasurableEmbedding.subtype_coe isOpen_interior.measurableSet).map_comap]
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
  refine ⟨measurable_subtype_coe.prodMap measurable_id, ?_⟩
  rw [phaseProbability, ← Measure.map_prod_map _ _ measurable_subtype_coe measurable_id,
    Measure.map_id]
  exact hsub.prod Measure.AbsolutelyContinuous.rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Convexity of the intersection of the defining half-spaces passes to
the open interior, even for an infinite collection of inequalities. -/
theorem connected_interior
    (hΩ : Ω = {x : E | ∀ j, ⟪n j, x⟫ ≤ c j}) (hne : (interior Ω).Nonempty) :
    IsConnected (interior Ω) := by
  have hconv : Convex ℝ Ω := by
    rw [hΩ, Set.setOf_forall]
    apply convex_iInter
    intro j
    exact convex_halfSpace_le (innerSL ℝ (n j)).isLinear (c j)
  exact hconv.interior.isConnected hne

/-- The weak equations determine the same angular class throughout the
interior. Unfolding then identifies that class across every facet. -/
theorem Sheet.factor [Nontrivial E] {f : Z Ω → ℂ} (B : Sheet n Ω f)
    (hc : IsConnected (interior Ω)) (hb : Bornology.IsBounded Ω) :
    ∃ a : Lp ℂ 2 (sphericalProbability E), f =ᵐ[phaseProbability Ω] a ∘ Prod.snd ∧
      ∀ j, ∀ᵐ v ∂sphericalProbability E, a (mirror (n j) • v) = a v := by
  obtain ⟨a, ha⟩ := LocalConstancy.factor B.measurable B.represents B.weak
    B.locallyIntegrable isOpen_interior hc
  refine ⟨a, ?_, fun j => Spatial.fixed_of_unfolding (B.facet j) ha⟩
  filter_upwards [B.physical, (phase_inclusion hc.nonempty hb).ae ha] with p hp h
  exact hp.trans (h p.1.property)

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {ψ : ℝ → X → X}
  {Φ : ℝ → Z Ω → Z Ω}

/-- The zero-frequency argument on the double gives velocity factorization
on the physical table once the flat kernel admits the local sheet data. -/
theorem factorization_of_charts [Nontrivial E] [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]
    (P : Folding ν (phaseProbability Ω) ψ Φ) (A : DoubleAnalysis ν ψ 0)
    (hp : ∀ t, MeasurePreserving (Φ t) (phaseProbability Ω) (phaseProbability Ω))
    (hΩ : Ω = {x : E | ∀ j, ⟪n j, x⟫ ≤ c j}) (hne : (interior Ω).Nonempty)
    (hb : Bornology.IsBounded Ω)
    (hlocal : ∀ f : Lp ℂ 2 (phaseProbability Ω),
      A.calculus.Flat (Lp.compMeasurePreserving P.fold P.preserve f) →
        Nonempty (Sheet n Ω f)) :
    VelocityFactorization n (phaseProbability Ω) Φ Prod.snd := by
  intro f hf hi
  have heig : Eigenfunction (phaseProbability Ω) Φ 0 (hf.toLp f) := by
    intro t
    filter_upwards [(hp t).quasiMeasurePreserving.ae hf.coeFn_toLp, hf.coeFn_toLp,
      hi t] with p hp₁ hp₂ ht
    rw [hp₁, hp₂, ht]
    simp
  obtain ⟨B⟩ := hlocal _ (A.pull_rigidity P heig).1
  obtain ⟨a, ha, hfix⟩ := B.factor (connected_interior hΩ hne) hb
  exact ⟨a, Lp.memLp a, hf.coeFn_toLp.symm.trans ha, hfix⟩

end

end Billiards.Polytope
