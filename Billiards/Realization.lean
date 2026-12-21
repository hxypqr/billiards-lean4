import Billiards.Assembly
import Billiards.PanelCover
import Billiards.PanelCore
import Billiards.Factor

/-!
# The physical billiard from a finite half-space presentation

We construct the chart family, regular distance, maximal development and
physical time maps before introducing any spectral assumptions.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Billiards.Frame
namespace Billiards.Polytope
open Regular Development

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} {n : ι → E} {c : ι → ℝ}

/-- Unit outward normals and one inequality per facet. -/
structure Presentation (Ω : Set E) (n : ι → E) (c : ι → ℝ) : Prop where
  defined : Ω = {x : E | ∀ i, ⟪n i, x⟫ ≤ c i}
  unit : ∀ i, ‖n i‖ = 1
  inside : (interior Ω).Nonempty
  irredundant : ∀ i, Ω ⊂ {y | ∀ j, j ≠ i → ⟪n j, y⟫ ≤ c j}
  dimension : 1 < Module.rank ℝ E
  bounded : Bornology.IsBounded Ω

namespace Presentation
variable (T : Presentation Ω n c)

def seed : Frame E := Classical.choice (Frame.exists_frame T.dimension)

variable [Fintype ι]

def wall : Wall Ω n := Wall.ofPresentation T.defined T.unit T.inside T.irredundant

theorem region : T.wall.region ⊆ Ω :=
  Wall.region_subset T.defined T.unit T.inside T.irredundant

structure Realization (T : Presentation Ω n c) where
  scale : ℝ
  panels : Set (Wall.Panel T.wall)
  countable : panels.Countable
  selection : Wall.Selection c scale panels

variable [FiniteDimensional ℝ E]

/-- Choose countably many developed panels with uniform clearance. -/
def realize : T.Realization := Classical.choice (show Nonempty T.Realization from by
  have hd := T.dimension
  rw [← Module.finrank_eq_rank] at hd
  have hdim : 1 < Module.finrank ℝ E := by exact_mod_cast hd
  obtain ⟨ε, hε, S, hS, hf, hb, hflip, hcover⟩ :=
    Wall.countable_panels T.defined T.unit T.inside T.irredundant hdim T.bounded
  exact ⟨⟨ε, S, hS, hε, Wall.radius_pos T.defined T.unit T.inside T.irredundant hdim
    T.bounded, hf, hb, hflip, hcover⟩⟩)

instance : Countable (↥T.realize.panels) := T.realize.countable.to_subtype

variable [MeasurableSpace E] [BorelSpace E] [Nonempty ι]

def window (P : T.realize.panels) : Wall.Window T.wall T.seed :=
  Wall.Panel.win T.seed T.inside T.bounded T.region P.val

theorem cover : Wall.Cover T.window c T.realize.scale :=
  T.realize.selection.atlas T.seed T.inside T.bounded T.region

def system : Wall.System (↥T.realize.panels) T.wall c T.seed (Wall.density Ω) :=
  T.cover.system

theorem model : Wall.Model T.system T.inside :=
  T.realize.selection.model T.seed T.inside T.bounded T.region

def billiard : ℝ → Z Ω → Z Ω := T.model.lift.physical

theorem project_flow (t : ℝ) (p : ↥(interior Ω) × Frame E) :
    T.wall.read T.inside T.seed (T.system.launch.flow t (T.wall.first p)) =
      T.billiard t (Frame.project p) ∧
    T.wall.read T.inside T.seed (T.system.launch.flow t (T.wall.second p)) =
      T.billiard t (Frame.project p) :=
  T.model.project_flow t p

theorem tubes : ∃ C, QuadraticTubes (T.wall.measure T.seed) (T.wall.radius c) C :=
  lifted_skeleton_tubes T.dimension T.unit T.defined T.inside T.bounded T.model.lift.folding
    ((T.wall.radius_ae T.inside T.seed c).mono fun _ h => h.le)

theorem double_dynamics : Koopman.Dynamics (T.wall.measure T.seed) T.system.launch.flow := by
  letI := T.wall.probability T.inside T.seed T.bounded
  obtain ⟨_, h⟩ := T.tubes
  exact T.system.dynamics h

/-- Liouville invariance, the almost-everywhere group laws, and strong
continuity on physical L², with no smoothing hypothesis. -/
theorem dynamics : Koopman.Dynamics (phaseProbability Ω) T.billiard :=
  T.model.lift.folding.dynamics T.double_dynamics
    (T.model.lift.measurable_physical T.system.control)

/-- For each fixed time the velocity is obtained by a finite reflection word. -/
theorem collisions (t : ℝ) :
    ∀ᵐ z ∂phaseProbability Ω, ∃ w : List ι, (T.billiard t z).2.val = bounce n z.2.val w := by
  obtain ⟨_, hc⟩ := T.tubes
  have hlaw : FacetLaw T.model.lift n T.wall.seam :=
    Facet.FrameFold.facetLaw T.model.lift T.model.fold (fun _ => Iff.rfl)
  have hu := unfolding_of_launch T.model.lift T.system.control T.system.measurable_radius hlaw
  exact Itineraries.polytope_table_collisions (v := Prod.snd)
    T.model.lift.folding.preserve T.model.lift.folding.intertwine measurable_snd
    (T.model.lift.measurable_physical T.system.control) hc (T.wall.seam_null T.seed) hu t

open Reflection Velocity

theorem words : VelocityWords n (phaseProbability Ω) T.billiard Prod.snd :=
  words_of_finite_collisions T.collisions

/-- Every invariant function of direction gives a billiard invariant. -/
theorem angular_invariant {a : Metric.sphere (0 : E) 1 → ℂ}
    (ha : ∀ g ∈ reflectionGroup n, ∀ᵐ u ∂sphericalProbability E, a (g • u) = a u)
    (t : ℝ) : ∀ᵐ z ∂phaseProbability Ω, a (T.billiard t z).2 = a z.2 := by
  letI : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).mp (zero_lt_one.trans T.dimension)
  letI := positionProbability_probability T.inside T.bounded
  exact invariant_of_words measurePreserving_snd T.words ha t

/-- The necessity direction of the polytope theorem is independent of
all regularization and core hypotheses. -/
theorem necessary (h : ErgodicFlow (phaseProbability Ω) T.billiard) :
    SphereTransitive n ∧ (reflectionGroup n).topologicalClosure = ⊤ ∧
      Infinite (reflectionGroup n) ∧ (facetGraph n).Connected := by
  letI : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).mp (zero_lt_one.trans T.dimension)
  letI := positionProbability_probability T.inside T.bounded
  have ht := sphereTransitive_of_ergodic measurePreserving_snd T.words h
  have hne := T.inside.mono interior_subset
  have hb := T.bounded
  rw [T.defined] at hne hb
  obtain ⟨full, graph⟩ := reflection_criterion T.dimension T.unit hne hb
  exact ⟨ht, (closure_eq_top_iff n).mpr (full.mp ht), graph.mp ht⟩

theorem graph_of_weakMixing (h : WeaklyMixing (phaseProbability Ω) T.billiard) :
    Infinite (reflectionGroup n) ∧ (facetGraph n).Connected := by
  letI : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).mp (zero_lt_one.trans T.dimension)
  letI := positionProbability_probability T.inside T.bounded
  letI : IsProbabilityMeasure (phaseProbability Ω) := by
    unfold phaseProbability
    infer_instance
  exact (T.necessary h.ergodic).2.2

/-- The remaining spectral input is a single regularization for the
untwisted flow and the local chart derivatives on its core. -/
theorem criterion {L : ℝ} (hL : 0 ≤ L)
    (M : Smoothing (T.double_dynamics.flow 0)
      (Cutoff.projection (T.wall.measure T.seed) T.system.measurable_radius L) 0
      (T.model.action T.bounded))
    (C : ∀ P : T.realize.panels, Frame.Chart T.seed (T.window P).U M.core)
    (hc : ∀ P, (T.window P).Reads (C P)) :
    Criterion n Ω T.billiard := by
  refine T.model.criterion T.dimension T.unit T.defined T.bounded hL (fun _ => M)
    (fun _ => T.model.readingsOfCover T.bounded T.region T.realize.selection.front ?_ C hc)
  intro x
  obtain ⟨P, hx⟩ := T.cover.cover x
  exact ⟨P.val, P.property, hx.1⟩

end Presentation
end Billiards.Polytope
