import Billiards.Realization
import Billiards.AngularKernel

/-!
# Angular modes preserve the skeleton cutoff

Fixing the frame to the seed in any developed chart leaves the physical
position unchanged. Thus distance to the skeleton depends only on the
spatial coordinate there, even on a folded panel.
-/

noncomputable section
open MeasureTheory
open scoped Billiards.Frame

namespace Billiards.Polytope.Presentation

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [Nonempty ι] {Ω : Set E} {n : ι → E} {c : ι → ℝ}

/-- Vanishing in a skeleton tube is preserved by each Fourier projection
of the frame action on the double. -/
theorem supported (T : Presentation Ω n c) (L : ℝ) :
    ∀ r, 0 < r → ∀ (j : ℤ) (v : Lp ℂ 2 (T.wall.measure T.seed)),
      Cutoff.projection _ T.system.measurable_radius L r v = 0 →
      Cutoff.projection _ T.system.measurable_radius L r
        ((T.model.action T.bounded).proj j v) = 0 := by
  letI := T.wall.probability T.inside T.seed T.bounded
  refine (T.system.angular T.model.fibers T.model.full).supported
    T.system.measurable_radius ?_ L
  intro i
  let e := (T.system.chart i).e
  refine ⟨fun z => T.wall.radius c (e.symm (z.1, T.seed)), ?_, fun _ _ => rfl⟩
  intro x hx
  have ht : ((e x).1, T.seed) ∈ e.target :=
    T.model.full i (e x) (e.map_source hx) T.seed
  have hp := T.model.base i x _ hx (e.map_target ht)
    (congrArg Prod.fst (e.right_inv ht)).symm
  exact congrArg (fun y => Metric.infDist y (skeleton Ω n c)) hp

end Billiards.Polytope.Presentation
