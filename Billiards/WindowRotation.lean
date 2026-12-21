import Billiards.Realization

/-!
# Rotation in the developed windows

The right circle action on the double has the same expression in every
window. Rotation leaves the base point fixed, so the coordinate formula
continues to hold for the reading extended by zero off the window.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped Billiards.Frame

namespace Billiards.Polytope.Presentation

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [Nonempty ι] {Ω : Set E} {n : ι → E} {c : ι → ℝ}
    (T : Presentation Ω n c) (P : T.realize.panels)

local notation "Circle" => AddCircle (2 * Real.pi)

/-- The global rotation is the chart rotation wherever the coordinate
point belongs to the base window. -/
theorem window_rotate_put (t : Circle) (z : E × Frame E) (hz : z.1 ∈ (T.window P).U) :
    (T.system.angular T.model.fibers T.model.full).rotate t ((T.window P).put z) =
      (T.window P).put (Frame.phase t z) := by
  let B := T.window P
  let A := T.system.angular T.model.fibers T.model.full
  have ht : z ∈ B.partialMap.target := ⟨hz, mem_univ _⟩
  have hs : B.put z ∈ (A.chart P).e.source := B.partialMap.map_target ht
  rw [A.rotate_eq P hs]
  change B.put (Frame.phase t (B.coord (B.put z))) = B.put (Frame.phase t z)
  rw [show B.coord (B.put z) = z from B.partialMap.right_inv ht]

/-- Pointwise compatibility for arbitrary representatives, including
the complement of the coordinate domain. -/
theorem window_value_rotate (t : Circle) (g : T.wall.State → ℂ) :
    (T.window P).value (g ∘ (T.system.angular T.model.fibers T.model.full).rotate t) =
      (T.window P).value g ∘ Frame.phase t := by
  funext z
  have stay : Frame.phase t z ∈ (T.window P).U ×ˢ univ ↔
      z ∈ (T.window P).U ×ˢ univ := Iff.rfl
  rw [comp_apply, Wall.Window.value, Wall.Window.value]
  by_cases hz : z ∈ (T.window P).U ×ˢ univ
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (stay.mpr hz), comp_apply, comp_apply,
      comp_apply, T.window_rotate_put P t z hz.1]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt stay.mp hz)]

/-- Pullback by rotation commutes with each window reading in product
measure. This statement uses the actual global L² action on the double. -/
theorem window_value_act (t : Circle) (g : Lp ℂ 2 (T.wall.measure T.seed)) :
    (T.window P).value ((T.model.action T.bounded).act t g) =ᵐ[volume.prod (Frame.stiefel T.seed)]
      (T.window P).value g ∘ Frame.phase t := by
  letI := T.wall.probability T.inside T.seed T.bounded
  rw [← T.window_value_rotate P t g]
  exact (T.window P).value_congr T.inside T.bounded
    ((T.system.angular T.model.fibers T.model.full).action_ae t g)

/-- Fubini form, with one exceptional set of positions for fixed angle
and input, followed by a null set of frames at each remaining position. -/
theorem window_value_act_ae (t : Circle) (g : Lp ℂ 2 (T.wall.measure T.seed)) :
    ∀ᵐ x ∂volume, ∀ᵐ k ∂Frame.stiefel T.seed,
      (T.window P).value ((T.model.action T.bounded).act t g) (x, k) =
        (T.window P).value g (x, Frame.rotate t k) :=
  Measure.ae_ae_of_ae_prod (T.window_value_act P t g)

/-- In any frame chart realizing this window, the same relation holds in
the fiber Hilbert space for almost every position. -/
theorem window_read_act {K : Set (Graph.Jet (Lp ℂ 2 (T.wall.measure T.seed)))}
    {C : Frame.Chart T.seed (T.window P).U K} (hc : (T.window P).Reads C)
    (t : Circle) (g : Lp ℂ 2 (T.wall.measure T.seed)) :
    ∀ᵐ x ∂volume, C.read ((T.model.action T.bounded).act t g) x =
      (Frame.action (Frame.stiefel_rotate T.seed)).act t (C.read g x) := by
  filter_upwards [T.window_value_act_ae P t g, hc ((T.model.action T.bounded).act t g), hc g]
    with x hv hrot hg
  apply Lp.ext
  filter_upwards [hv, hrot, (Frame.stiefel_rotate T.seed t).quasiMeasurePreserving.ae hg,
    Frame.action_ae (Frame.stiefel_rotate T.seed) t (C.read g x)] with k hk h₁ h₂ h₃
  exact (h₁.trans hk).trans (h₂.symm.trans h₃.symm)

/-- Intertwining as an equality in spatial L² with angular L² values. -/
theorem window_read_act_L2 {K : Set (Graph.Jet (Lp ℂ 2 (T.wall.measure T.seed)))}
    {C : Frame.Chart T.seed (T.window P).U K} (hc : (T.window P).Reads C)
    (t : Circle) (g : Lp ℂ 2 (T.wall.measure T.seed)) :
    C.read ((T.model.action T.bounded).act t g) =
      ((Frame.action (Frame.stiefel_rotate T.seed)).act t).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume (C.read g) := by
  let R := ((Frame.action (Frame.stiefel_rotate T.seed)).act t).toContinuousLinearEquiv
  apply Lp.ext
  filter_upwards [T.window_read_act P hc t g, R.toContinuousLinearMap.coeFn_compLpL (C.read g)]
    with x hx hx'
  exact hx.trans hx'.symm

end Billiards.Polytope.Presentation
