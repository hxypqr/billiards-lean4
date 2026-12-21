import Billiards.Panel

/-!
# Metric estimates in a panel of the regular double

Projecting developed coordinates to the table is nonexpanding. For a
facet panel the distance to the center is preserved on both sheets.
-/

noncomputable section
open Set Metric

namespace Billiards.Polytope.Wall.Panel

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] {Ω : Set E} {n : ι → E} {W : Wall Ω n}
    [Nonempty ι] (f : Frame E) (h : (interior Ω).Nonempty)
    (hb : Bornology.IsBounded Ω) (hw : W.region ⊆ Ω)

/-- Two developed points may be on opposite sides of a seam. Folding
can only shorten the distance between their base positions. -/
theorem distance (P : Panel W) (x y : W.State)
    (hx : x ∈ range (win f h hb hw P).place) (hy : y ∈ range (win f h hb hw P).place) :
    dist (W.position x) (W.position y) ≤
      dist ((win f h hb hw P).coord x).1 ((win f h hb hw P).coord y).1 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [Window.coord_place, Window.coord_place]
  cases P with
  | front => exact le_rfl
  | back => exact le_rfl
  | face i p s D =>
    change dist (W.position (D.chart a)) (W.position (D.chart b)) ≤ dist a.1.val b.1.val
    rw [D.position_chart, D.position_chart]
    exact Facet.foldPoint_dist D.patch.unit p _ _

/-- The center is on the reflecting hyperplane. The affine reflection
fixes this center, giving equality for the radial distance. -/
theorem to_center (i : ι) (p : E) (s : ℝ) (D : W.Disk i p s) (x : W.State)
    (hx : W.position x ∈ ball p s) :
    dist ((win f h hb hw (.face i p s D)).coord x).1 p = dist (W.position x) p := by
  have hx' : x ∈ range (win f h hb hw (.face i p s D)).place := by
    change x ∈ range D.chart
    rw [D.range_chart hw]
    exact hx
  obtain ⟨a, rfl⟩ := hx'
  rw [Window.coord_place]
  change dist a.1.val p = dist (W.position (D.chart a)) p
  rw [D.position_chart, Facet.foldPoint]
  split
  · rfl
  · rw [Facet.reflect_apply, dist_add_self_left, (Reflection.mirror (n i)).norm_map,
      dist_eq_norm_sub]

end Billiards.Polytope.Wall.Panel
