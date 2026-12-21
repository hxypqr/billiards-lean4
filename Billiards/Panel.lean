import Billiards.Window

/-!
# Indexing the two sheets and the unfolded disks
-/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace
namespace Billiards.Polytope.Wall
open Development

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] {Ω : Set E} {n : ι → E} {W : Wall Ω n}

/-- The full list of admissible domains before countable selection. -/
inductive Panel (W : Wall Ω n) where
  | front
  | back
  | face (i : ι) (p : E) (s : ℝ) (D : W.Disk i p s)

namespace Panel

def flip : Panel W → Panel W
  | front => back
  | back => front
  | face i p s D => face i p s D

variable [Nonempty ι] (f : Frame E) (h : (interior Ω).Nonempty)
    (hb : Bornology.IsBounded Ω) (hw : W.region ⊆ Ω)

def win : Panel W → Window W f
  | front => Window.first W f h hb
  | back => Window.second W f h hb
  | face _ _ _ D => Window.facet D hw hb f

end Panel
end Billiards.Polytope.Wall
