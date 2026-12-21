import Billiards.WindowAtlas
import Billiards.PanelMetric
import Billiards.PanelDeck
import Billiards.PanelChange
import Billiards.PanelFold

/-!
# A countable measured development on the frame double
-/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace
namespace Billiards.Polytope.Wall
open Development

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [Nonempty ι] {Ω : Set E} {n : ι → E} {W : Wall Ω n}
    {c : ι → ℝ} {ε : ℝ} {S : Set (Panel W)}

structure Selection (c : ι → ℝ) (ε : ℝ) (S : Set (Panel W)) : Prop where
  pos : 0 < ε
  radius : ∀ x, 0 < W.radius c x
  front : Panel.front ∈ S
  back : Panel.back ∈ S
  flip : ∀ P ∈ S, P.flip ∈ S
  cover : ∀ x : W.State, ball (W.position x) (ε * W.radius c x) ⊆ interior Ω ∨
    ∃ (i : ι) (p : E) (s : ℝ) (D : W.Disk i p s), Panel.face i p s D ∈ S ∧
      dist (W.position x) p + ε * W.radius c x < s

namespace Selection

variable (H : Selection c ε S) (f : Frame E) (h : (interior Ω).Nonempty)
    (hb : Bornology.IsBounded Ω) (hw : W.region ⊆ Ω)

include H in
theorem atlas :
    Cover (fun i : S => Panel.win f h hb hw i.val) c ε where
  pos := H.pos
  radius := H.radius
  distance i := Panel.distance f h hb hw i.val
  change i j := Panel.change f h hb hw i.val j.val
  cover x := by
    have hR := mul_pos H.pos (H.radius x)
    rcases H.cover x with hi | ⟨i, p, s, D, hu, hr⟩
    · have hx : x ∉ W.seam := not_not.mpr (hi (mem_ball_self hR))
      obtain ⟨p, rfl | rfl⟩ := W.off_cases hx
      · refine ⟨⟨_, H.front⟩, Window.safe_of_ball _ ⟨p, rfl⟩ ?_⟩
        change ball ((Window.first W f h hb).coord ((Window.first W f h hb).place p)).1 _ ⊆ _
        rw [Window.coord_place]
        exact hi
      · refine ⟨⟨_, H.back⟩, Window.safe_of_ball _ ⟨p, rfl⟩ ?_⟩
        change ball ((Window.second W f h hb).coord ((Window.second W f h hb).place p)).1 _ ⊆ _
        rw [Window.coord_place]
        exact hi
    · have hp : W.position x ∈ ball p s := mem_ball.mpr (by linarith)
      refine ⟨⟨_, hu⟩, Window.safe_of_ball _ ?_ ?_⟩
      · change x ∈ range D.chart
        rw [D.range_chart hw]
        exact hp
      · apply ball_subset_ball'
        rw [Panel.to_center f h hb hw i p s D x hp, add_comm]
        exact hr.le

theorem model : Model (H.atlas f h hb hw).system h where
  fibers := (H.atlas f h hb hw).fibers
  full := (H.atlas f h hb hw).full
  paired P := by
    obtain ⟨L, b, he⟩ := Panel.deck f h hb hw P.val
    exact ⟨⟨_, H.flip P.val P.property⟩, L, b, he⟩
  base := (H.atlas f h hb hw).base
  first := by
    refine ⟨⟨_, H.front⟩, fun p => ⟨⟨p, rfl⟩, ?_⟩⟩
    exact (Window.first W f h hb).coord_place p
  fold := Panel.frameFold h hb hw (fun i : S => i.val) ⟨⟨_, H.front⟩, rfl⟩
    ⟨⟨_, H.back⟩, rfl⟩ (H.atlas f h hb hw).system (fun _ => rfl)

end Selection
end Billiards.Polytope.Wall
