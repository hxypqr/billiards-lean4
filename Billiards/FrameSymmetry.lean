import Billiards.FrameDescent
import Billiards.AtlasAction
import Billiards.FlatControl

/-!
# Rigid symmetries of a measured frame atlas

The same whole-fiber transitions used for descent of the velocity also
glue the angular rotations. A chartwise deck isometry commutes with
straight flight and preserves the relation used in the physical lift.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Billiards.Development.FlatAtlas
open Regular

variable {X E κ : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure X} {r : X → ℝ}
    {a : ℝ≥0∞} {f : Frame E}
    (A : FlatAtlas κ μ (a • (volume : Measure E).prod (Frame.stiefel f)) Frame.v r)

def Full : Prop :=
  ∀ i z, z ∈ (A.chart i).e.target → ∀ k : Frame E, (z.1, k) ∈ (A.chart i).e.target

def angular (H : A.FrameFibers) (full : A.Full) :
    AtlasAction κ μ (a • (volume : Measure E).prod (Frame.stiefel f)) Frame.phase := by
  refine frameAtlas A.chart (fun x => ?_) A.continuousInv full ?_
  · obtain ⟨i, hi⟩ := A.cover x
    exact ⟨i, A.source i hi⟩
  intro i j x hi hj
  obtain ⟨Q, b, h⟩ := H.change i j x hi hj
  have hx := (h x hi rfl).2
  refine ⟨Q, congrArg Prod.snd hx, fun k => ?_⟩
  have ht := full i _ ((A.chart i).e.map_source hi) k
  have he := (A.chart i).e.right_inv ht
  obtain ⟨hs, hc⟩ := h _ ((A.chart i).e.map_target ht) (by rw [he])
  rw [he] at hc
  rw [hx]
  exact ((A.chart j).e.left_inv hs).symm.trans (congrArg (A.chart j).e.symm hc)

theorem radius_angular (H : A.FrameFibers) (full : A.Full) (t : AddCircle (2 * Real.pi))
    (x : X) : r ((A.angular H full).rotate t x) = r x := by
  obtain ⟨i, hi⟩ := A.cover x
  have hs := A.source i hi
  apply H.radius i _ _ ((A.angular H full).rotate_mem i t hs) hs
  have he := congrArg Prod.fst ((A.angular H full).coordinates i hs t)
  exact he

/-- Deck-related charts can be taken in pairs. -/
def Paired (d : X → X) : Prop :=
  ∀ i, ∃ (j : κ) (Q : E ≃ₗᵢ[ℝ] E) (b : E), ∀ x ∈ (A.chart i).e.source,
    d x ∈ (A.chart j).e.source ∧
    (A.chart j).e (d x) = (Q ((A.chart i).e x).1 + b,
      Frame.map Q.toLinearIsometry ((A.chart i).e x).2)

namespace Paired

variable {A} {d : X → X} (P : A.Paired d)
include P

theorem respects {x y : X} (h : A.sameFrame x y) : A.sameFrame (d x) (d y) := by
  refine A.sameFrame_map d ?_ h
  intro i z _
  obtain ⟨j, Q, b, hj⟩ := P i
  refine ⟨j, Q ((A.chart i).e z).1 + b, Q, ?_⟩
  intro u hu he
  rw [he]
  exact hj u hu

theorem commute [T2Space X] (x : X) :
    ∀ᶠ t in 𝓝 (0 : ℝ), d (A.launch.step t x) = A.launch.step t (d x) := by
  obtain ⟨i, hi⟩ := A.cover x
  obtain ⟨j, Q, b, hj⟩ := P i
  obtain ⟨hs, hd⟩ := hj x (A.source i hi)
  have hz : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < A.scale * r x :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds
      (by simp [mul_pos A.pos (A.radius x)])
  filter_upwards [hz, A.step_germ j (d x) hs] with t ht he
  change _ = A.step t (d x)
  rw [← he, path, hd]
  have hy := A.step_mem i x hi t ht
  have hf := (hj _ hy).2
  rw [A.step_chart i x hi t ht] at hf
  apply ((A.chart j).e.left_inv (hj _ hy).1).symm.trans
  apply congrArg (A.chart j).e.symm
  rw [hf]
  apply Prod.ext
  · change Q (((A.chart i).e x).1 + t • Frame.v ((A.chart i).e x).2) + b =
      Q ((A.chart i).e x).1 + b + t • Q (Frame.v ((A.chart i).e x).2)
    rw [map_add, map_smul, add_right_comm]
  · rfl

theorem deck [T2Space X] (hd : Function.Involutive d) (hr : ∀ x, r (d x) = r x) :
    Launch.Deck A.launch A.sameFrame d :=
  Launch.Deck.ofGerm hd P.respects hr P.commute

end Paired
end Billiards.Development.FlatAtlas
