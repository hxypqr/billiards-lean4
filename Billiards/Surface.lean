import Billiards.ConeAtlas

/-!
# Geometric inputs for the flat cone-surface theorem

An oriented atlas supplies no time maps. A disk is usable at a point if
its distance to the chart boundary dominates a fixed fraction of the
singular radius. This condition is measurable and permits a straight
flight in every direction. Rigid changes on planar neighborhoods give the
transition law on the tangent bundle. The chart images may overlap.
-/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace Billiards.Cone
open Polygon Development Regular Velocity

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {a : ℝ≥0∞} {r : X → ℝ}

/-- Countably many position charts equipped with their full angular fibers.
The function r can be a positive capped distance to the singularities. -/
structure DiskGeometry (μ : Measure X) (a : ℝ≥0∞) (r : X → ℝ) where
  pos : 0 < a
  finite : a ≠ ⊤
  chart : ℕ → Chart μ (a • (volume : Measure ℂ).prod angleProbability)
  U : ℕ → Set ℂ
  opened : ∀ i, IsOpen (U i)
  connected : ∀ i, IsConnected (U i)
  source : ∀ i, IsOpen (chart i).e.source
  target : ∀ i, (chart i).e.target = U i ×ˢ univ
  continuous : ∀ i, ContinuousOn (chart i).e (chart i).e.source
  inverse : ∀ i, ContinuousOn (chart i).e.symm (chart i).e.target
  radius : ∀ x, 0 < r x
  measurable : Measurable r
  lip : ∀ i x y, x ∈ (chart i).e.source → y ∈ (chart i).e.source →
    |r x - r y| ≤ ‖((chart i).e x).1 - ((chart i).e y).1‖
  scale : ℝ
  scale_pos : 0 < scale
  cover : ∀ x, ∃ i, x ∈ (chart i).e.source ∧
    scale * r x ≤ infDist ((chart i).e x).1 (U i)ᶜ
  transition : ∀ i j x, x ∈ (chart i).e.source → x ∈ (chart j).e.source →
    ∃ θ : Direction, ∃ C : RigidPatch chart U i j θ, ((chart i).e x).1 ∈ C.W

namespace DiskGeometry

variable (G : DiskGeometry μ a r)

def turn (θ : Direction) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  let f : ℂ →ₗᵢ[ℝ] ℂ :=
    { toLinearMap := LinearMap.mulLeft ℝ (velocity θ)
      norm_map' := fun z => by
        change ‖velocity θ * z‖ = ‖z‖
        rw [norm_mul, norm_velocity, one_mul] }
  f.toLinearIsometryEquiv rfl

theorem turn_velocity (θ v : Direction) : velocity (θ + v) = turn θ (velocity v) := by
  change velocity (θ + v) = velocity θ * velocity v
  apply Complex.ext
  · exact Real.Angle.cos_add θ v
  · change Real.Angle.sin (θ + v) =
      Real.Angle.cos θ * Real.Angle.sin v + Real.Angle.sin θ * Real.Angle.cos v
    exact (Real.Angle.sin_add θ v).trans (add_comm _ _)

def patch (i : ℕ) : Set X :=
  (G.chart i).e.source ∩ {x | G.scale * r x ≤ infDist ((G.chart i).e x).1 (G.U i)ᶜ}

theorem measurable_patch (i : ℕ) : MeasurableSet (G.patch i) :=
  (G.chart i).source.inter (measurableSet_le (measurable_const.mul G.measurable)
    ((continuous_infDist_pt _).measurable.comp (G.chart i).law.measurable.fst))

theorem contains (i : ℕ) (x : X) (hx : x ∈ G.patch i) (t : ℝ) (ht : |t| < G.scale * r x) :
    ((G.chart i).e x).1 + t • velocity ((G.chart i).e x).2 ∈ G.U i := by
  by_contra hn
  have h := infDist_le_dist_of_mem (x := ((G.chart i).e x).1)
    (show _ ∈ (G.U i)ᶜ from hn)
  rw [dist_self_add_right, norm_smul, norm_velocity, mul_one, Real.norm_eq_abs] at h
  exact (ht.trans_le hx.2).not_ge h

theorem nearby {i j : ℕ} {x : X} {θ : Direction} (C : RigidPatch G.chart G.U i j θ)
    (hx : x ∈ (G.chart i).e.source) (hw : ((G.chart i).e x).1 ∈ C.W) :
    ∀ᶠ y in 𝓝 x, (G.chart j).e y =
      (turn θ ((G.chart i).e y).1 + C.b, θ + ((G.chart i).e y).2) := by
  have ht := (G.continuous i).continuousAt ((G.source i).mem_nhds hx)
  filter_upwards [(G.source i).mem_nhds hx, ht.fst.eventually (C.opened.mem_nhds hw)]
    with y hy hz
  have he := C.formula _ hz ((G.chart i).e y).2
  rw [Prod.mk.eta, (G.chart i).e.left_inv hy] at he
  have hm : (velocity θ * ((G.chart i).e y).1 + C.b, θ + ((G.chart i).e y).2) ∈
      (G.chart j).e.target := by rw [G.target j]; exact ⟨C.right hz, mem_univ _⟩
  exact (congrArg (G.chart j).e he).trans ((G.chart j).e.right_inv hm)

def system : DiskSystem μ a r where
  chart := G.chart
  openSource := G.source
  openTarget i := by rw [G.target i]; exact (G.opened i).prod isOpen_univ
  continuousInv := G.inverse
  velocity := PlaneChart.continuous_velocity.measurable
  unit := norm_velocity
  scale := G.scale
  pos := G.scale_pos
  radius := G.radius
  measurable_radius := G.measurable
  patch := G.patch
  measurable_patch := G.measurable_patch
  cover := G.cover
  source _ := inter_subset_left
  stay i x hx t ht := by
    rw [G.target i]
    exact ⟨G.contains i x hx t ht, mem_univ _⟩
  lip i x y hx hy _ := G.lip i x y hx hy
  change i j x hi hj := by
    obtain ⟨θ, C, hw⟩ := G.transition i j x hi hj
    exact ⟨turn θ, C.b, MeasurableEquiv.addLeft θ, turn_velocity θ, G.nearby C hi hw⟩

def oriented : Oriented G.system where
  pos := G.pos
  finite := G.finite
  U := G.U
  opened := G.opened
  connected := G.connected
  target := G.target
  transition := G.transition

theorem radius_invariant (t : Direction) (x : X) : r (G.oriented.rotation.rotate t x) = r x := by
  obtain ⟨i, hi, _⟩ := G.cover x
  have hs := G.oriented.rotation.rotate_mem i t hi
  have he := G.oriented.rotation.coordinates i hi t
  have hz := G.lip i _ _ hs hi
  have hp : ((G.chart i).e (G.oriented.rotation.rotate t x)).1 = ((G.chart i).e x).1 :=
    by have h := congrArg Prod.fst he; exact h
  rw [hp, sub_self, norm_zero, abs_nonpos_iff, sub_eq_zero] at hz
  exact hz

end DiskGeometry
end Billiards.Cone
