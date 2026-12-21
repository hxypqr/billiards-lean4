import Billiards.Survival
import Billiards.Development

/-!
# The maximal flight from one-step developments

The injectivity used in the volume argument follows from the uniqueness
of the continued arcs. A continuous local symmetry of the step rule acts
on the maximal flow, including the extension by the identity after exit.
-/

noncomputable section
open MeasureTheory Set Filter Topology

namespace Billiards.Regular.Launch

variable {X : Type*} [TopologicalSpace X] [T2Space X] {r : X → ℝ}
    (L : Launch X r)

theorem short_injective (t : ℝ) : InjOn (L.step t) {x | |t| < L.scale * r x} := by
  intro x hx y hy he
  have hx' := (L.short hx).reverse
  have hy' := (L.short hy).reverse
  rw [he] at hx'
  exact hx'.unique hy'

theorem control_of_development [MeasurableSpace X] [HereditarilyLindelofSpace X]
    {Y : Type*} [MeasurableSpace Y] {μ : Measure X} {ρ : Measure Y}
    (hr : Measurable r) (hm : ∀ t, Measurable (L.step t))
    (hd : ∀ t x, |t| < L.scale * r x →
      ∃ P : Development.Branch μ ρ (L.step t), x ∈ interior P.domain) :
    L.Control μ := by
  intro t A hA
  have hu : MeasurableSet {x | |t| < L.scale * r x} :=
    measurableSet_lt measurable_const (measurable_const.mul hr)
  exact ⟨hu.inter (hm t hA),
    Development.control_of_local hu (hm t) (L.short_injective t) (hd t) A hA⟩

/-- It suffices that the symmetry commutes with the flow for infinitesimal steps. -/
structure Symmetry where
  map : X → X
  involutive : Function.Involutive map
  continuous : Continuous map
  commute : ∀ x, ∀ᶠ s in 𝓝 (0 : ℝ), map (L.step s x) = L.step s (map x)

namespace Symmetry
variable {L} (S : L.Symmetry)

omit [T2Space X] in
theorem maps_arc {I : Set ℝ} {p : ℝ → X} (h : Arc L.step I p) :
    Arc L.step I (S.map ∘ p) := by
  refine ⟨h.opened, h.connected, fun t ht => S.continuous.continuousAt.comp (h.cont _ ht), ?_⟩
  intro t ht
  have hu : Tendsto (fun u => u-t) (𝓝 t) (𝓝 0) := by
    simpa using! (continuous_id.sub (continuous_const (y := t))).tendsto t
  filter_upwards [h.local_eq t ht, hu.eventually (S.commute (p t))] with u h₁ h₂
  exact (congrArg S.map h₁).trans h₂

omit [T2Space X] in
theorem maps_path {x y : X} {t : ℝ} (h : Reaches L.step x t y) :
    Reaches L.step (S.map x) t (S.map y) := by
  obtain ⟨_, _, ha, h₀, ht, rfl, rfl⟩ := h
  exact ⟨_, _, S.maps_arc ha, h₀, ht, rfl, rfl⟩

theorem flow (t : ℝ) (x : X) : L.flow t (S.map x) = S.map (L.flow t x) := by
  by_cases h : x ∈ L.dom t
  · exact L.value (S.maps_path (L.travels h))
  have hn : S.map x ∉ L.dom t := by
    intro hx
    have he := S.maps_path (L.travels hx)
    rw [S.involutive x] at he
    exact h ⟨_, he⟩
  rw [Launch.flow, dif_neg hn, Launch.flow, dif_neg h]

end Symmetry
end Billiards.Regular.Launch
