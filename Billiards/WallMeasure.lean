import Billiards.FrameSpace
import Billiards.FrameSection
import Billiards.RegularFaces
import Billiards.FacetFlight

/-!
# The measured double of a polytope

For an irredundant presentation use the relative interiors of its facets
as seams. Give each interior sheet half the normalized frame law. Reading
only the first column gives the physical Liouville probability. A measurable
completion of a velocity chooses an actual lifted initial condition.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace Billiards.Polytope
open Regular

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [Nonempty ι] {Ω : Set E} {n : ι → E} {c : ι → ℝ}

namespace Wall

def ofPresentation (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i}) (hn : ∀ i, ‖n i‖ = 1)
    (hne : (interior Ω).Nonempty)
    (hir : ∀ i, Ω ⊂ {y | ∀ j, j ≠ i → ⟪n j, y⟫ ≤ c j}) : Wall Ω n where
  face := regularFace Ω n c
  nonempty i := regularFace_nonempty hΩ hn hne (hir i)
  outside i := regularFace_outside hΩ hn i
  separate _ _ hij := regularFace_separate hij

variable (W : Wall Ω n) (h : (interior Ω).Nonempty) (f : Frame E)

def measure : Measure W.State :=
  (2 : ℝ≥0∞)⁻¹ • ((Frame.frameProbability Ω f).map W.first +
    (Frame.frameProbability Ω f).map W.second)

theorem preserve : MeasurePreserving (W.read h f) (W.measure f) (phaseProbability Ω) := by
  have hm := W.read_measurable h f
  refine ⟨hm, ?_⟩
  have hl : W.read h f ∘ W.first = Frame.project := funext (W.read_first h f)
  have hr : W.read h f ∘ W.second = Frame.project := funext (W.read_second h f)
  rw [measure, Measure.map_smul, Measure.map_add _ _ hm, Measure.map_map hm W.first_measurable,
    Measure.map_map hm W.second_measurable, hl, hr, (Frame.project_phase Ω f).map_eq,
    smul_add, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]

include h in
theorem probability (hb : Bornology.IsBounded Ω) : IsProbabilityMeasure (W.measure f) := by
  letI : Nontrivial E := ⟨Frame.v f, 0, fun h₀ => by
    have hn := Frame.norm_v f
    simp [h₀] at hn⟩
  letI := positionProbability_probability h hb
  letI : IsProbabilityMeasure (phaseProbability Ω) := by unfold phaseProbability; infer_instance
  constructor
  simpa using (W.preserve h f).measure_preimage MeasurableSet.univ.nullMeasurableSet

omit [Nonempty ι] in
theorem seam_null : W.measure f W.seam = 0 := by
  have hl : W.first ⁻¹' W.seam = ∅ := eq_empty_of_forall_notMem W.first_off
  have hr : W.second ⁻¹' W.seam = ∅ := eq_empty_of_forall_notMem W.second_off
  rw [measure, Measure.smul_apply, Measure.add_apply, Measure.map_apply W.first_measurable
    W.seam_closed.measurableSet, Measure.map_apply W.second_measurable W.seam_closed.measurableSet,
    hl, hr]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem position_read {x : W.State} (hx : x ∉ W.seam) :
    (W.read h f x).1.val = W.position x := by
  obtain ⟨p, rfl | rfl⟩ := W.off_cases hx
  · rw [W.read_first, W.position_first]; rfl
  · rw [W.read_second, W.position_second]; rfl

def choose (p : Z Ω) : W.State := W.first (Frame.completePhase f p)

omit [Nonempty ι] in
theorem measurable_choose : Measurable (W.choose f) :=
  W.first_measurable.comp (Frame.measurable_completePhase f)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem read_choose (p : Z Ω) : W.read h f (W.choose f p) = p := by
  rw [choose, W.read_first]
  exact Frame.project_completePhase f p

omit [Nonempty ι] in
theorem deck_preserving : MeasurePreserving W.deck (W.measure f) (W.measure f) := by
  have hm := W.deck_continuous.measurable
  have hl : W.deck ∘ W.first = W.second := funext W.deck_first
  have hr : W.deck ∘ W.second = W.first := funext W.deck_second
  refine ⟨hm, ?_⟩
  rw [measure, Measure.map_smul, Measure.map_add _ _ hm, Measure.map_map hm W.first_measurable,
    Measure.map_map hm W.second_measurable, hl, hr, add_comm]

def radius (c : ι → ℝ) (x : W.State) : ℝ :=
  Metric.infDist (W.position x) (skeleton Ω n c)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nonempty ι] in
theorem radius_continuous (c : ι → ℝ) : Continuous (W.radius c) :=
  (Metric.continuous_infDist_pt _).comp W.position_continuous

theorem radius_ae (c : ι → ℝ) : ∀ᵐ x ∂W.measure f,
    Metric.infDist (W.read h f x).1.val (skeleton Ω n c) = W.radius c x := by
  have hn : ∀ᵐ x ∂W.measure f, x ∉ W.seam := by simpa [ae_iff] using W.seam_null f
  filter_upwards [hn] with x hx
  rw [W.position_read h f hx]
  rfl

/-- Selecting a transverse column lifts any physical initial condition to
the first sheet. The hypotheses on a relation concern only short steps
and points with the same position and initial velocity. -/
def lift {L : Launch W.State (W.radius c)} {R : W.State → W.State → Prop}
    (H : Launch.Compatible L R)
    (agree : ∀ {x y}, R x y → W.read h f x = W.read h f y)
    (first : ∀ p q, Frame.project p = Frame.project q → R (W.first p) (W.first q))
    (second : ∀ p q, Frame.project p = Frame.project q → R (W.second p) (W.first q)) :
    Launch.Lift L (W.measure f) (phaseProbability Ω) where
  project := W.read h f
  preserve := W.preserve h f
  choose := W.choose f
  measurable := W.measurable_choose f
  same := R
  compatible := H
  agree := agree
  section_ae := by
    have hn : ∀ᵐ x ∂W.measure f, x ∉ W.seam := by simpa [ae_iff] using W.seam_null f
    filter_upwards [hn] with x hx
    obtain ⟨p, rfl | rfl⟩ := W.off_cases hx
    · rw [W.read_first, choose]
      exact first _ _ (Frame.project_completePhase f _).symm
    · rw [W.read_second, choose]
      exact second _ _ (Frame.project_completePhase f _).symm

end Wall
end Billiards.Polytope
