import Billiards.Development
import Billiards.PolygonTable

/-!
# From Euclidean development to the planar chart measure

The geometric chart uses normalized angular probability while the plane
chart uses angular length. Inverting the chart and restoring the angular
circumference gives an exact identity on its source.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal
open Billiards.Polygon

namespace Billiards.Development.Chart

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A chart transports the restricted coordinate law back to its source.
No assumptions on the inverse outside the chart target enter the identity. -/
theorem inverse_preserving {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y} (C : Chart μ ρ) :
    MeasurePreserving C.e.symm (ρ.restrict C.e.target) (μ.restrict C.e.source) := by
  have he : C.e.symm ∘ C.e =ᵐ[μ.restrict C.e.source] id :=
    (ae_restrict_mem C.source).mono fun _ hx => C.e.left_inv hx
  refine ⟨C.inverse, ?_⟩
  rw [← C.law.map_eq, Measure.map_map C.inverse C.law.measurable,
    Measure.map_congr he, Measure.map_id]

variable {a : ℝ≥0∞} (C : Chart μ (a • (volume : Measure ℂ).prod angleProbability))
    {U : Set ℂ}

/-- Restoring angular length contributes the circumference, and undoing
the common chart normalization contributes the reciprocal of `a`. -/
theorem plane_measure (ha : 0 < a) (hf : a ≠ ⊤)
    (ht : C.e.target = U ×ˢ Set.univ) :
    ((volume.restrict U).prod volume).map C.e.symm =
      (ENNReal.ofReal (2 * Real.pi) * a⁻¹) • μ.restrict C.e.source := by
  have he := (C.inverse_preserving.smul_measure
    (ENNReal.ofReal (2 * Real.pi) * a⁻¹)).map_eq
  have hs : (ENNReal.ofReal (2 * Real.pi) * a⁻¹) •
      (a • (volume : Measure ℂ).prod angleProbability).restrict (U ×ˢ univ) =
      (volume.restrict U).prod (volume : Measure Direction) := by
    rw [Measure.restrict_smul, ← Measure.prod_restrict, Measure.restrict_univ,
      angleProbability, Measure.prod_smul_right, ← mul_smul, mul_assoc,
      ENNReal.inv_mul_cancel ha.ne' hf, mul_one, ← mul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr circlePeriod.out).ne'
        ENNReal.ofReal_ne_top, one_smul]
  rw [ht, hs] at he
  exact he

/-- The planar analytic chart associated to a full angular fiber over
an open connected planar patch. -/
def plane (ha : 0 < a) (hf : a ≠ ⊤) (hu : IsOpen U) (hc : IsConnected U)
    (ht : C.e.target = U ×ˢ Set.univ) : PlaneChart μ where
  U := U
  isOpen := hu
  connected := hc
  place := C.e.symm
  measurable := C.inverse
  c := ENNReal.ofReal (2 * Real.pi) * a⁻¹
  pos := ENNReal.mul_pos_iff.mpr
    ⟨ENNReal.ofReal_pos.mpr circlePeriod.out, ENNReal.inv_pos.mpr hf⟩
  finite := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr ha.ne')
  bound := by
    rw [C.plane_measure ha hf ht]
    intro B
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self B) bot_le

/-- Exact local law for pullback and covering arguments. -/
theorem plane_law (ha : 0 < a) (hf : a ≠ ⊤) (hu : IsOpen U) (hc : IsConnected U)
    (ht : C.e.target = U ×ˢ Set.univ) :
    (C.plane ha hf hu hc ht).phase.map (C.plane ha hf hu hc ht).place =
      (C.plane ha hf hu hc ht).c • μ.restrict C.e.source :=
  C.plane_measure ha hf ht

/-- The planar law gives full mass to the target of the development chart. -/
theorem plane_target (ha : 0 < a) (hf : a ≠ ⊤) (hu : IsOpen U) (hc : IsConnected U)
    (ht : C.e.target = U ×ˢ Set.univ) :
    ∀ᵐ p ∂(C.plane ha hf hu hc ht).phase, p ∈ C.e.target := by
  have he : (C.plane ha hf hu hc ht).phase =
      ((volume : Measure ℂ).prod (volume : Measure Direction)).restrict C.e.target := by
    rw [ht, ← Measure.prod_restrict, Measure.restrict_univ]
    rfl
  rw [he]
  exact ae_restrict_mem C.target

theorem plane_coordinates (ha : 0 < a) (hf : a ≠ ⊤) (hu : IsOpen U) (hc : IsConnected U)
    (ht : C.e.target = U ×ˢ Set.univ) :
    ∀ᵐ p ∂(C.plane ha hf hu hc ht).phase,
      (C.plane ha hf hu hc ht).place p ∈ C.e.source ∧
      C.e ((C.plane ha hf hu hc ht).place p) = p :=
  (C.plane_target ha hf hu hc ht).mono fun _ hp => ⟨C.e.map_target hp, C.e.right_inv hp⟩

end Billiards.Development.Chart
