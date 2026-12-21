import Billiards.Cutoff
import Billiards.Spectral

/-!
# Rigidity of Koopman eigenfunctions under the local chart hypotheses

The spatial calculus is specified on the doubled phase space (or the frame
lift). This theorem uses a time-by-time almost everywhere eigenfunction law.
It does not require a single exceptional set for all real times.
-/
open Filter Topology MeasureTheory

namespace Billiards

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {φ : ℝ → X → X} {r : X → ℝ} {L C ω : ℝ}
  {A : Averages.Flow (Lp ℂ 2 μ)}

/-- A time eigenfunction for the untwisted flow. -/
def Eigenfunction (μ : Measure X) (φ : ℝ → X → X) (ω : ℝ) (f : Lp ℂ 2 μ) : Prop :=
  ∀ t : ℝ, ∀ᵐ x ∂μ, f (φ t x) = Complex.exp (Complex.I * ω * t) * f x

theorem Eigenfunction.fixed {f : Lp ℂ 2 μ} (hf : Eigenfunction μ φ ω f)
    (hp : ∀ t, MeasurePreserving (φ t) μ μ) (ha : Cutoff.Twisted A φ ω) :
    ∀ t, A.op t f = f := by
  intro t
  have he : ∀ᵐ y ∂Measure.map (φ t) μ, A.op t f y = f y := by
    apply (ae_map_iff (hp t).measurable.aemeasurable
      (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
        (Lp.stronglyMeasurable _).measurable)).mpr
    filter_upwards [hf t, ha t f] with x h₁ h₂
    exact h₂.trans h₁.symm
  rw [(hp t).map_eq] at he
  exact Lp.ext he

/-- A common implication of the two papers, before the geometric descent.
The tube estimate and local regularization identities are explicit inputs. -/
theorem eigenfunction_rigidity [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]
    (hp : ∀ t, MeasurePreserving (φ t) μ μ) (hr : Measurable r)
    (ha : Cutoff.Twisted A φ ω)
    (hlip : ∀ᵐ x ∂μ, ∀ t u : ℝ, |r (φ t x) - r (φ u x)| ≤ |t - u|)
    (hC : 0 ≤ C)
    (htube : ∀ᶠ ε in 𝓝[>] (0 : ℝ), μ {x | r x ≤ (L + 1) * ε} ≤ ENNReal.ofReal (C * ε ^ 2))
    (D : Calculus A (Cutoff.projection μ hr L) ω)
    {f : Lp ℂ 2 μ} (hf : Eigenfunction μ φ ω f) :
    D.Flat f ∧ (ω ≠ 0 → f = 0) := by
  exact D.spectral (hf.fixed hp ha)
    ((Grid.scaled_modulus_toReal_tendsto f C).mono_left nhdsWithin_le_nhds)
    (Cutoff.cutoffs A hp hr ha hlip hC htube f)

end Billiards
