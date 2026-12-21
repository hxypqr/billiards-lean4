import Billiards.Cone
import Billiards.PolygonCore

/-!
# Spectral rigidity from a flat atlas and local smoothing

The angular subspace and the zero eigenspace are identified by an
isometric linear equivalence with an explicit almost-everywhere formula.
-/

noncomputable section
open MeasureTheory Filter
namespace Billiards.Cone
open Polygon Regular Velocity

variable {ι X : Type*} [MeasurableSpace X] {ν : Measure X}
    {φ : ℝ → X → X} {H : AddSubgroup Direction}
    [Countable ι] [Countable H] {T : Transport ν φ H}
    [TopologicalSpace X] [BorelSpace X] [NormalSpace X] [IsProbabilityMeasure ν]
    [ν.WeaklyRegular] [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]
    {r : X → ℝ} {C L : ℝ} {τ : ℝ} [Fact (0 < τ)]
    {R : Fourier.Action τ (Lp ℂ 2 ν)}

/-- The geometric inputs include the atlas, the transport coordinate,
local flow laws, tube control, and regularized operators. The only
derivative tests concern classical functions on the smooth core. -/
theorem criterion_of_smoothing (B : Atlas ι T) (F : LocalFlow ν φ r)
    (hc : QuadraticTubes ν r C) (hL : 0 ≤ L)
    (ho : ∀ᵐ x ∂ν, x ∈ F.complete → Continuous fun t => φ t x)
    (M : ∀ t : ℝ, Smoothing ((F.dynamics_of_complete hc ho).flow t)
      (Cutoff.projection ν F.radius L) t R)
    (hk : ∀ i, (B.chart i).ClassicalCore (M 0).core) :
    (∀ ω, ω ≠ 0 → ∀ f : Lp ℂ 2 ν, Eigenfunction ν φ ω f → f = 0) ∧
    (∃ e : angular H ≃ₗᵢ[ℂ] invariant (F.dynamics_of_complete hc ho),
      ∀ a, ⇑(e a).val =ᵐ[ν] a.val ∘ T.dir) ∧
    (WeaklyMixing ν φ ↔ ErgodicFlow ν φ) ∧
    (ErgodicFlow ν φ ↔ Dense (H : Set Direction)) ∧
    (WeaklyMixing ν φ ↔ Infinite H) := by
  let A := F.analysis hc hL ho (fun t => (M t).koopman)
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let test := TopologicalSpace.denseSeq AngleL2
  have hd : DenseRange test := TopologicalSpace.denseRange_denseSeq _
  have ht (i) : (B.chart i).PacketTests (A 0) test :=
    (B.chart i).packetTests_of_cartesian
      (PlaneChart.cartesianModes_of_smoothing F hc hL ho M (B.chart i)
        ((hk i).coreTests test))
  obtain ⟨hn, hs⟩ := criterion B A hd ht
  exact ⟨hn, ⟨zeroFrequency B A hd ht, zeroFrequency_ae B A hd ht⟩, hs⟩

end Billiards.Cone
