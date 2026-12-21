import Billiards.ConeCore
import Billiards.PolytopeCore
import Billiards.Twist

/-!
# The three conditional criteria with a single untwisted regularization

There is no separate input for nonzero time frequencies. The operator
family and the chart core are supplied once for the ordinary flow.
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
theorem main (B : Atlas ι T) (F : LocalFlow ν φ r)
    (hc : QuadraticTubes ν r C) (hL : 0 ≤ L)
    (ho : ∀ᵐ x ∂ν, x ∈ F.complete → Continuous fun t => φ t x)
    (M : Smoothing ((F.dynamics_of_complete hc ho).flow 0)
      (Cutoff.projection ν F.radius L) 0 R)
    (hk : ∀ i, (B.chart i).ClassicalCore M.core) :
    (∀ ω, ω ≠ 0 → ∀ f : Lp ℂ 2 ν, Eigenfunction ν φ ω f → f = 0) ∧
    (∃ e : angular H ≃ₗᵢ[ℂ] invariant (F.dynamics_of_complete hc ho),
      ∀ a, ⇑(e a).val =ᵐ[ν] a.val ∘ T.dir) ∧
    (WeaklyMixing ν φ ↔ ErgodicFlow ν φ) ∧
    (ErgodicFlow ν φ ↔ Dense (H : Set Direction)) ∧
    (WeaklyMixing ν φ ↔ Infinite H) :=
  criterion_of_smoothing B F hc hL ho M.twist hk

end Billiards.Cone

namespace Billiards.Polygon
open Regular

variable {n : ℕ} {a : Fin (n + 1) → ℝ} {β : Fin n → ℝ}
    {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure S} {ν : Measure X} {η : Measure Y}
    {φ : ℝ → S → S} {ψ : ℝ → X → X} {v : S → Direction}

variable [TopologicalSpace X] [BorelSpace X] [NormalSpace X] [IsFiniteMeasure ν]
    [ν.WeaklyRegular] [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)] [NeZero η]
    {r : X → ℝ} {C L : ℝ} {Z : Set X}
    (F : LocalFlow ν ψ r) (hc : QuadraticTubes ν r C) (hL : 0 ≤ L)
    (ho : ∀ᵐ x ∂ν, x ∈ F.complete → Continuous fun t => ψ t x)
    {T : ℝ} [Fact (0 < T)] {R : Fourier.Action T (Lp ℂ 2 ν)}
    (M : Smoothing ((F.dynamics_of_complete hc ho).flow 0)
      (Cutoff.projection ν F.radius L) 0 R)

include hL in
/-- On a core with differentiable spatial representatives, even the weak
test identities and choice of a dense family of angular tests are automatic. -/
theorem main {Ω : Set ℂ} (hne : (interior Ω).Nonempty)
    (hb : Bornology.IsBounded Ω) {Φ : ℝ → Phase Ω → Phase Ω}
    {P : Folding ν (phaseProbability Ω) ψ Φ} {B : Charts P η Prod.snd a} (D : B.Atlas)
    (hm : ∀ t, Measurable (Φ t)) (hZ : ν Z = 0)
    (hU : Itineraries.Unfolding F Z (Prod.snd ∘ P.fold) (fun u i => reflect (a i) u))
    (hs : D.sheet.ClassicalCore M.core)
    (he : ∀ i, (D.side i).ClassicalCore M.core)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = Real.pi - β i) :
    Criterion (phaseProbability Ω) Φ Prod.snd a β :=
  phase_criterion_of_classical_core F hc hL ho M.twist hne hb D hm hZ hU hs he hturn

end Billiards.Polygon

open scoped RealInnerProductSpace
open Metric Set
open Billiards.Reflection Billiards.Polygon

namespace Billiards.Polytope

variable {E ι X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ι → E} {c : ι → ℝ} {Ω : Set E}
    [MeasurableSpace X] {ν : Measure X} {ψ : ℝ → X → X} {Φ : ℝ → Z Ω → Z Ω}
variable [Finite ι] {r : X → ℝ} {L T : ℝ} [Fact (0 < T)]
    [TopologicalSpace X] [BorelSpace X] [NormalSpace X] [ν.WeaklyRegular]
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]

/-- Untwisted smoothing data and integration by parts on the
smooth core at frequency zero suffice for the spectral criterion. -/
theorem main (hdim : 1 < Module.rank ℝ E) (hn : ∀ j, ‖n j‖ = 1)
    (hΩ : Ω = {x : E | ∀ j, ⟪n j, x⟫ ≤ c j})
    (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (P : Folding ν (phaseProbability Ω) ψ Φ) (F : Regular.LocalFlow ν ψ r)
    (hm : ∀ t, Measurable (Φ t))
    (hdist : ∀ᵐ x ∂ν, infDist (P.fold x).1.val (skeleton Ω n c) ≤ r x)
    {seam : Set X} (hA : ν seam = 0)
    (hu : Itineraries.Unfolding F seam (fun x => (P.fold x).2.val)
      (fun u i => mirror (n i) u))
    (ho : ∀ᵐ x ∂ν, x ∈ F.complete → Continuous fun t => ψ t x) (hL : 0 ≤ L)
    {R : Fourier.Action T (Lp ℂ 2 ν)}
    (M : ∀ (D : Koopman.Dynamics ν ψ),
      Smoothing (D.flow 0) (Cutoff.projection ν F.radius L) 0 R)
    (atlas : ∀ D, CoreAtlas n Ω P (M D).core) :
    Criterion n Ω Φ :=
  criterion_of_smoothing hdim hn hΩ hne hb P F hm hdist hA hu ho hL
    (fun D => (M D).twist) atlas

end Billiards.Polytope
