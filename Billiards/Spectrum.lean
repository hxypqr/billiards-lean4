import Billiards.Factor
import Billiards.Mixing

/-!
# Point spectrum and the polygonal weak mixing criterion

The inputs are specified on the double. Strong continuity on the physical
space descends through the folding, as does separability of the L² space.
Weak mixing means ergodicity of the synchronous product flow.
-/

noncomputable section
open Real MeasureTheory Filter Function
namespace Billiards.Polygon
open Billiards.Velocity

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure S} {ν : Measure X} {η : Measure Y}
    {φ : ℝ → S → S} {ψ : ℝ → X → X}
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]
    (P : Folding ν μ ψ φ) (A : ∀ ω : ℝ, DoubleAnalysis ν ψ ω)

include P in
theorem Folding.separable : TopologicalSpace.SeparableSpace (Lp ℂ 2 μ) := by
  let L : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 ν := Lp.compMeasurePreservingₗᵢ ℂ P.fold P.preserve
  exact L.isometry.isEmbedding.separableSpace

include P A

/-- All nonzero time eigenspaces vanish, without ergodicity. -/
theorem Folding.no_eigenfunctions (ω : ℝ) (hω : ω ≠ 0)
    (f : Lp ℂ 2 μ) (hf : Eigenfunction μ φ ω f) : f = 0 :=
  ((A ω).pull_rigidity P hf).2 hω

theorem Folding.mixing_iff [IsProbabilityMeasure μ] (D : Koopman.Dynamics μ φ) :
    WeaklyMixing μ φ ↔ ErgodicFlow μ φ := by
  letI := P.separable
  exact D.weaklyMixing_iff_ergodic (P.no_eigenfunctions A)

omit P A
variable {n : ℕ} {a : Fin (n + 1) → ℝ} {β : Fin n → ℝ}
    {v : S → Direction} {P : Folding ν μ ψ φ} [NeZero η]
    [IsProbabilityMeasure μ]

/-- Conditional polygon criterion with both implications, including the
rational obstruction. No spectral characterization of weak mixing is assumed. -/
theorem weakMixing_criterion (B : Charts P η v a) (A : ∀ ω : ℝ, DoubleAnalysis ν ψ ω)
    (hm : ∀ t, Measurable (φ t))
    (hlocal : ∀ F, (A 0).calculus.Flat F → B.LocallyAngular F)
    (hv : Measure.QuasiMeasurePreserving v μ volume)
    (hfull : (volume : Measure Direction) ≪ μ.map v)
    (hw : FiniteWords μ φ v a)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = π - β i) :
    (WeaklyMixing μ φ ↔ ErgodicFlow μ φ) ∧
    (ErgodicFlow μ φ ↔ ∃ i, Irrational (β i / π)) ∧
    (WeaklyMixing μ φ ↔ ∃ i, Irrational (β i / π)) := by
  have hmixed := P.mixing_iff A (B.dynamics (A 0).dynamics hm)
  have herg := B.ergodicFlow_iff_irrational (A 0) hlocal hv hfull hw hturn
  exact ⟨hmixed, herg, hmixed.trans herg⟩

end Billiards.Polygon
