import Billiards.Calculus
import Billiards.Koopman

/-!
# Locality of the twisted Koopman generator

A vector that vanishes in a measurable tube has a generator derivative
vanishing in the same tube. Pair the restricted difference quotient with
a transported test vector and let time tend to zero in L². This argument
does not require any condition on the boundary of the tube.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace Billiards

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ : ℝ → X → X}
    {r : X → ℝ} {hr : Measurable r} {D : Koopman.Dynamics μ φ} {L ε ω : ℝ}

namespace Koopman.Dynamics

/-- At a fixed time the transported tube and the transported input are
disjoint almost everywhere, even after the latter is cut off again. -/
theorem projection_pull_orthogonal (D : Dynamics μ φ) {g : Lp ℂ 2 μ}
    (hg : Cutoff.projection μ hr L ε g = 0) (ω t : ℝ) (v : Lp ℂ 2 μ) :
    ⟪Cutoff.projection μ hr L ε ((D.flow ω).op (-t) g),
      D.pull t (Cutoff.projection μ hr L ε v)⟫_ℂ = 0 := by
  let B := {x | r x ≤ L * ε}
  have he (u : Lp ℂ 2 μ) : ⇑(Cutoff.projection μ hr L ε u) =ᵐ[μ] B.indicator u :=
    Cutoff.projection_ae hr u
  have hz : B.indicator g =ᵐ[μ] 0 := by
    have h := he g
    rw [hg] at h
    exact h.symm.trans (Lp.coeFn_zero ℂ 2 μ)
  rw [D.flow_apply, neg_neg, L2.inner_def]
  apply integral_eq_zero_of_ae
  have hp := (D.preserve t).quasiMeasurePreserving
  filter_upwards [he (phase ω (-t) • D.pull t g),
    Lp.coeFn_smul (phase ω (-t)) (D.pull t g), D.pull_ae t g,
    D.pull_ae t (Cutoff.projection μ hr L ε v), hp.ae (he v), hp.ae hz]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₄, Function.comp_apply, h₅]
  by_cases hy : φ t x ∈ B
  · rw [Set.indicator_of_mem hy] at h₆
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, h₂, Pi.smul_apply, h₃, Function.comp_apply, h₆,
        Pi.zero_apply, smul_zero, inner_zero_left]
      rfl
    · rw [Set.indicator_of_notMem hx, inner_zero_left]
      rfl
  · rw [Set.indicator_of_notMem hy, inner_zero_right]
    rfl

/-- Locality holds for every vector in the domain of the generator. -/
theorem support_derivative (D : Dynamics μ φ) {g b : Lp ℂ 2 μ}
    (hg : Cutoff.projection μ hr L ε g = 0)
    (hd : HasDerivAt (fun t => (D.flow ω).op (-t) g) b 0) :
    Cutoff.projection μ hr L ε b = 0 := by
  let P := Cutoff.projection μ hr L ε
  have hs := (P.continuous.tendsto b).comp hd.tendsto_slope
  have hc : Continuous (fun t => D.pull t (P b)) := D.strong (P b)
  have ht : Tendsto (fun t => D.pull t (P b)) (𝓝[≠] (0 : ℝ)) (𝓝 (P b)) := by
    simpa only [D.pull_zero] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine tendsto_nhds_unique_of_eventuallyEq (hs.inner ht) tendsto_const_nhds ?_
  refine Eventually.of_forall fun t => ?_
  simp only [Function.comp_apply, slope_def_module, sub_zero, neg_zero, (D.flow ω).zero,
    P, map_smul, map_sub, hg, inner_smul_left_eq_smul,
    D.projection_pull_orthogonal hg, smul_zero]

end Koopman.Dynamics

/-- The derivative of a supported packet obeys the same support constraint. -/
theorem Packet.support_derivative (p : Packet (D.flow ω) (Cutoff.projection μ hr L)) :
    Cutoff.projection μ hr L p.r p.b = 0 :=
  D.support_derivative p.supp p.deriv

end Billiards
