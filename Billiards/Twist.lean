import Billiards.Smoothing
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# One untwisted smoothing construction suffices for all frequencies

Removing the character changes the strong generator by iω times the
input. This is exactly the correction in the reconstructed horizontal
jet, so the core and all operator estimates can be kept fixed.
-/

noncomputable section
open MeasureTheory Filter Topology
namespace Billiards
open Koopman

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {φ : ℝ → X → X}
    {D : Dynamics ν φ} {ω : ℝ} {cut : ℝ → Lp ℂ 2 ν →L[ℝ] Lp ℂ 2 ν}

theorem phase_deriv (ω : ℝ) :
    HasDerivAt (phase ω) (Complex.I * (ω : ℂ)) 0 := by
  have he : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
  simpa [phase] using! (he.const_mul (Complex.I * (ω : ℂ))).cexp

/-- Untwisting keeps the support and shifts the generator. -/
theorem Packet.untwist (p : Packet (D.flow ω) cut) :
    HasDerivAt (fun t => (D.flow 0).op (-t) p.g)
      (p.b + (Complex.I * (ω : ℂ)) • p.g) 0 := by
    have h := (phase_deriv ω).smul p.deriv
    erw [phase_zero, one_smul, neg_zero, (D.flow ω).zero] at h
    refine h.congr_of_eventuallyEq ?_
    refine Eventually.of_forall fun t => ?_
    change phase 0 (-t) • D.pull (- -t) p.g =
      phase ω t • phase ω (-t) • D.pull (- -t) p.g
    rw [smul_smul, ← phase_add, add_neg_cancel, phase_zero]
    simp [phase]

namespace Smoothing
variable {τ : ℝ} [Fact (0 < τ)] {R : Fourier.Action τ (Lp ℂ 2 ν)}
    (M : Smoothing (D.flow 0) cut 0 R)

private theorem jet_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {s : ℝ} [Fact (0 < s)] (U : Fourier.Action s E) (S : E →L[ℂ] E)
    (g b d : E) (a : ℝ) (j : ℤ) :
    (Jets.Input.mk (S g) (S b) d).jet U a j =
    (Jets.Input.mk (S g) (S (b + (Complex.I * (a : ℂ)) • g)) d).jet U 0 j := by
  simp only [Jets.Input.jet, Jets.Input.coefficients, Jets.Input.X,
    Complex.ofReal_zero, mul_zero, zero_smul, add_zero, map_add, map_smul]

private def retwist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {s : ℝ} [Fact (0 < s)] {U : Fourier.Action s E}
    {F G : Averages.Flow E} {K : ℝ → E →L[ℝ] E}
    (N : Smoothing F K 0 U) (a : ℝ)
    (h : ∀ p : Packet G K, HasDerivAt (fun t => F.op (-t) p.g)
      (p.b + (Complex.I * (a : ℂ)) • p.g) 0) :
    Smoothing G K a U where
  S := N.S
  D := N.D
  C := N.C
  pos := N.pos
  contraction := N.contraction
  gradient := N.gradient
  tests := N.tests
  dense := N.dense
  smooth := N.smooth
  regular := N.regular
  angular := N.angular
  supported := N.supported
  symmetry := N.symmetry
  interior p := N.interior ⟨p.r, p.pos, p.g, _, p.supp, h p⟩
  core := N.core
  relations := N.relations
  membership p j := by
    rw [jet_aux]
    exact N.membership ⟨p.r, p.pos, p.g, _, p.supp, h p⟩ j

/-- Use the same operators, constants and core for every frequency. -/
def twist (ω : ℝ) : Smoothing (D.flow ω) cut ω R :=
  retwist M ω fun p => p.untwist

end Smoothing
end Billiards
