import Billiards.Regular
import Billiards.PolygonFlow

/-!
# Analysis on the double from a local flow

Quadratic control of the singular tubes gives one conull set on which
the orbit laws and radius estimates hold at every time. Only continuity
on these trajectories is needed to obtain strong continuity on L².
-/

noncomputable section
open MeasureTheory Filter Topology

namespace Billiards.Regular

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : ℝ → X → X} {r : X → ℝ} {C L : ℝ}

/-- Rescaling the tube radius by a positive constant costs its square. -/
theorem QuadraticTubes.rescale (hc : QuadraticTubes μ r C) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), μ {x | r x ≤ a * ε} ≤ ENNReal.ofReal (C * a ^ 2 * ε ^ 2) := by
  have ht : Tendsto (fun ε => a * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Continuous (fun ε : ℝ => a * ε) := by fun_prop
      simpa only [mul_zero] using (h.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos ha hε
  filter_upwards [ht.eventually hc.2] with ε hε
  simpa only [mul_pow, mul_assoc] using hε

namespace LocalFlow

variable (F : LocalFlow μ φ r)

include F in
/-- The local Lipschitz bound extends simultaneously to all pairs of times. -/
theorem lipschitz_ae (hc : QuadraticTubes μ r C) :
    ∀ᵐ x ∂μ, ∀ t u, |r (φ t x) - r (φ u x)| ≤ |t - u| := by
  filter_upwards [F.complete_ae hc] with x hx
  exact fun t u => F.lip t u (hx t) (hx u)

variable [TopologicalSpace X] [BorelSpace X] [IsFiniteMeasure μ] [NormalSpace X]
    [μ.WeaklyRegular]

/-- No continuity is needed on trajectories that reach a singularity. -/
theorem dynamics_of_complete (hc : QuadraticTubes μ r C)
    (ho : ∀ᵐ x ∂μ, x ∈ F.complete → Continuous fun t => φ t x) :
    Koopman.Dynamics μ φ := by
  refine ⟨F.preserve hc, Eventually.of_forall F.zero, ?_, Koopman.strong_of_orbits _ ?_⟩
  · intro s t
    filter_upwards [F.complete_ae hc] with x hx
    exact F.add s t (hx _) (hx _)
  · filter_upwards [F.complete_ae hc, ho] with x hx h
    exact h hx

/-- Assemble all frequencies using the same radius, cutoff and tube constant. -/
def analysis (hc : QuadraticTubes μ r C) (hL : 0 ≤ L)
    (ho : ∀ᵐ x ∂μ, x ∈ F.complete → Continuous fun t => φ t x)
    (hcalc : ∀ ω, Calculus ((F.dynamics_of_complete hc ho).flow ω)
      (Cutoff.projection μ F.radius L) ω) (ω : ℝ) : Polygon.DoubleAnalysis μ φ ω where
  dynamics := F.dynamics_of_complete hc ho
  radius := r
  measurable := F.radius
  lipschitz := F.lipschitz_ae hc
  L := L
  C := C * (L + 1) ^ 2
  nonneg := mul_nonneg hc.1 (sq_nonneg _)
  tube := hc.rescale (add_pos_of_nonneg_of_pos hL zero_lt_one)
  calculus := hcalc ω

/-- Specialization to the original local continuity hypothesis of `LocalFlow.dynamics`. -/
def analysisOfContinuousOn (hc : QuadraticTubes μ r C) (hL : 0 ≤ L)
    (ho : ∀ x, ContinuousOn (fun t => φ t x) {t | x ∈ F.dom t})
    (hcalc : ∀ ω, Calculus ((F.dynamics hc ho).flow ω) (Cutoff.projection μ F.radius L) ω) :
    ∀ ω, Polygon.DoubleAnalysis μ φ ω :=
  F.analysis hc hL (Eventually.of_forall fun x hx =>
    continuousOn_univ.mp ((ho x).mono fun t _ => hx t)) hcalc

end LocalFlow
end Billiards.Regular
