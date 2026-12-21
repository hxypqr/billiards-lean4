import Billiards.Itineraries
import Billiards.LocalAnalysis
import Billiards.PolygonCharts

/-!
# Polygonal weak mixing from the local flow on the double

The atlas determines the angular measure class. The local flow and
single-seam unfolding law give finite collision words, while the tube
estimate and continuity of complete orbits supply the global dynamics.
The analytic inputs are a calculus for the smoothed packets and their
chart identities at zero frequency.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Billiards.Polygon
open Billiards.Velocity Regular

variable {n : ℕ} {a : Fin (n + 1) → ℝ} {β : Fin n → ℝ}
    {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure S} {ν : Measure X} {η : Measure Y}
    {φ : ℝ → S → S} {ψ : ℝ → X → X} {v : S → Direction}

/-- Spectral and dynamical conclusions for a polygonal billiard. -/
structure Criterion (μ : Measure S) (φ : ℝ → S → S) (v : S → Direction)
    (a : Fin (n + 1) → ℝ) (β : Fin n → ℝ) : Prop where
  dynamics : Koopman.Dynamics μ φ
  nonzero : ∀ ω, ω ≠ 0 → ∀ f : Lp ℂ 2 μ, Eigenfunction μ φ ω f → f = 0
  invariant : ∀ f : S → ℂ, MemLp f 2 μ →
    ((∀ t, ∀ᵐ s ∂μ, f (φ t s) = f s) ↔ ∃ b : Direction → ℂ, MemLp b 2 volume ∧
      f =ᵐ[μ] b ∘ v ∧ ∀ i, b ∘ reflect (a i) =ᵐ[volume] b)
  mixing : WeaklyMixing μ φ ↔ ErgodicFlow μ φ
  ergodic : ErgodicFlow μ φ ↔ ∃ i, Irrational (β i / Real.pi)
  obstruction : (∀ i, ¬Irrational (β i / Real.pi)) →
    ∃ q : ℕ, q ≠ 0 ∧ MemLp (harmonic (a 0) q ∘ v) 2 μ ∧
      (∀ t, ∀ᵐ s ∂μ, harmonic (a 0) q (v (φ t s)) = harmonic (a 0) q (v s)) ∧
      ¬ ∃ c, harmonic (a 0) q ∘ v =ᵐ[μ] Function.const S c

theorem Criterion.weakMixing_iff (H : Criterion μ φ v a β) :
    WeaklyMixing μ φ ↔ ∃ i, Irrational (β i / Real.pi) :=
  H.mixing.trans H.ergodic

namespace Charts

variable {P : Folding ν μ ψ φ} {B : Charts P η v a}

/-- The position-angle parametrization of the first sheet pulls back
angular null sets to physical null sets. -/
theorem Atlas.velocity_qmp (D : B.Atlas) : Measure.QuasiMeasurePreserving v μ volume :=
  Measure.quasiMeasurePreserving_snd.comp D.first.qmp

/-- In the reverse direction, a single unfolded half-chart sees the
whole angular law. Its spatial measure only needs to be nonzero. -/
theorem angular_full [NeZero η] (B : Charts P η v a) (hv : Measurable v) :
    (volume : Measure Direction) ≪ μ.map v := by
  have hp : MeasurePreserving v μ (μ.map v) := ⟨hv, rfl⟩
  have hh : Measure.QuasiMeasurePreserving Prod.snd (η.prod volume) (μ.map v) :=
    ((hp.comp P.preserve).quasiMeasurePreserving.comp
      (B.left_qmp 0)).congr measurable_snd (B.left_angle 0)
  have hm := hh.absolutelyContinuous
  rw [Measure.map_snd_prod] at hm
  exact (Measure.absolutelyContinuous_smul (NeZero.ne (η Set.univ))).trans hm

end Charts

/-- Normalized angular Haar measure, with circumference 2π. -/
def angleProbability : Measure Direction :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume : Measure Direction)

instance angleProbability_probability : IsProbabilityMeasure angleProbability where
  measure_univ := by
    rw [angleProbability, Measure.smul_apply, smul_eq_mul, AddCircle.measure_univ]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr circlePeriod.out).ne'
      ENNReal.ofReal_ne_top

instance angleProbability_haar : Measure.IsAddHaarMeasure angleProbability :=
  Measure.IsAddHaarMeasure.smul (volume : Measure Direction)
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr circlePeriod.out).ne')

/-- For any probability distribution on positions the velocity projection
has precisely normalized angular Haar law. -/
theorem velocity_law [IsProbabilityMeasure μ] :
    MeasurePreserving Prod.snd (μ.prod angleProbability) angleProbability :=
  measurePreserving_snd

theorem velocity_class [IsProbabilityMeasure μ] :
    Measure.QuasiMeasurePreserving Prod.snd (μ.prod angleProbability) volume ∧
      (volume : Measure Direction) ≪ (μ.prod angleProbability).map Prod.snd := by
  refine ⟨⟨measurable_snd, ?_⟩, ?_⟩
  · rw [(velocity_law (μ := μ)).map_eq]
    exact Measure.smul_absolutelyContinuous
  · rw [(velocity_law (μ := μ)).map_eq]
    exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)

/-- Physical phase space of a plane table, omitting its boundary. -/
abbrev Phase (Ω : Set ℂ) := ↥(interior Ω) × Direction

/-- Normalized planar area times normalized angular Haar measure. -/
def phaseProbability (Ω : Set ℂ) : Measure (Phase Ω) :=
  (Polytope.positionProbability Ω).prod angleProbability

theorem phase_probability {Ω : Set ℂ} (hne : (interior Ω).Nonempty)
    (hb : Bornology.IsBounded Ω) : IsProbabilityMeasure (phaseProbability Ω) := by
  letI := Polytope.positionProbability_probability hne hb
  unfold phaseProbability
  infer_instance

variable [TopologicalSpace X] [BorelSpace X] [NormalSpace X] [IsFiniteMeasure ν]
    [ν.WeaklyRegular] [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)] [NeZero η]
    {test : ℕ → AngleL2} {r : X → ℝ} {C L : ℝ} {M : Set X}
    (F : LocalFlow ν ψ r) (hc : QuadraticTubes ν r C) (hL : 0 ≤ L)
    (ho : ∀ᵐ x ∂ν, x ∈ F.complete → Continuous fun t => ψ t x)
    (hcalc : ∀ ω, Calculus ((F.dynamics_of_complete hc ho).flow ω)
      (Cutoff.projection ν F.radius L) ω)

namespace Charts

variable [IsProbabilityMeasure μ] {P : Folding ν μ ψ φ} {B : Charts P η v a}

/-- Assemble the spectrum, the invariant functions and the rational
obstruction. The measure-class assumptions will be discharged either
from the chart parametrizations or directly from the product measure. -/
theorem criterion_of_velocity_class (D : B.Atlas)
    (hm : ∀ t, Measurable (φ t)) (hM : ν M = 0)
    (hU : Itineraries.Unfolding F M (v ∘ P.fold) (fun u i => reflect (a i) u))
    (hd : DenseRange test) (ht : D.PacketTests (F.analysis hc hL ho hcalc 0) test)
    (hv : Measure.QuasiMeasurePreserving v μ volume)
    (hfull : (volume : Measure Direction) ≪ μ.map v)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = Real.pi - β i) :
    Criterion μ φ v a β := by
  let A := F.analysis hc hL ho hcalc
  have hw := Itineraries.polygon_table_words B hc hM hU
  obtain ⟨hmix, herg, _⟩ := weakMixing_of_packet_tests D A hm hd ht hv hfull hw hturn
  have hlocal := local_of_packet_tests D hd ht
  refine ⟨B.dynamics (A 0).dynamics hm, P.no_eigenfunctions A,
    fun _ hf => B.invariant_iff (A 0) hlocal hv hw hm hf, hmix, herg, ?_⟩
  intro hrat
  obtain ⟨q, hq, hi, hn⟩ := rational_obstruction hv.measurable hfull hw hturn hrat
  exact ⟨q, hq, harmonic_pull_memLp hv.measurable _ _, hi, hn⟩

/-- The local-flow criterion on an arbitrary measured realization of
the physical table. No velocity distribution or global itinerary
hypothesis is required. -/
theorem criterion_of_local_flow (D : B.Atlas)
    (hm : ∀ t, Measurable (φ t)) (hM : ν M = 0)
    (hU : Itineraries.Unfolding F M (v ∘ P.fold) (fun u i => reflect (a i) u))
    (hd : DenseRange test) (ht : D.PacketTests (F.analysis hc hL ho hcalc 0) test)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = Real.pi - β i) :
    Criterion μ φ v a β :=
  criterion_of_velocity_class F hc hL ho hcalc D hm hM hU hd ht D.velocity_qmp
    (angular_full B D.velocity_qmp.measurable) hturn

/-- Weak Cartesian derivative formulas on the sheet and across each
side suffice for all the packet test identities. -/
theorem criterion_of_cartesian (D : B.Atlas)
    (hm : ∀ t, Measurable (φ t)) (hM : ν M = 0)
    (hU : Itineraries.Unfolding F M (v ∘ P.fold) (fun u i => reflect (a i) u))
    (hd : DenseRange test) (hs : D.sheet.CartesianModes (F.analysis hc hL ho hcalc 0) test)
    (he : ∀ i, (D.side i).CartesianModes (F.analysis hc hL ho hcalc 0) test)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = Real.pi - β i) :
    Criterion μ φ v a β :=
  criterion_of_local_flow F hc hL ho hcalc D hm hM hU hd
    ⟨D.sheet.packetTests_of_cartesian hs, fun i => (D.side i).packetTests_of_cartesian (he i)⟩ hturn

end Charts

/-- The polygon criterion for the normalized position-angle product on a
bounded planar table with nonempty interior. Both angular absolute
continuity statements follow directly from the exact velocity law. -/
theorem phase_criterion {Ω : Set ℂ} (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    {Φ : ℝ → Phase Ω → Phase Ω} {P : Folding ν (phaseProbability Ω) ψ Φ}
    {B : Charts P η Prod.snd a} (D : B.Atlas)
    (hm : ∀ t, Measurable (Φ t)) (hM : ν M = 0)
    (hU : Itineraries.Unfolding F M (Prod.snd ∘ P.fold) (fun u i => reflect (a i) u))
    (hd : DenseRange test) (ht : D.PacketTests (F.analysis hc hL ho hcalc 0) test)
    (hturn : ∀ i : Fin n, a i.succ - a i.castSucc = Real.pi - β i) :
    Criterion (phaseProbability Ω) Φ Prod.snd a β := by
  letI := Polytope.positionProbability_probability hne hb
  letI := phase_probability hne hb
  obtain ⟨hv, hfull⟩ := velocity_class (μ := Polytope.positionProbability Ω)
  exact Charts.criterion_of_velocity_class F hc hL ho hcalc D hm hM hU hd ht hv hfull hturn

end Billiards.Polygon
