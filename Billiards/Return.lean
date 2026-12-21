import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory Filter Function
namespace Billiards.Return

/-!
# From a first-return cocycle to an eigenfunction of the flow

The return-time corollary in the polygon paper uses only the abstract suspension
properties below once the geometric flight coordinates have been constructed.
The time of the n-th crossing is a sum of roof values. No uniform lower bound
on the roof is assumed.
-/

/-- The time character with angular frequency `ω`. -/
def phase (ω t : ℝ) : ℂ := Complex.exp ((↑(ω * t) : ℂ) * Complex.I)

@[simp] theorem phase_zero (ω : ℝ) : phase ω 0 = 1 := by simp [phase]

theorem phase_add (ω s t : ℝ) : phase ω (s + t) = phase ω s * phase ω t := by
  simp only [phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

@[simp] theorem norm_phase (ω t : ℝ) : ‖phase ω t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_ne_zero (ω t : ℝ) : phase ω t ≠ 0 := Complex.exp_ne_zero _

theorem phase_measurable (ω : ℝ) : Measurable (phase ω) :=
  (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul continuous_id)).mul continuous_const)).measurable

/-- Normalizing the boundary data handles solutions which need not be
square integrable on the collision section. Division by zero gives zero. -/
def unitPart (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

theorem unitPart_measurable : Measurable unitPart :=
  measurable_id.div (Complex.continuous_ofReal.comp continuous_norm).measurable

theorem norm_unitPart_le (z : ℂ) : ‖unitPart z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz, unitPart]
  · rw [unitPart, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]

@[simp] theorem unitPart_eq_zero_iff (z : ℂ) : unitPart z = 0 ↔ z = 0 := by
  simp [unitPart, div_eq_zero_iff]

theorem unitPart_phase (ω t : ℝ) (z : ℂ) : unitPart (phase ω t * z) = phase ω t * unitPart z := by
  rw [unitPart, norm_mul, norm_phase, one_mul, unitPart, mul_div_assoc]

variable {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    {η : Measure X} {μ : Measure S}

/-- Flight coordinates carry the product measure on the open roof strip. -/
def flightMeasure (η : Measure X) (τ : X → ℝ) : Measure (X × ℝ) :=
  (η.prod volume).restrict {z | 0 < z.2 ∧ z.2 < τ z.1}

/-- Fubini gives the length-weighted measure on the collision section. -/
theorem flightMeasure_project (η : Measure X) {τ : X → ℝ} (hτ : Measurable τ) :
    (flightMeasure η τ).map Prod.fst = η.withDensity (fun x => ENNReal.ofReal (τ x)) := by
  have hm : MeasurableSet {z : X × ℝ | 0 < z.2 ∧ z.2 < τ z.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hτ.comp measurable_fst))
  ext A hA
  rw [flightMeasure, Measure.map_apply measurable_fst hA,
    Measure.restrict_apply (measurable_fst hA), Measure.prod_apply ((measurable_fst hA).inter hm),
    withDensity_apply _ hA, ← lintegral_indicator hA]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ A
  · have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' A ∩ {z : X × ℝ | 0 < z.2 ∧ z.2 < τ z.1}) =
        Set.Ioo 0 (τ x) := by
      ext t
      simp [hx]
    rw [he, Real.volume_Ioo, sub_zero, Set.indicator_of_mem hx]
  · have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' A ∩ {z : X × ℝ | 0 < z.2 ∧ z.2 < τ z.1}) = ∅ := by
      ext t
      simp [hx]
    rw [he, measure_empty, Set.indicator_of_notMem hx]

theorem flightMeasure_base_qmp (η : Measure X) {τ : X → ℝ} (hτ : Measurable τ) :
    Measure.QuasiMeasurePreserving Prod.fst (flightMeasure η τ) η := by
  refine ⟨measurable_fst, ?_⟩
  rw [flightMeasure_project η hτ]
  exact withDensity_absolutelyContinuous _ _

theorem flightMeasure_base_ac {τ : X → ℝ} (hτ : Measurable τ) (hpos : ∀ᵐ x ∂η, 0 < τ x) :
    η ≪ (flightMeasure η τ).map Prod.fst := by
  rw [flightMeasure_project η hτ]
  apply withDensity_absolutelyContinuous' hτ.ennreal_ofReal.aemeasurable
  exact hpos.mono fun _ hx => (ENNReal.ofReal_pos.mpr hx).ne'

/-- A bounded billiard table supplies an upper bound on the roof even
when arbitrarily short flights occur. -/
theorem flightMeasure_finite [IsFiniteMeasure η] {τ : X → ℝ} (hτ : Measurable τ)
    {L : ℝ} (hb : ∀ᵐ x ∂η, τ x ≤ L) : IsFiniteMeasure (flightMeasure η τ) := by
  rw [← Measure.isFiniteMeasure_map_iff (measurable_fst.aemeasurable
    (μ := flightMeasure η τ)), flightMeasure_project η hτ]
  apply isFiniteMeasure_withDensity
  have hle : (∫⁻ x, ENNReal.ofReal (τ x) ∂η) ≤ ∫⁻ _ : X, ENNReal.ofReal L ∂η :=
    lintegral_mono_ae (hb.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
  rw [lintegral_const] at hle
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top η Set.univ)) hle

/-- The roof sum over a finite number of collisions. -/
def flightTime (T : X → X) (τ : X → ℝ) (n : ℕ) (x : X) : ℝ :=
  ∑ k ∈ Finset.range n, τ (T^[k] x)

/-- The iterated cocycle holds simultaneously at all finite crossing numbers,
allowing the number of collisions to depend on the orbit point. -/
theorem cocycle_iterates {T : X → X} {τ : X → ℝ} {f : X → ℂ} {ω : ℝ}
    (hT : Measure.QuasiMeasurePreserving T η η)
    (hc : ∀ᵐ x ∂η, f (T x) = phase ω (τ x) * f x) :
    ∀ᵐ x ∂η, ∀ n : ℕ, f (T^[n] x) = phase ω (flightTime T τ n x) * f x := by
  rw [ae_all_iff]
  intro n
  induction n with
  | zero => simp [flightTime]
  | succ n ih =>
    filter_upwards [ih, (hT.iterate n).tendsto_ae.eventually hc] with x hx hy
    rw [iterate_succ_apply', hy, hx, flightTime, flightTime, Finset.sum_range_succ, phase_add]
    ring

/-- Measurable suspension coordinates for a flow `Φ` over a return map `T`.
The projection's pushforward and the section measure have the same null sets,
as for a positive roof with length-weighted base measure. The last condition
specifies the finite crossing number separately at each forward time. -/
structure Suspension (η : Measure X) (μ : Measure S)
    (T : X → X) (τ : X → ℝ) (Φ : ℝ → S → S) where
  base : S → X
  elapsed : S → ℝ
  base_qmp : Measure.QuasiMeasurePreserving base μ η
  base_ac : η ≪ μ.map base
  elapsed_measurable : Measurable elapsed
  return_qmp : Measure.QuasiMeasurePreserving T η η
  flow_qmp : ∀ t, Measure.QuasiMeasurePreserving (Φ t) μ μ
  inverse : ∀ t, ∀ᵐ s ∂μ, Φ (-t) (Φ t s) = s
  crossing : ∀ t : ℝ, 0 ≤ t → ∀ᵐ s ∂μ, ∃ n : ℕ,
    base (Φ t s) = T^[n] (base s) ∧
    elapsed (Φ t s) = elapsed s + t - flightTime T τ n (base s)

namespace Suspension

variable {T : X → X} {τ : X → ℝ} {Φ : ℝ → S → S}
    (D : Suspension η μ T τ Φ) {f : X → ℂ} {ω : ℝ}

/-- Extend normalized collision data into the interior of the flights. -/
def lift (ω : ℝ) (f : X → ℂ) (s : S) : ℂ :=
  phase ω (D.elapsed s) * unitPart (f (D.base s))

theorem lift_memLp [IsFiniteMeasure μ] (ω : ℝ) (hf : AEMeasurable f η) :
    MemLp (D.lift ω f) 2 μ := by
  have hm : AEMeasurable (D.lift ω f) μ :=
    ((phase_measurable ω).comp D.elapsed_measurable).aemeasurable.mul
      (unitPart_measurable.comp_aemeasurable (hf.comp_quasiMeasurePreserving D.base_qmp))
  apply MemLp.of_bound hm.aestronglyMeasurable 1
  filter_upwards with s
  rw [lift, norm_mul, norm_phase, one_mul]
  exact norm_unitPart_le _

theorem lift_zero_iff (ω : ℝ) (hf : AEMeasurable f η) :
    (∀ᵐ s ∂μ, D.lift ω f s = 0) ↔ ∀ᵐ x ∂η, f x = 0 := by
  constructor
  · intro h
    have hm : ∀ᵐ s ∂μ, hf.mk f (D.base s) = 0 := by
      filter_upwards [h, D.base_qmp.tendsto_ae.eventually hf.ae_eq_mk] with s hs hs'
      rw [← hs']
      exact (unitPart_eq_zero_iff _).mp ((mul_eq_zero.mp hs).resolve_left (phase_ne_zero _ _))
    have hh : ∀ᵐ x ∂μ.map D.base, hf.mk f x = 0 :=
      (ae_map_iff D.base_qmp.measurable.aemeasurable
        (measurableSet_eq_fun hf.measurable_mk measurable_const)).mpr hm
    filter_upwards [hf.ae_eq_mk, hh.filter_mono D.base_ac.ae_le] with x hx hx'
    exact hx.trans hx'
  · intro h
    filter_upwards [D.base_qmp.tendsto_ae.eventually h] with s hs
    simp [lift, hs, unitPart]

theorem lift_forward (hc : ∀ᵐ x ∂η, f (T x) = phase ω (τ x) * f x)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ s ∂μ, D.lift ω f (Φ t s) = phase ω t * D.lift ω f s := by
  filter_upwards [D.crossing t ht, D.base_qmp.tendsto_ae.eventually
    (cocycle_iterates D.return_qmp hc)] with s hs hi
  obtain ⟨n, hb, he⟩ := hs
  rw [lift, hb, he, hi n, unitPart_phase, ← mul_assoc, ← phase_add, sub_add_cancel,
    add_comm, phase_add, mul_assoc, lift]

theorem lift_eigenfunction (hc : ∀ᵐ x ∂η, f (T x) = phase ω (τ x) * f x) (t : ℝ) :
    ∀ᵐ s ∂μ, D.lift ω f (Φ t s) = phase ω t * D.lift ω f s := by
  rcases le_total 0 t with ht | ht
  · exact D.lift_forward hc ht
  · filter_upwards [D.inverse t, (D.flow_qmp t).tendsto_ae.eventually
      (D.lift_forward hc (neg_nonneg.mpr ht))] with s hi he
    rw [hi] at he
    rw [he, ← mul_assoc, ← phase_add, add_neg_cancel, phase_zero, one_mul]

include D in
/-- If the suspension has no eigenfunction at a given frequency, every
measurable solution to the corresponding return equation vanishes a.e. -/
theorem return_obstruction [IsFiniteMeasure μ] (hf : AEMeasurable f η)
    (hc : ∀ᵐ x ∂η, f (T x) = phase ω (τ x) * f x)
    (hspec : ∀ g : S → ℂ, MemLp g 2 μ →
      (∀ t, ∀ᵐ s ∂μ, g (Φ t s) = phase ω t * g s) → ∀ᵐ s ∂μ, g s = 0) :
    ∀ᵐ x ∂η, f x = 0 := by
  exact (D.lift_zero_iff ω hf).mp
    (hspec _ (D.lift_memLp ω hf) (D.lift_eigenfunction hc))

end Suspension

/-- Return-time obstruction in the actual flight strip. Only the dynamics
of the cross-section and the absence of a time eigenfunction remain inputs.
The strip measure, its finiteness and the equivalence of base null sets are
handled above. -/
theorem no_return_solution [IsFiniteMeasure η] {T : X → X} {τ : X → ℝ}
    {Φ : ℝ → X × ℝ → X × ℝ} {ω : ℝ} {f : X → ℂ} {L : ℝ}
    (hτ : Measurable τ) (hpos : ∀ᵐ x ∂η, 0 < τ x) (hb : ∀ᵐ x ∂η, τ x ≤ L)
    (hT : Measure.QuasiMeasurePreserving T η η)
    (hΦ : ∀ t, Measure.QuasiMeasurePreserving (Φ t) (flightMeasure η τ) (flightMeasure η τ))
    (hinv : ∀ t, ∀ᵐ s ∂flightMeasure η τ, Φ (-t) (Φ t s) = s)
    (hcross : ∀ t : ℝ, 0 ≤ t → ∀ᵐ s ∂flightMeasure η τ, ∃ n : ℕ,
      (Φ t s).1 = T^[n] s.1 ∧ (Φ t s).2 = s.2 + t - flightTime T τ n s.1)
    (hf : AEMeasurable f η)
    (hc : ∀ᵐ x ∂η, f (T x) = phase ω (τ x) * f x)
    (hspec : ∀ g : X × ℝ → ℂ, MemLp g 2 (flightMeasure η τ) →
      (∀ t, ∀ᵐ s ∂flightMeasure η τ, g (Φ t s) = phase ω t * g s) →
      ∀ᵐ s ∂flightMeasure η τ, g s = 0) :
    ∀ᵐ x ∂η, f x = 0 := by
  letI := flightMeasure_finite hτ hb
  let D : Suspension η (flightMeasure η τ) T τ Φ :=
    ⟨Prod.fst, Prod.snd, flightMeasure_base_qmp η hτ, flightMeasure_base_ac hτ hpos,
      measurable_snd, hT, hΦ, hinv, hcross⟩
  exact D.return_obstruction hf hc hspec

end Billiards.Return
