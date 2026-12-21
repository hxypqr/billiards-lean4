import Billiards.Cutoff
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The twisted Koopman group on L²

The time maps need satisfy their group laws only almost everywhere for
each fixed pair of times. The twist turns the positive-frequency
eigenfunction equation into the fixed-vector equation used in averaging.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Billiards.Koopman

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ : ℝ → X → X}

/-- Strong continuity for the untwisted pullback representation. -/
def StronglyContinuous (hp : ∀ t, MeasurePreserving (φ t) μ μ) : Prop :=
  ∀ a : Lp ℂ 2 μ, Continuous fun t => Lp.compMeasurePreserving (φ t) (hp t) a

/-- A measure preserving group modulo null sets. -/
structure Dynamics (μ : Measure X) (φ : ℝ → X → X) : Prop where
  preserve : ∀ t, MeasurePreserving (φ t) μ μ
  zero : ∀ᵐ x ∂μ, φ 0 x = x
  add : ∀ s t, ∀ᵐ x ∂μ, φ (s + t) x = φ s (φ t x)
  strong : StronglyContinuous preserve

namespace Dynamics

variable (D : Dynamics μ φ)

/-- Composition with the forward time map. -/
def pull (t : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (φ t) (D.preserve t)).toContinuousLinearMap

theorem pull_ae (t : ℝ) (a : Lp ℂ 2 μ) : ⇑(D.pull t a) =ᵐ[μ] a ∘ φ t :=
  Lp.coeFn_compMeasurePreserving a (D.preserve t)

theorem pull_zero (a : Lp ℂ 2 μ) : D.pull 0 a = a := by
  apply Lp.ext
  filter_upwards [D.pull_ae 0 a, D.zero] with x hx hz
  rw [hx, Function.comp_apply, hz]

theorem pull_add (s t : ℝ) (a : Lp ℂ 2 μ) :
    D.pull (s + t) a = D.pull s (D.pull t a) := by
  apply Lp.ext
  filter_upwards [D.pull_ae (s + t) a, D.pull_ae s (D.pull t a),
    (D.preserve s).quasiMeasurePreserving.ae (D.pull_ae t a), D.add t s] with x h h₁ h₂ ha
  rw [h, h₁, Function.comp_apply, Function.comp_apply, h₂, Function.comp_apply, add_comm s t, ha]

theorem pull_norm (t : ℝ) (a : Lp ℂ 2 μ) : ‖D.pull t a‖ = ‖a‖ :=
  Lp.norm_compMeasurePreserving a (D.preserve t)

end Dynamics

/-- The character in the averaging convention. -/
def phase (ω t : ℝ) : ℂ := Complex.exp (Complex.I * ω * t)

theorem phase_add (ω s t : ℝ) : phase ω (s + t) = phase ω s * phase ω t := by
  simp only [phase, Complex.ofReal_add, mul_add, Complex.exp_add]

@[simp] theorem phase_zero (ω : ℝ) : phase ω 0 = 1 := by simp [phase]

@[simp] theorem phase_norm (ω t : ℝ) : ‖phase ω t‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

namespace Dynamics

variable (D : Dynamics μ φ)

/-- The real-linear flow acting by a phase times the backward pullback. -/
def flow (ω : ℝ) : Averages.Flow (Lp ℂ 2 μ) where
  op t := (phase ω t • D.pull (-t)).restrictScalars ℝ
  zero a := by
    change phase ω 0 • D.pull (-0) a = a
    rw [phase_zero, neg_zero, D.pull_zero, one_smul]
  add s t a := by
    change phase ω (s + t) • D.pull (-(s + t)) a =
      phase ω s • D.pull (-s) (phase ω t • D.pull (-t) a)
    rw [phase_add, neg_add, D.pull_add, map_smul, smul_smul]
  cont a := by
    change Continuous fun t => phase ω t • D.pull (-t) a
    have hc : Continuous (fun t => D.pull t a) := D.strong a
    exact (show Continuous (phase ω) by unfold phase; fun_prop).smul (hc.comp continuous_neg)
  contract t a := by
    change ‖phase ω t • D.pull (-t) a‖ ≤ ‖a‖
    rw [norm_smul, phase_norm, one_mul, D.pull_norm]

theorem flow_apply (ω t : ℝ) (a : Lp ℂ 2 μ) :
    (D.flow ω).op t a = phase ω t • D.pull (-t) a := rfl

/-- Transported evaluation, allowing time-dependent exceptional sets. -/
theorem twisted (ω : ℝ) : Cutoff.Twisted (D.flow ω) φ ω := by
  intro t a
  rw [D.flow_apply]
  have hp := (D.preserve t).quasiMeasurePreserving
  filter_upwards [hp.ae (Lp.coeFn_smul (phase ω t) (D.pull (-t) a)),
    hp.ae (D.pull_ae (-t) a), D.add (-t) t, D.zero] with x h₁ h₂ h₃ h₄
  rw [neg_add_cancel, h₄] at h₃
  rw [h₁, Pi.smul_apply, h₂, Function.comp_apply, ← h₃]
  rfl

/-- A fixed vector for the twisted average is precisely a Koopman eigenvector. -/
theorem fixed_iff (ω : ℝ) (a : Lp ℂ 2 μ) :
    (∀ t, (D.flow ω).op t a = a) ↔ (∀ t, D.pull t a = phase ω t • a) := by
  constructor
  · intro h t
    have ht := congrArg (D.pull t) (h t)
    rw [D.flow_apply, map_smul, ← D.pull_add, add_neg_cancel, D.pull_zero] at ht
    exact ht.symm
  · intro h t
    rw [D.flow_apply, h, smul_smul, ← phase_add, add_neg_cancel, phase_zero, one_smul]

/-- A pointwise eigenfunction relation for each fixed time suffices. There
is no common null-set assumption over all real times. -/
theorem fixed_iff_ae (ω : ℝ) (a : Lp ℂ 2 μ) :
    (∀ t, (D.flow ω).op t a = a) ↔
      ∀ t, ∀ᵐ x ∂μ, a (φ t x) = Complex.exp (Complex.I * ω * t) * a x := by
  constructor
  · intro h t
    have ht := D.twisted ω t a
    rw [h t] at ht
    exact ht
  · intro h
    apply (D.fixed_iff ω a).mpr
    intro t
    apply Lp.ext
    filter_upwards [D.pull_ae t a, Lp.coeFn_smul (phase ω t) a, h t] with x hx hf he
    rw [hx, Function.comp_apply, he, hf]
    rfl

/-- Passage from an eigenfunction of the measurable flow to the closed
target prescribed by the critical rigidity theorem. -/
theorem eigen_mem [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]
    {r : X → ℝ} {L C ω : ℝ} (hr : Measurable r)
    (hlip : ∀ᵐ x ∂μ, ∀ t u : ℝ, |r (φ t x) - r (φ u x)| ≤ |t - u|)
    (hC : 0 ≤ C)
    (htube : ∀ᶠ ε in 𝓝[>] (0 : ℝ), μ {x | r x ≤ (L + 1) * ε} ≤ ENNReal.ofReal (C * ε ^ 2))
    {S : Set (Lp ℂ 2 μ)} (hS : IsClosed S)
    (hrig : Averages.CriticalRigidity (D.flow ω) (Cutoff.projection μ hr L) S)
    {a : Lp ℂ 2 μ}
    (ha : ∀ t, ∀ᵐ x ∂μ, a (φ t x) = Complex.exp (Complex.I * ω * t) * a x) :
    a ∈ S :=
  Cutoff.mem_of_critical (D.flow ω) D.preserve hr (D.twisted ω) hlip hC htube hS hrig
    ((D.fixed_iff_ae ω a).mpr ha)

end Dynamics

/-- Joint continuity on a regular Borel space suffices for strong continuity,
by the compact-open continuity of composition on L². -/
theorem strong_of_joint [TopologicalSpace X] [BorelSpace X] [R1Space X]
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
    (hp : ∀ t, MeasurePreserving (φ t) μ μ)
    (hc : Continuous (fun p : ℝ × X => φ p.1 p.2)) :
    StronglyContinuous hp := by
  let F : C(ℝ × X, X) := ⟨_, hc⟩
  intro a
  exact (continuous_const (y := a)).compMeasurePreservingLp F.curry.continuous hp (by norm_num)


section Orbit

variable [TopologicalSpace X] [BorelSpace X] [IsFiniteMeasure μ]

/-- For a bounded continuous observable, one may work directly with the
difference of the two evaluations along an orbit. The representatives of
L² functions only enter the comparison for each fixed time. -/
theorem continuous_bounded (hp : ∀ t, MeasurePreserving (φ t) μ μ)
    (ho : ∀ᵐ x ∂μ, Continuous (fun t => φ t x)) (a : BoundedContinuousFunction X ℂ) :
    Continuous (fun t => Lp.compMeasurePreserving (φ t) (hp t)
      (BoundedContinuousFunction.toLp 2 μ ℂ a)) := by
  let u : Lp ℂ 2 μ := BoundedContinuousFunction.toLp 2 μ ℂ a
  let F : ℝ → Lp ℂ 2 μ := fun t => Lp.compMeasurePreserving (φ t) (hp t) u
  have hF (t : ℝ) : ∀ᵐ x ∂μ, F t x = a (φ t x) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving u (hp t),
      (hp t).quasiMeasurePreserving.ae (BoundedContinuousFunction.coeFn_toLp 2 μ ℂ a)]
      with x hx h
    exact hx.trans h
  change Continuous F
  rw [continuous_iff_continuousAt]
  intro s
  let G (t : ℝ) (x : X) := a (φ t x) - a (φ s x)
  have hG : Continuous (fun t => ∫ x, inner ℂ (G t x) (G t x) ∂μ) := by
    apply continuous_of_dominated (bound := fun _ => (‖a‖ + ‖a‖) * (‖a‖ + ‖a‖))
    · intro t
      have hgt : Measurable (G t) :=
        (a.continuous.measurable.comp (hp t).measurable).sub
          (a.continuous.measurable.comp (hp s).measurable)
      exact (Continuous.measurable2 (continuous_inner (𝕜 := ℂ)) hgt hgt).aestronglyMeasurable
    · intro t
      exact Eventually.of_forall fun x => by
        have hl : ‖G t x‖ ≤ ‖a‖ + ‖a‖ :=
          norm_sub_le_of_le (a.norm_coe_le_norm _) (a.norm_coe_le_norm _)
        exact (norm_inner_le_norm _ _).trans
          (mul_self_le_mul_self (norm_nonneg _) hl)
    · exact integrable_const _
    · filter_upwards [ho] with x hx
      have hgc : Continuous (fun t => G t x) :=
        (a.continuous.comp hx).sub continuous_const
      exact hgc.inner hgc
  have he (t : ℝ) : inner ℂ (F t - F s) (F t - F s) =
      ∫ x, inner ℂ (G t x) (G t x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F t) (F s), hF t, hF s] with x h h₁ h₂
    rw [h, Pi.sub_apply, h₁, h₂]
  simp_rw [← he] at hG
  have hsq : Continuous (fun t => ‖F t - F s‖ ^ 2) := by
    simp_rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact Complex.continuous_re.comp hG
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Real.sqrt_sq (norm_nonneg _)] using (hsq.tendsto s).sqrt

/-- Almost-everywhere continuity of orbits suffices on a finite regular
Borel space. The maps need not be continuous in the initial point. -/
theorem strong_of_orbits [NormalSpace X] [μ.WeaklyRegular]
    (hp : ∀ t, MeasurePreserving (φ t) μ μ)
    (ho : ∀ᵐ x ∂μ, Continuous (fun t => φ t x)) :
    StronglyContinuous hp := by
  let U (p : Lp ℂ 2 μ × ℝ) := Lp.compMeasurePreserving (φ p.2) (hp p.2) p.1
  have hu : Continuous U := by
    apply continuous_prod_of_dense_continuous_lipschitzWith U 1
      (BoundedContinuousFunction.toLp_denseRange ℂ μ ℂ (p := 2) (by norm_num))
    · rintro _ ⟨a, rfl⟩
      exact continuous_bounded hp ho a
    · intro t
      exact (Lp.isometry_compMeasurePreserving (hp t)).lipschitz
  intro a
  exact hu.comp (continuous_const.prodMk continuous_id)

end Orbit

end Billiards.Koopman

