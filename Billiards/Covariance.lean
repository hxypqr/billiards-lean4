import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Covariance operators of square-integrable vector observations

The operator is the uncentered second moment. All integrals are in operator
norm. No countability assumption on the acting group is used.
-/

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

noncomputable section

namespace Billiards.Covariance

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {μ : Measure X} {g : X → H}

/-- Uncentered covariance, with the convention that the inner product
is linear in its second variable. -/
def covariance (μ : Measure X) (g : X → H) : H →L[ℂ] H :=
  ∫ x, rankOne ℂ (g x) (g x) ∂μ

private theorem continuous_rank : Continuous fun v : H => rankOne ℂ v v := by
  exact ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp
    (innerSL ℂ (E := H)).continuous).clm_apply continuous_id

theorem integrable_rank (hg : MemLp g 2 μ) :
    Integrable (fun x => rankOne ℂ (g x) (g x)) μ := by
  refine hg.norm.integrable_sq.mono' (continuous_rank.comp_aestronglyMeasurable
    hg.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_rankOne, pow_two]

theorem apply (hg : MemLp g 2 μ) (v : H) :
    covariance μ g v = ∫ x, ⟪g x, v⟫_ℂ • g x ∂μ :=
  ContinuousLinearMap.integral_apply (integrable_rank hg) v

/-- Orthogonality of one fixed vector to the observed fibers. -/
theorem annihilates (hg : MemLp g 2 μ) (v : H) (ho : ∀ᵐ x ∂μ, ⟪v, g x⟫_ℂ = 0) :
    covariance μ g v = 0 := by
  rw [apply hg]
  apply integral_eq_zero_of_ae
  filter_upwards [ho] with x hx
  rw [← inner_conj_symm, hx, map_zero, zero_smul]
  rfl

/-- Rank-one maps factor through the finite-dimensional scalar field. -/
private theorem rank_compact (v : H) : IsCompactOperator (rankOne ℂ v v) := by
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ v)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ v)

variable [CompleteSpace H]

/-- Compute the integral inside the closed submodule of compact operators. -/
theorem compact (hg : MemLp g 2 μ) : IsCompactOperator (covariance μ g) := by
  let K := compactOperator (RingHom.id ℂ) H H
  haveI hclosed : IsClosed (K : Set (H →L[ℂ] H)) := isClosed_setOf_isCompactOperator
  haveI hcomplete : CompleteSpace K := IsClosed.completeSpace_coe
  let T : H → K := fun v => ⟨rankOne ℂ v v, rank_compact v⟩
  have hc : Continuous T := continuous_rank.subtype_mk (fun v => rank_compact v)
  have hi : Integrable (fun x => T (g x)) μ := by
    refine (integrable_rank hg).norm.mono'
      (hc.comp_aestronglyMeasurable hg.aestronglyMeasurable) ?_
    filter_upwards with x
    exact le_rfl
  let incl : K →L[ℂ] (H →L[ℂ] H) := K.subtypeL
  have he := ContinuousLinearMap.integral_comp_comm (𝕜 := ℂ) (Fₗ := H →L[ℂ] H) (E := K) incl hi
  have hcov : covariance μ g = incl (∫ x, T (g x) ∂μ) := he
  rw [hcov]
  exact (∫ x, T (g x) ∂μ).property

/-- The quadratic form records the second moment of each scalar test. -/
theorem quadratic (hg : MemLp g 2 μ) (v : H) :
    ⟪v, covariance μ g v⟫_ℂ = ((∫ x, ‖⟪v, g x⟫_ℂ‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hi := (integrable_rank hg).apply_continuousLinearMap v
  rw [covariance, ContinuousLinearMap.integral_apply (integrable_rank hg), ← integral_inner hi,
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_right_rankOne_apply, ← inner_conj_symm (g x) v, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem annihilates_iff (hg : MemLp g 2 μ) (v : H) :
    covariance μ g v = 0 ↔ ∀ᵐ x ∂μ, ⟪v, g x⟫_ℂ = 0 := by
  refine ⟨fun hz => ?_, annihilates hg v⟩
  have hint : Integrable (fun x => ‖⟪v, g x⟫_ℂ‖ ^ 2) μ := by
    refine (hg.norm.integrable_sq.const_mul (‖v‖ ^ 2)).mono'
      (((aestronglyMeasurable_const (b := v)).inner (𝕜 := ℂ)
        hg.aestronglyMeasurable).norm.pow 2) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (norm_inner_le_norm _ _)
  have he := quadratic hg v
  rw [hz, inner_zero_right, eq_comm, Complex.ofReal_eq_zero] at he
  have hall := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).mp he
  filter_upwards [hall] with x hx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- A countable dense family gives a common conull set of vanishing tests. -/
theorem eq_zero_iff [TopologicalSpace.SeparableSpace H] (hg : MemLp g 2 μ) :
    covariance μ g = 0 ↔ ∀ᵐ x ∂μ, g x = 0 := by
  constructor
  · intro hz
    have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, ⟪TopologicalSpace.denseSeq H n, g x⟫_ℂ = 0 :=
      ae_all_iff.mpr fun n => (annihilates_iff hg _).mp (by rw [hz]; rfl)
    filter_upwards [hall] with x hx
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    refine (TopologicalSpace.denseRange_denseSeq H).induction_on
      (p := fun v => ⟪v, g x⟫_ℂ = 0) (g x) ?_ hx
    exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
  · intro hz
    apply ContinuousLinearMap.ext
    intro v
    apply annihilates hg v
    filter_upwards [hz] with x hx
    rw [hx, inner_zero_right]

/-- A measure-preserving transformation need not be invertible. The
equivariance hypothesis is imposed only almost everywhere for this map. -/
theorem commutes (hg : MemLp g 2 μ) (U : H ≃ₗᵢ[ℂ] H) {φ : X → X}
    (hφ : MeasurePreserving φ μ μ) (he : ∀ᵐ x ∂μ, g (φ x) = U (g x)) (v : H) :
    covariance μ g (U v) = U (covariance μ g v) := by
  let L : H →L[ℂ] H := U.toLinearIsometry.toContinuousLinearMap
  have hi (z : H) : Integrable (fun x => ⟪g x, z⟫_ℂ • g x) μ :=
    (integrable_rank hg).apply_continuousLinearMap z
  have hm : AEStronglyMeasurable (fun x => ⟪g x, U v⟫_ℂ • g x) (μ.map φ) := by
    rw [hφ.map_eq]
    exact (hi _).aestronglyMeasurable
  have hp := integral_map (μ := μ) hφ.measurable.aemeasurable hm
  rw [hφ.map_eq] at hp
  rw [apply hg, hp, apply hg]
  change _ = L (∫ x, ⟪g x, v⟫_ℂ • g x ∂μ)
  rw [← L.integral_comp_comm (hi v)]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx, U.inner_map_map, map_smul]
  rfl

/-- The range lies in the orthogonal complement of every direction annihilated
by the observations, including the constants in the centered kernel argument. -/
theorem range_orthogonal (hg : MemLp g 2 μ) (v : H) (ho : ∀ᵐ x ∂μ, ⟪v, g x⟫_ℂ = 0)
    (u : H) : ⟪v, covariance μ g u⟫_ℂ = 0 := by
  have hi := (integrable_rank hg).apply_continuousLinearMap u
  rw [covariance, ContinuousLinearMap.integral_apply (integrable_rank hg), ← integral_inner hi]
  apply integral_eq_zero_of_ae
  filter_upwards [ho] with x hx
  rw [inner_right_rankOne_apply, hx, zero_mul]
  rfl

theorem symmetric (hg : MemLp g 2 μ) :
    (covariance μ g).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪covariance μ g u, v⟫_ℂ = ⟪u, covariance μ g v⟫_ℂ
  have hi := (integrable_rank hg).apply_continuousLinearMap
  rw [covariance, ContinuousLinearMap.integral_apply (integrable_rank hg),
    ContinuousLinearMap.integral_apply (integrable_rank hg), ← integral_inner (hi v),
    ← inner_conj_symm, ← integral_inner (hi u), ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_conj_symm, inner_left_rankOne_apply, inner_right_rankOne_apply]

end Billiards.Covariance

