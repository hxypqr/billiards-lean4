import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Horizontal recovery by conditional angular averaging

At fixed velocity, choose an orthonormal frame starting with that velocity.
The remaining columns identify its orthogonal complement with the transverse
coordinates. We need only sign changes and coordinate interchanges in the
transverse sphere law. These are sufficient for the second-moment formula,
and the resulting horizontal recovery works for Banach-valued test pairings.
-/

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace Billiards.Horizontal

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The conditional law in an orthonormal basis of the transverse space.
Only a finite subgroup of orthogonal invariance is used. -/
structure SphereLaw (μ : Measure (ι → ℝ)) : Prop where
  unit : ∀ᵐ t ∂μ, ∑ k, (t k) ^ 2 = (1 : ℝ)
  flip : ∀ i : ι, MeasurePreserving (fun t : ι → ℝ => fun j => if j = i then -t j else t j) μ μ
  swap : ∀ i j : ι, MeasurePreserving (fun t : ι → ℝ => fun k => t (Equiv.swap i j k)) μ μ

variable {μ : Measure (ι → ℝ)} (h : SphereLaw μ)

namespace SphereLaw

include h

theorem coord_le (i : ι) : ∀ᵐ t ∂μ, |t i| ≤ 1 := by
  filter_upwards [h.unit] with t ht
  apply abs_le_of_sq_le_sq _ zero_le_one
  rw [one_pow, ← ht]
  exact Finset.single_le_sum (f := fun j => t j ^ 2)
    (fun j _ => sq_nonneg (t j)) (Finset.mem_univ i)

theorem off_diagonal {i j : ι} (hne : i ≠ j) :
    (∫ t, t i * t j ∂μ) = 0 := by
  have H := integral_map (μ := μ) (h.flip i).measurable.aemeasurable
    (f := fun t => t i * t j)
    (((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable)
  rw [(h.flip i).map_eq] at H
  simp only [if_true, if_neg hne.symm, neg_mul, integral_neg] at H
  linarith only [H]

theorem diagonal_eq (i j : ι) :
    (∫ t, t i * t i ∂μ) = ∫ t, t j * t j ∂μ := by
  have H := integral_map (μ := μ) (h.swap i j).measurable.aemeasurable
    (f := fun t => t i * t i)
    (((measurable_pi_apply i).mul (measurable_pi_apply i)).aestronglyMeasurable)
  rw [(h.swap i j).map_eq] at H
  simpa only [Equiv.swap_apply_left] using H

variable [IsProbabilityMeasure μ]

theorem prod_integrable (i j : ι) : Integrable (fun t => t i * t j) μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono'
    (((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable) ?_
  filter_upwards [h.coord_le i, h.coord_le j] with t hi hj
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_one₀ hi (abs_nonneg _) hj

/-- Normalization by the trace, including the one-dimensional transverse case. -/
theorem diagonal (i : ι) :
    (Fintype.card ι : ℝ) * (∫ t, t i * t i ∂μ) = 1 := by
  calc
    _ = ∑ _j : ι, ∫ t, t i * t i ∂μ := by simp
    _ = ∑ j : ι, ∫ t, t j * t j ∂μ :=
      Finset.sum_congr rfl (fun j _ => h.diagonal_eq i j)
    _ = ∫ t, ∑ j, t j * t j ∂μ :=
      (integral_finsetSum (μ := μ) Finset.univ (f := fun j (t : ι → ℝ) => t j * t j)
        (fun j _ => h.prod_integrable j j)).symm
    _ = ∫ _t, (1 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [h.unit] with t ht
      simpa only [pow_two] using ht
    _ = 1 := by simp

theorem second_moment (i j : ι) :
    (Fintype.card ι : ℝ) * (∫ t, t i * t j ∂μ) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    simpa using h.diagonal i
  · rw [h.off_diagonal hij, mul_zero, if_neg hij]

end SphereLaw

variable [IsProbabilityMeasure μ]

namespace SphereLaw

omit [DecidableEq ι] in
private theorem prod_expansion (a b t : ι → ℝ) :
    (∑ k, a k * t k) * (∑ l, b l * t l) =
    ∑ k, ∑ l, (a k * b l) * (t k * t l) := by
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

include h

theorem integrable_linear_prod (a b : ι → ℝ) :
    Integrable (fun t => (∑ k, a k * t k) * (∑ l, b l * t l)) μ := by
  simp only [prod_expansion]
  exact integrable_finsetSum _ (fun k _ =>
    integrable_finsetSum _ (fun l _ => (h.prod_integrable k l).const_mul _))

theorem linear_moment (a b : ι → ℝ) :
    (Fintype.card ι : ℝ) * (∫ t, (∑ k, a k * t k) * (∑ l, b l * t l) ∂μ) =
      ∑ k, a k * b k := by
  simp only [prod_expansion]
  have hint (k l : ι) : Integrable (fun t => (a k * b l) * (t k * t l)) μ :=
    (h.prod_integrable k l).const_mul _
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hint k l)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ (fun l _ => hint k l), Finset.mul_sum]
  simp_rw [integral_const_mul, mul_left_comm (Fintype.card ι : ℝ), h.second_moment]
  simp

end SphereLaw

variable [Fintype κ] [DecidableEq κ]
variable (b : OrthonormalBasis (Option ι) ℝ (EuclideanSpace ℝ κ))

/-- The first column of the adapted frame is v. -/
noncomputable def velocity (i : κ) : ℝ := b none i

/-- Transverse coordinate vector t expressed in the ambient coordinates. -/
noncomputable def direction (t : ι → ℝ) (i : κ) : ℝ := ∑ k, b (some k) i * t k

omit [DecidableEq κ] [DecidableEq ι] in
private theorem orthogonal (p q : Option ι) (hne : p ≠ q) :
    ∑ j, b p j * b q j = 0 := by
  have he := b.orthonormal.2 hne
  simpa only [PiLp.inner_apply, Real.inner_apply] using he

omit [DecidableEq κ] [DecidableEq ι] in
theorem transverse (t : ι → ℝ) : ∑ j, velocity b j * direction b t j = 0 := by
  simp only [velocity, direction, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  rw [← Finset.sum_mul, orthogonal b none (some k) (by simp), zero_mul]

omit [DecidableEq κ] in
theorem direction_component (t : ι → ℝ) (k : ι) :
    ∑ j, b (some k) j * direction b t j = t k := by
  have hrow (l : ι) :
      ∑ j, b (some k) j * b (some l) j = if k = l then 1 else 0 := by
    simpa only [PiLp.inner_apply, Real.inner_apply, Option.some.injEq] using
      b.inner_eq_ite (some k) (some l)
  simp only [direction, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hrow]
  simp

omit [DecidableEq κ] in
theorem direction_length (t : ι → ℝ) : ∑ j, direction b t j ^ 2 = ∑ k, t k ^ 2 := by
  calc
    _ = ∑ j, ∑ k, t k * (b (some k) j * direction b t j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_two]
      conv_lhs => lhs; unfold direction
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ k, t k ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, direction_component, pow_two]

omit [DecidableEq ι] in
/-- The orthonormal basis resolves the identity into the longitudinal
and transverse projections. -/
theorem resolve (i j : κ) :
    velocity b i * velocity b j + ∑ k, b (some k) i * b (some k) j =
    if i = j then 1 else 0 := by
  have H := b.sum_inner_mul_inner (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [Fintype.sum_option] at H
  simpa [velocity, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    PiLp.single_apply, eq_comm] using H

include h

/-- The conditional covariance of the random direction w at velocity v. -/
theorem covariance (i j : κ) :
    velocity b i * velocity b j +
      (Fintype.card ι : ℝ) * (∫ t, direction b t i * direction b t j ∂μ) =
      if i = j then 1 else 0 := by
  unfold direction
  rw [h.linear_moment]
  exact resolve b i j

/-- The ambient version with denominator d - 1. This is the matrix of
the orthogonal projection onto the transverse space divided by its rank. -/
theorem conditional_moment [Nonempty ι] (i j : κ) :
    (∫ t, direction b t i * direction b t j ∂μ) =
    ((if i = j then 1 else 0) - velocity b i * velocity b j) /
      ((Fintype.card κ : ℝ) - 1) := by
  have hdim : Fintype.card κ = Fintype.card ι + 1 := by
    simpa only [finrank_euclideanSpace, Fintype.card_option] using
      Module.finrank_eq_card_basis b.toBasis
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [hdim, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, eq_div_iff hn]
  linarith only [covariance h b i j]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Recovery for a fixed velocity and a fixed test. The entries of g are
independent of the auxiliary transverse parameter t. -/
theorem recover (g : κ → G) (i : κ) :
    velocity b i • (∑ j, velocity b j • g j) +
      (Fintype.card ι : ℝ) •
        (∫ t, direction b t i • (∑ j, direction b t j • g j) ∂μ) = g i := by
  have hint (j : κ) : Integrable
      (fun t => (direction b t i * direction b t j) • g j) μ :=
    (h.integrable_linear_prod (fun k => b (some k) i) (fun k => b (some k) j)).smul_const _
  simp only [Finset.smul_sum, smul_smul]
  rw [integral_finsetSum _ (fun j _ => hint j), Finset.smul_sum, ← Finset.sum_add_distrib]
  simp_rw [integral_smul_const, smul_smul, ← add_smul, covariance h b]
  simp

/-- Vanishing X and all averaged tests of Y imply horizontal constancy
at the level of test pairings. -/
theorem horizontal_zero (g : κ → G) (hX : ∑ j, velocity b j • g j = 0)
    (hY : ∀ i, (∫ t, direction b t i • (∑ j, direction b t j • g j) ∂μ) = 0)
    (i : κ) : g i = 0 := by
  rw [← recover h b g i, hX, hY, smul_zero, smul_zero, add_zero]

theorem horizontal_zero_of_ae (g : κ → G) (hX : ∑ j, velocity b j • g j = 0)
    (hY : ∀ᵐ t ∂μ, ∑ j, direction b t j • g j = 0) (i : κ) : g i = 0 := by
  apply horizontal_zero h b g hX _ i
  intro k
  apply integral_eq_zero_of_ae
  filter_upwards [hY] with t ht
  simp only [ht, smul_zero, Pi.zero_apply]

end Billiards.Horizontal
