import Billiards.Fourier

/-!
# Positive angular tails of a circle action

Unconditional Fourier reconstruction allows restriction to every half-line
of weights. Parseval's identity makes this operation contractive. Operators
preserving the angular weights then commute with the resulting projection.
-/

noncomputable section

namespace Billiards.Fourier.Action

open Filter Topology
open scoped InnerProductSpace

variable {T : ℝ} [Fact (0 < T)] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (R : Action T E)

/-- Equality of all Fourier components determines a vector. -/
theorem modes_ext {v w : E} (h : ∀ j, R.proj j v = R.proj j w) : v = w := by
  have hv := R.reconstruct v
  simp_rw [h] at hv
  exact hv.unique (R.reconstruct w)

private theorem tail_summable (m : ℤ) (v : E) :
    Summable (fun j => if m < j then R.proj j v else 0) := by
  apply ((R.reconstruct v).summable.indicator (Set.Ioi m)).congr
  intro j
  by_cases h : m < j <;> simp [Set.indicator, h]

private def tailSum (m : ℤ) (v : E) : E := ∑' j, if m < j then R.proj j v else 0

private theorem proj_tailSum (m j : ℤ) (v : E) :
    R.proj j (R.tailSum m v) = if m < j then R.proj j v else 0 := by
  unfold tailSum
  rw [(R.proj j).map_tsum (R.tail_summable m v), tsum_eq_single j]
  · by_cases h : m < j <;> simp [h, R.proj_proj]
  · intro k hk
    by_cases h : m < k <;> simp [h, R.proj_proj, Ne.symm hk]

private theorem tailSum_norm (m : ℤ) (v : E) : ‖R.tailSum m v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq (hasSum_le ?_ (R.parseval (R.tailSum m v)) (R.parseval v))
    (norm_nonneg _)
  intro j
  rw [R.proj_tailSum]
  split
  · exact le_rfl
  · simp

/-- Orthogonal projection onto the weights strictly greater than m. -/
def tail (m : ℤ) : E →L[ℂ] E :=
  LinearMap.mkContinuous
    ({ toFun := R.tailSum m
       map_add' := by
         intro v w
         apply R.modes_ext
         intro j
         by_cases h : m < j <;> simp [R.proj_tailSum, h]
       map_smul' := by
         intro c v
         apply R.modes_ext
         intro j
         by_cases h : m < j <;> simp [R.proj_tailSum, h] } : E →ₗ[ℂ] E)
    1 (fun v => by rw [one_mul]; exact R.tailSum_norm m v)

theorem tail_hasSum (m : ℤ) (v : E) :
    HasSum (fun j => if m < j then R.proj j v else 0) (R.tail m v) :=
  (R.tail_summable m v).hasSum

theorem tail_norm (m : ℤ) (v : E) : ‖R.tail m v‖ ≤ ‖v‖ := R.tailSum_norm m v

theorem tail_opNorm (m : ℤ) : ‖R.tail m‖ ≤ 1 :=
  (R.tail m).opNorm_le_bound zero_le_one (fun v => by rw [one_mul]; exact R.tail_norm m v)

theorem proj_tail (m j : ℤ) (v : E) :
    R.proj j (R.tail m v) = if m < j then R.proj j v else 0 :=
  R.proj_tailSum m j v

theorem tail_proj (m j : ℤ) (v : E) :
    R.tail m (R.proj j v) = if m < j then R.proj j v else 0 := by
  apply R.modes_ext
  intro k
  by_cases hk : k = j
  · subst k
    by_cases h : m < j <;> simp [R.proj_tail, R.proj_proj, h]
  · by_cases h : m < j <;> simp [R.proj_tail, R.proj_proj, hk, h]

theorem tail_commute (m : ℤ) (L : E →L[ℂ] E)
    (h : ∀ j v, R.proj j (L v) = L (R.proj j v)) (v : E) :
    R.tail m (L v) = L (R.tail m v) := by
  apply R.modes_ext
  intro j
  rw [R.proj_tail, h, h, R.proj_tail]
  split <;> simp

theorem tail_tail (m n : ℤ) (v : E) : R.tail m (R.tail n v) = R.tail (max m n) v := by
  apply R.modes_ext
  intro j
  by_cases hm : m < j <;> by_cases hn : n < j <;> simp [R.proj_tail, hm, hn]

/-- The spectral cutoff is self-adjoint. -/
theorem tail_symm (m : ℤ) (v w : E) :
    ⟪R.tail m v, w⟫_ℂ = ⟪v, R.tail m w⟫_ℂ := by
  have hv := (innerSL ℂ (R.tail m v)).hasSum (R.reconstruct w)
  have hw := (innerSL ℂ v).hasSum (R.reconstruct (R.tail m w))
  have h (j : ℤ) :
      ⟪R.tail m v, R.proj j w⟫_ℂ = ⟪v, R.proj j (R.tail m w)⟫_ℂ := by
    rw [← R.orth, R.proj_tail, R.proj_tail]
    split <;> simp [R.orth]
  apply hv.unique
  simpa only [innerSL_apply_apply, h] using hw

/-- Lowering the cutoff by one adds exactly the boundary mode. -/
theorem tail_step (m : ℤ) (v : E) : R.tail (m - 1) v = R.proj m v + R.tail m v := by
  apply R.modes_ext
  intro j
  rcases lt_trichotomy j m with h | h | h
  · simp [R.proj_tail, R.proj_proj, h.ne, show ¬ m - 1 < j by omega, h.not_gt]
  · subst j
    simp [R.proj_tail, R.proj_proj]
  · simp [R.proj_tail, R.proj_proj, h.ne', show m - 1 < j by omega, h]

/-- The tails converge strongly to zero. Every finite sum of modes is
eventually killed by the projection, whose norm is uniformly bounded. -/
theorem tail_tendsto_zero (v : E) : Tendsto (fun m => R.tail m v) atTop (𝓝 0) := by
  have hv : Tendsto (fun S : Finset ℤ => ∑ j ∈ S, R.proj j v) atTop (𝓝 v) :=
    R.reconstruct v
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨S, hS⟩ := (Metric.tendsto_nhds.mp hv ε hε).exists
  obtain ⟨M, hM⟩ := S.finite_toSet.bddAbove
  filter_upwards [eventually_ge_atTop M] with m hm
  have hz : R.tail m (∑ j ∈ S, R.proj j v) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun j hj => by
      rw [R.tail_proj, if_neg (not_lt.mpr ((hM hj).trans hm))]
  rw [dist_zero_right, ← sub_zero (R.tail m v), ← hz, ← map_sub]
  apply (R.tail_norm m _).trans_lt
  rwa [dist_eq_norm, norm_sub_rev] at hS

end Billiards.Fourier.Action
