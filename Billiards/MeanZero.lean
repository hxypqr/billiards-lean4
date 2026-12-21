import Billiards.Koopman
import Billiards.WeakMixing
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Centering the Koopman representation

The compact-operator criterion applies to the Hilbert space of mean-zero
functions. Passing from K to K* K lets us work on this subspace when only
the action of K on the constant function is known.
-/

noncomputable section

namespace Billiards.MeanZero

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ : ℝ → X → X}

/-- The Koopman pullbacks as a family of unitary operators. -/
def unitary (D : Koopman.Dynamics μ φ) (t : ℝ) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun := D.pull t
  invFun := D.pull (-t)
  left_inv f := by rw [← D.pull_add, neg_add_cancel, D.pull_zero]
  right_inv f := by rw [← D.pull_add, add_neg_cancel, D.pull_zero]
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' := D.pull_norm t

theorem unitary_apply (D : Koopman.Dynamics μ φ) (t : ℝ) (f : Lp ℂ 2 μ) :
    unitary D t f = D.pull t f := rfl

variable [IsProbabilityMeasure μ]

/-- Integration against the probability measure as an L² functional. -/
def mean (μ : Measure X) [IsProbabilityMeasure μ] : Lp ℂ 2 μ →L[ℂ] ℂ :=
  innerSL ℂ (Lp.const 2 μ (1 : ℂ))

theorem mean_apply (f : Lp ℂ 2 μ) : mean μ f = ∫ x, f x ∂μ := by
  change ⟪Lp.const 2 μ (1 : ℂ), f⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 μ (1 : ℂ)] with x hx
  rw [hx, Function.const_apply, RCLike.inner_apply, map_one, mul_one]

theorem mean_const (μ : Measure X) [IsProbabilityMeasure μ] (c : ℂ) :
    mean μ (Lp.const 2 μ c) = c := by
  rw [mean_apply, integral_congr_ae (Lp.coeFn_const 2 μ c)]
  change (∫ _ : X, c ∂μ) = c
  rw [integral_const, probReal_univ, one_smul]

theorem pull_const (D : Koopman.Dynamics μ φ) (t : ℝ) (c : ℂ) :
    D.pull t (Lp.const 2 μ c) = Lp.const 2 μ c := by
  apply Lp.ext
  filter_upwards [D.pull_ae t (Lp.const 2 μ c), Lp.coeFn_const 2 μ c,
    (D.preserve t).quasiMeasurePreserving.ae (Lp.coeFn_const 2 μ c)] with x h h₁ h₂
  rw [h, Function.comp_apply, h₂, h₁]
  rfl

theorem mean_pull (D : Koopman.Dynamics μ φ) (t : ℝ) (f : Lp ℂ 2 μ) :
    mean μ (D.pull t f) = mean μ f := by
  have h := (unitary D t).inner_map_map (Lp.const 2 μ (1 : ℂ)) f
  rw [unitary_apply, pull_const] at h
  exact h

/-- Orthogonal projection subtracting the spatial mean. -/
def center (μ : Measure X) [IsProbabilityMeasure μ] : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  ContinuousLinearMap.id ℂ _ - (Lp.constL 2 μ ℂ).comp (mean μ)

theorem center_eq (f : Lp ℂ 2 μ) :
    center μ f = f - Lp.const 2 μ (mean μ f) := rfl

theorem center_apply (f : Lp ℂ 2 μ) :
    center μ f = f - Lp.const 2 μ (∫ x, f x ∂μ) := by
  rw [center_eq, mean_apply]

theorem center_ae (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, center μ f x = f x - ∫ y, f y ∂μ := by
  rw [center_apply]
  filter_upwards [Lp.coeFn_sub f (Lp.const 2 μ (∫ x, f x ∂μ)),
    Lp.coeFn_const 2 μ (∫ x, f x ∂μ)] with x h h₁
  rw [h, Pi.sub_apply, h₁]
  rfl

theorem mean_center (f : Lp ℂ 2 μ) : mean μ (center μ f) = 0 := by
  rw [center_eq, map_sub, mean_const, sub_self]

theorem inner_center (f : Lp ℂ 2 μ) : ⟪Lp.const 2 μ (1 : ℂ), center μ f⟫_ℂ = 0 :=
  mean_center f

theorem center_center (f : Lp ℂ 2 μ) : center μ (center μ f) = center μ f := by
  rw [center_eq (center μ f), mean_center, map_zero, sub_zero]

theorem center_const (μ : Measure X) [IsProbabilityMeasure μ] (c : ℂ) :
    center μ (Lp.const 2 μ c) = 0 := by
  rw [center_eq, mean_const, sub_self]

theorem center_zero_iff (f : Lp ℂ 2 μ) : center μ f = 0 ↔ ∃ c : ℂ, ∀ᵐ x ∂μ, f x = c := by
  constructor
  · intro h
    rw [center_eq, sub_eq_zero] at h
    generalize mean μ f = c at h
    rw [h]
    exact ⟨c, Lp.coeFn_const 2 μ c⟩
  · rintro ⟨c, hc⟩
    have h : f = Lp.const 2 μ c :=
      Lp.ext ((show ⇑f =ᵐ[μ] Function.const X c from hc).trans (Lp.coeFn_const 2 μ c).symm)
    rw [h, center_const]

theorem center_pull (D : Koopman.Dynamics μ φ) (t : ℝ) (f : Lp ℂ 2 μ) :
    center μ (D.pull t f) = D.pull t (center μ f) := by
  rw [center_eq, mean_pull, center_eq, map_sub, pull_const]

/-- The closed subspace on which weak mixing excludes all eigenvectors. -/
def space (μ : Measure X) [IsProbabilityMeasure μ] : Submodule ℂ (Lp ℂ 2 μ) :=
  LinearMap.ker (mean μ).toLinearMap

instance : CompleteSpace (space μ) := by
  letI : IsClosed (space μ : Set (Lp ℂ 2 μ)) := (mean μ).isClosed_ker
  exact IsClosed.completeSpace_coe

theorem pull_mem (D : Koopman.Dynamics μ φ) (t : ℝ) {f : Lp ℂ 2 μ} (hf : f ∈ space μ) :
    D.pull t f ∈ space μ := by
  change mean μ (D.pull t f) = 0
  rw [mean_pull]
  exact hf

/-- The restricted group on the mean-zero subspace. -/
def restricted (D : Koopman.Dynamics μ φ) (t : ℝ) : space μ ≃ₗᵢ[ℂ] space μ where
  toFun f := ⟨D.pull t f, pull_mem D t f.property⟩
  invFun f := ⟨D.pull (-t) f, pull_mem D (-t) f.property⟩
  left_inv f := by
    apply Subtype.ext
    change D.pull (-t) (D.pull t f) = f.val
    rw [← D.pull_add, neg_add_cancel, D.pull_zero]
  right_inv f := by
    apply Subtype.ext
    change D.pull t (D.pull (-t) f) = f.val
    rw [← D.pull_add, add_neg_cancel, D.pull_zero]
  map_add' f g := Subtype.ext (map_add (D.pull t) f.val g.val)
  map_smul' c f := Subtype.ext (map_smul (D.pull t) c f.val)
  norm_map' f := D.pull_norm t f.val

/-- On the mean-zero space every time eigenvector is zero under the
constant-eigenfunctions hypothesis, so the compact commutant vanishes. -/
theorem restricted_compact_eq_zero (D : Koopman.Dynamics μ φ)
    (hspec : ∀ (ω : ℝ) (f : Lp ℂ 2 μ),
      (∀ t, D.pull t f = Complex.exp (Complex.I * ω * t) • f) →
      ∃ c : ℂ, ∀ᵐ x ∂μ, f x = c)
    (B : space μ →L[ℂ] space μ) (hB : IsCompactOperator B)
    (hcomm : ∀ t f, B (restricted D t f) = restricted D t (B f)) : B = 0 := by
  refine WeakMixing.compact_eq_zero (restricted D) ?_ ?_ ?_ ?_ B hB hcomm
  · exact fun f => Subtype.ext (D.pull_zero f.val)
  · exact fun s t f => Subtype.ext (D.pull_add s t f.val)
  · intro f
    exact (show Continuous (fun t => D.pull t f.val) from D.strong f.val).subtype_mk _
  · intro ω f he
    have h := (center_zero_iff f.val).mpr (hspec ω f.val
      (fun t => congrArg (fun v : space μ => v.val) (he t)))
    rw [center_eq, show mean μ f.val = 0 from f.property, map_zero, sub_zero] at h
    exact Subtype.ext h

/-- A compact intertwiner annihilating the constant one is zero. The range
of K itself need not be assumed to lie in the mean-zero subspace. -/
theorem compact_eq_zero (D : Koopman.Dynamics μ φ)
    (hspec : ∀ (ω : ℝ) (f : Lp ℂ 2 μ),
      (∀ t, D.pull t f = Complex.exp (Complex.I * ω * t) • f) →
      ∃ c : ℂ, ∀ᵐ x ∂μ, f x = c)
    (K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hk : IsCompactOperator K)
    (hu : ∀ t f, K (D.pull t f) = D.pull t (K f))
    (h1 : K (Lp.const 2 μ (1 : ℂ)) = 0) : K = 0 := by
  let B := (adjoint K).comp K
  have hB : IsCompactOperator B := hk.clm_comp (adjoint K)
  have hi (f : Lp ℂ 2 μ) (_ : f ∈ space μ) : B f ∈ space μ := by
    change ⟪Lp.const 2 μ (1 : ℂ), adjoint K (K f)⟫_ℂ = 0
    rw [adjoint_inner_right, h1, inner_zero_left]
  have hcomm (t : ℝ) (f : Lp ℂ 2 μ) : B (D.pull t f) = D.pull t (B f) := by
    apply ext_inner_right ℂ
    intro y
    obtain ⟨z, rfl⟩ := (unitary D t).surjective y
    change ⟪adjoint K (K (D.pull t f)), D.pull t z⟫_ℂ =
      ⟪unitary D t (adjoint K (K f)), unitary D t z⟫_ℂ
    rw [adjoint_inner_left, hu, hu, (unitary D t).inner_map_map, adjoint_inner_left]
    exact (unitary D t).inner_map_map _ _
  have hz : B.restrict hi = 0 := by
    apply restricted_compact_eq_zero D hspec
    · exact IsCompactOperator.restrict' (f := B.toLinearMap) hB hi
    · intro t f
      exact Subtype.ext (hcomm t f.val)
  have hbc (c : ℂ) : B (Lp.const 2 μ c) = 0 := by
    have hc : Lp.const 2 μ c = c • Lp.const 2 μ (1 : ℂ) := by
      change Lp.constL 2 μ ℂ c = c • Lp.constL 2 μ ℂ (1 : ℂ)
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hc, map_smul]
    change c • adjoint K (K (Lp.const 2 μ (1 : ℂ))) = 0
    rw [h1, map_zero, smul_zero]
  apply adjoint_comp_self_eq_zero_iff.mp
  change B = 0
  apply ContinuousLinearMap.ext
  intro f
  let f₀ : space μ := ⟨center μ f, mean_center f⟩
  have hf : B (center μ f) = 0 := congrArg (fun T : space μ →L[ℂ] space μ => (T f₀).val) hz
  rw [center_eq, map_sub, hbc, sub_zero] at hf
  exact hf

end Billiards.MeanZero
