import Billiards.Kernel

/-!
# Rigid changes of coordinates for normalized radial smoothing

The general bump used in `Profile.standard` is chosen by `someContDiffBumpBase`.
Its symmetry under negation does not imply orthogonal invariance. Here we use
the explicit inner product bump with the same radii and normalize it by volume.
The coordinate identities apply to every radial profile, at every scale.
-/

noncomputable section
open MeasureTheory Function Metric Set
open scoped ContDiff

namespace Billiards.Kernel.Profile
open Billiards.Mollifier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def raw (x : E) : ℝ :=
  (ContDiffBumpBase.ofInnerProductSpace E).toFun 2 ((2 : ℝ) • x)

private theorem raw_smooth : ContDiff ℝ 1 (raw (E := E)) := by
  let B := ContDiffBumpBase.ofInnerProductSpace E
  let g : E → ℝ × E := fun x => (2, (2 : ℝ) • x)
  have hg : ContDiff ℝ 1 g := by unfold g; fun_prop
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have h : Ioi (1 : ℝ) ×ˢ (univ : Set E) ∈ nhds (g x) :=
    (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨(one_lt_two : (1 : ℝ) < 2), mem_univ _⟩
  exact ((B.smooth.contDiffAt h).of_le (by simp)).comp x hg.contDiffAt

private theorem raw_nonneg (x : E) : 0 ≤ raw x :=
  ((ContDiffBumpBase.ofInnerProductSpace E).mem_Icc _ _).1

private theorem raw_support : support (raw (E := E)) = ball 0 1 := by
  let B := ContDiffBumpBase.ofInnerProductSpace E
  change support (B.toFun 2 ∘ fun x => (2 : ℝ) • x) = _
  rw [support_comp_eq_preimage, B.support _ one_lt_two]
  ext x
  simp only [mem_preimage, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem raw_integral_pos : 0 < ∫ x : E, raw x := by
  letI : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  have hc : HasCompactSupport (raw (E := E)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      (raw_support.subset.trans ball_subset_closedBall)
  rw [integral_pos_iff_support_of_nonneg raw_nonneg
    (raw_smooth.continuous.integrable_of_hasCompactSupport hc), raw_support]
  exact measure_ball_pos volume 0 one_pos

/-- The standard normalized radial bump for a Euclidean chart, with inner
radius 1/2 and outer radius 1. -/
def radial : Profile (volume : Measure E) where
  ρ x := raw x / ∫ y : E, raw y
  regular := raw_smooth.div_const _
  nonneg x := div_nonneg (raw_nonneg x) raw_integral_pos.le
  mass := by rw [integral_div, div_self raw_integral_pos.ne']
  small := by
    rw [support_div, raw_support]
    exact inter_subset_left

/-- Constancy on spheres about the origin. -/
def IsRadial (P : Profile (volume : Measure E)) : Prop :=
  ∀ x y : E, ‖x‖ = ‖y‖ → P.ρ x = P.ρ y

theorem radial_isRadial : (radial (E := E)).IsRadial := by
  intro x y h
  simp only [radial, raw, ContDiffBumpBase.ofInnerProductSpace, norm_smul, h]

variable {P : Profile (volume : Measure E)} (hr : P.IsRadial)
    (L : E ≃ₗᵢ[ℝ] E) (b : E) (δ : ℝ)

include hr in
theorem IsRadial.even (x : E) : P.ρ (-x) = P.ρ x :=
  hr _ _ (norm_neg x)

include hr in
theorem IsRadial.linear (x : E) : P.ρ (L x) = P.ρ x :=
  hr _ _ (L.norm_map x)

include hr in
theorem IsRadial.derivative (x v : E) :
    fderiv ℝ P.ρ (L x) (L v) = fderiv ℝ P.ρ x v := by
  have hc := (P.regular.differentiable one_ne_zero (L x)).hasFDerivAt.comp x L.hasFDerivAt
  have he : P.ρ ∘ L = P.ρ := funext (hr.linear L)
  rw [he] at hc
  rw [hc.fderiv]
  rfl

include hr in
theorem IsRadial.kernel_affine (x y : E) :
    kernel P.ρ δ (L x + b) (L y + b) = kernel P.ρ δ x y := by
  unfold kernel dilate
  rw [add_sub_add_right_eq_sub, ← map_sub, ← map_smul, hr.linear L]

include hr in
theorem IsRadial.directional_affine (v x y : E) :
    directional P.ρ δ (L v) (L x + b) (L y + b) = directional P.ρ δ v x y := by
  rw [directional_eq P.regular, directional_eq P.regular]
  unfold kernel dilate
  simp only [add_sub_add_right_eq_sub, ← map_sub, ← map_smul, hr.derivative L]

/-- Change variables in a complex integral by an arbitrary rigid motion.
No integrability hypothesis is required for the Bochner integral identity. -/
theorem integral_affine (f : E → ℂ) :
    (∫ y, f (L y + b)) = ∫ y, f y := by
  exact (L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
    (fun z => f (z + b))).trans (integral_add_right_eq_self f b)

private theorem apply_affine {K K' : E → E → ℝ} {x : E}
    (hk : ∀ y, K' (L x + b) (L y + b) = K x y) {f g : E → ℂ}
    (hfg : ∀ᵐ y, g (L y + b) = f y) :
    Schur.applyKernel volume K' g (L x + b) = Schur.applyKernel volume K f x := by
  unfold Schur.applyKernel
  rw [← integral_affine L b]
  apply integral_congr_ae
  filter_upwards [hfg] with y hy
  rw [hk, hy]

include hr in
/-- The smoothed values agree whenever the two inputs agree almost
everywhere under the coordinate change. -/
theorem IsRadial.applyKernel_affine (x : E) {f g : E → ℂ}
    (hfg : ∀ᵐ y, g (L y + b) = f y) :
    Schur.applyKernel volume (kernel P.ρ δ) g (L x + b) =
      Schur.applyKernel volume (kernel P.ρ δ) f x :=
  apply_affine L b (hr.kernel_affine L b δ x) hfg

include hr in
theorem IsRadial.applyDirectional_affine (v x : E) {f g : E → ℂ}
    (hfg : ∀ᵐ y, g (L y + b) = f y) :
    Schur.applyKernel volume (directional P.ρ δ (L v)) g (L x + b) =
      Schur.applyKernel volume (directional P.ρ δ v) f x :=
  apply_affine L b (hr.directional_affine L b δ v x) hfg

include hr in
/-- Push forward an arbitrary complex input by the inverse coordinate map. -/
theorem IsRadial.convolution_affine (f : E → ℂ) (x : E) :
    (∫ y, kernel P.ρ δ (L x + b) y • f (L.symm (y - b))) =
      ∫ y, kernel P.ρ δ x y • f y :=
  hr.applyKernel_affine L b δ x (g := fun y => f (L.symm (y - b))) (f := f)
    (Filter.Eventually.of_forall fun y => by simp)

include hr in
theorem IsRadial.directional_convolution_affine (f : E → ℂ) (v x : E) :
    (∫ y, directional P.ρ δ (L v) (L x + b) y • f (L.symm (y - b))) =
      ∫ y, directional P.ρ δ v x y • f y :=
  hr.applyDirectional_affine L b δ v x (g := fun y => f (L.symm (y - b))) (f := f)
    (Filter.Eventually.of_forall fun y => by simp)

end Billiards.Kernel.Profile
