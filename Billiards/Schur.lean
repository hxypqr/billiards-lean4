import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Schur estimates and restricted symmetry for the spatial kernel

The kernel is real, with either sign, and the input can be vector-valued.
Both measure spaces may be infinite. The estimates are stated for actual
integrals, then for L² classes. Kernel symmetry is required only on the
support of the source under consideration.
-/

open MeasureTheory
open scoped ENNReal

namespace Billiards.Schur

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weighted Cauchy--Schwarz, by integrating a nonnegative quadratic.
The scalar weight is allowed to vanish identically. -/
theorem weighted_sq {w f : Y → ℝ} (hw : ∀ y, 0 ≤ w y) (hi : Integrable w ν)
    (hf : Integrable (fun y => w y * f y) ν)
    (h₂ : Integrable (fun y => w y * f y ^ 2) ν) :
    (∫ y, w y * f y ∂ν) ^ 2 ≤ (∫ y, w y ∂ν) * ∫ y, w y * f y ^ 2 ∂ν := by
  have h (r : ℝ) : 0 ≤ (∫ y, w y ∂ν) * (r * r) +
      (2 * (∫ y, w y * f y ∂ν)) * r + (∫ y, w y * f y ^ 2 ∂ν) := by
    have hmix : Integrable (fun y => w y * (r * r) + 2 * (w y * f y) * r) ν :=
      (hi.mul_const _).add ((hf.const_mul _).mul_const _)
    rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const,
      ← integral_add (hi.mul_const _) ((hf.const_mul _).mul_const _),
      ← integral_add hmix h₂]
    apply integral_nonneg
    intro y
    change 0 ≤ w y * (r * r) + 2 * (w y * f y) * r + w y * f y ^ 2
    linarith only [mul_nonneg (hw y) (sq_nonneg (r + f y))]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

/-- An integral operator with a real, possibly signed kernel and vector inputs. -/
noncomputable def applyKernel (ν : Measure Y) (K : X → Y → ℝ) (f : Y → E) (x : X) : E :=
  ∫ y, K x y • f y ∂ν

/-- Schur hypotheses for an operator from the space with measure ν to that with μ. -/
structure Bounds (μ : Measure X) (ν : Measure Y) (K : X → Y → ℝ) (R C : ℝ) : Prop where
  measurable : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν)
  row_nonneg : 0 ≤ R
  col_nonneg : 0 ≤ C
  row : ∀ᵐ x ∂μ, Integrable (K x) ν ∧ (∫ y, ‖K x y‖ ∂ν) ≤ R
  col : ∀ᵐ y ∂ν, Integrable (fun x => K x y) μ ∧ (∫ x, ‖K x y‖ ∂μ) ≤ C

variable {K : X → Y → ℝ} {R C : ℝ} {f : Y → E}

private theorem row_integrable {k : Y → ℝ} (hk : Integrable k ν)
    (hf : AEStronglyMeasurable f ν)
    (h₂ : Integrable (fun y => ‖k y‖ * ‖f y‖ ^ 2) ν) :
    Integrable (fun y => k y • f y) ν := by
  refine (hk.norm.add h₂).mono' (hk.aestronglyMeasurable.smul hf) ?_
  filter_upwards with y
  rw [norm_smul]
  change ‖k y‖ * ‖f y‖ ≤ ‖k y‖ + ‖k y‖ * ‖f y‖ ^ 2
  have h : ‖f y‖ ≤ 1 + ‖f y‖ ^ 2 := by linarith only [sq_nonneg (‖f y‖ - 1 / 2)]
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left h (norm_nonneg (k y))

private theorem row_bound {k : Y → ℝ} (hk : Integrable k ν)
    (hr : (∫ y, ‖k y‖ ∂ν) ≤ R) (hf : AEStronglyMeasurable f ν)
    (h₂ : Integrable (fun y => ‖k y‖ * ‖f y‖ ^ 2) ν) :
    ‖∫ y, k y • f y ∂ν‖ ^ 2 ≤ R * (∫ y, ‖k y‖ * ‖f y‖ ^ 2 ∂ν) := by
  have h₁ : Integrable (fun y => ‖k y‖ * ‖f y‖) ν := by
    simpa only [norm_smul] using (row_integrable hk hf h₂).norm
  have hb : ‖∫ y, k y • f y ∂ν‖ ≤ ∫ y, ‖k y‖ * ‖f y‖ ∂ν := by
    simpa only [norm_smul] using norm_integral_le_integral_norm (μ := ν) (fun y => k y • f y)
  calc
    _ ≤ (∫ y, ‖k y‖ * ‖f y‖ ∂ν) ^ 2 := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hb)).mpr hb
    _ ≤ (∫ y, ‖k y‖ ∂ν) * (∫ y, ‖k y‖ * ‖f y‖ ^ 2 ∂ν) :=
      weighted_sq (f := fun y => ‖f y‖) (fun y => norm_nonneg (k y)) hk.norm h₁ h₂
    _ ≤ _ := mul_le_mul_of_nonneg_right hr
      (integral_nonneg (fun y => mul_nonneg (norm_nonneg _) (sq_nonneg _)))

variable [SFinite μ] [SFinite ν]

namespace Bounds

variable (h : Bounds μ ν K R C)
include h

theorem transpose : Bounds ν μ (fun y x => K x y) C R where
  measurable := h.measurable.prod_swap
  row_nonneg := h.col_nonneg
  col_nonneg := h.row_nonneg
  row := h.col
  col := h.row

omit [NormedSpace ℝ E] [SFinite μ] [SFinite ν] in
private theorem column_bound (f : Y → E) :
    ∀ᵐ y ∂ν, (∫ x, ‖K x y‖ * ‖f y‖ ^ 2 ∂μ) ≤ C * ‖f y‖ ^ 2 := by
  filter_upwards [h.col] with y hy
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hy.2 (sq_nonneg _)

omit [NormedSpace ℝ E] in
theorem energy_integrable (hf : MemLp f 2 ν) :
    Integrable (fun z : X × Y => ‖K z.1 z.2‖ * ‖f z.2‖ ^ 2) (μ.prod ν) := by
  have hmeas : AEStronglyMeasurable (fun z : X × Y => ‖K z.1 z.2‖ * ‖f z.2‖ ^ 2) (μ.prod ν) :=
    h.measurable.norm.mul (hf.aestronglyMeasurable.comp_snd.norm.pow 2)
  apply (integrable_prod_iff' hmeas).mpr
  constructor
  · filter_upwards [h.col] with y hy
    exact hy.1.norm.mul_const _
  · refine (hf.norm.integrable_sq.const_mul C).mono' hmeas.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [h.column_bound f] with y hy
    have hn (x : X) : 0 ≤ ‖K x y‖ * ‖f y‖ ^ 2 := mul_nonneg (norm_nonneg _) (sq_nonneg _)
    simp only [Real.norm_of_nonneg (hn _), Real.norm_of_nonneg (integral_nonneg hn)]
    exact hy

theorem integrable_ae (hf : MemLp f 2 ν) :
    ∀ᵐ x ∂μ, Integrable (fun y => K x y • f y) ν := by
  filter_upwards [h.row, (h.energy_integrable hf).prod_right_ae] with x hx hx₂
  exact row_integrable hx.1 hf.aestronglyMeasurable hx₂

private theorem pointwise (hf : MemLp f 2 ν) :
    ∀ᵐ x ∂μ, ‖applyKernel ν K f x‖ ^ 2 ≤ R * (∫ y, ‖K x y‖ * ‖f y‖ ^ 2 ∂ν) := by
  filter_upwards [h.row, (h.energy_integrable hf).prod_right_ae] with x hx hx₂
  exact row_bound hx.1 hx.2 hf.aestronglyMeasurable hx₂

/-- Joint measurability and the row/column estimates give an L² output. -/
theorem memLp (hf : MemLp f 2 ν) : MemLp (applyKernel ν K f) 2 μ := by
  have hm : AEStronglyMeasurable (applyKernel ν K f) μ :=
    (h.measurable.smul hf.aestronglyMeasurable.comp_snd).integral_prod_right'
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine ((h.energy_integrable hf).integral_prod_left.const_mul R).mono' (hm.norm.pow 2) ?_
  filter_upwards [h.pointwise hf] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hx

/-- Schur's L² estimate in squared integral form, for vector inputs. -/
theorem schur (hf : MemLp f 2 ν) :
    (∫ x, ‖applyKernel ν K f x‖ ^ 2 ∂μ) ≤ R * C * (∫ y, ‖f y‖ ^ 2 ∂ν) := by
  have HI := h.energy_integrable hf
  calc
    _ ≤ ∫ x, R * (∫ y, ‖K x y‖ * ‖f y‖ ^ 2 ∂ν) ∂μ :=
      integral_mono_ae (h.memLp hf).norm.integrable_sq (HI.integral_prod_left.const_mul R)
        (h.pointwise hf)
    _ = R * (∫ y, ∫ x, ‖K x y‖ * ‖f y‖ ^ 2 ∂μ ∂ν) := by
      rw [integral_const_mul, ← integral_prod _ HI, integral_prod_symm _ HI]
    _ ≤ R * (∫ y, C * ‖f y‖ ^ 2 ∂ν) :=
      mul_le_mul_of_nonneg_left
        (integral_mono_ae HI.integral_prod_right (hf.norm.integrable_sq.const_mul C)
          (h.column_bound f)) h.row_nonneg
    _ = _ := by rw [integral_const_mul, mul_assoc]

omit h in
/-- The normalized smoothing kernel is contractive. -/
theorem contraction {K : X → Y → ℝ} (hs : Bounds μ ν K 1 1) (hf : MemLp f 2 ν) :
    (∫ x, ‖applyKernel ν K f x‖ ^ 2 ∂μ) ≤ (∫ y, ‖f y‖ ^ 2 ∂ν) := by
  simpa only [one_mul] using hs.schur hf

omit h in
/-- A differentiated kernel with Schur bounds C / δ costs only one inverse
length scale in L². -/
theorem derivative {K : X → Y → ℝ} {δ C : ℝ} (hd : 0 < δ)
    (hs : Bounds μ ν K (C / δ) (C / δ)) (hf : MemLp f 2 ν) :
    δ ^ 2 * (∫ x, ‖applyKernel ν K f x‖ ^ 2 ∂μ) ≤ C ^ 2 * (∫ y, ‖f y‖ ^ 2 ∂ν) := by
  have he : δ ^ 2 * (C / δ * (C / δ)) = C ^ 2 := by
    rw [← pow_two, ← mul_pow, mul_div_cancel₀ _ hd.ne']
  have hbound := mul_le_mul_of_nonneg_left (hs.schur hf) (sq_nonneg δ)
  rwa [← mul_assoc, he] at hbound

end Bounds

open scoped InnerProductSpace

namespace Bounds

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

/-- The adjoint kernel is the transpose. Integrability of the mixed term
follows from the two weighted square estimates, without assuming that
either underlying space has finite measure. -/
theorem adjoint (h : Bounds μ ν K R C) {f : Y → F} {g : X → F}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 μ) :
    (∫ x, ⟪g x, applyKernel ν K f x⟫_ℂ ∂μ) =
      ∫ y, ⟪applyKernel μ (fun y x => K x y) g y, f y⟫_ℂ ∂ν := by
  let H : X × Y → ℂ := fun z => K z.1 z.2 • ⟪g z.1, f z.2⟫_ℂ
  have hm : AEStronglyMeasurable H (μ.prod ν) :=
    h.measurable.smul (hg.aestronglyMeasurable.comp_fst.inner (𝕜 := ℂ)
      hf.aestronglyMeasurable.comp_snd)
  have hint : Integrable H (μ.prod ν) := by
    refine ((h.energy_integrable hf).add (h.transpose.energy_integrable hg).swap).mono' hm ?_
    filter_upwards with z
    change ‖K z.1 z.2 • ⟪g z.1, f z.2⟫_ℂ‖ ≤
      ‖K z.1 z.2‖ * ‖f z.2‖ ^ 2 + ‖K z.1 z.2‖ * ‖g z.1‖ ^ 2
    rw [norm_smul, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_inner_le_norm _ _).trans
    linarith only [sq_nonneg (‖g z.1‖ - ‖f z.2‖), sq_nonneg (‖g z.1‖ + ‖f z.2‖)]
  calc
    _ = ∫ x, ∫ y, H (x, y) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [h.integrable_ae hf] with x hx
      unfold applyKernel
      rw [← integral_inner hx]
      simp only [H, inner_smul_right_eq_smul]
    _ = ∫ y, ∫ x, H (x, y) ∂μ ∂ν := by
      rw [← integral_prod H hint, integral_prod_symm H hint]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [h.transpose.integrable_ae hg] with y hy
      unfold applyKernel
      rw [← inner_conj_symm, ← integral_inner hy, ← integral_conj]
      simp only [H, inner_conj_symm, inner_smul_left_eq_smul]

/-- It is enough to have kernel symmetry at sources where f is nonzero.
This applies to a convolution cut off at its target only. -/
theorem restricted_symmetry {K : X → X → ℝ} (h : Bounds μ μ K R C)
    {f g : X → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hs : ∀ᵐ y ∂μ, f y ≠ 0 → ∀ᵐ x ∂μ, K x y = K y x) :
    (∫ x, ⟪g x, applyKernel μ K f x⟫_ℂ ∂μ) =
      ∫ y, ⟪applyKernel μ K g y, f y⟫_ℂ ∂μ := by
  rw [h.adjoint hf hg]
  apply integral_congr_ae
  filter_upwards [hs] with y hy
  by_cases hz : f y = 0
  · simp only [hz, inner_zero_right]
  · have he : applyKernel μ (fun a b => K b a) g y = applyKernel μ K g y := by
      apply integral_congr_ae
      filter_upwards [hy hz] with x hx
      rw [hx]
    rw [he]

end Bounds

namespace Bounds

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

omit [SFinite μ] in
private theorem toLp_sq {u : X → G} (hu : MemLp u 2 μ) :
    ‖hu.toLp u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- The sharp norm estimate for the induced L² classes. -/
theorem norm_le (h : Bounds μ ν K R C) {u : Y → G} (hu : MemLp u 2 ν) :
    ‖(h.memLp hu).toLp (applyKernel ν K u)‖ ≤ Real.sqrt (R * C) * ‖hu.toLp u‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (mul_nonneg h.row_nonneg h.col_nonneg), toLp_sq, toLp_sq]
  exact h.schur hu

theorem derivative_norm {δ : ℝ} (hd : 0 < δ) (hc : 0 ≤ C)
    (h : Bounds μ ν K (C / δ) (C / δ)) {u : Y → G} (hu : MemLp u 2 ν) :
    δ * ‖(h.memLp hu).toLp (applyKernel ν K u)‖ ≤ C * ‖hu.toLp u‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow, mul_pow, toLp_sq, toLp_sq]
  exact derivative hd h hu

end Bounds

end Billiards.Schur
