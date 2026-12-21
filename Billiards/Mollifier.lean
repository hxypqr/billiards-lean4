import Billiards.Schur
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Spatial mollifiers on a flat chart

The normalization uses real dimension and additive Haar measure. Translation
and dilation give both Schur bounds, including a uniform directional
derivative estimate. Cutoff at the target never increases either bound.
-/

open MeasureTheory Measure Filter Topology Module Function
open scoped Convolution

noncomputable section
namespace Billiards.Mollifier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ρ : E → ℝ} {δ : ℝ}

/-- Rescale a profile at spatial scale δ. -/
def dilate (ρ : E → ℝ) (δ : ℝ) (x : E) : ℝ :=
  (δ ^ finrank ℝ E)⁻¹ * ρ (δ⁻¹ • x)

/-- Kernel in a fixed chart, before truncation at the target. -/
def kernel (ρ : E → ℝ) (δ : ℝ) (x y : E) : ℝ := dilate ρ δ (x - y)

/-- The actual derivative of the rescaled profile in direction v. -/
def directional (ρ : E → ℝ) (δ : ℝ) (v x y : E) : ℝ :=
  fderiv ℝ (dilate ρ δ) (x - y) v

theorem continuous_dilate (hc : Continuous ρ) (δ : ℝ) : Continuous (dilate ρ δ) := by
  unfold dilate
  fun_prop

theorem directional_eq (hc : ContDiff ℝ 1 ρ) (δ : ℝ) (v x y : E) :
    directional ρ δ v x y =
      δ⁻¹ * kernel (fun z => fderiv ℝ ρ z v) δ x y := by
  have hsc := (hasFDerivAt_id (𝕜 := ℝ) (x - y)).const_smul δ⁻¹
  have hh := ((hc.differentiable one_ne_zero _).hasFDerivAt.comp (x - y) hsc).const_mul
    (δ ^ finrank ℝ E)⁻¹
  simp only [Function.comp_apply, Pi.smul_apply, id_eq] at hh
  unfold directional kernel dilate
  rw [hh.fderiv]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

local instance proper : ProperSpace E := FiniteDimensional.proper_rclike ℝ E

theorem integral_dilate (μ : Measure E) [μ.IsAddHaarMeasure] (ρ : E → ℝ) (hδ : 0 < δ) :
    (∫ x, dilate ρ δ x ∂μ) = ∫ x, ρ x ∂μ := by
  unfold dilate
  rw [integral_const_mul, integral_comp_inv_smul_of_nonneg μ ρ hδ.le, smul_eq_mul,
    inv_mul_cancel_left₀ (pow_ne_zero _ hδ.ne')]

theorem integral_norm_dilate (μ : Measure E) [μ.IsAddHaarMeasure] (ρ : E → ℝ)
    (hδ : 0 < δ) : (∫ x, ‖dilate ρ δ x‖ ∂μ) = ∫ x, ‖ρ x‖ ∂μ := by
  have h : 0 ≤ (δ ^ finrank ℝ E)⁻¹ := inv_nonneg.mpr (pow_nonneg hδ.le _)
  simpa only [dilate, norm_mul, Real.norm_of_nonneg h] using
    integral_dilate μ (fun x => ‖ρ x‖) hδ

private theorem translated (hc : Continuous ρ) (hi : Integrable ρ μ)
    {C : ℝ} (hm : (∫ z, ‖ρ z‖ ∂μ) ≤ C) :
    Schur.Bounds μ μ (fun x y => ρ (x - y)) C C := by
  have hp : 0 ≤ C := (integral_nonneg (fun z => norm_nonneg (ρ z))).trans hm
  refine ⟨(hc.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable,
    hp, hp, ?_, ?_⟩
  · refine Eventually.of_forall fun x => ⟨hi.comp_sub_left x, ?_⟩
    exact (integral_sub_left_eq_self (fun z => ‖ρ z‖) μ x).trans_le hm
  · refine Eventually.of_forall fun y => ⟨hi.comp_sub_right y, ?_⟩
    exact (integral_sub_right_eq_self (fun z => ‖ρ z‖) y).trans_le hm

theorem kernel_bounds (hc : Continuous ρ) (hi : Integrable ρ μ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : (∫ x, ρ x ∂μ) = 1) (hδ : 0 < δ) :
    Schur.Bounds μ μ (kernel ρ δ) 1 1 := by
  apply translated (continuous_dilate hc δ)
  · exact ((integrable_comp_smul_iff μ ρ (inv_ne_zero hδ.ne')).mpr hi).const_mul _
  · rw [integral_norm_dilate μ ρ hδ]
    simp only [Real.norm_of_nonneg (hn _), hm, le_refl]

/-- Every direction of norm at most one has the same inverse-scale bound. -/
theorem directional_bounds (hc : ContDiff ℝ 1 ρ) (hs : HasCompactSupport ρ)
    (μ : Measure E) [μ.IsAddHaarMeasure] (hδ : 0 < δ) {v : E} (hv : ‖v‖ ≤ 1) :
    Schur.Bounds μ μ (directional ρ δ v)
      ((∫ z, ‖fderiv ℝ ρ z‖ ∂μ) / δ) ((∫ z, ‖fderiv ℝ ρ z‖ ∂μ) / δ) := by
  let D := fun z => fderiv ℝ ρ z v
  have hd : Continuous D := (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : Integrable D μ := hd.integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v)
  have hi' : Integrable (dilate D δ) μ :=
    ((integrable_comp_smul_iff μ D (inv_ne_zero hδ.ne')).mpr hi).const_mul _
  have hb : (∫ z, ‖D z‖ ∂μ) ≤ ∫ z, ‖fderiv ℝ ρ z‖ ∂μ := by
    apply integral_mono hi.norm
      ((hc.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hs.fderiv ℝ)).norm
    intro z
    exact ((fderiv ℝ ρ z).le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  simp only [show directional ρ δ v = fun x y => δ⁻¹ * dilate D δ (x - y) from
    funext fun x => funext fun y => directional_eq hc δ v x y]
  apply translated (ρ := fun x => δ⁻¹ * dilate D δ x)
    (continuous_const.mul (continuous_dilate hd δ)) (hi'.const_mul _)
  simp only [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
  rw [integral_const_mul, integral_norm_dilate μ D hδ, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hδ.le)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Dilation puts the profile inside the ball of radius δ. -/
theorem support_dilate (hs : support ρ ⊆ Metric.ball 0 1) (hδ : 0 < δ) :
    support (dilate ρ δ) ⊆ Metric.ball 0 δ := by
  intro x hx
  have hh : ρ (δ⁻¹ • x) ≠ 0 := fun he => hx (by simp only [dilate, he, mul_zero])
  have hl := hs hh
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos
    (inv_pos.mpr hδ), ← div_eq_inv_mul, div_lt_iff₀ hδ, one_mul] at hl
  rwa [Metric.mem_ball, dist_zero_right]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Pointwise approximation for continuous tests, with no global bound on the test. -/
theorem tendsto_test (hn : ∀ x, 0 ≤ ρ x) (hm : (∫ x, ρ x ∂μ) = 1)
    (hs : support ρ ⊆ Metric.ball 0 1) {f : E → H} (hf : Continuous f) (x : E) :
    Tendsto (fun r => Schur.applyKernel μ (kernel ρ r) f x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  have hn' : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z, 0 ≤ dilate ρ r z := by
    filter_upwards [eventually_mem_nhdsWithin] with r hr z
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (show 0 < r from hr).le _)) (hn _)
  have hm' : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫ z, dilate ρ r z ∂μ) = 1 := by
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    exact (integral_dilate μ ρ hr).trans hm
  have shrink : Tendsto (fun r => support (dilate ρ r)) (𝓝[>] 0) (𝓝 (0 : E)).smallSets := by
    rw [tendsto_smallSets_iff]
    intro S hS
    obtain ⟨b, hb, hsub⟩ := Metric.mem_nhds_iff.mp hS
    filter_upwards [eventually_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hb)] with r hr hr'
    exact (support_dilate hs hr).trans ((Metric.ball_subset_ball (le_of_lt hr')).trans hsub)
  have h := convolution_tendsto_right (g := fun _ => f) (k := fun _ => x) hn' hm'
    shrink (Eventually.of_forall fun _ => hf.aestronglyMeasurable)
    ((hf.tendsto x).comp tendsto_snd) tendsto_const_nhds
  simp only [convolution_lsmul_swap] at h
  exact h

omit [MeasurableSpace E] [BorelSpace E] in
private theorem dilate_compact (hs : support ρ ⊆ Metric.ball 0 1) (hδ : 0 < δ) :
    HasCompactSupport (dilate ρ δ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 δ)
    ((support_dilate hs hδ).trans Metric.ball_subset_closedBall)

omit [CompleteSpace H] in
/-- The differentiated kernel gives the derivative of the actual integral
on the whole coordinate chart, even for merely locally integrable inputs. -/
theorem fderiv_applyKernel (hc : ContDiff ℝ 1 ρ)
    (hs : support ρ ⊆ Metric.ball 0 1) (hδ : 0 < δ)
    {f : E → H} (hf : LocallyIntegrable f μ) (x v : E) :
    fderiv ℝ (Schur.applyKernel μ (kernel ρ δ) f) x v =
      Schur.applyKernel μ (directional ρ δ v) f x := by
  let L : ℝ →L[ℝ] H →L[ℝ] H := ContinuousLinearMap.lsmul ℝ ℝ
  have he : Schur.applyKernel μ (kernel ρ δ) f = dilate ρ δ ⋆[L, μ] f :=
    funext fun _ => convolution_lsmul_swap.symm
  have hd : ContDiff ℝ 1 (dilate ρ δ) :=
    contDiff_const.mul (hc.comp (contDiff_id.const_smul δ⁻¹))
  have hcpt := dilate_compact hs hδ
  have hder := hcpt.hasFDerivAt_convolution_left L hd hf x
  have hint := (hcpt.fderiv ℝ).convolutionExists_left (L.precompL E)
    (hd.continuous_fderiv one_ne_zero) hf x
  rw [he, hder.fderiv, convolution_def, ContinuousLinearMap.integral_apply hint v]
  simp only [ContinuousLinearMap.precompL_apply, L, ContinuousLinearMap.lsmul_apply]
  unfold Schur.applyKernel
  rw [← integral_sub_left_eq_self (fun y => directional ρ δ v x y • f y) μ x]
  simp only [directional, sub_sub_cancel]

omit [CompleteSpace H] in
/-- A Schur estimate on the directional derivative of the convolution itself. -/
theorem derivative_energy (hc : ContDiff ℝ 1 ρ) (hs : support ρ ⊆ Metric.ball 0 1)
    (hδ : 0 < δ) {v : E} (hv : ‖v‖ ≤ 1) {f : E → H} (hf : MemLp f 2 μ) :
    δ ^ 2 * (∫ x, ‖fderiv ℝ (Schur.applyKernel μ (kernel ρ δ) f) x v‖ ^ 2 ∂μ) ≤
      (∫ z, ‖fderiv ℝ ρ z‖ ∂μ) ^ 2 * (∫ y, ‖f y‖ ^ 2 ∂μ) := by
  have hcp := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    (hs.trans Metric.ball_subset_closedBall)
  simp only [fderiv_applyKernel hc hs hδ (hf.locallyIntegrable (by norm_num))]
  exact Schur.Bounds.derivative hδ (directional_bounds hc hcp μ hδ hv) hf

/-- Extending the output by zero away from the interior preserves both
bounds. In the derivative application the operator is restricted only
after differentiation in a flat coordinate patch. -/
theorem truncate {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {K : X → X → ℝ} {R C : ℝ} (h : Schur.Bounds ν ν K R C)
    {U : Set X} (hU : MeasurableSet U) :
    Schur.Bounds ν ν (fun x y => U.indicator (fun z => K z y) x) R C := by
  classical
  refine ⟨?_, h.row_nonneg, h.col_nonneg, ?_, ?_⟩
  · have he : uncurry (fun x y => U.indicator (fun z => K z y) x) =
        (Prod.fst ⁻¹' U).indicator (uncurry K) := by
      funext p
      simp only [uncurry, Set.indicator, Set.mem_preimage]
    rw [he]
    exact h.measurable.indicator (measurable_fst hU)
  · filter_upwards [h.row] with x hx
    by_cases hu : x ∈ U
    · simpa only [Set.indicator_of_mem hu] using hx
    · simp only [Set.indicator_of_notMem hu, norm_zero, integral_zero]
      exact ⟨integrable_zero _ _ _, h.row_nonneg⟩
  · filter_upwards [h.col] with y hy
    refine ⟨hy.1.indicator hU, le_trans (integral_mono (hy.1.indicator hU).norm hy.1.norm ?_) hy.2⟩
    intro x
    change ‖U.indicator (fun z => K z y) x‖ ≤ ‖K x y‖
    by_cases hu : x ∈ U
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, norm_zero]
      exact norm_nonneg _

/-- A convolution of normalized kernels approximates every compactly
supported continuous test in L². The dominating ball is independent of
the scale once the radius is smaller than one. -/
theorem tendsto_test_L2 (hc : Continuous ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : (∫ x, ρ x ∂μ) = 1)
    (hs : support ρ ⊆ Metric.ball 0 1) {f : E → H} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    Tendsto (fun r => ∫ x, ‖Schur.applyKernel μ (kernel ρ r) f x - f x‖ ^ 2 ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf
  have hu : ∀ y, f y ≠ 0 → ‖y‖ ≤ R := by
    intro y hy
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR (subset_tsupport f hy)
  have hi := hc.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      (hs.trans Metric.ball_subset_closedBall))
  let S := fun r => Schur.applyKernel μ (kernel ρ r) f
  let K := Metric.closedBall (0 : E) (R + 1)
  let b := K.indicator (fun _ => (B + B) ^ 2)
  have hb : Integrable b μ :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hmeas : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun x => ‖S r x - f x‖ ^ 2) μ := by
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    have hm' := (kernel_bounds hc hi hn hm hr).memLp (hf.memLp_of_hasCompactSupport hfc)
    exact (hm'.aestronglyMeasurable.sub hf.aestronglyMeasurable).norm.pow 2
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μ, ‖‖S r x - f x‖ ^ 2‖ ≤ b x := by
    filter_upwards [eventually_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with r hr hr'
    filter_upwards [(kernel_bounds hc hi hn hm hr).row] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases h : x ∈ K
    · have hS : ‖S r x‖ ≤ B := by
        calc
          _ ≤ ∫ y, ‖kernel ρ r x y‖ * B ∂μ := by
            apply norm_integral_le_of_norm_le (hx.1.norm.mul_const B)
            filter_upwards with y
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _)
          _ ≤ B := by
            rw [integral_mul_const]
            exact mul_le_of_le_one_left ((norm_nonneg _).trans (hB x)) hx.2
      rw [show b x = (B + B) ^ 2 from Set.indicator_of_mem h _]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_le hS (hB x)) _
    · have hfar : R + 1 < ‖x‖ := by
        simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using h
      have hz : f x = 0 := by
        by_contra hh
        linarith only [hfar, hu x hh]
      have hS : S r x = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards with y
        change kernel ρ r x y • f y = 0
        by_cases hy : f y = 0
        · rw [hy, smul_zero]
        have ht : kernel ρ r x y = 0 := by
          by_contra hk
          have hh : x - y ∈ Metric.ball 0 r := support_dilate hs hr hk
          rw [Metric.mem_ball, dist_zero_right] at hh
          have ha := norm_add_le (x - y) y
          rw [sub_add_cancel] at ha
          linarith only [ha, hh, hu y hy, hfar, show r < 1 from hr']
        rw [ht, zero_smul]
      simp only [b, Set.indicator_of_notMem h, hS, hz, sub_zero, norm_zero,
        sq, zero_mul, le_refl]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun r => ‖S r x - f x‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((fun _ : E => (0 : ℝ)) x)) := by
    filter_upwards with x
    simpa only [sub_self, norm_zero, sq, zero_mul] using
      ((tendsto_test hn hm hs hf x).sub (tendsto_const_nhds (x := f x))).norm.pow 2
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence b hmeas hbound hb hlim

omit [CompleteSpace H] in
/-- On smooth tests the derivative can instead fall on the input. -/
theorem commute_test (hi : Integrable ρ μ) (hδ : 0 < δ)
    {f : E → H} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (x v : E) :
    fderiv ℝ (Schur.applyKernel μ (kernel ρ δ) f) x v =
      Schur.applyKernel μ (kernel ρ δ) (fun y => fderiv ℝ f y v) x := by
  let L : ℝ →L[ℝ] H →L[ℝ] H := ContinuousLinearMap.lsmul ℝ ℝ
  have he : Schur.applyKernel μ (kernel ρ δ) f = dilate ρ δ ⋆[L, μ] f :=
    funext fun _ => convolution_lsmul_swap.symm
  have hi' : Integrable (dilate ρ δ) μ :=
    ((integrable_comp_smul_iff μ ρ (inv_ne_zero hδ.ne')).mpr hi).const_mul _
  have hder := hs.hasFDerivAt_convolution_right L hi'.locallyIntegrable hf x
  have hint := (hs.fderiv ℝ).convolutionExists_right (L.precompR E)
    hi'.locallyIntegrable (hf.continuous_fderiv one_ne_zero) x
  rw [he, hder.fderiv, convolution_def, ContinuousLinearMap.integral_apply hint v]
  simp only [ContinuousLinearMap.precompR_apply, L]
  exact (convolution_lsmul (f := dilate ρ δ) (g := fun y => fderiv ℝ f y v)
    (μ := μ) (x := x)).symm.trans convolution_lsmul_swap

omit [CompleteSpace H] in
/-- The derivative energy of every compactly supported C¹ test is bounded
uniformly as the smoothing radius shrinks. -/
theorem test_energy (hc : Continuous ρ) (hi : Integrable ρ μ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : (∫ x, ρ x ∂μ) = 1) (hδ : 0 < δ)
    {f : E → H} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (v : E) :
    (∫ x, ‖fderiv ℝ (Schur.applyKernel μ (kernel ρ δ) f) x v‖ ^ 2 ∂μ) ≤
      ∫ x, ‖fderiv ℝ f x v‖ ^ 2 ∂μ := by
  have hD : Continuous (fun x => fderiv ℝ f x v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  simp only [commute_test hi hδ hf hs]
  exact Schur.Bounds.contraction (kernel_bounds hc hi hn hm hδ)
    (hD.memLp_of_hasCompactSupport (hs.fderiv_apply ℝ v))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A target cutoff preserves symmetry on the source points whose whole
δ-ball is in the interior region. Evenness is sufficient for this step. -/
theorem restricted_symmetry (he : ∀ x, ρ (-x) = ρ x)
    (hs : support ρ ⊆ Metric.ball 0 1) (hδ : 0 < δ)
    {U : Set E} {y : E} (hy : Metric.ball y δ ⊆ U) (x : E) :
    U.indicator (fun z => kernel ρ δ z y) x = U.indicator (fun z => kernel ρ δ z x) y := by
  have hk : kernel ρ δ y x = kernel ρ δ x y := by
    unfold kernel dilate
    rw [← neg_sub x y, smul_neg, he]
  rw [Set.indicator_of_mem (hy (Metric.mem_ball_self hδ)), hk]
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx]
  rw [Set.indicator_of_notMem hx]
  symm
  by_contra hn
  have hball : x - y ∈ Metric.ball 0 δ := support_dilate hs hδ hn
  apply hx
  apply hy
  simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hball

end Billiards.Mollifier

