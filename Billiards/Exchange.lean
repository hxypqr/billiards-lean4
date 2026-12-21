import Billiards.Kernel
import Billiards.Calculus
import Billiards.Cutoff
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Two-scale exchange for the spatial derivative

The derivative of a convolution can be placed on either factor. We first
use this identity on compactly supported tests and pass to L² by boundedness.
For truncated kernels, the inner cutoff is invisible on supported inputs,
and the outer cutoff is invisible against supported test vectors.
-/

noncomputable section
open MeasureTheory Measure Filter Topology Function
open scoped InnerProductSpace Convolution

namespace Billiards.Kernel.Profile
open Mollifier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (P Q : Profile μ) {δ τ : ℝ} {v : E}

local instance properExchange : ProperSpace E := FiniteDimensional.proper_rclike ℝ E

/-- A compactly supported input has a compactly supported C¹ convolution. -/
theorem regular_convolution (hd : 0 < δ) {f : E → ℂ} (hs : HasCompactSupport f)
    (hi : LocallyIntegrable f μ) :
    HasCompactSupport (Schur.applyKernel μ (kernel P.ρ δ) f) ∧
      ContDiff ℝ 1 (Schur.applyKernel μ (kernel P.ρ δ) f) := by
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  have he : Schur.applyKernel μ (kernel P.ρ δ) f = dilate P.ρ δ ⋆[L, μ] f :=
    funext fun _ => convolution_lsmul_swap.symm
  have hc : HasCompactSupport (dilate P.ρ δ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 δ)
      ((support_dilate P.small hd).trans Metric.ball_subset_closedBall)
  have hdiff : ContDiff ℝ 1 (dilate P.ρ δ) :=
    contDiff_const.mul (P.regular.comp (contDiff_id.const_smul δ⁻¹))
  rw [he]
  exact ⟨hc.convolution L hs, hc.contDiff_convolution_left L (n := 1) hdiff hi⟩

private theorem smooth_gradient_test (hv : ‖v‖ ≤ 1) (hd : 0 < δ) (ht : 0 < τ)
    {u : Lp ℂ 2 μ} (hu : u ∈ tests μ) :
    P.smooth δ (Q.gradient hv τ u) = P.gradient hv δ (Q.smooth τ u) := by
  obtain ⟨f, he, hs, _⟩ := hu
  let s := Schur.applyKernel μ (kernel Q.ρ τ) f
  have hq : ⇑(Q.smooth τ u) =ᵐ[μ] s := by
    rw [smooth, dif_pos ht]
    exact (Q.bounds ht).operator_ae_of_eq he
  have hg : ⇑(Q.gradient hv τ u) =ᵐ[μ] fun x => (-Complex.I) • fderiv ℝ s x v :=
    Q.gradient_ae hv ht he
  obtain ⟨hc, hdiff⟩ := Q.regular_convolution ht hs
    (((Lp.memLp u).ae_eq he).locallyIntegrable (by norm_num))
  apply Lp.ext
  rw [smooth, dif_pos hd]
  filter_upwards [(P.bounds hd).operator_ae_of_eq hg, P.gradient_ae hv hd hq]
    with x hx hy
  rw [hx, hy, commute_test P.integrable hd hdiff hc]
  unfold Schur.applyKernel
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  exact smul_comm _ _ _

/-- Two-scale exchange holds on all L² vectors, even with distinct profiles. -/
theorem smooth_gradient (hv : ‖v‖ ≤ 1) (hd : 0 < δ) (ht : 0 < τ) (u : Lp ℂ 2 μ) :
    P.smooth δ (Q.gradient hv τ u) = P.gradient hv δ (Q.smooth τ u) := by
  have hc := isClosed_eq ((P.smooth δ).continuous.comp (Q.gradient hv τ).continuous)
    ((P.gradient hv δ).continuous.comp (Q.smooth τ).continuous)
  exact closure_minimal (fun _ hu => P.smooth_gradient_test Q hv hd ht hu) hc
    (dense_tests μ u)

/-- For an even outer kernel, the full-chart pairing also exchanges scales. -/
theorem exchange (he : ∀ x, P.ρ (-x) = P.ρ x) (hv : ‖v‖ ≤ 1)
    (hd : 0 < δ) (ht : 0 < τ) (u z : Lp ℂ 2 μ) :
    ⟪Q.gradient hv τ u, P.smooth δ z⟫_ℂ =
      ⟪P.gradient hv δ (Q.smooth τ u), z⟫_ℂ := by
  rw [← P.symmetry he hd, P.smooth_gradient Q hv hd ht u]

variable {U V : Set E}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The derivative also vanishes on the boundary of the support, since
the rescaled profile is nonnegative and any zero is a local minimum. -/
theorem zero_outside (hd : 0 < δ) {x y : E} (hx : x ∉ Metric.ball y δ) (v : E) :
    kernel P.ρ δ x y = 0 ∧ directional P.ρ δ v x y = 0 := by
  have hz : dilate P.ρ δ (x - y) = 0 := by
    by_contra h
    apply hx
    simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using support_dilate P.small hd h
  have hm : IsLocalMin (dilate P.ρ δ) (x - y) := by
    filter_upwards with z
    rw [hz]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hd.le _)) (P.nonneg _)
  exact ⟨hz, by rw [directional, hm.fderiv_eq_zero]; rfl⟩

/-- At inner scale the target cutoff leaves the full smoothed vector
unchanged if every source ball lies in the target. -/
theorem smoothOn_eq (hU : MeasurableSet U) (hd : 0 < δ) {u : Lp ℂ 2 μ}
    (hu : ∀ᵐ y ∂μ, u y ≠ 0 → Metric.ball y δ ⊆ U) :
    P.smoothOn hU δ u = P.smooth δ u := by
  apply Lp.ext
  filter_upwards [P.smoothOn_ae hU hd u, P.smooth_ae hd u] with x hx hx'
  rw [hx]
  by_cases h : x ∈ U
  · rw [Set.indicator_of_mem h]
  rw [Set.indicator_of_notMem h, hx']
  symm
  apply integral_eq_zero_of_ae
  filter_upwards [hu] with y hy
  by_cases hzero : u y = 0
  · rw [hzero, smul_zero]
    rfl
  have hout : x ∉ Metric.ball y δ := fun he => h (hy hzero he)
  rw [(P.zero_outside hd hout 0).1, zero_smul]
  rfl

/-- The same source balls suffice for the derivative, including when
the support of the derivative meets the sphere of radius δ. -/
theorem gradientOn_eq (hU : MeasurableSet U) (hv : ‖v‖ ≤ 1) (hd : 0 < δ)
    {u : Lp ℂ 2 μ} (hu : ∀ᵐ y ∂μ, u y ≠ 0 → Metric.ball y δ ⊆ U) :
    P.gradientOn hU hv δ u = P.gradient hv δ u := by
  apply Lp.ext
  filter_upwards [P.gradientOn_ae hU hv hd u, P.gradient_ae hv hd (u := u) EventuallyEq.rfl]
    with x hx hx'
  rw [hx]
  by_cases h : x ∈ U
  · rw [Set.indicator_of_mem h]
  rw [Set.indicator_of_notMem h, hx', fderiv_applyKernel P.regular P.small hd
    ((Lp.memLp u).locallyIntegrable (by norm_num))]
  suffices hz : Schur.applyKernel μ (directional P.ρ δ v) u x = 0 by rw [hz, smul_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [hu] with y hy
  by_cases hzero : u y = 0
  · rw [hzero, smul_zero]
    rfl
  have hout : x ∉ Metric.ball y δ := fun he => h (hy hzero he)
  rw [(P.zero_outside hd hout v).2, zero_smul]
  rfl

/-- The two outer cutoffs agree at every target, so even the truncated
exchange holds as an equality of L² vectors. -/
theorem smoothOn_gradientOn (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hv : ‖v‖ ≤ 1) (hd : 0 < δ) (ht : 0 < τ) {u : Lp ℂ 2 μ}
    (hu : ∀ᵐ y ∂μ, u y ≠ 0 → Metric.ball y τ ⊆ V) :
    P.smoothOn hU δ (Q.gradientOn hV hv τ u) =
      P.gradientOn hU hv δ (Q.smoothOn hV τ u) := by
  rw [Q.gradientOn_eq hV hv ht hu, Q.smoothOn_eq hV ht hu]
  apply Lp.ext
  refine (P.smoothOn_ae hU hd (Q.gradient hv τ u)).trans ?_
  rw [P.smooth_gradient Q hv hd ht u]
  exact (P.gradientOn_ae hU hv hd (Q.smooth τ u)).symm

/-- Exchange of the two factors in the pairing, before angular projection. -/
theorem exchangeOn (he : ∀ x, P.ρ (-x) = P.ρ x)
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hv : ‖v‖ ≤ 1) (hd : 0 < δ) (ht : 0 < τ) {u z : Lp ℂ 2 μ}
    (hu : ∀ᵐ y ∂μ, u y ≠ 0 → Metric.ball y τ ⊆ V)
    (hz : ∀ᵐ y ∂μ, z y ≠ 0 → Metric.ball y δ ⊆ U) :
    ⟪Q.gradientOn hV hv τ u, P.smoothOn hU δ z⟫_ℂ =
      ⟪P.gradientOn hU hv δ (Q.smoothOn hV τ u), z⟫_ℂ := by
  rw [← P.smoothOn_gradientOn Q hU hV hv hd ht hu, ← inner_conj_symm,
    P.symmetryOn he hU hd z _ hz, inner_conj_symm]

variable {F : Averages.Flow (Lp ℂ 2 μ)} {cut : ℝ → Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ}

/-- The interior identity for packets. Only the inner input requires a
support condition, so the outer test vector is arbitrary. -/
theorem interior {W : ℝ → Set E} (hW : ∀ δ, MeasurableSet (W δ))
    (hguard : ∀ δ, 0 < δ → ∀ u, cut δ u = 0 →
      ∀ᵐ y ∂μ, u y ≠ 0 → Metric.ball y δ ⊆ W δ)
    (hv : ‖v‖ ≤ 1) (p : Packet F cut) (δ : ℝ) (hd : 0 < δ) (z : Lp ℂ 2 μ) :
    ⟪P.smoothOn (hW δ) δ (P.gradientOn (hW p.r) hv p.r p.g), z⟫_ℂ =
      ⟪P.gradientOn (hW δ) hv δ (P.smoothOn (hW p.r) p.r p.g), z⟫_ℂ := by
  rw [P.smoothOn_gradientOn P (hW δ) (hW p.r) hv hd p.pos (hguard _ p.pos _ p.supp)]

variable {r : E → ℝ} {L : ℝ}

/-- Target region with one radius of clearance removed from the input cutoff. -/
def region (r : E → ℝ) (L δ : ℝ) : Set E := {x | (L - 1) * δ < r x}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_region (hr : Measurable r) (L δ : ℝ) : MeasurableSet (region r L δ) :=
  measurableSet_lt measurable_const hr

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A 1-Lipschitz radius gives the required source balls at every scale. -/
theorem guard {hr : Measurable r} (hlip : ∀ y x, r y - r x ≤ dist y x)
    (δ : ℝ) (u : Lp ℂ 2 μ) (hu : Cutoff.projection μ hr L δ u = 0) :
    ∀ᵐ y ∂μ, u y ≠ 0 → Metric.ball y δ ⊆ region r L δ := by
  have he := Cutoff.projection_ae (L := L) (ε := δ) hr u
  rw [hu] at he
  filter_upwards [he, Lp.coeFn_zero ℂ 2 μ] with y hy hy' hne
  have hr' : L * δ < r y := by
    by_contra! h
    rw [Set.indicator_of_mem (show y ∈ {x | r x ≤ L * δ} from h) u, hy'] at hy
    exact hne hy.symm
  intro x hx
  rw [Metric.mem_ball, dist_comm] at hx
  change (L - 1) * δ < r x
  linarith only [hlip y x, hx, hr']

/-- Interior exchange for the concrete forbidden-tube projection. -/
theorem interior_cutoff {hr : Measurable r} (hlip : ∀ y x, r y - r x ≤ dist y x)
    (hv : ‖v‖ ≤ 1) (p : Packet F (Cutoff.projection μ hr L))
    (δ : ℝ) (hd : 0 < δ) (z : Lp ℂ 2 μ) :
    ⟪P.smoothOn (measurable_region hr L δ) δ
      (P.gradientOn (measurable_region hr L p.r) hv p.r p.g), z⟫_ℂ =
    ⟪P.gradientOn (measurable_region hr L δ) hv δ
      (P.smoothOn (measurable_region hr L p.r) p.r p.g), z⟫_ℂ :=
  P.interior (measurable_region hr L) (fun δ _ => guard hlip δ) hv p δ hd z

/-- Restricted symmetry for the same forbidden-tube projection. -/
theorem symmetry_cutoff {hr : Measurable r} (hlip : ∀ y x, r y - r x ≤ dist y x)
    (he : ∀ x, P.ρ (-x) = P.ρ x)
    (hd : 0 < δ) (u : Lp ℂ 2 μ) (hu : Cutoff.projection μ hr L δ u = 0)
    (z : Lp ℂ 2 μ) :
    ⟪P.smoothOn (measurable_region hr L δ) δ u, z⟫_ℂ =
      ⟪u, P.smoothOn (measurable_region hr L δ) δ z⟫_ℂ :=
  P.symmetryOn he _ hd u z (guard hlip δ u hu)

/-- Vanishing scales recover every L² input when the radius is positive
almost everywhere. No estimate on the volume of the tubes is needed. -/
theorem tendsto_cutoff (hr : Measurable r) (hpos : ∀ᵐ x ∂μ, 0 < r x)
    (L : ℝ) (u : Lp ℂ 2 μ) :
    Tendsto (fun δ => P.smoothOn (measurable_region hr L δ) δ u) (𝓝[>] 0) (𝓝 u) := by
  apply P.tendsto_smoothOn (measurable_region hr L)
  filter_upwards [hpos] with x hx _
  have hc : Continuous (fun δ : ℝ => (L - 1) * δ) := by fun_prop
  exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (by simpa only [mul_zero] using hx))

end Billiards.Kernel.Profile
