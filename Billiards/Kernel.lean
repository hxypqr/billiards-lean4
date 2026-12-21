import Billiards.Mollifier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Bounded spatial operators on a flat chart

A real Schur kernel acts complex-linearly on L². For a normalized C¹
profile the smoothing operators are contractions. Their directional
derivatives, multiplied by −i, have a uniform inverse-scale estimate
and a scale-independent bound on a dense space of tests.
-/

noncomputable section
open MeasureTheory Measure Filter Topology Function
open scoped InnerProductSpace ContDiff

namespace Billiards
namespace Schur.Bounds

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {K : X → Y → ℝ} {R C : ℝ} (h : Bounds μ ν K R C)

private def act (f : Lp ℂ 2 ν) : Lp ℂ 2 μ :=
  (h.memLp (Lp.memLp f)).toLp (applyKernel ν K f)

private theorem act_ae (f : Lp ℂ 2 ν) : ⇑(h.act f) =ᵐ[μ] applyKernel ν K f :=
  (h.memLp (Lp.memLp f)).coeFn_toLp

private theorem act_norm (f : Lp ℂ 2 ν) : ‖h.act f‖ ≤ Real.sqrt (R * C) * ‖f‖ := by
  simpa only [act, Lp.toLp_coeFn] using h.norm_le (Lp.memLp f)

/-- Complex-linear realization of a real Schur kernel on L² classes. -/
def operator : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    ({ toFun := h.act
       map_add' := by
         intro f g
         apply Lp.ext
         filter_upwards [h.act_ae (f + g), Lp.coeFn_add (h.act f) (h.act g),
           h.act_ae f, h.act_ae g, h.integrable_ae (Lp.memLp f),
           h.integrable_ae (Lp.memLp g)] with x hx ha hf hg hi hj
         rw [hx, ha, Pi.add_apply, hf, hg]
         unfold applyKernel
         rw [← integral_add hi hj]
         apply integral_congr_ae
         filter_upwards [Lp.coeFn_add f g] with y hy
         rw [hy, Pi.add_apply, smul_add]
       map_smul' := by
         intro c f
         change h.act (c • f) = c • h.act f
         apply Lp.ext
         filter_upwards [h.act_ae (c • f), Lp.coeFn_smul c (h.act f), h.act_ae f]
           with x hx ha hf
         rw [hx, ha, Pi.smul_apply, hf]
         unfold applyKernel
         rw [← integral_smul]
         apply integral_congr_ae
         filter_upwards [Lp.coeFn_smul c f] with y hy
         rw [hy, Pi.smul_apply, smul_comm] } : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 μ)
    (Real.sqrt (R * C)) h.act_norm

theorem operator_ae (f : Lp ℂ 2 ν) : ⇑(h.operator f) =ᵐ[μ] applyKernel ν K f :=
  h.act_ae f

theorem operator_ae_of_eq {f : Lp ℂ 2 ν} {g : Y → ℂ} (he : ⇑f =ᵐ[ν] g) :
    ⇑(h.operator f) =ᵐ[μ] applyKernel ν K g := by
  refine (h.operator_ae f).trans (Eventually.of_forall fun x => ?_)
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]

theorem operator_bound (f : Lp ℂ 2 ν) : ‖h.operator f‖ ≤ Real.sqrt (R * C) * ‖f‖ :=
  h.act_norm f

theorem operator_le (h : Bounds μ ν K C C) (f : Lp ℂ 2 ν) : ‖h.operator f‖ ≤ C * ‖f‖ := by
  simpa only [Real.sqrt_mul_self h.row_nonneg] using h.operator_bound f

theorem operator_symmetry {K : X → X → ℝ} (h : Bounds μ μ K R C)
    (f g : Lp ℂ 2 μ) (hs : ∀ᵐ y ∂μ, f y ≠ 0 → ∀ᵐ x ∂μ, K x y = K y x) :
    ⟪h.operator f, g⟫_ℂ = ⟪f, h.operator g⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_conj_symm f]
  congr 1
  rw [L2.inner_def, L2.inner_def]
  refine Eq.trans ?_ ((h.restricted_symmetry (Lp.memLp f) (Lp.memLp g) hs).trans ?_)
  · apply integral_congr_ae
    filter_upwards [h.operator_ae f] with x hx
    rw [hx]
  · apply integral_congr_ae
    filter_upwards [h.operator_ae g] with x hx
    rw [hx]

end Schur.Bounds

namespace Kernel
open Mollifier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Data of a normalized profile supported in the open unit ball. -/
structure Profile (μ : Measure E) where
  ρ : E → ℝ
  regular : ContDiff ℝ 1 ρ
  nonneg : ∀ x, 0 ≤ ρ x
  mass : (∫ x, ρ x ∂μ) = 1
  small : support ρ ⊆ Metric.ball 0 1

variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The test space as a set of L² classes, independent of the profile. -/
def tests (μ : Measure E) : Set (Lp ℂ 2 μ) :=
  {u | ∃ f : E → ℂ, ⇑u =ᵐ[μ] f ∧ HasCompactSupport f ∧ ContDiff ℝ 1 f}

theorem dense_tests (μ : Measure E) [μ.IsAddHaarMeasure] : Dense (tests μ) := by
  refine (Lp.dense_hasCompactSupport_contDiff (F := ℂ) (μ := μ) (p := 2)
    (by norm_num)).mono ?_
  rintro u ⟨f, he, hs, hf⟩
  exact ⟨f, he, hs, hf.of_le (by simp)⟩

namespace Profile

private def bump (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContDiffBump (0 : E) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The normalized smooth bump with inner radius 1/2 and outer radius 1. -/
def standard [HasContDiffBump E] (μ : Measure E) [μ.IsAddHaarMeasure] : Profile μ where
  ρ := (bump E).normed μ
  regular := (bump E).contDiff_normed (n := 1)
  nonneg := (bump E).nonneg_normed
  mass := (bump E).integral_normed
  small := (bump E).support_normed_eq.subset

theorem standard_even [HasContDiffBump E] (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) :
    (standard μ).ρ (-x) = (standard μ).ρ x := (bump E).normed_neg x

variable (P : Profile μ) {δ : ℝ} {v : E}

local instance proper : ProperSpace E := FiniteDimensional.proper_rclike ℝ E

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem compact : HasCompactSupport P.ρ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    (P.small.trans Metric.ball_subset_closedBall)

theorem integrable : Integrable P.ρ μ :=
  P.regular.continuous.integrable_of_hasCompactSupport P.compact

theorem bounds (hd : 0 < δ) : Schur.Bounds μ μ (kernel P.ρ δ) 1 1 :=
  kernel_bounds P.regular.continuous P.integrable P.nonneg P.mass hd

/-- The total L¹ norm of the derivative controls all unit directions. -/
def cost : ℝ := ∫ z, ‖fderiv ℝ P.ρ z‖ ∂μ

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem cost_nonneg : 0 ≤ P.cost := integral_nonneg fun _ => norm_nonneg _

theorem gradient_bounds (hv : ‖v‖ ≤ 1) (hd : 0 < δ) :
    Schur.Bounds μ μ (directional P.ρ δ v) (P.cost / δ) (P.cost / δ) :=
  directional_bounds P.regular P.compact μ hd hv

/-- Spatial smoothing, set to zero at nonpositive scales. -/
def smooth (δ : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  if hd : 0 < δ then (P.bounds hd).operator else 0

/-- The operator −i times the spatial derivative of the smoothed vector. -/
def gradient (hv : ‖v‖ ≤ 1) (δ : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  if hd : 0 < δ then (-Complex.I) • (P.gradient_bounds hv hd).operator else 0

theorem contraction (hd : 0 < δ) (u : Lp ℂ 2 μ) : ‖P.smooth δ u‖ ≤ ‖u‖ := by
  simpa only [smooth, dif_pos hd, one_mul] using (P.bounds hd).operator_le u

theorem gradient_le (hv : ‖v‖ ≤ 1) (hd : 0 < δ) (u : Lp ℂ 2 μ) :
    δ * ‖P.gradient hv δ u‖ ≤ P.cost * ‖u‖ := by
  rw [gradient, dif_pos hd, _root_.smul_apply, norm_smul,
    norm_neg, Complex.norm_I, one_mul]
  have h := mul_le_mul_of_nonneg_left ((P.gradient_bounds hv hd).operator_le u) hd.le
  rwa [← mul_assoc, mul_div_cancel₀ _ hd.ne'] at h

theorem smooth_ae (hd : 0 < δ) (u : Lp ℂ 2 μ) :
    ⇑(P.smooth δ u) =ᵐ[μ] Schur.applyKernel μ (kernel P.ρ δ) u := by
  rw [smooth, dif_pos hd]
  exact (P.bounds hd).operator_ae u

/-- The derivative is computed from the pointwise convolution before
taking its L² equivalence class. -/
theorem gradient_ae (hv : ‖v‖ ≤ 1) (hd : 0 < δ) {u : Lp ℂ 2 μ}
    {f : E → ℂ} (he : ⇑u =ᵐ[μ] f) :
    ∀ᵐ x ∂μ, P.gradient hv δ u x =
      (-Complex.I) • fderiv ℝ (Schur.applyKernel μ (kernel P.ρ δ) f) x v := by
  rw [gradient, dif_pos hd, _root_.smul_apply]
  have hi := ((Lp.memLp u).ae_eq he).locallyIntegrable (by norm_num)
  filter_upwards [Lp.coeFn_smul (-Complex.I) ((P.gradient_bounds hv hd).operator u),
    (P.gradient_bounds hv hd).operator_ae_of_eq he] with x hx hx'
  rw [hx, Pi.smul_apply, hx', fderiv_applyKernel P.regular P.small hd hi]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem norm_sq (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- The L² approximation theorem on the dense test space. -/
theorem tendsto_test {u : Lp ℂ 2 μ} (hu : u ∈ tests μ) :
    Tendsto (fun δ => P.smooth δ u) (𝓝[>] 0) (𝓝 u) := by
  obtain ⟨f, he, hs, hf⟩ := hu
  have ht := tendsto_test_L2 P.regular.continuous P.nonneg P.mass P.small hf.continuous hs
  have hsq : Tendsto (fun δ => ‖P.smooth δ u - u‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with δ hd
    change 0 < δ at hd
    rw [norm_sq, smooth, dif_pos hd]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((P.bounds hd).operator u) u,
      (P.bounds hd).operator_ae_of_eq he, he] with x hx hx' h
    rw [hx, Pi.sub_apply, hx', h]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt)

/-- Contractivity extends the convergence to every L² input. -/
theorem tendsto_smooth (u : Lp ℂ 2 μ) :
    Tendsto (fun δ => P.smooth δ u) (𝓝[>] 0) (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro a ha
  obtain ⟨w, hw, hdist⟩ := (dense_tests μ).exists_dist_lt u (show 0 < a / 3 by positivity)
  filter_upwards [eventually_mem_nhdsWithin,
    Metric.tendsto_nhds.mp (P.tendsto_test hw) (a / 3) (by positivity)] with δ hd h
  have hs : dist (P.smooth δ u) (P.smooth δ w) ≤ dist u w := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact P.contraction hd _
  have ht := dist_triangle (P.smooth δ u) (P.smooth δ w) u
  have ht' := dist_triangle (P.smooth δ w) w u
  rw [dist_comm w u] at ht'
  linarith only [hs, ht, ht', hdist, h]

/-- On the same dense test space a single bound works for all positive
scales and all directions of norm at most one. -/
theorem regular_test {u : Lp ℂ 2 μ} (hu : u ∈ tests μ) :
    ∃ K : ℝ, ∀ {v : E} (hv : ‖v‖ ≤ 1) {δ : ℝ}, 0 < δ → ‖P.gradient hv δ u‖ ≤ K := by
  obtain ⟨f, he, hs, hf⟩ := hu
  have hi : MemLp (fderiv ℝ f) 2 μ :=
    (hf.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hs.fderiv ℝ)
  refine ⟨Real.sqrt (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ), fun {v} hv {δ} hd => ?_⟩
  apply Real.le_sqrt_of_sq_le
  rw [norm_sq]
  refine le_trans ?_ (le_trans (test_energy P.regular.continuous P.integrable
    P.nonneg P.mass hd hf hs v) ?_)
  · apply le_of_eq
    apply integral_congr_ae
    filter_upwards [P.gradient_ae hv hd he] with x hx
    rw [hx, norm_smul, norm_neg, Complex.norm_I, one_mul]
  · have hc : Continuous (fun x => fderiv ℝ f x v) :=
      (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hi' : MemLp (fun x => fderiv ℝ f x v) 2 μ :=
      hc.memLp_of_hasCompactSupport (hs.fderiv_apply ℝ v)
    apply integral_mono hi'.norm.integrable_sq hi.norm.integrable_sq
    intro x
    exact pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℝ f x).le_opNorm v).trans
      (mul_le_of_le_one_right (norm_nonneg _) hv)) _

/-- For an even profile the operator on the full chart is self-adjoint. -/
theorem symmetry (he : ∀ x, P.ρ (-x) = P.ρ x) (hd : 0 < δ) (u w : Lp ℂ 2 μ) :
    ⟪P.smooth δ u, w⟫_ℂ = ⟪u, P.smooth δ w⟫_ℂ := by
  rw [smooth, dif_pos hd]
  apply (P.bounds hd).operator_symmetry
  filter_upwards with y _
  filter_upwards with x
  unfold kernel dilate
  rw [← neg_sub x y, smul_neg, he]

variable {U : Set E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem truncate_ae [SFinite μ] {K : E → E → ℝ} {R C : ℝ}
    (h : Schur.Bounds μ μ K R C) (hU : MeasurableSet U) (u : Lp ℂ 2 μ) :
    ⇑((truncate h hU).operator u) =ᵐ[μ] U.indicator (h.operator u) := by
  filter_upwards [(truncate h hU).operator_ae u, h.operator_ae u] with x hx hx'
  rw [hx]
  by_cases hu : x ∈ U
  · rw [Set.indicator_of_mem hu, hx']
    simp only [Schur.applyKernel, Set.indicator_of_mem hu]
  · simp only [Schur.applyKernel, Set.indicator_of_notMem hu, zero_smul, integral_zero]

/-- Smoothing with the result extended by zero off a target region. -/
def smoothOn (hU : MeasurableSet U) (δ : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  if hd : 0 < δ then (truncate (P.bounds hd) hU).operator else 0

theorem contractionOn (hU : MeasurableSet U) (hd : 0 < δ) (u : Lp ℂ 2 μ) :
    ‖P.smoothOn hU δ u‖ ≤ ‖u‖ := by
  simpa only [smoothOn, dif_pos hd, one_mul] using (truncate (P.bounds hd) hU).operator_le u

/-- The symmetry needed on packet inputs only requires that the ball
around each nonzero source value stays inside the target region. -/
theorem symmetryOn (he : ∀ x, P.ρ (-x) = P.ρ x) (hU : MeasurableSet U) (hd : 0 < δ)
    (u w : Lp ℂ 2 μ) (hs : ∀ᵐ y ∂μ, u y ≠ 0 → Metric.ball y δ ⊆ U) :
    ⟪P.smoothOn hU δ u, w⟫_ℂ = ⟪u, P.smoothOn hU δ w⟫_ℂ := by
  rw [smoothOn, dif_pos hd]
  apply (truncate (P.bounds hd) hU).operator_symmetry
  filter_upwards [hs] with y hy h
  exact Eventually.of_forall (restricted_symmetry he P.small hd (hy h))

theorem smoothOn_ae (hU : MeasurableSet U) (hd : 0 < δ) (u : Lp ℂ 2 μ) :
    ⇑(P.smoothOn hU δ u) =ᵐ[μ] U.indicator (P.smooth δ u) := by
  rw [smoothOn, smooth, dif_pos hd, dif_pos hd]
  exact truncate_ae (P.bounds hd) hU u

/-- Strong convergence survives a varying cutoff, provided almost every
point of the support eventually belongs to the target region. -/
theorem tendsto_smoothOn {V : ℝ → Set E} (hV : ∀ δ, MeasurableSet (V δ)) (u : Lp ℂ 2 μ)
    (hu : ∀ᵐ x ∂μ, u x ≠ 0 → ∀ᶠ δ in 𝓝[>] (0 : ℝ), x ∈ V δ) :
    Tendsto (fun δ => P.smoothOn (hV δ) δ u) (𝓝[>] 0) (𝓝 u) := by
  let b := fun x => ‖u x‖ ^ 2
  let c := fun δ => (V δ)ᶜ.indicator b
  have hi : Integrable b μ := (Lp.memLp u).norm.integrable_sq
  have hi' (δ) : Integrable (c δ) μ := hi.indicator (hV δ).compl
  have ht : Tendsto (fun δ => ∫ x, c δ x ∂μ) (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← integral_zero E ℝ (μ := μ)]
    apply tendsto_integral_filter_of_dominated_convergence b _ _ hi
    · filter_upwards [hu] with x hx
      refine tendsto_const_nhds.congr' ?_
      by_cases h : u x = 0
      · filter_upwards with δ
        simp [c, b, Set.indicator, h]
      · filter_upwards [hx h] with δ hd
        simp only [c, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hd)]
    · exact Eventually.of_forall fun δ => (hi' δ).aestronglyMeasurable
    · filter_upwards with δ
      filter_upwards with x
      by_cases h : x ∈ (V δ)ᶜ
      · simp only [c, Set.indicator_of_mem h, b, Real.norm_of_nonneg (sq_nonneg _), le_refl]
      · simp only [c, Set.indicator_of_notMem h, norm_zero, b, sq_nonneg]
  have hsq : Tendsto (fun δ => ‖P.smoothOn (hV δ) δ u - u‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hh := ((tendsto_iff_norm_sub_tendsto_zero.mp (P.tendsto_smooth u)).pow 2).add ht
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hh
    refine squeeze_zero' (Eventually.of_forall fun δ => sq_nonneg _) ?_ hh
    filter_upwards [eventually_mem_nhdsWithin] with δ hd
    rw [norm_sq, norm_sq, ← integral_add (Lp.memLp _).norm.integrable_sq (hi' δ)]
    apply integral_mono_ae (Lp.memLp _).norm.integrable_sq
      ((Lp.memLp _).norm.integrable_sq.add (hi' δ))
    filter_upwards [P.smoothOn_ae (hV δ) hd u, Lp.coeFn_sub (P.smoothOn (hV δ) δ u) u,
      Lp.coeFn_sub (P.smooth δ u) u] with x hx hx' h
    rw [Pi.add_apply, hx', h, Pi.sub_apply, Pi.sub_apply, hx]
    by_cases hy : x ∈ V δ
    · simp [c, hy]
    · simp [c, b, hy]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt)

/-- Truncation occurs after taking the derivative in the chart. -/
def gradientOn (hU : MeasurableSet U) (hv : ‖v‖ ≤ 1) (δ : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  if hd : 0 < δ then (-Complex.I) • (truncate (P.gradient_bounds hv hd) hU).operator else 0

theorem gradientOn_ae (hU : MeasurableSet U) (hv : ‖v‖ ≤ 1) (hd : 0 < δ)
    (u : Lp ℂ 2 μ) : ⇑(P.gradientOn hU hv δ u) =ᵐ[μ] U.indicator (P.gradient hv δ u) := by
  rw [gradientOn, gradient, dif_pos hd, dif_pos hd, _root_.smul_apply, _root_.smul_apply]
  have h := P.gradient_bounds hv hd
  filter_upwards [truncate_ae h hU u,
    Lp.coeFn_smul (-Complex.I) ((truncate h hU).operator u),
    Lp.coeFn_smul (-Complex.I) (h.operator u)] with x hx hx' hx''
  by_cases hy : x ∈ U
  · rw [Set.indicator_of_mem hy, hx', hx'', Pi.smul_apply, Pi.smul_apply, hx,
      Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy, hx', Pi.smul_apply, hx, Set.indicator_of_notMem hy, smul_zero]

theorem gradientOn_le (hU : MeasurableSet U) (hv : ‖v‖ ≤ 1) (hd : 0 < δ) (u : Lp ℂ 2 μ) :
    ‖P.gradientOn hU hv δ u‖ ≤ ‖P.gradient hv δ u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [P.gradientOn_ae hU hv hd u] with x hx
  rw [hx]
  by_cases h : x ∈ U
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, norm_zero]
    exact norm_nonneg _

theorem gradientOn_bound (hU : MeasurableSet U) (hv : ‖v‖ ≤ 1) (hd : 0 < δ)
    (u : Lp ℂ 2 μ) : δ * ‖P.gradientOn hU hv δ u‖ ≤ P.cost * ‖u‖ :=
  (mul_le_mul_of_nonneg_left (P.gradientOn_le hU hv hd u) hd.le).trans (P.gradient_le hv hd u)

theorem regular_testOn {u : Lp ℂ 2 μ} (hu : u ∈ tests μ) :
    ∃ K : ℝ, ∀ {U : Set E} (hU : MeasurableSet U) {v : E} (hv : ‖v‖ ≤ 1) {δ : ℝ},
      0 < δ → ‖P.gradientOn hU hv δ u‖ ≤ K := by
  obtain ⟨K, hK⟩ := P.regular_test hu
  exact ⟨K, fun {_} hU {_} hv {_} hd => (P.gradientOn_le hU hv hd u).trans (hK hv hd)⟩

end Profile
end Kernel
end Billiards
