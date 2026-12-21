import Billiards.Exchange

/-!
# Direction-dependent operators on product L²

Only the spatial variable is integrated. The second coordinate can be a
direction, a frame or any measured parameter. In particular the action
that leaves this coordinate fixed needs no density on pairs of frames.
-/

noncomputable section
open MeasureTheory Measure Filter Topology Function
open scoped InnerProductSpace Classical

namespace Billiards.BundleKernel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

omit [SFinite μ] in
private theorem norm_sq (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem fibers {p : X × Y → Prop} (h : ∀ᵐ z ∂μ.prod ν, p z) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (x, y) :=
  ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae h)

/-- Choose the zero class at exceptional values of the parameter. -/
def slice (f : Lp ℂ 2 (μ.prod ν)) (y : Y) : Lp ℂ 2 μ :=
  if h : MemLp (fun x => f (x, y)) 2 μ then h.toLp _ else 0

theorem slice_ae (f : Lp ℂ 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, ⇑(slice f y) =ᵐ[μ] fun x => f (x, y) := by
  filter_upwards [(Lp.memLp f).norm.integrable_sq.prod_left_ae,
    (Lp.memLp f).aestronglyMeasurable.prodMk_right] with y hi hm
  have h := (memLp_two_iff_integrable_sq_norm hm).mpr hi
  rw [slice, dif_pos h]
  exact h.coeFn_toLp

theorem slice_add (f g : Lp ℂ 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, slice (f + g) y = slice f y + slice g y := by
  filter_upwards [slice_ae f, slice_ae g, slice_ae (f + g),
    fibers (Lp.coeFn_add f g)] with y hf hg hs he
  apply Lp.ext
  filter_upwards [hf, hg, hs, he, Lp.coeFn_add (slice f y) (slice g y)] with x h k l m n
  rw [l, m, n, Pi.add_apply, Pi.add_apply, h, k]

theorem slice_smul (c : ℂ) (f : Lp ℂ 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, slice (c • f) y = c • slice f y := by
  filter_upwards [slice_ae f, slice_ae (c • f), fibers (Lp.coeFn_smul c f)] with y hf hs he
  apply Lp.ext
  filter_upwards [hf, hs, he, Lp.coeFn_smul c (slice f y)] with x h l m n
  rw [l, m, n, Pi.smul_apply, Pi.smul_apply, h]

theorem inner_eq (f g : Lp ℂ 2 (μ.prod ν)) :
    ⟪f, g⟫_ℂ = ∫ y, ⟪slice f y, slice g y⟫_ℂ ∂ν := by
  rw [L2.inner_def, integral_prod_symm _ (L2.integrable_inner f g)]
  apply integral_congr_ae
  filter_upwards [slice_ae f, slice_ae g] with y hf hg
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, hg] with x h k
  rw [h, k]

theorem slice_ext {f g : Lp ℂ 2 (μ.prod ν)} (h : ∀ᵐ y ∂ν, slice f y = slice g y) :
    f = g := by
  apply ext_inner_left ℂ
  intro w
  rw [inner_eq, inner_eq w g]
  apply integral_congr_ae
  filter_upwards [h] with y he
  rw [he]

private theorem energy_ae (f : Lp ℂ 2 (μ.prod ν)) :
    (fun y => ∫ x, ‖f (x, y)‖ ^ 2 ∂μ) =ᵐ[ν] fun y => ‖slice f y‖ ^ 2 := by
  filter_upwards [slice_ae f] with y hy
  rw [norm_sq]
  apply integral_congr_ae
  filter_upwards [hy] with x hx
  rw [hx]

theorem integrable_energy (f : Lp ℂ 2 (μ.prod ν)) :
    Integrable (fun y => ‖slice f y‖ ^ 2) ν :=
  (Lp.memLp f).norm.integrable_sq.integral_prod_right.congr (energy_ae f)

theorem energy_eq (f : Lp ℂ 2 (μ.prod ν)) :
    ‖f‖ ^ 2 = ∫ y, ‖slice f y‖ ^ 2 ∂ν := by
  rw [norm_sq, integral_prod_symm _ (Lp.memLp f).norm.integrable_sq]
  exact integral_congr_ae (energy_ae f)

/-- A measurable realization of a uniformly bounded field of operators.
Joint measurability is needed only after applying it to a vector. -/
structure Field (μ : Measure X) (ν : Measure Y) (C : ℝ) where
  op : Y → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ
  nonneg : 0 ≤ C
  bound : ∀ y f, ‖op y f‖ ≤ C * ‖f‖
  raw : Lp ℂ 2 (μ.prod ν) → X × Y → ℂ
  measurable : ∀ f, AEStronglyMeasurable (raw f) (μ.prod ν)
  agree : ∀ f, ∀ᵐ y ∂ν, ⇑(op y (slice f y)) =ᵐ[μ] fun x => raw f (x, y)

namespace Field
variable {C : ℝ} (A : Field μ ν C)

theorem mem (f : Lp ℂ 2 (μ.prod ν)) : MemLp (A.raw f) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm (A.measurable f)).mpr
  have hm := (A.measurable f).norm.pow 2
  apply (integrable_prod_iff' hm).mpr
  constructor
  · filter_upwards [A.agree f] with y hy
    exact ((Lp.memLp _).ae_eq hy).norm.integrable_sq
  · refine ((integrable_energy f).const_mul (C ^ 2)).mono'
      hm.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [A.agree f] with y hy
    have he : (∫ x, ‖‖A.raw f (x, y)‖ ^ 2‖ ∂μ) = ‖A.op y (slice f y)‖ ^ 2 := by
      rw [norm_sq]
      apply integral_congr_ae
      filter_upwards [hy] with x hx
      rw [hx, Real.norm_of_nonneg (sq_nonneg _)]
    simp only [Pi.pow_apply]
    rw [he, Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.bound y _) _

private def act (f : Lp ℂ 2 (μ.prod ν)) := (A.mem f).toLp _

private theorem slice_act (f : Lp ℂ 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, slice (A.act f) y = A.op y (slice f y) := by
  filter_upwards [slice_ae (A.act f), fibers (A.mem f).coeFn_toLp, A.agree f] with y hs hr ha
  apply Lp.ext
  filter_upwards [hs, hr, ha] with x h k l
  exact h.trans (k.trans l.symm)

private theorem act_bound (f : Lp ℂ 2 (μ.prod ν)) : ‖A.act f‖ ≤ C * ‖f‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg A.nonneg (norm_nonneg _))
  rw [mul_pow, energy_eq, energy_eq f, ← integral_const_mul]
  apply integral_mono_ae (integrable_energy _) ((integrable_energy f).const_mul _)
  filter_upwards [A.slice_act f] with y hy
  rw [hy, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.bound y _) _

/-- Apply an operator at each fixed parameter. -/
def lift : Lp ℂ 2 (μ.prod ν) →L[ℂ] Lp ℂ 2 (μ.prod ν) :=
  LinearMap.mkContinuous
    ({ toFun := A.act
       map_add' := by
         intro f g
         apply slice_ext
         filter_upwards [A.slice_act (f + g), slice_add f g, slice_add (A.act f) (A.act g),
           A.slice_act f, A.slice_act g] with y h₁ h₂ h₃ h₄ h₅
         rw [h₁, h₂, h₃, h₄, h₅, map_add]
       map_smul' := by
         intro c f
         change A.act (c • f) = c • A.act f
         apply slice_ext
         filter_upwards [A.slice_act (c • f), slice_smul c f,
           slice_smul c (A.act f), A.slice_act f] with y h₁ h₂ h₃ h₄
         rw [h₁, h₂, h₃, h₄, map_smul] } :
      Lp ℂ 2 (μ.prod ν) →ₗ[ℂ] Lp ℂ 2 (μ.prod ν)) C A.act_bound

theorem slice_lift (f : Lp ℂ 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, slice (A.lift f) y = A.op y (slice f y) := A.slice_act f

theorem lift_ae (f : Lp ℂ 2 (μ.prod ν)) : ⇑(A.lift f) =ᵐ[μ.prod ν] A.raw f :=
  (A.mem f).coeFn_toLp

theorem lift_bound (f : Lp ℂ 2 (μ.prod ν)) : ‖A.lift f‖ ≤ C * ‖f‖ := A.act_bound f

end Field

/-- A jointly measurable family of real kernels, optionally multiplied
by a complex phase. Each Schur estimate concerns spatial volume alone. -/
def kernelField {C : ℝ} (ν : Measure Y) [SFinite ν] (K : Y → X → X → ℝ)
    (hm : Measurable (fun p : (X × Y) × X => K p.1.2 p.1.1 p.2))
    (hb : ∀ y, Schur.Bounds μ μ (K y) C C) (hn : 0 ≤ C) (c : ℂ) (hc : ‖c‖ = 1) :
    Field μ ν C where
  op y := c • (hb y).operator
  nonneg := hn
  bound y f := by
    rw [_root_.smul_apply, norm_smul, hc, one_mul]
    exact (hb y).operator_le f
  raw f z := c • Schur.applyKernel μ (K z.2) (fun x => f (x, z.2)) z.1
  measurable f := by
    have hf : StronglyMeasurable (fun p : (X × Y) × X => f (p.2, p.1.2)) :=
      (Lp.stronglyMeasurable f).comp_measurable
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    have he := StronglyMeasurable.integral_prod_right' (ν := μ) (hm.stronglyMeasurable.smul hf)
    exact ((stronglyMeasurable_const (b := c)).smul he).aestronglyMeasurable
  agree f := by
    filter_upwards [slice_ae f] with y hy
    rw [_root_.smul_apply]
    filter_upwards [(hb y).operator_ae_of_eq hy,
      Lp.coeFn_smul c ((hb y).operator (slice f y))] with x hx hs
    rw [hs, Pi.smul_apply, hx]

namespace Spatial
open Mollifier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
    (P : Kernel.Profile m) {v : Y → E} {δ τ : ℝ} {U V : Set E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem target_meas (hU : MeasurableSet U) {K : Y → E → E → ℝ}
    (hm : Measurable (fun p : (E × Y) × E => K p.1.2 p.1.1 p.2)) :
    Measurable (fun p : (E × Y) × E =>
      U.indicator (fun z => K p.1.2 z p.2) p.1.1) := by
  have hh := hm.indicator ((measurable_fst.comp measurable_fst) hU)
  convert hh using 1
  funext p
  simp only [Set.indicator, Set.mem_preimage, comp_apply]

/-- Smoothing, with a common target region across all frames. -/
def smoothing (ν : Measure Y) [SFinite ν] (hU : MeasurableSet U) (hd : 0 < δ) :
    Field m ν 1 :=
  kernelField ν (fun _ x y => U.indicator (fun z => kernel P.ρ δ z y) x)
    (target_meas (K := fun _ => kernel P.ρ δ) hU
      ((continuous_dilate P.regular.continuous δ).measurable.comp
        ((measurable_fst.comp measurable_fst).sub measurable_snd)))
    (fun _ => truncate (P.bounds hd) hU) zero_le_one 1 norm_one

/-- Minus i times differentiation in the measurable direction v(y). -/
def derivative (hU : MeasurableSet U) (hv : Measurable v) (hu : ∀ y, ‖v y‖ ≤ 1)
    (hd : 0 < δ) : Field m ν (P.cost / δ) := by
  have hc : Continuous (fun p : (E × E) × E => directional P.ρ δ p.1.2 p.1.1 p.2) := by
    have hh : ContDiff ℝ 1 (dilate P.ρ δ) :=
      contDiff_const.mul (P.regular.comp (contDiff_id.const_smul δ⁻¹))
    exact ((hh.continuous_fderiv one_ne_zero).comp
      ((continuous_fst.comp continuous_fst).sub continuous_snd)).clm_apply
        (continuous_snd.comp continuous_fst)
  have hm : Measurable (fun p : (E × Y) × E => directional P.ρ δ (v p.1.2) p.1.1 p.2) :=
    hc.measurable.comp (((measurable_fst.comp measurable_fst).prodMk
      (hv.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
  exact kernelField ν
    (fun y x z => U.indicator (fun a => directional P.ρ δ (v y) a z) x)
    (target_meas (K := fun y => directional P.ρ δ (v y)) hU hm)
    (fun y => truncate (P.gradient_bounds (hu y) hd) hU)
    (div_nonneg P.cost_nonneg hd.le) (-Complex.I) (by simp)

def S (hU : MeasurableSet U) (δ : ℝ) :
    Lp ℂ 2 (m.prod ν) →L[ℂ] Lp ℂ 2 (m.prod ν) :=
  if hd : 0 < δ then (smoothing P ν hU hd).lift else 0

def D (hU : MeasurableSet U) (hv : Measurable v) (hu : ∀ y, ‖v y‖ ≤ 1) (δ : ℝ) :
    Lp ℂ 2 (m.prod ν) →L[ℂ] Lp ℂ 2 (m.prod ν) :=
  if hd : 0 < δ then (derivative P hU hv hu hd).lift else 0

theorem contraction (hU : MeasurableSet U) (hd : 0 < δ) (f : Lp ℂ 2 (m.prod ν)) :
    ‖S P hU δ f‖ ≤ ‖f‖ := by
  simpa only [S, dif_pos hd, one_mul] using (smoothing P ν hU hd).lift_bound f

theorem gradient (hU : MeasurableSet U) (hv : Measurable v) (hu : ∀ y, ‖v y‖ ≤ 1)
    (hd : 0 < δ) (f : Lp ℂ 2 (m.prod ν)) :
    δ * ‖D P hU hv hu δ f‖ ≤ P.cost * ‖f‖ := by
  rw [D, dif_pos hd]
  have h := mul_le_mul_of_nonneg_left ((derivative P hU hv hu hd).lift_bound f) hd.le
  rwa [← mul_assoc, mul_div_cancel₀ _ hd.ne'] at h

theorem slice_S (hU : MeasurableSet U) (hd : 0 < δ) (f : Lp ℂ 2 (m.prod ν)) :
    ∀ᵐ y ∂ν, slice (S P hU δ f) y = P.smoothOn hU δ (slice f y) := by
  rw [S, dif_pos hd, Kernel.Profile.smoothOn, dif_pos hd]
  filter_upwards [(smoothing P ν hU hd).slice_lift f] with y hy
  rw [hy]
  change (1 : ℂ) • (truncate (P.bounds hd) hU).operator (slice f y) = _
  rw [one_smul]

theorem slice_D (hU : MeasurableSet U) (hv : Measurable v) (hu : ∀ y, ‖v y‖ ≤ 1)
    (hd : 0 < δ) (f : Lp ℂ 2 (m.prod ν)) :
    ∀ᵐ y ∂ν, slice (D P hU hv hu δ f) y = P.gradientOn hU (hu y) δ (slice f y) := by
  rw [D, dif_pos hd]
  filter_upwards [(derivative P hU hv hu hd).slice_lift f] with y hy
  rw [hy, Kernel.Profile.gradientOn, dif_pos hd]
  rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] [NormedSpace ℝ E] [m.IsAddHaarMeasure] in
theorem guard_fiber [SFinite m] {f : Lp ℂ 2 (m.prod ν)}
    (hf : ∀ᵐ z ∂m.prod ν, f z ≠ 0 → Metric.ball z.1 τ ⊆ V) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂m, slice f y x ≠ 0 → Metric.ball x τ ⊆ V := by
  filter_upwards [fibers hf, slice_ae f] with y hy he
  filter_upwards [hy, he] with x hx h
  rw [h]
  exact hx

theorem symmetry (he : ∀ x, P.ρ (-x) = P.ρ x) (hU : MeasurableSet U) (hd : 0 < δ)
    (f g : Lp ℂ 2 (m.prod ν)) (hf : ∀ᵐ z ∂m.prod ν, f z ≠ 0 → Metric.ball z.1 δ ⊆ U) :
    ⟪S P hU δ f, g⟫_ℂ = ⟪f, S P hU δ g⟫_ℂ := by
  rw [inner_eq, inner_eq f]
  apply integral_congr_ae
  filter_upwards [slice_S P hU hd f, slice_S P hU hd g, guard_fiber hf] with y h k hy
  rw [h, k, P.symmetryOn he hU hd _ _ hy]

theorem exchange (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hv : Measurable v) (hu : ∀ y, ‖v y‖ ≤ 1) (hd : 0 < δ) (ht : 0 < τ)
    (f : Lp ℂ 2 (m.prod ν)) (hf : ∀ᵐ z ∂m.prod ν, f z ≠ 0 → Metric.ball z.1 τ ⊆ V) :
    S P hU δ (D P hV hv hu τ f) = D P hU hv hu δ (S P hV τ f) := by
  apply slice_ext
  filter_upwards [slice_S P hU hd (D P hV hv hu τ f), slice_D P hV hv hu ht f,
    slice_D P hU hv hu hd (S P hV τ f), slice_S P hV ht f, guard_fiber hf]
    with y h₁ h₂ h₃ h₄ hy
  rw [h₁, h₂, h₃, h₄, P.smoothOn_gradientOn P hU hV (hu y) hd ht hy]

/-- Strong convergence with a varying target region, for every product
L² vector. The exceptional sets for the slice formulas may depend on δ. -/
theorem tendsto_S {W : ℝ → Set E} (hW : ∀ δ, MeasurableSet (W δ))
    (hcover : ∀ᵐ x ∂m, ∀ᶠ δ in 𝓝[>] (0 : ℝ), x ∈ W δ)
    (f : Lp ℂ 2 (m.prod ν)) :
    Tendsto (fun δ => S P (hW δ) δ f) (𝓝[>] 0) (𝓝 f) := by
  let g (δ : ℝ) (y : Y) := ‖P.smoothOn (hW δ) δ (slice f y) - slice f y‖ ^ 2
  let b (y : Y) := 4 * ‖slice f y‖ ^ 2
  have he (δ : ℝ) (hd : 0 < δ) :
      (fun y => ‖slice (S P (hW δ) δ f - f) y‖ ^ 2) =ᵐ[ν] g δ := by
    filter_upwards [slice_ae (S P (hW δ) δ f - f), slice_ae f,
      slice_ae (S P (hW δ) δ f), fibers (Lp.coeFn_sub (S P (hW δ) δ f) f),
      slice_S P (hW δ) hd f] with y hs hf hg hy ho
    have hsub : slice (S P (hW δ) δ f - f) y = slice (S P (hW δ) δ f) y - slice f y := by
      apply Lp.ext
      filter_upwards [hs, hf, hg, hy, Lp.coeFn_sub (slice (S P (hW δ) δ f) y) (slice f y)]
        with x hx h₁ h₂ h₃ h₄
      rw [hx, h₃, h₄, Pi.sub_apply, Pi.sub_apply, h₁, h₂]
    rw [hsub, ho]
  have ht : Tendsto (fun δ => ∫ y, g δ y ∂ν) (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← integral_zero Y ℝ (μ := ν)]
    apply tendsto_integral_filter_of_dominated_convergence b _ _
      ((integrable_energy f).const_mul 4)
    · filter_upwards with y
      have h := P.tendsto_smoothOn hW (slice f y) (hcover.mono fun _ hx _ => hx)
      simpa only [zero_pow (by decide : 2 ≠ 0)] using
        (tendsto_iff_norm_sub_tendsto_zero.mp h).pow 2
    · filter_upwards [eventually_mem_nhdsWithin] with δ hd
      exact ((integrable_energy _).congr (he δ hd)).aestronglyMeasurable
    · filter_upwards [eventually_mem_nhdsWithin] with δ hd
      filter_upwards with y
      have hu := P.contractionOn (hW δ) hd (slice f y)
      unfold g b
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have ha := norm_sub_le_of_le hu (le_refl ‖slice f y‖)
      linarith only [pow_le_pow_left₀ (norm_nonneg _) ha 2]
  have hs : Tendsto (fun δ => ‖S P (hW δ) δ f - f‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with δ hd
    rw [energy_eq, integral_congr_ae (he δ hd)]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt)

end Spatial
end Billiards.BundleKernel
