import Billiards.Frame
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Unitary circle actions over a measurable position space

Jointly continuous rotations preserving a regular measure act strongly
continuously on L². The same conclusion holds on a product with an arbitrary
measurable position space when the action fixes position. The proof integrates
the squared L² distances on the fibers and uses dominated convergence. This
allows frame rotations in a chart even when the base has no chosen topology.
-/

noncomputable section

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace

namespace Billiards.FrameAction

variable {T : ℝ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

section ContinuousAction

variable [TopologicalSpace Y] [BorelSpace Y] [R1Space Y]
    [ν.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ν]

/-- Joint continuity of the point action gives strong continuity of pullback. -/
theorem strong (ψ : AddCircle T → Y → Y) (hp : ∀ t, MeasurePreserving (ψ t) ν ν)
    (hc : Continuous (Function.uncurry ψ)) (f : Lp ℂ 2 ν) :
    Continuous (fun t => Lp.compMeasurePreserving (ψ t) (hp t) f) := by
  let P : C(AddCircle T × Y, Y) := ⟨_, hc⟩
  exact (show Continuous (fun _ : AddCircle T => f) from continuous_const).compMeasurePreservingLp
    P.curry.continuous hp (by norm_num)

/-- Circle representation associated to a continuous measure-preserving action. -/
def ofContinuous (ψ : AddCircle T → Y → Y) (hp : ∀ t, MeasurePreserving (ψ t) ν ν)
    (hzero : ∀ y, ψ 0 y = y) (hadd : ∀ s t y, ψ (s + t) y = ψ s (ψ t y))
    (hc : Continuous (Function.uncurry ψ)) : Fourier.Action T (Lp ℂ 2 ν) :=
  Fourier.ofMeasurePreserving ψ hp (Eventually.of_forall hzero)
    (fun s t => Eventually.of_forall (hadd s t)) (strong ψ hp hc)

variable [AddAction (AddCircle T) Y] [ContinuousVAdd (AddCircle T) Y]
    [VAddInvariantMeasure (AddCircle T) Y ν]

/-- The same construction in terms of the standard additive action classes. -/
def circle (T : ℝ) (ν : Measure Y) [ν.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ν]
    [AddAction (AddCircle T) Y] [ContinuousVAdd (AddCircle T) Y]
    [VAddInvariantMeasure (AddCircle T) Y ν] : Fourier.Action T (Lp ℂ 2 ν) :=
  ofContinuous (fun t y => t +ᵥ y) (fun t => measurePreserving_vadd t ν)
    (zero_vadd _) add_vadd continuous_vadd

theorem circle_ae (t : AddCircle T) (f : Lp ℂ 2 ν) :
    ⇑((circle T ν).act t f) =ᵐ[ν] fun y => f (t +ᵥ y) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_vadd t ν)

end ContinuousAction

section Energy

private theorem energy (u : Lp ℂ 2 μ) {g : X → ℂ} (h : ⇑u =ᵐ[μ] g) :
    ‖u‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq u, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [real_inner_self_eq_norm_sq, hx]

/-- Squared pullback distance expressed using any common representative. -/
private theorem pull_distance (ψ : AddCircle T → X → X)
    (hp : ∀ t, MeasurePreserving (ψ t) μ μ) (u : Lp ℂ 2 μ)
    {g : X → ℂ} (h : ⇑u =ᵐ[μ] g) (t s : AddCircle T) :
    ‖Lp.compMeasurePreserving (ψ t) (hp t) u - Lp.compMeasurePreserving (ψ s) (hp s) u‖ ^ 2 =
      (∫ x, ‖g (ψ t x) - g (ψ s x)‖ ^ 2 ∂μ) ∧
    Integrable (fun x => ‖g (ψ t x) - g (ψ s x)‖ ^ 2) μ := by
  let U (a : AddCircle T) := Lp.compMeasurePreserving (ψ a) (hp a) u
  have he : ⇑(U t - U s) =ᵐ[μ] fun x => g (ψ t x) - g (ψ s x) := by
    filter_upwards [Lp.coeFn_sub (U t) (U s), Lp.coeFn_compMeasurePreserving u (hp t),
      Lp.coeFn_compMeasurePreserving u (hp s), (hp t).quasiMeasurePreserving.ae h,
      (hp s).quasiMeasurePreserving.ae h] with x hx ht hs h₁ h₂
    rw [hx, Pi.sub_apply, ht, hs, Function.comp_apply, Function.comp_apply, h₁, h₂]
  refine ⟨energy _ he, ((Lp.memLp (U t - U s)).norm.integrable_sq).congr ?_⟩
  filter_upwards [he] with x hx
  rw [hx]

end Energy

section Base

variable [SFinite μ] [SFinite ν]

/-- The identity on the base need only preserve measure. The fiber
representation supplies pointwise convergence on almost every L² section. -/
theorem product_strong (ψ : AddCircle T → Y → Y) (hp : ∀ t, MeasurePreserving (ψ t) ν ν)
    (hc : ∀ g : Lp ℂ 2 ν, Continuous fun t => Lp.compMeasurePreserving (ψ t) (hp t) g)
    (f : Lp ℂ 2 (μ.prod ν)) :
    Continuous fun t => Lp.compMeasurePreserving (Prod.map id (ψ t))
      ((MeasurePreserving.id μ).prod (hp t)) f := by
  let φ (t : AddCircle T) := Prod.map (@id X) (ψ t)
  have hφ (t : AddCircle T) : MeasurePreserving (φ t) (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).prod (hp t)
  let U (t : AddCircle T) := Lp.compMeasurePreserving (φ t) (hφ t) f
  apply continuous_iff_continuousAt.mpr
  intro s
  let D (t : AddCircle T) (x : X) := ∫ y, ‖f (x, ψ t y) - f (x, ψ s y)‖ ^ 2 ∂ν
  let B (x : X) := 4 * ∫ y, ‖f (x, y)‖ ^ 2 ∂ν
  have hf := (Lp.memLp f).norm.integrable_sq
  have hB : Integrable B μ := hf.integral_prod_left.const_mul 4
  have hD (t : AddCircle T) : Integrable (D t) μ ∧
      ‖U t - U s‖ ^ 2 = ∫ x, D t x ∂μ := by
    obtain ⟨he, hi⟩ := pull_distance φ hφ f EventuallyEq.rfl t s
    exact ⟨hi.integral_prod_left, he.trans (integral_prod _ hi)⟩
  have hs : ∀ᵐ x ∂μ, MemLp (fun y => f (x, y)) 2 ν := by
    filter_upwards [hf.prod_right_ae, (Lp.memLp f).aestronglyMeasurable.prodMk_left]
      with x hx hm
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hx
  have hlim : Tendsto (fun t => ∫ x, D t x ∂μ) (𝓝 s) (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun t => (hD t).1.aestronglyMeasurable) _ hB
    · filter_upwards [hs] with x hx
      let u := hx.toLp _
      have he (t : AddCircle T) := (pull_distance ψ hp u hx.coeFn_toLp t s).1
      have h := (((hc u).tendsto s).sub (tendsto_const_nhds (x :=
        Lp.compMeasurePreserving (ψ s) (hp s) u))).norm.pow 2
      simpa only [he, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] using h
    · apply Eventually.of_forall
      intro t
      filter_upwards [hs] with x hx
      let u := hx.toLp _
      change ‖∫ y, ‖f (x, ψ t y) - f (x, ψ s y)‖ ^ 2 ∂ν‖ ≤ 4 * ∫ y, ‖f (x, y)‖ ^ 2 ∂ν
      rw [← (pull_distance ψ hp u hx.coeFn_toLp t s).1, ← energy u hx.coeFn_toLp,
        Real.norm_of_nonneg (sq_nonneg _)]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      rw [Lp.norm_compMeasurePreserving, Lp.norm_compMeasurePreserving]
      exact le_of_eq (by ring)
  change Tendsto U (𝓝 s) (𝓝 (U s))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he (t : AddCircle T) : (∫ x, D t x ∂μ) = ‖U t - U s‖ ^ 2 := (hD t).2.symm
  simpa only [he, integral_zero, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hlim.sqrt

end Base

section Bundle

variable [TopologicalSpace Y] [BorelSpace Y] [R1Space Y]
    [ν.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ν] [SFinite ν]
    (σ : Measure X) [SFinite σ] (ψ : AddCircle T → Y → Y)
    (hp : ∀ t, MeasurePreserving (ψ t) ν ν)
    (hzero : ∀ y, ψ 0 y = y) (hadd : ∀ s t y, ψ (s + t) y = ψ s (ψ t y))
    (hc : Continuous (Function.uncurry ψ))

/-- A continuous circle action on the fiber lifts to a strongly continuous
representation on the product over any s-finite measured base. -/
def bundle : Fourier.Action T (Lp ℂ 2 (σ.prod ν)) :=
  Fourier.ofMeasurePreserving (fun t => Prod.map id (ψ t))
    (fun t => (MeasurePreserving.id σ).prod (hp t))
    (Eventually.of_forall fun p => Prod.ext rfl (hzero p.2))
    (fun s t => Eventually.of_forall fun p => Prod.ext rfl (hadd s t p.2))
    (product_strong ψ hp (strong ψ hp hc))

theorem bundle_ae (t : AddCircle T) (f : Lp ℂ 2 (σ.prod ν)) :
    ⇑((bundle σ ψ hp hzero hadd hc).act t f) =ᵐ[σ.prod ν] fun p => f (p.1, ψ t p.2) :=
  Lp.coeFn_compMeasurePreserving f ((MeasurePreserving.id σ).prod (hp t))

end Bundle

section Frame

open scoped Billiards.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (σ : Measure X) [SFinite σ] (k : Frame E)

/-- The chart rotation representation with uniform two-frames and an arbitrary
s-finite position law, including finite laws and unnormalized chart volume. -/
def stiefel : Fourier.Action (2 * π) (Lp ℂ 2 (σ.prod (Frame.stiefel k))) :=
  bundle σ Frame.rotate (Frame.stiefel_rotate k) Frame.rotate_zero Frame.rotate_add
    Frame.continuous_rotate

theorem stiefel_ae (t : AddCircle (2 * π)) (f : Lp ℂ 2 (σ.prod (Frame.stiefel k))) :
    ⇑((stiefel σ k).act t f) =ᵐ[σ.prod (Frame.stiefel k)] f ∘ Frame.phase t :=
  bundle_ae σ Frame.rotate (Frame.stiefel_rotate k) Frame.rotate_zero Frame.rotate_add
    Frame.continuous_rotate t f

theorem stiefel_strong (f : Lp ℂ 2 (σ.prod (Frame.stiefel k))) :
    Continuous (fun t => (stiefel σ k).act t f) :=
  (stiefel σ k).cont f

/-- For a finite Borel position law on a Polish space this is the same
representation as the construction using joint continuity on the product. -/
theorem agrees [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    (τ : Measure X) [IsFiniteMeasure τ] :
    stiefel τ k = Frame.stiefelAction τ k := rfl

end Frame

end Billiards.FrameAction
