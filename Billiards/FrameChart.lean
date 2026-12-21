import Billiards.PolytopeCore
import Billiards.FrameMoment

/-!
# Conditional averaging on frame charts

Multiply by the two-column covariance weight and apply the adjoint
of pullback along the first column. On functions of velocity alone
this produces the identity matrix of angular L² operators. For smooth
frame fields the divergence of the matrix is computed from the two
directional derivatives. These facts supply both the integration by
parts identity and the diagonal sections of a polytope chart.
-/

noncomputable section
open Filter MeasureTheory
open scoped RealInnerProductSpace Billiards.Polytope ENNReal
open Billiards.Polytope

namespace Billiards.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "S" => (Metric.sphere (0 : E) 1)
local notation "A" => Lp ℂ 2 (sphericalProbability E)
local notation "I" => Fin (Module.finrank ℝ E)
local notation "basisE" => stdOrthonormalBasis ℝ E

/-- Longitudinal and transverse second moments in two ambient directions. -/
def weight (a b : E) (k : Frame E) : ℝ :=
  ⟪v k, a⟫ * ⟪v k, b⟫ + ((Module.finrank ℝ E : ℝ) - 1) * ⟪w k, a⟫ * ⟪w k, b⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_weight (a b : E) : Continuous (weight a b) := by
  have hv : Continuous (v (E := E)) := continuous_subtype_val.fst
  have hw : Continuous (w (E := E)) := continuous_subtype_val.snd
  unfold weight
  exact ((hv.inner continuous_const).mul (hv.inner continuous_const)).add
    ((continuous_const.mul (hw.inner continuous_const)).mul (hw.inner continuous_const))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weight_bound (a b : E) (k : Frame E) :
    ‖weight a b k‖ ≤ ‖a‖ * ‖b‖ + ‖(Module.finrank ℝ E : ℝ) - 1‖ * ‖a‖ * ‖b‖ := by
  have hv (x : E) : ‖⟪v k, x⟫‖ ≤ ‖x‖ := by
    simpa only [norm_v, one_mul] using norm_inner_le_norm (𝕜 := ℝ) (v k) x
  have hw (x : E) : ‖⟪w k, x⟫‖ ≤ ‖x‖ := by
    simpa only [norm_w, one_mul] using norm_inner_le_norm (𝕜 := ℝ) (w k) x
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  exact add_le_add (mul_le_mul (hv a) (hv b) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (mul_le_mul_of_nonneg_left (hw a) (norm_nonneg _)) (hw b)
      (norm_nonneg _) (by positivity))

omit [FiniteDimensional ℝ E] in
private theorem integrable_column {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {h : Y → ℝ} (hh : Integrable h μ) {p : Y → E} (hm : Measurable p)
    (hp : ∀ y, ‖p y‖ = 1) (a : E) :
    Integrable (fun y => h y * ⟪p y, a⟫) μ := by
  apply hh.mul_bdd (c := ‖a‖)
    ((continuous_id.inner continuous_const).measurable.comp hm).aestronglyMeasurable
  exact Eventually.of_forall fun y => by
    simpa only [hp, one_mul, Function.comp_apply, id_eq] using norm_inner_le_norm (𝕜 := ℝ) (p y) a

/-- The weighted integral of any first-column observable is exactly its
spherical integral times the inner product of the two test directions. -/
theorem weight_integral (f : Frame E) {h : S → ℝ}
    (hh : Integrable h (sphericalProbability E)) (a b : E) :
    (∫ k, weight a b k * h (first k) ∂stiefel f) =
      ⟪a, b⟫ * (∫ x, h x ∂sphericalProbability E) := by
  let D := (Module.finrank ℝ E : ℝ) - 1
  let t (x : S) := h x * ⟪x.val, a⟫ * ⟪x.val, b⟫
  let u (k : Frame E) := h (first k) * ⟪w k, a⟫ * ⟪w k, b⟫
  have hn (x : S) : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have ht : Integrable t (sphericalProbability E) :=
    integrable_column (integrable_column hh measurable_subtype_coe hn a) measurable_subtype_coe hn b
  have hw : Measurable (w (E := E)) := continuous_second.measurable.subtype_val
  have hu : Integrable u (stiefel f) := integrable_column
    (integrable_column ((first_preserving f).integrable_comp_of_integrable hh) hw norm_w a)
    hw norm_w b
  have hcond : D * (∫ k, u k ∂stiefel f) =
      ∫ x, h x * ⟪a, b⟫ - t x ∂sphericalProbability E := by
    refine (conditional_moment f h hh a b).trans ?_
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by unfold t; ring
  rw [integral_sub (hh.mul_const _) ht, integral_mul_const] at hcond
  have hfirst : (∫ k, t (first k) ∂stiefel f) = ∫ x, t x ∂sphericalProbability E := by
    have hp := first_preserving f
    have hm : AEStronglyMeasurable t ((stiefel f).map first) := by
      rw [hp.map_eq]
      exact ht.aestronglyMeasurable
    rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq]
  have he (k : Frame E) : weight a b k * h (first k) = t (first k) + D * u k := by
    change weight a b k * h (first k) =
      h (first k) * ⟪v k, a⟫ * ⟪v k, b⟫ + D * u k
    unfold weight D u
    ring
  simp_rw [he]
  have ht' : Integrable (fun k => t (first k)) (stiefel f) :=
    (first_preserving f).integrable_comp_of_integrable ht
  rw [integral_add ht' (hu.const_mul D),
    integral_const_mul, hfirst, hcond]
  ring

/-- Pull a velocity field back to the two-frame space. Its adjoint averages
out the transverse column. -/
def pullFirst (f : Frame E) : A →L[ℂ] Lp ℂ 2 (stiefel f) :=
  (Lp.compMeasurePreservingₗᵢ ℂ first (first_preserving f)).toContinuousLinearMap

theorem pullFirst_ae (f : Frame E) (g : A) :
    ⇑(pullFirst f g) =ᵐ[stiefel f] g ∘ first :=
  Lp.coeFn_compMeasurePreserving g (first_preserving f)

private theorem weight_mem (f : Frame E) (a b : E) : MemLp (weight a b) ∞ (stiefel f) :=
  memLp_top_of_bound (continuous_weight a b).aestronglyMeasurable _
    (Eventually.of_forall (weight_bound a b))

/-- Pointwise multiplication by the bounded frame weight. -/
def multiplier (f : Frame E) (a b : E) :
    Lp ℂ 2 (stiefel f) →L[ℂ] Lp ℂ 2 (stiefel f) :=
  (ContinuousLinearMap.lsmul ℂ (E := ℂ) ℂ).holderL (stiefel f) ∞ 2 2
    (((weight_mem f a b).ofReal (K := ℂ)).toLp _)

theorem multiplier_ae (f : Frame E) (a b : E) (g : Lp ℂ 2 (stiefel f)) :
    ⇑(multiplier f a b g) =ᵐ[stiefel f] fun k => weight a b k • g k := by
  rw [multiplier, ContinuousLinearMap.holderL_apply_apply]
  refine (ContinuousLinearMap.coeFn_holder _ _ _).trans ?_
  filter_upwards [((weight_mem f a b).ofReal (K := ℂ)).coeFn_toLp] with k hk
  rw [hk]
  exact Complex.coe_smul _ _

/-- Weighted conditional average as a bounded complex-linear operator. -/
def moment (f : Frame E) (a b : E) : Lp ℂ 2 (stiefel f) →L[ℂ] A :=
  (ContinuousLinearMap.adjoint (pullFirst f)).comp (multiplier f a b)

private theorem re_L2 {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (u v : Lp ℂ 2 μ) : ⟪u, v⟫ = RCLike.re (inner ℂ u v) := by
  rw [L2.inner_def, L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
  exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_eq_re_inner ℂ _ _)

/-- Compressing the multiplier to first-column functions gives the scalar
inner product times the identity on complex angular L². -/
theorem moment_pullFirst (f : Frame E) (a b : E) (g : A) :
    moment f a b (pullFirst f g) = ⟪a, b⟫ • g := by
  apply ext_inner_left ℝ
  intro h
  rw [moment, ContinuousLinearMap.comp_apply, re_L2,
    ContinuousLinearMap.adjoint_inner_right, ← re_L2, real_inner_smul_right,
    L2.inner_def, L2.inner_def, ← weight_integral f (L2.integrable_inner (𝕜 := ℝ) h g) a b]
  apply integral_congr_ae
  filter_upwards [pullFirst_ae f h, multiplier_ae f a b (pullFirst f g), pullFirst_ae f g]
    with k hh hm hg
  rw [hh, hm, hg, real_inner_smul_right]
  rfl

theorem moment_diagonal (f : Frame E) (i j : I) (g : A) :
    moment f (basisE i) (basisE j) (pullFirst f g) = if i = j then g else 0 := by
  rw [moment_pullFirst, (basisE).inner_eq_ite]
  split <;> simp

section Columns

variable (f : Frame E)
local notation "F" => Lp ℂ 2 (stiefel f)

private theorem column_mem {p : Frame E → S} (hp : Continuous p) (a : E) :
    MemLp (fun k => ⟪(p k).val, a⟫) ∞ (stiefel f) := by
  refine memLp_top_of_bound ((continuous_subtype_val.comp hp).inner
    continuous_const).aestronglyMeasurable ‖a‖ (Eventually.of_forall fun k => ?_)
  simpa only [mem_sphere_zero_iff_norm.mp (p k).property, one_mul] using
    norm_inner_le_norm (𝕜 := ℝ) (p k).val a

/-- Multiplication by a coordinate of a unit column. -/
def coordinate {p : Frame E → S} (hp : Continuous p) (a : E) : F →L[ℂ] F :=
  (ContinuousLinearMap.lsmul ℂ (E := ℂ) ℂ).holderL (stiefel f) ∞ 2 2
    (((column_mem f hp a).ofReal (K := ℂ)).toLp _)

theorem coordinate_ae {p : Frame E → S} (hp : Continuous p) (a : E) (g : F) :
    ⇑(coordinate f hp a g) =ᵐ[stiefel f] fun k => ⟪(p k).val, a⟫ • g k := by
  rw [coordinate, ContinuousLinearMap.holderL_apply_apply]
  refine (ContinuousLinearMap.coeFn_holder _ _ _).trans ?_
  filter_upwards [((column_mem f hp a).ofReal (K := ℂ)).coeFn_toLp] with k hk
  rw [hk]
  exact Complex.coe_smul _ _

/-- Average the longitudinal derivative multiplied by the first coordinate. -/
def longitudinal (a : E) : F →L[ℂ] A :=
  (ContinuousLinearMap.adjoint (pullFirst f)).comp (coordinate f continuous_first a)

/-- The transverse derivative uses the dimension of the perpendicular space. -/
def transverse (a : E) : F →L[ℂ] A :=
  ((Module.finrank ℝ E : ℝ) - 1) •
    (ContinuousLinearMap.adjoint (pullFirst f)).comp (coordinate f continuous_second a)

/-- The weighted divergence splits into the two frame derivatives. -/
theorem split_moment (a b : E) (g : F) :
    longitudinal f a (coordinate f continuous_first b g) +
      transverse f a (coordinate f continuous_second b g) = moment f a b g := by
  let D := (Module.finrank ℝ E : ℝ) - 1
  let X := coordinate f continuous_first a (coordinate f continuous_first b g)
  let Y := coordinate f continuous_second a (coordinate f continuous_second b g)
  have he : X + D • Y = multiplier f a b g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add X (D • Y), Lp.coeFn_smul D Y,
      coordinate_ae f continuous_first a (coordinate f continuous_first b g),
      coordinate_ae f continuous_first b g,
      coordinate_ae f continuous_second a (coordinate f continuous_second b g),
      coordinate_ae f continuous_second b g, multiplier_ae f a b g]
      with k h hs hx hx' hy hy' hm
    rw [h, Pi.add_apply, hs, Pi.smul_apply, hm]
    unfold X Y
    rw [hx, hy, hx', hy', smul_smul, smul_smul, smul_smul, ← add_smul]
    unfold weight D first second
    rw [mul_assoc]
  let U := (ContinuousLinearMap.adjoint (pullFirst f)).restrictScalars ℝ
  change U X + D • U Y = U (multiplier f a b g)
  rw [← map_smul, ← map_add, he]

end Columns

open Billiards.Graph

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {U : Set E} {core : Set (Jet H)}

/-- The angular Hilbert space before forgetting the transverse column. -/
abbrev Fiber (f : Frame E) := ↥(Lp ℂ 2 (stiefel f))

/-- A local restriction to a frame chart, extended by zero outside. Core
triples are required only to represent values and the two ordinary
directional derivatives in these coordinates, on each compact test set. -/
structure Chart (f : Frame E) (U : Set E) (core : Set (Jet H)) where
  read : H →L[ℂ] Lp (Fiber f) 2 (volume : Measure E)
  smooth : ∀ z ∈ core, ∀ K : Set E, IsCompact K → K ⊆ U →
    ∃ g : E → Fiber f, ContDiff ℝ 1 g ∧ ∀ᵐ x ∂volume, x ∈ K →
      read z.1 x = g x ∧
      read z.2.1 x = ∑ j : I, coordinate f continuous_first (basisE j)
        (fderiv ℝ g x (basisE j)) ∧
      read z.2.2 x = ∑ j : I, coordinate f continuous_second (basisE j)
        (fderiv ℝ g x (basisE j))

namespace Chart

variable {f : Frame E} (B : Chart f U core)

local notation "W" => Lp A 2 (volume : Measure E)

/-- Weighted moments, applied independently at almost every position. -/
def moments (i j : I) : H →L[ℂ] W :=
  ((moment f (basisE i) (basisE j)).compLpL 2 volume).comp B.read

/-- Average the two horizontal derivative slots in the same chart. -/
def gradient (i : I) : H × H →L[ℂ] W :=
  (((longitudinal f (basisE i)).compLpL 2 volume).comp B.read).comp
    (ContinuousLinearMap.fst ℂ H H) +
  (((transverse f (basisE i)).compLpL 2 volume).comp B.read).comp
    (ContinuousLinearMap.snd ℂ H H)

theorem moments_ae (i j : I) (z : H) :
    ⇑(B.moments i j z) =ᵐ[volume] fun x => moment f (basisE i) (basisE j) (B.read z x) :=
  ContinuousLinearMap.coeFn_compLpL _ _

theorem gradient_ae (i : I) (z : H × H) :
    ⇑(B.gradient i z) =ᵐ[volume] fun x =>
      longitudinal f (basisE i) (B.read z.1 x) + transverse f (basisE i) (B.read z.2 x) := by
  let L := longitudinal f (basisE i)
  let T := transverse f (basisE i)
  let p := L.compLpL 2 volume (B.read z.1)
  let q := T.compLpL 2 volume (B.read z.2)
  change ⇑(p + q) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add p q, L.coeFn_compLpL (B.read z.1), T.coeFn_compLpL (B.read z.2)]
    with x hx hp hq
  rw [hx, Pi.add_apply]
  exact congrArg₂ (· + ·) hp hq

/-- Recover the core integration by parts identities from the two
directional derivative formulas. Passing continuous linear averages
through the spatial derivative uses the ordinary chain rule. -/
def toCoreChart : CoreChart U core := by
  refine CoreChart.ofSmooth B.moments B.gradient ?_
  intro z hz i K hc hs
  obtain ⟨g, hg, hr⟩ := B.smooth z hz K hc hs
  let L (j : I) := (moment f (basisE i) (basisE j)).restrictScalars ℝ
  refine ⟨fun j => L j ∘ g, fun j => (L j).contDiff.comp hg, ?_, ?_⟩
  · intro j
    filter_upwards [B.moments_ae i j z.1, hr] with x hx hx' hK
    rw [hx, (hx' hK).1]
    rfl
  · filter_upwards [B.gradient_ae i z.2, hr] with x hx hx' hK
    obtain ⟨_, h1, h2⟩ := hx' hK
    rw [hx, h1, h2, map_sum, map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hchain := (L j).hasFDerivAt.comp x ((hg.differentiable one_ne_zero x).hasFDerivAt)
    rw [hchain.fderiv, ContinuousLinearMap.comp_apply, split_moment]
    rfl

/-- A folded field is independent of the transverse column. Its entire
matrix of averaged sections follows from the conditional moment law. -/
theorem diagonal {z : H} {g : W}
    (h : ∀ᵐ x ∂volume, ∀ᵐ k ∂stiefel f, B.read z x k = g x (first k)) (i j : I) :
    B.moments i j z = if i = j then g else 0 := by
  apply Lp.ext
  filter_upwards [B.moments_ae i j z, h] with x hx hx'
  have he : B.read z x = pullFirst f (g x) :=
    Lp.ext (EventuallyEq.trans (g := ⇑(g x) ∘ first) hx' (pullFirst_ae f (g x)).symm)
  rw [hx, he, moment_diagonal]
  split <;> simp

/-- The local section data used by the polytope criterion now require
only the physical representative and its lift, with no moment hypothesis. -/
def sectionOfLift (z : H) {G : E × ↥(Metric.sphere (0 : E) 1) → ℂ}
    (hm : Measurable G) (g : W)
    (hg : ∀ᵐ x ∂volume, x ∈ U → ∀ᵐ v ∂sphericalProbability E, G (x, v) = g x v)
    (h : ∀ᵐ x ∂volume, ∀ᵐ k ∂stiefel f, B.read z x k = g x (first k)) :
    B.toCoreChart.Section z G where
  measurable := hm
  g := g
  represents := hg
  diagonal := B.diagonal h

/-- A jointly measurable representative and the first-column lift law alone
supply the angular sections. One diagonal entry constructs their joint
spatial L² class, so no selection of representatives in position is needed. -/
def sectionOfRepresentative (z : H) {G : E × ↥(Metric.sphere (0 : E) 1) → ℂ}
    (hm : Measurable G)
    (h : ∀ᵐ x ∂volume, ∀ᵐ k ∂stiefel f, B.read z x k = G (x, first k)) :
    B.toCoreChart.Section z G := by
  letI := nontrivial_ambient f
  let i : I := ⟨0, Module.finrank_pos⟩
  let g := B.moments i i z
  have hg : ∀ᵐ x ∂volume, ∀ᵐ u ∂sphericalProbability E, G (x, u) = g x u := by
    filter_upwards [B.moments_ae i i z, h] with x hx hx'
    let t (u : S) := G (x, u)
    have ht : Measurable t := hm.comp measurable_prodMk_left
    have hp := first_preserving f
    have ht₂ : MemLp t 2 (sphericalProbability E) := by
      rw [← hp.map_eq, memLp_map_measure_iff ht.aestronglyMeasurable hp.measurable.aemeasurable]
      exact (Lp.memLp (B.read z x)).ae_eq hx'
    have he : B.read z x = pullFirst f (ht₂.toLp t) := by
      apply Lp.ext
      filter_upwards [pullFirst_ae f (ht₂.toLp t), hx',
        hp.quasiMeasurePreserving.ae ht₂.coeFn_toLp] with k hk hk' hk''
      rw [hk, Function.comp_apply, hk'', hk']
    have hv : g x = ht₂.toLp t := by
      unfold g
      rw [hx, he, moment_diagonal, if_pos rfl]
    rw [hv]
    exact ht₂.coeFn_toLp.symm
  refine B.sectionOfLift z hm g (hg.mono fun _ hx _ => hx) ?_
  filter_upwards [h, hg] with x hx hG
  filter_upwards [hx, (first_preserving f).quasiMeasurePreserving.ae hG] with k hk hk'
  exact hk.trans hk'

end Chart
end Billiards.Frame
