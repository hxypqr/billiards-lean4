import Billiards.Fourier
import Billiards.Polytope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Tactic.Module

/-!
# Right rotations of ordered orthonormal two-frames

A frame is a pair of orthogonal unit vectors in the ambient Euclidean space.
Right rotation mixes the two columns while a change of ambient coordinates
acts on both columns from the left. The two actions commute. For a finite
invariant measure, pullback by right rotation supplies the strongly continuous
unitary circle action used in the angular Fourier decomposition.
-/

noncomputable section

open Filter MeasureTheory Real
open scoped RealInnerProductSpace

namespace Billiards

/-- The Stiefel space of ordered orthonormal pairs in a real inner product space. -/
abbrev Frame (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  {p : E × E // ⟪p.1, p.1⟫ = 1 ∧ ⟪p.2, p.2⟫ = 1 ∧ ⟪p.1, p.2⟫ = 0}

namespace Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "A" => AddCircle (2 * π)
scoped instance circlePeriod : Fact (0 < 2 * π) := ⟨mul_pos zero_lt_two Real.pi_pos⟩

/-- The velocity column of a frame. -/
def v (f : Frame E) : E := f.val.1

/-- The transverse column of a frame. -/
def w (f : Frame E) : E := f.val.2

theorem ext {f g : Frame E} (hv : v f = v g) (hw : w f = w g) : f = g :=
  Subtype.ext (Prod.ext hv hw)

@[simp] theorem vv (f : Frame E) : ⟪v f, v f⟫ = 1 := f.property.1
@[simp] theorem ww (f : Frame E) : ⟪w f, w f⟫ = 1 := f.property.2.1
@[simp] theorem vw (f : Frame E) : ⟪v f, w f⟫ = 0 := f.property.2.2
@[simp] theorem wv (f : Frame E) : ⟪w f, v f⟫ = 0 := (real_inner_comm _ _).trans (vw f)

theorem norm_v (f : Frame E) : ‖v f‖ = 1 := by
  have h := vv f
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (v f)]

theorem norm_w (f : Frame E) : ‖w f‖ = 1 := by
  have h := ww f
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (w f)]

theorem inner_pair (f : Frame E) (a b c d : ℝ) :
    ⟪a • v f + b • w f, c • v f + d • w f⟫ = a * c + b * d := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    vv, ww, vw, wv]
  ring

/-- The positive angular convention sends the velocity towards the transverse vector. -/
def rotate (t : A) (f : Frame E) : Frame E :=
  ⟨(Angle.cos t • v f + Angle.sin t • w f,
    (-Angle.sin t) • v f + Angle.cos t • w f), by
    dsimp only
    have h := Angle.cos_sq_add_sin_sq t
    constructor
    · rw [inner_pair]
      nlinarith
    constructor
    · rw [inner_pair]
      nlinarith
    · rw [inner_pair]
      ring⟩

theorem rotate_v (t : A) (f : Frame E) :
    v (rotate t f) = Angle.cos t • v f + Angle.sin t • w f := rfl

theorem rotate_w (t : A) (f : Frame E) :
    w (rotate t f) = (-Angle.sin t) • v f + Angle.cos t • w f := rfl

@[simp] theorem rotate_zero (f : Frame E) : rotate 0 f = f := by
  have hc : Angle.cos (0 : A) = 1 := Angle.cos_zero
  have hs : Angle.sin (0 : A) = 0 := Angle.sin_zero
  apply ext <;> simp [rotate_v, rotate_w, hc, hs]

theorem rotate_add (s t : A) (f : Frame E) :
    rotate (s + t) f = rotate s (rotate t f) := by
  have hc : Angle.cos (s + t) = Angle.cos s * Angle.cos t - Angle.sin s * Angle.sin t :=
    Angle.cos_add s t
  have hs : Angle.sin (s + t) = Angle.sin s * Angle.cos t + Angle.cos s * Angle.sin t :=
    Angle.sin_add s t
  apply ext <;> simp only [rotate_v, rotate_w, hc, hs] <;> module

theorem continuous_rotate : Continuous (fun p : A × Frame E => rotate p.1 p.2) := by
  have hc : Continuous (fun t : A => Angle.cos t) := Angle.continuous_cos
  have hs : Continuous (fun t : A => Angle.sin t) := Angle.continuous_sin
  have hv : Continuous (fun p : A × Frame E => v p.2) :=
    (continuous_subtype_val.comp continuous_snd).fst
  have hw : Continuous (fun p : A × Frame E => w p.2) :=
    (continuous_subtype_val.comp continuous_snd).snd
  exact ((((hc.comp continuous_fst).smul hv).add ((hs.comp continuous_fst).smul hw)).prodMk
    (((hs.comp continuous_fst).neg.smul hv).add ((hc.comp continuous_fst).smul hw))).subtype_mk _

/-- The corresponding continuous additive action on the frame space. -/
scoped instance rotationAction : AddAction A (Frame E) where
  vadd := rotate
  zero_vadd := rotate_zero
  add_vadd := rotate_add

scoped instance continuousRotation : ContinuousVAdd A (Frame E) := ⟨continuous_rotate⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Change of ambient coordinates, applied to both frame vectors. -/
def map (L : E →ₗᵢ[ℝ] F) (f : Frame E) : Frame F :=
  ⟨(L (v f), L (w f)), by simp only [L.inner_map_map, vv, ww, vw, and_self]⟩

theorem map_rotate (L : E →ₗᵢ[ℝ] F) (t : A) (f : Frame E) :
    map L (rotate t f) = rotate t (map L f) := by
  apply ext
  · change L (v (rotate t f)) = _
    rw [rotate_v, map_add, map_smul, map_smul, rotate_v]
    rfl
  · change L (w (rotate t f)) = _
    rw [rotate_w, map_add, map_smul, map_smul, rotate_w]
    rfl

theorem continuous_map (L : E →ₗᵢ[ℝ] F) : Continuous (map L) :=
  ((L.continuous.comp continuous_subtype_val.fst).prodMk
    (L.continuous.comp continuous_subtype_val.snd)).subtype_mk _

/-- Differentiation along the lifted real angle gives the transverse column. -/
theorem deriv_v (f : Frame E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => v (rotate (u : A) f)) (w (rotate (t : A) f)) t := by
  exact ((Real.hasDerivAt_cos t).smul_const (v f)).add ((Real.hasDerivAt_sin t).smul_const (w f))

theorem deriv_w (f : Frame E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => w (rotate (u : A) f)) (-v (rotate (t : A) f)) t := by
  rw [rotate_v, neg_add, ← neg_smul, ← neg_smul]
  exact ((Real.hasDerivAt_sin t).neg.smul_const (v f)).add ((Real.hasDerivAt_cos t).smul_const (w f))

section Position

variable {X : Type*}

/-- The position remains fixed during right rotation. -/
def phase (t : A) (p : X × Frame E) : X × Frame E := (p.1, rotate t p.2)

@[simp] theorem phase_zero (p : X × Frame E) : phase 0 p = p := by simp [phase]

theorem phase_add (s t : A) (p : X × Frame E) : phase (s + t) p = phase s (phase t p) :=
  Prod.ext rfl (rotate_add s t p.2)

theorem phase_map {Y : Type*} (g : X → Y) (L : E →ₗᵢ[ℝ] F) (t : A) (p : X × Frame E) :
    Prod.map g (map L) (phase t p) = phase t (Prod.map g (map L) p) :=
  Prod.ext rfl (map_rotate L t p.2)

theorem continuous_phase [TopologicalSpace X] :
    Continuous (fun p : A × (X × Frame E) => phase p.1 p.2) :=
  continuous_snd.fst.prodMk (continuous_rotate.comp
    (continuous_fst.prodMk continuous_snd.snd))

end Position

/-- Closedness of the Gram matrix constraints gives a Polish frame space. -/
scoped instance framePolish [PolishSpace E] : PolishSpace (Frame E) := by
  have h (f g : E × E → E) (hf : Continuous f) (hg : Continuous g) (r : ℝ) :
      IsClosed {x | ⟪f x, g x⟫ = r} := isClosed_eq (hf.inner hg) continuous_const
  exact ((h _ _ continuous_fst continuous_fst 1).inter
    ((h _ _ continuous_snd continuous_snd 1).inter
      (h _ _ continuous_fst continuous_snd 0))).polishSpace

section Measure

variable [MeasurableSpace E] [BorelSpace E] [PolishSpace E]
variable {μ : Measure (Frame E)} [IsFiniteMeasure μ]

/-- The unitary representation on the frame fiber for any finite invariant measure. -/
def action (hp : ∀ t, MeasurePreserving (rotate t) μ μ) :
    Fourier.Action (2 * π) (Lp ℂ 2 μ) := by
  refine Fourier.ofMeasurePreserving rotate hp (Eventually.of_forall rotate_zero)
    (fun s t => Eventually.of_forall (rotate_add s t)) ?_
  intro f
  let R : C(A × Frame E, Frame E) := ⟨_, continuous_rotate⟩
  exact (show Continuous (fun _ : A => f) from continuous_const).compMeasurePreservingLp
    R.curry.continuous hp (by norm_num)

theorem action_ae (hp : ∀ t, MeasurePreserving (rotate t) μ μ) (t : A) (f : Lp ℂ 2 μ) :
    ⇑((action hp).act t f) =ᵐ[μ] f ∘ rotate t :=
  Lp.coeFn_compMeasurePreserving f (hp t)

variable {X : Type*} [MeasurableSpace X]

omit [BorelSpace E] [PolishSpace E] in
theorem phase_preserving (ν : Measure X) [IsFiniteMeasure ν]
    (hp : ∀ t, MeasurePreserving (rotate t) μ μ) (t : A) :
    MeasurePreserving (phase t) (ν.prod μ) (ν.prod μ) :=
  (MeasurePreserving.id ν).prod (hp t)

variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    {ρ : Measure (X × Frame E)} [IsFiniteMeasure ρ]

/-- Pullback on the full position and frame space, for a finite invariant law. -/
def phaseAction (hp : ∀ t, MeasurePreserving (phase t) ρ ρ) :
    Fourier.Action (2 * π) (Lp ℂ 2 ρ) := by
  refine Fourier.ofMeasurePreserving phase hp (Eventually.of_forall phase_zero)
    (fun s t => Eventually.of_forall (phase_add s t)) ?_
  intro f
  let R : C(A × (X × Frame E), X × Frame E) := ⟨_, continuous_phase⟩
  exact (show Continuous (fun _ : A => f) from continuous_const).compMeasurePreservingLp
    R.curry.continuous hp (by norm_num)

theorem phaseAction_ae (hp : ∀ t, MeasurePreserving (phase t) ρ ρ)
    (t : A) (f : Lp ℂ 2 ρ) :
    ⇑((phaseAction hp).act t f) =ᵐ[ρ] f ∘ phase t :=
  Lp.coeFn_compMeasurePreserving f (hp t)

end Measure

section Stiefel

open scoped Billiards.Polytope
open Billiards.Polytope

local notation "O" => E ≃ₗᵢ[ℝ] E

/-- Evaluate an orthogonal change of coordinates at a fixed reference frame. -/
def orbit (f : Frame E) (g : O) : Frame E := map g.toLinearIsometry f

theorem continuous_orbit (f : Frame E) : Continuous (orbit f) :=
  ((continuous_evaluation (v f)).prodMk (continuous_evaluation (w f))).subtype_mk _

/-- The first reflection aligns the velocities. A second reflection fixes
the common velocity and aligns the transverse columns. -/
theorem transitive (f k : Frame E) : ∃ g : O, orbit f g = k := by
  let a := Reflection.mirror (v f - v k)
  have ha : a (v f) = v k :=
    Submodule.reflection_sub ((norm_v f).trans (norm_v k).symm)
  let b := Reflection.mirror (a (w f) - w k)
  have hbw : b (a (w f)) = w k := Submodule.reflection_sub (by rw [a.norm_map, norm_w, norm_w])
  have hbv : b (v k) = v k := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, wv,
      ← ha, a.inner_map_map, wv, sub_zero]
  refine ⟨b * a, ext ?_ hbw⟩
  change b (a (v f)) = _
  rw [ha, hbv]

variable [FiniteDimensional ℝ E]

local instance orthogonalMS : MeasurableSpace O := borel O
local instance orthogonalBorel : BorelSpace O := ⟨rfl⟩

private def groupLaw : Measure O :=
  ((Measure.haar : Measure O) Set.univ)⁻¹ • (Measure.haar : Measure O)

local instance groupProbability : IsProbabilityMeasure (groupLaw (E := E)) := by
  unfold groupLaw
  infer_instance

local instance groupHaar : Measure.IsHaarMeasure (groupLaw (E := E)) := by
  exact Measure.IsHaarMeasure.smul Measure.haar
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (ENNReal.inv_ne_top.mpr (NeZero.ne _))

private theorem right_preserving (g : O) :
    MeasurePreserving (fun a : O => a * g) groupLaw groupLaw := by
  have h : Measurable (fun a : O => a * g) := (continuous_id.mul continuous_const).measurable
  haveI : IsProbabilityMeasure ((groupLaw (E := E)).map (fun a => a * g)) :=
    Measure.isProbabilityMeasure_map h.aemeasurable
  exact ⟨h, Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- Normalized Stiefel measure as the image of probability Haar measure on O(E).
A reference frame supplies the dimension condition. -/
def stiefel (f : Frame E) : Measure (Frame E) := groupLaw.map (orbit f)

instance stiefel_probability (f : Frame E) : IsProbabilityMeasure (stiefel f) :=
  Measure.isProbabilityMeasure_map (continuous_orbit f).measurable.aemeasurable

/-- Independence of the reference frame follows from right Haar invariance. -/
theorem stiefel_eq (f k : Frame E) : stiefel f = stiefel k := by
  obtain ⟨g, rfl⟩ := transitive k f
  have he : orbit (orbit k g) = orbit k ∘ (fun a : O => a * g) := rfl
  unfold stiefel
  rw [he, ← Measure.map_map (continuous_orbit k).measurable (right_preserving g).measurable,
    (right_preserving g).map_eq]

theorem stiefel_left (f : Frame E) (g : O) :
    MeasurePreserving (map g.toLinearIsometry) (stiefel f) (stiefel f) := by
  have h := (continuous_map g.toLinearIsometry).measurable
  have hg := measurePreserving_mul_left groupLaw g
  have he : map g.toLinearIsometry ∘ orbit f = orbit f ∘ (fun a => g * a) := rfl
  refine ⟨h, ?_⟩
  unfold stiefel
  rw [Measure.map_map h (continuous_orbit f).measurable, he,
    ← Measure.map_map (continuous_orbit f).measurable hg.measurable, hg.map_eq]

/-- Right rotations preserve the Stiefel probability measure. -/
theorem stiefel_rotate (f : Frame E) (t : A) :
    MeasurePreserving (rotate t) (stiefel f) (stiefel f) := by
  have h : Measurable (rotate (E := E) t) :=
    (continuous_rotate.comp (continuous_const.prodMk continuous_id)).measurable
  have he : rotate t ∘ orbit f = orbit (rotate t f) :=
    funext fun g => (map_rotate g.toLinearIsometry t f).symm
  refine ⟨h, ?_⟩
  unfold stiefel
  rw [Measure.map_map h (continuous_orbit f).measurable, he]
  exact stiefel_eq _ _

/-- Concrete Fourier action on a position space times a uniform frame. -/
def stiefelAction {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X]
    [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν] (f : Frame E) :
    Fourier.Action (2 * π) (Lp ℂ 2 (ν.prod (stiefel f))) :=
  phaseAction (phase_preserving ν (stiefel_rotate f))

theorem stiefelAction_ae {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X]
    [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν] (f : Frame E) (t : A)
    (h : Lp ℂ 2 (ν.prod (stiefel f))) :
    ⇑((stiefelAction ν f).act t h) =ᵐ[ν.prod (stiefel f)] h ∘ phase t :=
  phaseAction_ae (phase_preserving ν (stiefel_rotate f)) t h

end Stiefel

end Frame
end Billiards
