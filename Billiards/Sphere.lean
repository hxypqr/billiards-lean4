import Billiards.Horizontal
import Billiards.Polytope

/-!
# The transverse sphere law from normalized surface area

Push the normalized area on the Euclidean unit sphere to the space of
coordinate functions. Orthogonal invariance gives both symmetries used
in the horizontal recovery argument. The final formulas use surface area
on the sphere itself, so they require no separate law on coordinate space.
-/

open MeasureTheory Billiards.Polytope Billiards.Horizontal
open scoped Billiards.Polytope

namespace Billiards.Sphere

noncomputable section
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "S" => Metric.sphere (0 : E) 1

/-- The coordinates of a unit vector in the transverse Euclidean space. -/
def coordinates (x : S) : ι → ℝ := x.val.ofLp

theorem coordinates_embedding : MeasurableEmbedding (coordinates (ι := ι)) :=
  (EuclideanSpace.equiv ι ℝ).toHomeomorph.measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet)

/-- The coordinate distribution of a uniform point on the transverse sphere. -/
def coordinateLaw (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  (sphericalProbability (EuclideanSpace ℝ ι)).map coordinates

instance probability [Nonempty ι] : IsProbabilityMeasure (coordinateLaw ι) :=
  Measure.isProbabilityMeasure_map coordinates_embedding.measurable.aemeasurable

/-- Every coordinate transformation lifting to an orthogonal map preserves the law. -/
theorem preserving_of_lift (f : (ι → ℝ) → (ι → ℝ)) (hf : Measurable f)
    (g : E ≃ₗᵢ[ℝ] E) (h : ∀ x : S, f (coordinates x) = (g x.val).ofLp) :
    MeasurePreserving f (coordinateLaw ι) (coordinateLaw ι) := by
  refine ⟨hf, ?_⟩
  have he : f ∘ coordinates = coordinates ∘ (fun x : S => g • x) := funext h
  have hg := measurePreserving_smul g (sphericalProbability E)
  unfold coordinateLaw
  rw [Measure.map_map hf coordinates_embedding.measurable, he,
      ← Measure.map_map coordinates_embedding.measurable hg.measurable, hg.map_eq]

theorem unit (x : S) : ∑ k, coordinates x k ^ 2 = 1 := by
  unfold coordinates
  rw [← EuclideanSpace.real_norm_sq_eq]
  simp

variable [DecidableEq ι]

/-- The unit constraint and both symmetries of the horizontal moment calculation. -/
theorem sphereLaw (ι : Type*) [Fintype ι] [DecidableEq ι] :
    SphereLaw (coordinateLaw ι) where
  unit := coordinates_embedding.ae_map_iff.mpr (Filter.Eventually.of_forall unit)
  flip i := by
    let e (j : ι) : ℝ ≃ₗᵢ[ℝ] ℝ :=
      if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
    refine preserving_of_lift _ ?_ (LinearIsometryEquiv.piLpCongrRight 2 e) ?_
    · apply measurable_pi_lambda
      intro j
      by_cases hj : j = i <;> simp only [hj, if_true, if_false] <;> fun_prop
    · intro x
      funext j
      change (if j = i then -x.val j else x.val j) = e j (x.val j)
      by_cases hj : j = i <;> simp [e, hj]
  swap i j := by
    refine preserving_of_lift _ ?_
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)) ?_
    · exact measurable_pi_lambda _ (fun k => measurable_pi_apply _)
    · intro x
      rfl

variable [Nonempty ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (b : OrthonormalBasis (Option ι) ℝ (EuclideanSpace ℝ κ))

/-- The conditional second moment with respect to normalized surface area. -/
theorem conditional_moment (i j : κ) :
    (∫ x, direction b (coordinates x) i * direction b (coordinates x) j
      ∂sphericalProbability E) =
    ((if i = j then 1 else 0) - velocity b i * velocity b j) /
      ((Fintype.card κ : ℝ) - 1) := by
  have h := Horizontal.conditional_moment (sphereLaw ι) b i j
  unfold coordinateLaw at h
  rw [coordinates_embedding.integral_map] at h
  exact h

/-- Horizontal recovery when the transverse identity holds for almost every
unit vector with respect to the normalized Euclidean sphere measure. -/
theorem horizontal_zero_of_ae {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (g : κ → G) (hX : ∑ j, velocity b j • g j = 0)
    (hY : ∀ᵐ x ∂sphericalProbability E, ∑ j, direction b (coordinates x) j • g j = 0)
    (i : κ) : g i = 0 :=
  Horizontal.horizontal_zero_of_ae (sphereLaw ι) b g hX
    (coordinates_embedding.ae_map_iff.mpr hY) i

end
end Billiards.Sphere
