import Billiards.Frame

/-!
# The velocity marginal of the uniform frame measure

Averaging over the orthogonal group identifies every invariant probability
on the unit sphere with normalized area. The two column maps of a frame are
equivariant, hence both have this law. Forgetting the transverse column
therefore preserves the prescribed position and velocity measure.
-/

noncomputable section

open MeasureTheory Billiards.Polytope Billiards.Reflection
open scoped Billiards.Polytope

namespace Billiards.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "O" => E ≃ₗᵢ[ℝ] E
local notation "S" => Metric.sphere (0 : E) 1

/-- Forget the transverse vector. -/
def first (f : Frame E) : S := ⟨v f, mem_sphere_zero_iff_norm.mpr (norm_v f)⟩

/-- Retain only the transverse vector. -/
def second (f : Frame E) : S := ⟨w f, mem_sphere_zero_iff_norm.mpr (norm_w f)⟩

theorem continuous_first : Continuous (first (E := E)) :=
  continuous_subtype_val.fst.subtype_mk _

theorem continuous_second : Continuous (second (E := E)) :=
  continuous_subtype_val.snd.subtype_mk _

theorem first_map (g : O) (f : Frame E) : first (map g.toLinearIsometry f) = g • first f := rfl

theorem second_map (g : O) (f : Frame E) : second (map g.toLinearIsometry f) = g • second f := rfl

/-- A simultaneous reflection of both frame vectors. -/
def reflect (n : E) : Frame E → Frame E := map (mirror n).toLinearIsometry

theorem first_reflect (n : E) (f : Frame E) : first (reflect n f) = mirror n • first f := rfl

theorem second_reflect (n : E) (f : Frame E) : second (reflect n f) = mirror n • second f := rfl

/-- Project at a fixed position. -/
def project {X : Type*} : X × Frame E → X × ↥S := Prod.map id first

theorem continuous_project {X : Type*} [TopologicalSpace X] :
    Continuous (project (X := X) (E := E)) :=
  continuous_fst.prodMk (continuous_first.comp continuous_snd)

theorem project_map {X Y : Type*} (a : X → Y) (g : O) (p : X × Frame E) :
    project (Prod.map a (map g.toLinearIsometry) p) =
      Prod.map a (fun x => g • x) (project p) := rfl

theorem project_reflect {X : Type*} (n : E) (p : X × Frame E) :
    project (Prod.map id (reflect n) p) =
      Prod.map id (fun x => mirror n • x) (project p) := rfl

/-- Lift a finite collision word by reflecting the two columns together. -/
def bounceFrame {ι : Type*} (n : ι → E) (f : Frame E) (word : List ι) : Frame E :=
  word.foldl (fun u i => reflect (n i) u) f

theorem bounce_columns {ι : Type*} (n : ι → E) (f : Frame E) (word : List ι) :
    v (bounceFrame n f word) = bounce n (v f) word ∧
      w (bounceFrame n f word) = bounce n (w f) word := by
  induction word generalizing f with
  | nil => exact ⟨rfl, rfl⟩
  | cons i l ih => exact ih (reflect (n i) f)

section Haar

attribute [local instance] orthogonalMS orthogonalBorel

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Average a measurable set over the orthogonal group. Left Haar invariance
makes the average independent of the starting vector, using inverse actions. -/
private theorem average (x₀ : S) (ν : Measure O) [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant ν] (μ : Measure S) [IsProbabilityMeasure μ]
    (hp : ∀ g : O, MeasurePreserving (fun x : S => g • x) μ μ)
    (s : Set S) (hs : MeasurableSet s) :
    μ s = ν {g : O | g⁻¹ • x₀ ∈ s} := by
  let B := {p : O × ↥S | p.1⁻¹ • p.2 ∈ s}
  have hB : MeasurableSet B := hs.preimage
    (continuous_fst.inv.smul continuous_snd).measurable
  have hv (g : O) : μ (Prod.mk g ⁻¹' B) = μ s :=
    (hp g⁻¹).measure_preimage hs.nullMeasurableSet
  have hu (x : S) : ν ((fun g => (g, x)) ⁻¹' B) = ν {g : O | g⁻¹ • x₀ ∈ s} := by
    let a := mirror (x.val - x₀.val)
    have ha : a • x = x₀ := Subtype.ext (Submodule.reflection_sub (by simp))
    have hpre : (fun g => (g, x)) ⁻¹' B =
        (fun g => a * g) ⁻¹' {g : O | g⁻¹ • x₀ ∈ s} := by
      ext g
      change g⁻¹ • x ∈ s ↔ (a * g)⁻¹ • x₀ ∈ s
      rw [mul_inv_rev, mul_smul, ← ha, inv_smul_smul]
    rw [hpre]
    exact (measurePreserving_mul_left ν a).measure_preimage
      (hs.preimage (continuous_inv.smul continuous_const).measurable).nullMeasurableSet
  calc
    μ s = (ν.prod μ) B := by rw [Measure.prod_apply hB]; simp [hv]
    _ = ν {g : O | g⁻¹ • x₀ ∈ s} := by rw [Measure.prod_apply_symm hB]; simp [hu]

/-- Uniqueness of the orthogonally invariant probability on the unit sphere. -/
theorem uniform_sphere (x₀ : S) (μ : Measure S) [IsProbabilityMeasure μ]
    (hp : ∀ g : O, MeasurePreserving (fun x : S => g • x) μ μ) :
    μ = sphericalProbability E := by
  haveI : Nontrivial E := ⟨x₀.val, 0, fun h => by
    have hx := mem_sphere_zero_iff_norm.mp x₀.property
    simp [h] at hx⟩
  let ν : Measure O := ((Measure.haar : Measure O) Set.univ)⁻¹ • Measure.haar
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  haveI : Measure.IsMulLeftInvariant ν := by unfold ν; infer_instance
  ext s hs
  exact (average x₀ ν μ hp s hs).trans
    (average x₀ ν (sphericalProbability E) (fun g => measurePreserving_smul g _) s hs).symm

/-- Every continuous equivariant unit vector extracted from a uniform frame
has normalized spherical area as its distribution. -/
theorem column_preserving (f : Frame E) (u : Frame E → S) (hc : Continuous u)
    (he : ∀ (g : O) (k : Frame E), u (map g.toLinearIsometry k) = g • u k) :
    MeasurePreserving u (stiefel f) (sphericalProbability E) := by
  haveI : IsProbabilityMeasure ((stiefel f).map u) :=
    Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
  refine ⟨hc.measurable, uniform_sphere (u f) _ (fun g => ?_)⟩
  have hg := stiefel_left f g
  have hm : Measurable (fun x : S => g • x) := measurable_const_smul g
  have hcomm : (fun x : S => g • x) ∘ u = u ∘ map g.toLinearIsometry :=
    (funext (he g)).symm
  refine ⟨hm, ?_⟩
  rw [Measure.map_map hm hc.measurable, hcomm, ← Measure.map_map hc.measurable hg.measurable,
    hg.map_eq]

theorem first_preserving (f : Frame E) :
    MeasurePreserving first (stiefel f) (sphericalProbability E) :=
  column_preserving f first continuous_first first_map

theorem second_preserving (f : Frame E) :
    MeasurePreserving second (stiefel f) (sphericalProbability E) :=
  column_preserving f second continuous_second second_map

theorem reflect_preserving (f : Frame E) (n : E) :
    MeasurePreserving (reflect n) (stiefel f) (stiefel f) :=
  stiefel_left f (mirror n)

theorem bounceFrame_preserving {ι : Type*} (f : Frame E) (n : ι → E) (word : List ι) :
    MeasurePreserving (fun k => bounceFrame n k word) (stiefel f) (stiefel f) := by
  induction word with
  | nil => exact MeasurePreserving.id _
  | cons i l ih => exact ih.comp (reflect_preserving f (n i))

theorem project_preserving {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] (f : Frame E) :
    MeasurePreserving project (ν.prod (stiefel f)) (ν.prod (sphericalProbability E)) :=
  (MeasurePreserving.id ν).prod (first_preserving f)

/-- The normalized position measure times the uniform frame measure. -/
def frameProbability (Ω : Set E) (f : Frame E) : Measure (↥(interior Ω) × Frame E) :=
  (positionProbability Ω).prod (stiefel f)

theorem frameProbability_probability {Ω : Set E} (hne : (interior Ω).Nonempty)
    (hb : Bornology.IsBounded Ω) (f : Frame E) :
    IsProbabilityMeasure (frameProbability Ω f) := by
  haveI := positionProbability_probability hne hb
  unfold frameProbability
  infer_instance

theorem position_finite (Ω : Set E) : IsFiniteMeasure (positionProbability Ω) := by
  constructor
  rw [positionProbability, Measure.smul_apply,
      (MeasurableEmbedding.subtype_coe isOpen_interior.measurableSet).comap_apply,
      Set.image_univ, Subtype.range_val, smul_eq_mul]
  exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) ENNReal.one_lt_top

/-- The frame lift projects to the exact phase law used in the polytope criterion. -/
theorem project_phase (Ω : Set E) (f : Frame E) :
    MeasurePreserving project (frameProbability Ω f) (phaseProbability Ω) := by
  haveI := position_finite Ω
  exact project_preserving _ f

/-- Pullback of phase observables to the frame space is an isometric embedding. -/
def phaseLift (Ω : Set E) (f : Frame E) :
    Lp ℂ 2 (phaseProbability Ω) →ₗᵢ[ℂ] Lp ℂ 2 (frameProbability Ω f) :=
  Lp.compMeasurePreservingₗᵢ ℂ project (project_phase Ω f)

theorem phaseLift_ae (Ω : Set E) (f : Frame E) (h : Lp ℂ 2 (phaseProbability Ω)) :
    ⇑(phaseLift Ω f h) =ᵐ[frameProbability Ω f] h ∘ project :=
  Lp.coeFn_compMeasurePreserving h (project_phase Ω f)

end Haar

end Billiards.Frame
