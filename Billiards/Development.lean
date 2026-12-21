import Billiards.Regular
import Billiards.Polytope

/-!
# Measure control by Euclidean development

A surviving geodesic admits a local description by a shear in position
followed by a rigid chart transition. The fiber law can describe directions
or frames. A countable chart cover and injectivity on the survival domain
allow us to sum the exact image measures without counting overlaps.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace Billiards.Development

section Flight

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace V] {v : V → E}

/-- Free flight in a developed chart. The measurable function `v` selects
the velocity from either a direction or a frame. -/
def flight (hv : Measurable v) (t : ℝ) : E × V ≃ᵐ E × V where
  toFun z := (z.1 + t • v z.2, z.2)
  invFun z := (z.1 - t • v z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := (measurable_fst.add ((hv.comp measurable_snd).const_smul t)).prodMk
    measurable_snd
  measurable_invFun := (measurable_fst.sub ((hv.comp measurable_snd).const_smul t)).prodMk
    measurable_snd

/-- Integrate the position sections at fixed velocity. Each section is
translated by the single vector `t • v w`. -/
theorem flight_preserving (hv : Measurable v) (t : ℝ) (ν : Measure V) [SFinite ν] :
    MeasurePreserving (flight hv t) (volume.prod ν) (volume.prod ν) := by
  have hm := (flight hv t).measurable
  refine ⟨hm, Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply hm hB, Measure.prod_apply_symm (hm hB), Measure.prod_apply_symm hB]
  apply lintegral_congr
  intro w
  have hs : MeasurableSet ((fun x : E => (x, w)) ⁻¹' B) :=
    (measurable_id.prodMk measurable_const) hB
  exact (measurePreserving_add_right volume (t • v w)).measure_preimage hs.nullMeasurableSet

/-- Free flight followed by a change of Euclidean coordinates and a
corresponding measurable transformation on the velocity fiber. -/
def transport (hv : Measurable v) (t : ℝ) (Q : E ≃ₗᵢ[ℝ] E) (b : E) (R : V ≃ᵐ V) :
    E × V ≃ᵐ E × V :=
  (flight hv t).trans
    ((Q.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addRight b)).prodCongr R)

theorem transport_apply (hv : Measurable v) (t : ℝ) (Q : E ≃ₗᵢ[ℝ] E) (b : E)
    (R : V ≃ᵐ V) (z : E × V) :
    transport hv t Q b R z = (Q (z.1 + t • v z.2) + b, R z.2) := rfl

theorem transport_preserving (hv : Measurable v) (t : ℝ) (Q : E ≃ₗᵢ[ℝ] E) (b : E)
    {ν : Measure V} [SFinite ν] {R : V ≃ᵐ V} (hR : MeasurePreserving R ν ν)
    (a : ℝ≥0∞) :
    MeasurePreserving (transport hv t Q b R) (a • volume.prod ν) (a • volume.prod ν) := by
  have hq := (measurePreserving_add_right volume b).comp Q.measurePreserving
  exact ((hq.prod hR).comp (flight_preserving hv t ν)).smul_measure a

/-- Orthogonal changes of frame may rotate every component, while free
flight uses only the selected velocity. -/
theorem frame_preserving [MulAction (E ≃ₗᵢ[ℝ] E) V] [MeasurableConstSMul (E ≃ₗᵢ[ℝ] E) V]
    (hv : Measurable v) (t : ℝ) (Q : E ≃ₗᵢ[ℝ] E) (b : E)
    (ν : Measure V) [SFinite ν] [SMulInvariantMeasure (E ≃ₗᵢ[ℝ] E) V ν]
    (a : ℝ≥0∞) :
    MeasurePreserving (transport hv t Q b (MeasurableEquiv.smul Q))
      (a • volume.prod ν) (a • volume.prod ν) :=
  transport_preserving hv t Q b (measurePreserving_smul Q ν) a

open Billiards.Polytope in
theorem direction_preserving [Nontrivial E] (t : ℝ) (Q : E ≃ₗᵢ[ℝ] E) (b : E)
    (a : ℝ≥0∞) :
    MeasurePreserving (transport measurable_subtype_coe t Q b (MeasurableEquiv.smul Q))
      (a • volume.prod (sphericalProbability E)) (a • volume.prod (sphericalProbability E)) :=
  frame_preserving measurable_subtype_coe t Q b (sphericalProbability E) a

end Flight

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ρ : Measure Y}
    {f : X → X} {D B : Set X}

/-- The Euclidean measure `ρ` includes the common normalization of the atlas.
Only its restrictions to the chart images are prescribed. -/
structure Chart (μ : Measure X) (ρ : Measure Y) where
  e : PartialEquiv X Y
  source : MeasurableSet e.source
  target : MeasurableSet e.target
  inverse : Measurable e.symm
  law : MeasurePreserving e (μ.restrict e.source) (ρ.restrict e.target)

namespace Chart

variable (C : Chart μ ρ)

theorem measurable_image (hs : B ⊆ C.e.source) (hb : MeasurableSet B) :
    MeasurableSet (C.e '' B) := by
  rw [C.e.image_eq_target_inter_inv_preimage hs]
  exact C.target.inter (C.inverse hb)

theorem measurable_of_image (hs : B ⊆ C.e.source) (hb : MeasurableSet (C.e '' B)) :
    MeasurableSet B := by
  rw [← C.e.injOn.preimage_image_inter hs]
  exact (C.law.measurable hb).inter C.source

theorem measure_image (hs : B ⊆ C.e.source) (hb : MeasurableSet B) :
    ρ (C.e '' B) = μ B := by
  have he := C.measurable_image hs hb
  have hi : C.e '' B ⊆ C.e.target := image_subset_iff.mpr fun _ hx => C.e.map_source (hs hx)
  have h := C.law.measure_preimage he.nullMeasurableSet
  rw [Measure.restrict_apply (C.law.measurable he), C.e.injOn.preimage_image_inter hs,
    Measure.restrict_apply he, inter_eq_self_of_subset_left hi] at h
  exact h.symm

end Chart

/-- A single developed branch of a fixed time map. The initial and final
charts need not be disjoint or come from the same sheet. -/
structure Branch (μ : Measure X) (ρ : Measure Y) (f : X → X) where
  initial : Chart μ ρ
  final : Chart μ ρ
  domain : Set X
  measurable : MeasurableSet domain
  start : domain ⊆ initial.e.source
  finish : MapsTo f domain final.e.source
  T : Y ≃ᵐ Y
  preserving : MeasurePreserving T ρ ρ
  develop : ∀ x ∈ domain, final.e (f x) = T (initial.e x)

namespace Branch

variable (P : Branch μ ρ f)

/-- Exact local image measure, including measurability of the image in the
original phase space. -/
theorem image (hs : B ⊆ P.domain) (hb : MeasurableSet B) :
    MeasurableSet (f '' B) ∧ μ (f '' B) = μ B := by
  have hstart := hs.trans P.start
  have hfinish : f '' B ⊆ P.final.e.source :=
    image_subset_iff.mpr fun _ hx => P.finish (hs hx)
  have he : P.final.e '' (f '' B) = P.T '' (P.initial.e '' B) := by
    rw [image_image, image_image]
    exact image_congr fun x hx => P.develop x (hs hx)
  have hm := P.T.measurableSet_image.mpr (P.initial.measurable_image hstart hb)
  have him := P.final.measurable_of_image hfinish (he.symm ▸ hm)
  refine ⟨him, ?_⟩
  rw [← P.final.measure_image hfinish him, he,
    ← P.preserving.measure_preimage hm.nullMeasurableSet,
    P.T.injective.preimage_image, P.initial.measure_image hstart hb]

/-- Construct a branch directly from a coordinate formula for free
transport and an invariant velocity or frame law. -/
def of_transport {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace V] {ν : Measure V} [SFinite ν] {v : V → E} {a : ℝ≥0∞}
    (C C' : Chart μ (a • (volume : Measure E).prod ν))
    (hs : MeasurableSet B) (hi : B ⊆ C.e.source) (ho : MapsTo f B C'.e.source)
    (hv : Measurable v) (t : ℝ) (Q : E ≃ₗᵢ[ℝ] E) (b : E)
    (R : V ≃ᵐ V) (hR : MeasurePreserving R ν ν)
    (he : ∀ x ∈ B, C'.e (f x) = (Q ((C.e x).1 + t • v (C.e x).2) + b, R (C.e x).2)) :
    Branch μ (a • (volume : Measure E).prod ν) f where
  initial := C
  final := C'
  domain := B
  measurable := hs
  start := hi
  finish := ho
  T := transport hv t Q b R
  preserving := transport_preserving hv t Q b hR a
  develop := he

end Branch

/-- Countable gluing on a measurable subset of the survival domain.
Injectivity is only used on that domain, for disjointness of the images.
The chart domains may overlap. -/
theorem image_of_cover {ι : Type*} [Countable ι] (hi : InjOn f D)
    (P : ι → Branch μ ρ f) (hcov : D ⊆ ⋃ i, (P i).domain)
    (hs : B ⊆ D) (hb : MeasurableSet B) :
    MeasurableSet (f '' B) ∧ μ (f '' B) = μ B := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have he : B = ∅ := eq_empty_of_subset_empty (by simpa using hs.trans hcov)
    simp [he]
  | inr h =>
    obtain ⟨k, hk⟩ := exists_surjective_nat ι
    let U := fun n => B ∩ (P (k n)).domain
    have hm : ∀ n, MeasurableSet (U n) := fun n => hb.inter (P (k n)).measurable
    have hU : ⋃ n, disjointed U n = B := by
      rw [iUnion_disjointed]
      unfold U
      rw [← inter_iUnion, hk.iUnion_comp (fun i => (P i).domain),
        inter_eq_self_of_subset_left (hs.trans hcov)]
    have hu (n : ℕ) : disjointed U n ⊆ B := (disjointed_le U n).trans inter_subset_left
    have him (n : ℕ) : MeasurableSet (f '' disjointed U n) ∧
        μ (f '' disjointed U n) = μ (disjointed U n) :=
      (P (k n)).image ((disjointed_le U n).trans inter_subset_right)
        (MeasurableSet.disjointed hm n)
    have hd : Pairwise fun i j => Disjoint (f '' disjointed U i) (f '' disjointed U j) := by
      intro i j hij
      rw [disjoint_iff_inter_eq_empty, ← hi.image_inter ((hu i).trans hs) ((hu j).trans hs),
        disjoint_iff_inter_eq_empty.mp (disjoint_disjointed U hij), Set.image_empty]
    rw [← hU, image_iUnion]
    refine ⟨MeasurableSet.iUnion fun n => (him n).1, ?_⟩
    rw [measure_iUnion hd (fun n => (him n).1),
      measure_iUnion (disjoint_disjointed U) (MeasurableSet.disjointed hm)]
    exact tsum_congr fun n => (him n).2

/-- The loss in the control bound is exactly the part of the target
outside the image of the survival domain. -/
theorem survival_measure {ι : Type*} [Countable ι] (hD : MeasurableSet D) (hf : Measurable f)
    (hi : InjOn f D) (P : ι → Branch μ ρ f) (hcov : D ⊆ ⋃ i, (P i).domain)
    (A : Set X) (hA : MeasurableSet A) : μ (D ∩ f ⁻¹' A) = μ (f '' D ∩ A) := by
  rw [← (image_of_cover hi P hcov inter_subset_left (hD.inter (hf hA))).2]
  rw [Set.image_inter_preimage]

/-- The control estimate for a fixed measurable time map. -/
theorem control {ι : Type*} [Countable ι] (hD : MeasurableSet D) (hf : Measurable f)
    (hi : InjOn f D) (P : ι → Branch μ ρ f) (hcov : D ⊆ ⋃ i, (P i).domain)
    (A : Set X) (hA : MeasurableSet A) : μ (D ∩ f ⁻¹' A) ≤ μ A := by
  rw [survival_measure hD hf hi P hcov A hA]
  exact measure_mono inter_subset_right

/-- For a second-countable manifold, a development near each surviving
point suffices. The pointwise collection need not be countable. -/
theorem control_of_local [TopologicalSpace X] [HereditarilyLindelofSpace X]
    (hD : MeasurableSet D) (hf : Measurable f) (hi : InjOn f D)
    (h : ∀ x ∈ D, ∃ P : Branch μ ρ f, x ∈ interior P.domain)
    (A : Set X) (hA : MeasurableSet A) : μ (D ∩ f ⁻¹' A) ≤ μ A := by
  have hc : D ⊆ ⋃ P : Branch μ ρ f, interior P.domain :=
    fun x hx => mem_iUnion.mpr (h x hx)
  obtain ⟨s, hs, hcov⟩ := (HereditarilyLindelofSpace.isLindelof D).elim_countable_subcover
    (fun P : Branch μ ρ f => interior P.domain) (fun _ => isOpen_interior) hc
  letI : Countable s := hs.to_subtype
  refine control hD hf hi (fun P : s => P.val) ?_ A hA
  intro x hx
  obtain ⟨P, hP, hp⟩ := mem_iUnion₂.mp (hcov hx)
  exact mem_iUnion.mpr ⟨⟨P, hP⟩, interior_subset hp⟩

section Flow

variable {φ : ℝ → X → X} {dom : ℝ → Set X} {r : X → ℝ}

omit [MeasurableSpace X] in
/-- On a survival domain, time `-t` is a left inverse for time `t`.
No inverse law is required outside the domain. -/
theorem injective_on
    (hd : ∀ x, x ∈ dom 0) (hz : ∀ x, φ 0 x = x)
    (ha : ∀ {x} s t, x ∈ dom t → x ∈ dom (s + t) → φ (s + t) x = φ s (φ t x))
    (t : ℝ) : InjOn (φ t) (dom t) := by
  have hback (x : X) (hx : x ∈ dom t) : φ (-t) (φ t x) = x := by
    rw [← ha _ _ hx (by simpa only [neg_add_cancel] using hd x), neg_add_cancel, hz]
  intro x hx y hy hxy
  exact (hback x hx).symm.trans ((congrArg (φ (-t)) hxy).trans (hback y hy))

/-- Construct a local flow using countably many developed branches at each
time. The control field follows from the image formula and the time law. -/
def localFlow {ι : Type*} [Countable ι]
    (hd : ∀ x, x ∈ dom 0) (hz : ∀ x, φ 0 x = x)
    (hseg : ∀ {x t u}, x ∈ dom t → u ∈ uIcc (0 : ℝ) t → x ∈ dom u)
    (hshift : ∀ {x} s t, x ∈ dom t → (φ t x ∈ dom s ↔ x ∈ dom (s + t)))
    (ha : ∀ {x} s t, x ∈ dom t → x ∈ dom (s + t) → φ (s + t) x = φ s (φ t x))
    (hm : ∀ t, Measurable (φ t)) (hdom : ∀ t, MeasurableSet (dom t))
    (hr : Measurable r)
    (hlip : ∀ {x} t u, x ∈ dom t → x ∈ dom u → |r (φ t x) - r (φ u x)| ≤ |t - u|)
    (hexit : ∀ {x t}, x ∉ dom t → ∀ δ : ℝ, 0 < δ →
      ∃ u, x ∈ dom u ∧ |u| ≤ |t| ∧ r (φ u x) < δ)
    (hdev : ∀ t, ∃ P : ι → Branch μ ρ (φ t), dom t ⊆ ⋃ i, (P i).domain) :
    Regular.LocalFlow μ φ r where
  dom := dom
  domain_zero := hd
  zero := hz
  segment := hseg
  shift := hshift
  add := ha
  measurable := hm
  measurable_dom := hdom
  radius := hr
  control := by
    intro t
    obtain ⟨P, hP⟩ := hdev t
    exact control (hdom t) (hm t) (injective_on hd hz ha t) P hP
  lip := hlip
  approaches := hexit

end Flow

end Billiards.Development
