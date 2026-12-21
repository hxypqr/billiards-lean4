import Billiards.PolygonTable

/-!
# Propagating angular data across a flat atlas

Each overlap compares two representations of the same phase point on
a positive-area product patch. The induced identity between the angular
coefficients is proved by Fubini. Successive changes of coordinates
add their rotation angles, so closed chains give holonomy invariance.
-/

noncomputable section

open MeasureTheory Filter
open Billiards.Polygon

namespace Billiards.Cone

variable {ι X : Type*} [MeasurableSpace X] {ν : Measure X}
    {C : ι → PlaneChart ν} {i₀ i j k : ι} {a c : Direction} {H : AddSubgroup Direction}

/-- A positive-area overlap, with the two planar coordinate maps defined
on a common parameter patch. The right chart records angle `a + v` when
the left chart records angle `v`. No observable enters this definition. -/
structure Overlap (P Q : PlaneChart ν) (a : Direction) where
  U : Set ℂ
  positive : 0 < volume U
  left : ℂ → ℂ
  right : ℂ → ℂ
  left_qmp : Measure.QuasiMeasurePreserving (fun p => (left p.1, p.2))
    ((volume.restrict U).prod volume) P.phase
  right_qmp : Measure.QuasiMeasurePreserving (fun p => (right p.1, a + p.2))
    ((volume.restrict U).prod volume) Q.phase
  agree : ∀ᵐ p ∂(volume.restrict U).prod (volume : Measure Direction),
    P.place (left p.1, p.2) = Q.place (right p.1, a + p.2)

namespace Overlap

variable {P Q : PlaneChart ν}

/-- The spatial part of an oriented flat transition preserves planar area. -/
theorem rigid_preserving (a : Direction) (w : ℂ) :
    MeasurePreserving (fun z : ℂ => velocity a * z + w) volume volume := by
  let e : ℂ →ₗᵢ[ℝ] ℂ :=
    { toLinearMap := LinearMap.mulLeft ℝ (velocity a)
      norm_map' := fun z => by
        change ‖velocity a * z‖ = ‖z‖
        rw [norm_mul, norm_velocity, one_mul] }
  exact (measurePreserving_add_right volume w).comp
    (e.toLinearIsometryEquiv rfl).measurePreserving

/-- Ordinary Euclidean chart overlaps give the required parametrizations.
Both measure bounds are consequences of the rigid transition formula. -/
def ofRigid {U : Set ℂ} (ho : IsOpen U) (hne : U.Nonempty) (hl : U ⊆ P.U)
    (w : ℂ) (hr : Set.MapsTo (fun z => velocity a * z + w) U Q.U)
    (he : ∀ z ∈ U, ∀ v, P.place (z, v) = Q.place (velocity a * z + w, a + v)) :
    Overlap P Q a := by
  refine ⟨U, ho.measure_pos volume hne, id, (fun z => velocity a * z + w), ?_, ?_, ?_⟩
  · exact (MeasurePreserving.id P.phase).quasiMeasurePreserving.mono_left
      (Measure.absolutelyContinuous_of_le
        (Measure.prod_mono (Measure.restrict_mono hl le_rfl) le_rfl))
  · have h := ((rigid_preserving a w).restrict_preimage Q.isOpen.measurableSet).prod
      (measurePreserving_add_left volume a)
    exact h.quasiMeasurePreserving.mono_left
      (Measure.absolutelyContinuous_of_le
        (Measure.prod_mono (Measure.restrict_mono hr le_rfl) le_rfl))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem ho.measurableSet)] with p hp
    exact he _ hp _

/-- Read the same physical overlap in the opposite order. -/
def reverse (o : Overlap P Q a) : Overlap Q P (-a) := by
  have h := ((MeasurePreserving.id (volume.restrict o.U)).prod
    (measurePreserving_add_left volume (-a))).quasiMeasurePreserving
  refine ⟨o.U, o.positive, o.right, o.left, ?_, o.left_qmp.comp h, ?_⟩
  · simpa only [Function.comp_def, Prod.map, id_eq, add_neg_cancel_left]
      using o.right_qmp.comp h
  · filter_upwards [h.ae o.agree] with p hp
    simpa only [Prod.map, id_eq, add_neg_cancel_left] using hp.symm

/-- Comparing the two representatives gives a rotation identity for
almost every angle. Positivity in the spatial variable lets us extract
one full-measure angular slice. -/
theorem transfer (o : Overlap P Q a) {F : X → ℂ} {b d : AngleL2}
    (hb : ∀ᵐ p ∂P.phase, F (P.place p) = b p.2)
    (hd : ∀ᵐ p ∂Q.phase, F (Q.place p) = d p.2) :
    ∀ᵐ v ∂(volume : Measure Direction), d (a + v) = b v := by
  have h : ∀ᵐ p ∂(volume.restrict o.U).prod (volume : Measure Direction),
      d (a + p.2) = b p.2 := by
    filter_upwards [o.left_qmp.ae hb, o.right_qmp.ae hd, o.agree] with p hl hr he
    exact hr.symm.trans ((congrArg F he.symm).trans hl)
  letI : NeZero (volume.restrict o.U) :=
    ⟨fun he => o.positive.ne' (Measure.restrict_eq_zero.mp he)⟩
  exact (Measure.ae_ae_of_ae_prod h).exists.choose_spec

end Overlap

/-- A finite chain records its starting and ending charts and its total
angular change. Each step is witnessed by a spatial overlap. -/
inductive Chain (C : ι → PlaneChart ν) : ι → ι → Direction → Prop
  | nil (i : ι) : Chain C i i 0
  | step {i j k : ι} {a c : Direction} :
      Chain C i j a → Overlap (C j) (C k) c → Chain C i k (a + c)

namespace Chain

theorem single (o : Overlap (C i) (C j) a) : Chain C i j a := by
  simpa only [zero_add] using (Chain.nil i).step o

theorem append (p : Chain C i j a) (q : Chain C j k c) : Chain C i k (a + c) := by
  induction q with
  | nil => simpa using p
  | step _ o ih =>
    rw [← add_assoc]
    exact ih.step o

theorem reverse (p : Chain C i j a) : Chain C j i (-a) := by
  induction p with
  | nil => rw [neg_zero]; exact .nil _
  | step _ o ih =>
    rw [neg_add_rev]
    exact (single o.reverse).append ih

/-- Translations preserve angular Haar measure, so the exceptional sets
from earlier steps remain null when a new overlap is appended. -/
theorem transfer (p : Chain C i j a) {F : X → ℂ} {b : ι → AngleL2}
    (hb : ∀ i, ∀ᵐ z ∂(C i).phase, F ((C i).place z) = b i z.2) :
    ∀ᵐ v ∂(volume : Measure Direction), b j (a + v) = b i v := by
  induction p with
  | nil => simp
  | @step j k a c _ o ih =>
    have h := (measurePreserving_add_left volume a).quasiMeasurePreserving.ae
      (o.transfer (hb j) (hb k))
    filter_upwards [ih, h] with v hv he
    rw [add_comm a c, add_assoc]
    exact he.trans hv

end Chain

/-- The reachable rotations along closed overlap chains form a subgroup. -/
def loopGroup (C : ι → PlaneChart ν) (i₀ : ι) : AddSubgroup Direction where
  carrier := {a | Chain C i₀ i₀ a}
  zero_mem' := .nil _
  add_mem' := fun p q => Chain.append p q
  neg_mem' := fun p => Chain.reverse p

/-- Each chart is oriented along a chosen path from the base chart.
Every prescribed holonomy rotation is realized by a closed chain. -/
structure ConnectedCharts (C : ι → PlaneChart ν) (i₀ : ι) (H : AddSubgroup Direction) : Prop where
  paths : ∀ i, Chain C i₀ i 0
  loops : ∀ a ∈ H, Chain C i₀ i₀ a

namespace ConnectedCharts

/-- It suffices to exhibit loops for any system of generators. -/
theorem of_generators (hp : ∀ i, Chain C i₀ i 0) {s : Set Direction}
    (hs : H ≤ AddSubgroup.closure s) (hg : ∀ a ∈ s, Chain C i₀ i₀ a) :
    ConnectedCharts C i₀ H := by
  have h : AddSubgroup.closure s ≤ loopGroup C i₀ :=
    (AddSubgroup.closure_le _).mpr fun a ha => hg a ha
  exact ⟨hp, fun _ ha => h (hs ha)⟩

/-- All angular representatives agree in L². Invariance holds for
each rotation separately, with no countability requirement on H. -/
theorem propagate (hc : ConnectedCharts C i₀ H) {F : X → ℂ} {b : ι → AngleL2}
    (hb : ∀ i, ∀ᵐ p ∂(C i).phase, F ((C i).place p) = b i p.2) :
    (∀ i, b i = b i₀) ∧ ∀ a ∈ H, ∀ᵐ v ∂(volume : Measure Direction),
      b i₀ (a + v) = b i₀ v := by
  refine ⟨fun i => Lp.ext ?_, fun a ha => (hc.loops a ha).transfer hb⟩
  simpa only [EventuallyEq, zero_add] using (hc.paths i).transfer hb

end ConnectedCharts

/-- All one-step rotation angles witnessed by physical chart overlaps. -/
def angles (C : ι → PlaneChart ν) : Set Direction :=
  {a | ∃ i j, Nonempty (Overlap (C i) (C j) a)}

/-- In the orientations chosen along paths from a base chart, a single
overlap can be closed up without altering its angle. Consequently the
holonomy subgroup is precisely the subgroup generated by the overlaps. -/
theorem loopGroup_eq (hp : ∀ i, Chain C i₀ i 0) :
    loopGroup C i₀ = AddSubgroup.closure (angles C) := by
  have hchain {i j : ι} {a : Direction} (p : Chain C i j a) :
      a ∈ AddSubgroup.closure (angles C) := by
    induction p with
    | nil => exact (AddSubgroup.closure (angles C)).zero_mem
    | @step j k a c _ o ih =>
      exact (AddSubgroup.closure (angles C)).add_mem ih
        (AddSubgroup.subset_closure ⟨j, k, ⟨o⟩⟩)
  refine le_antisymm (fun _ ha => hchain (i := i₀) (j := i₀) ha)
    ((AddSubgroup.closure_le _).mpr ?_)
  rintro a ⟨i, j, ⟨o⟩⟩
  change Chain C i₀ i₀ a
  simpa only [zero_add, neg_zero, add_zero] using
    (((hp i).step o).append (hp j).reverse)

/-- For the subgroup generated by all overlaps, the oriented connecting
paths alone suffice. -/
theorem ConnectedCharts.of_angles (hp : ∀ i, Chain C i₀ i 0) :
    ConnectedCharts C i₀ (AddSubgroup.closure (angles C)) := by
  rw [← loopGroup_eq hp]
  exact ⟨hp, fun _ ha => ha⟩

end Billiards.Cone
