import Billiards.PolygonTable

/-!
# Parallel extension of holonomy-invariant angular data

Choose the angular coordinate by transporting a base frame to each point.
Different path choices differ by an element of the countable holonomy group.
The angular map is measure preserving for Liouville probability, and induces
a linear isometry by pullback.
-/

noncomputable section
open MeasureTheory Filter
namespace Billiards.Cone
open Polygon

variable {ι X : Type*} [MeasurableSpace X] {ν : Measure X}
    {φ : ℝ → X → X} {H : AddSubgroup Direction}

/-- Common fixed vectors of a family of measure-preserving maps. -/
def fixedSpace (ν : Measure X) (g : ι → X → X)
    (h : ∀ i, MeasurePreserving (g i) ν ν) : Submodule ℂ (Lp ℂ 2 ν) where
  carrier := {f | ∀ i, Lp.compMeasurePreserving (g i) (h i) f = f}
  zero_mem' i := map_zero _
  add_mem' {a b} ha hb i := by rw [map_add, ha i, hb i]
  smul_mem' c f hf i := by
    change Lp.compMeasurePreservingₗᵢ ℂ (g i) (h i) (c • f) = _
    rw [map_smul]
    exact congrArg (c • ·) (hf i)

theorem fixed_iff {g : ι → X → X} {h : ∀ i, MeasurePreserving (g i) ν ν}
    {f : Lp ℂ 2 ν} : f ∈ fixedSpace ν g h ↔ ∀ i, ∀ᵐ x ∂ν, f (g i x) = f x := by
  constructor
  · intro hf i
    have he := Lp.coeFn_compMeasurePreserving f (h i)
    rw [show Lp.compMeasurePreserving (g i) (h i) f = f from hf i] at he
    exact he.symm
  · intro he i
    exact Lp.ext ((Lp.coeFn_compMeasurePreserving f (h i)).trans (he i))

abbrev angular (H : AddSubgroup Direction) :=
  fixedSpace angleProbability (fun a : H => fun v => a.val + v)
    (fun a => measurePreserving_add_left _ a.val)

abbrev invariant (D : Koopman.Dynamics ν φ) := fixedSpace ν φ D.preserve

structure Transport (ν : Measure X) (φ : ℝ → X → X) (H : AddSubgroup Direction) where
  dir : X → Direction
  preserve : MeasurePreserving dir ν angleProbability
  word : ∀ t, ∀ᵐ x ∂ν, ∃ a : H, dir (φ t x) = a.val + dir x

namespace Transport

variable (T : Transport ν φ H) (D : Koopman.Dynamics ν φ) [Countable H]

theorem extend (a : angular H) :
    Lp.compMeasurePreserving T.dir T.preserve a.val ∈ invariant D := by
  have ha : ∀ᵐ v ∂angleProbability, ∀ h : H, a.val (h.val + v) = a.val v :=
    ae_all_iff.mpr (fixed_iff.mp a.property)
  have he := Lp.coeFn_compMeasurePreserving a.val T.preserve
  refine fixed_iff.mpr fun t => ?_
  filter_upwards [he, (D.preserve t).quasiMeasurePreserving.ae he, T.word t,
    T.preserve.quasiMeasurePreserving.ae ha] with x hx ht hw hv
  obtain ⟨h, hh⟩ := hw
  rw [ht, hx, Function.comp_apply, Function.comp_apply, hh, hv h]

/-- The direction law gives the norm identity, with no choice of a trace at
the base point. -/
def parallel : angular H →ₗᵢ[ℂ] invariant D where
  toFun a := ⟨_, T.extend D a⟩
  map_add' a b := Subtype.ext (map_add (Lp.compMeasurePreservingₗᵢ ℂ T.dir T.preserve) a.val b.val)
  map_smul' c a := Subtype.ext (map_smul (Lp.compMeasurePreservingₗᵢ ℂ T.dir T.preserve) c a.val)
  norm_map' a := Lp.norm_compMeasurePreserving a.val T.preserve

theorem parallel_ae (a : angular H) :
    ⇑(T.parallel D a).val =ᵐ[ν] a.val ∘ T.dir :=
  Lp.coeFn_compMeasurePreserving a.val T.preserve

/-- A surjective extension identifies ergodicity with constancy of
holonomy-invariant angular data. -/
theorem ergodic_iff [IsProbabilityMeasure ν] (hs : Function.Surjective (T.parallel D)) :
    Velocity.ErgodicFlow ν φ ↔
    (∀ b : Direction → ℂ, MemLp b 2 angleProbability →
      (∀ a ∈ H, ∀ᵐ v ∂angleProbability, b (a + v) = b v) →
        ∃ c : ℂ, ∀ᵐ v ∂angleProbability, b v = c) := by
  constructor
  · intro he b hb hfix
    have hf : hb.toLp b ∈ angular H := by
      apply fixed_iff.mpr
      intro a
      filter_upwards [(measurePreserving_add_left angleProbability a.val).quasiMeasurePreserving.ae
        hb.coeFn_toLp, hb.coeFn_toLp, hfix a.val a.property] with v hv hv' h
      exact hv.trans (h.trans hv'.symm)
    let a : angular H := ⟨_, hf⟩
    let y := T.parallel D a
    obtain ⟨c, hc⟩ := he.ae_constant (Lp.stronglyMeasurable y.val).measurable
      (fixed_iff.mp y.property)
    have hh : ∀ᵐ v ∂ν.map T.dir, a.val v = c := by
      apply (ae_map_iff T.preserve.measurable.aemeasurable
        (measurableSet_eq_fun (Lp.stronglyMeasurable a.val).measurable measurable_const)).mpr
      exact (T.parallel_ae D a).symm.trans hc
    rw [T.preserve.map_eq] at hh
    exact ⟨c, hb.coeFn_toLp.symm.trans hh⟩
  · intro h
    apply Velocity.ergodicFlow_of_L2
    intro f hf hi
    have he : hf.toLp f ∈ invariant D := by
      apply fixed_iff.mpr
      intro t
      filter_upwards [(D.preserve t).quasiMeasurePreserving.ae hf.coeFn_toLp, hi t,
        hf.coeFn_toLp] with x h₁ h₂ h₃
      exact h₁.trans (h₂.trans h₃.symm)
    obtain ⟨a, ha⟩ := hs ⟨_, he⟩
    obtain ⟨c, hc⟩ := h a.val (Lp.memLp _) (fun v hv => fixed_iff.mp a.property ⟨v, hv⟩)
    have heq := T.parallel_ae D a
    rw [ha] at heq
    exact ⟨c, hf.coeFn_toLp.symm.trans (heq.trans (T.preserve.quasiMeasurePreserving.ae hc))⟩

end Transport
end Billiards.Cone
