import Billiards.Koopman
import Billiards.Velocity
import Billiards.Field

/-! # The synchronous product and invariant sections

The section argument is kept separate from the construction of the
compact intertwiner. All exceptional sets may depend on time.
-/

open Filter MeasureTheory Function

namespace Billiards

open Velocity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ : ℝ → X → X}

def diagonalFlow (φ : ℝ → X → X) (t : ℝ) (z : X × X) := (φ t z.1, φ t z.2)

def WeaklyMixing (μ : Measure X) (φ : ℝ → X → X) : Prop :=
  ErgodicFlow (μ.prod μ) (diagonalFlow φ)

variable [IsProbabilityMeasure μ]

theorem WeaklyMixing.ergodic (h : WeaklyMixing μ φ) : ErgodicFlow μ φ := by
  intro B hB hi
  have fst : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have h' : EventuallyConst (Prod.fst ⁻¹' B : Set (X × X)) (ae (μ.prod μ)) := by
    apply h _ (measurable_fst hB)
    intro t
    filter_upwards [fst.quasiMeasurePreserving.ae ((hi t).mem_iff)] with z hz
    exact propext hz
  rw [eventuallyConst_set] at h' ⊢
  rcases h' with h' | h'
  · left
    rw [← fst.map_eq]
    exact (ae_map_iff fst.aemeasurable (p := fun x => x ∈ B) hB).mpr h'
  · right
    rw [← fst.map_eq]
    exact (ae_map_iff fst.aemeasurable (p := fun x => x ∉ B) hB.compl).mpr h'

namespace Koopman.Dynamics

variable (D : Dynamics μ φ)

omit [IsProbabilityMeasure μ] in
theorem pull_constant (t : ℝ) {f : Lp ℂ 2 μ} {c : ℂ} (hc : ∀ᵐ x ∂μ, f x = c) :
    D.pull t f = f := by
  apply Lp.ext
  filter_upwards [D.pull_ae t f, (D.preserve t).quasiMeasurePreserving.ae hc, hc]
    with x hx hy hz
  exact hx.trans (hy.trans hz.symm)

variable [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]

include D in
theorem invariant_sections_constant (he : ErgodicFlow μ φ)
    {g : X → Lp ℂ 2 μ} (hg : MemLp g 2 μ)
    (hflow : ∀ t, ∀ᵐ x ∂μ, g (φ t x) = D.pull (-t) (g x))
    (hsec : ∀ᵐ x ∂μ, ∃ c : ℂ, ∀ᵐ y ∂μ, g x y = c) :
    ∃ c : ℂ, ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, g x y = c := by
  letI : MeasurableSpace (Lp ℂ 2 μ) := borel _
  letI : BorelSpace (Lp ℂ 2 μ) := ⟨rfl⟩
  let f := hg.aestronglyMeasurable.mk g
  have hfg : g =ᵐ[μ] f := hg.aestronglyMeasurable.ae_eq_mk
  have him (t : ℝ) : ∀ᵐ x ∂μ, f (φ t x) = f x := by
    filter_upwards [(D.preserve t).quasiMeasurePreserving.ae hfg, hfg,
      hflow t, hsec] with x h₁ h₂ h₃ h₄
    obtain ⟨c, hc⟩ := h₄
    exact h₁.symm.trans (h₃.trans ((D.pull_constant (-t) hc).trans h₂))
  have hk : ∃ k, f =ᵐ[μ] const X k := by
    apply exists_eventuallyEq_const_of_forall_separating IsOpen
    intro V hV
    refine eventuallyConst_set.mp (he _ (hg.aestronglyMeasurable.measurable_mk
      hV.measurableSet) ?_)
    intro t
    filter_upwards [him t] with x hx
    exact propext (show f (φ t x) ∈ V ↔ f x ∈ V by rw [hx])
  obtain ⟨k, hk⟩ := hk
  have heq : ∀ᵐ x ∂μ, g x = k := hfg.trans hk
  obtain ⟨a, ha, c, hc⟩ := (heq.and hsec).exists
  refine ⟨c, ?_⟩
  filter_upwards [heq] with x hx
  rw [hx, ← ha]
  exact hc

/-- A sectionwise constant invariant indicator is globally trivial. -/
theorem trivial_of_sections (he : ErgodicFlow μ φ)
    {B : Set (X × X)} (hB : MeasurableSet B)
    {g : X → Lp ℂ 2 μ} (hg : MemLp g 2 μ)
    (hrepr : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, g x y = B.indicator (fun _ => (1 : ℂ)) (x, y))
    (hflow : ∀ t, ∀ᵐ x ∂μ, g (φ t x) = D.pull (-t) (g x))
    (hsec : ∀ᵐ x ∂μ, ∃ c : ℂ, ∀ᵐ y ∂μ, g x y = c) :
    EventuallyConst B (ae (μ.prod μ)) := by
  obtain ⟨c, hc⟩ := D.invariant_sections_constant he hg hflow hsec
  have hh : ∀ᵐ z ∂μ.prod μ, B.indicator (fun _ => (1 : ℂ)) z = c := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (measurable_const.indicator hB) measurable_const)).mpr
    filter_upwards [hc, hrepr] with x hx hr
    filter_upwards [hx, hr] with y hy hr'
    exact hr'.symm.trans hy
  rw [eventuallyConst_set]
  by_cases hz : c = 0
  · right
    filter_upwards [hh] with z h
    intro hmem
    rw [Set.indicator_of_mem hmem, hz] at h
    exact one_ne_zero h
  · left
    filter_upwards [hh] with z h
    by_contra hmem
    rw [Set.indicator_of_notMem hmem] at h
    exact hz h.symm

end Koopman.Dynamics
end Billiards
