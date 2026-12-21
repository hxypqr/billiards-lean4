import Billiards.PolygonFlow

/-!
# Koopman dynamics descend through the folding of the double

The equality of time evolutions is tested separately at each time or pair of
times. Strong continuity descends along the isometric pullback, independently
of the existence of a measurable section and of any separability hypotheses.
-/

open MeasureTheory Filter Function

namespace Billiards.Polygon.Folding
noncomputable section

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    {μ : Measure S} {ν : Measure X}
    {φ : ℝ → S → S} {ψ : ℝ → X → X}

variable (P : Folding ν μ ψ φ)
include P

/-- Push forward the invariant measure through the folding. -/
theorem preserve_time (D : Koopman.Dynamics ν ψ) (hm : ∀ t, Measurable (φ t))
    (t : ℝ) : MeasurePreserving (φ t) μ μ := by
  refine ⟨hm t, ?_⟩
  calc
    μ.map (φ t) = (ν.map P.fold).map (φ t) := by rw [P.preserve.map_eq]
    _ = ν.map (φ t ∘ P.fold) := Measure.map_map (hm t) P.preserve.measurable
    _ = ν.map (P.fold ∘ ψ t) := (Measure.map_congr (P.intertwine t)).symm
    _ = μ := (P.preserve.comp (D.preserve t)).map_eq

/-- The two possible orders of Koopman pullback and folding agree in L². -/
theorem pull_intertwines (D : Koopman.Dynamics ν ψ)
    (hp : ∀ t, MeasurePreserving (φ t) μ μ) (t : ℝ) (a : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving P.fold P.preserve (Lp.compMeasurePreserving (φ t) (hp t) a) =
    Lp.compMeasurePreserving (ψ t) (D.preserve t)
      (Lp.compMeasurePreserving P.fold P.preserve a) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (φ t) (hp t) a) P.preserve,
    P.preserve.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving a (hp t)),
    Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving P.fold P.preserve a) (D.preserve t),
    (D.preserve t).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving a P.preserve),
    P.intertwine t] with x h₁ h₂ h₃ h₄ ht
  rw [h₁, h₃, comp_apply, comp_apply, h₂, h₄, comp_apply, comp_apply, ht]

/-- The pullback is an isometric embedding, so continuity can be checked upstairs. -/
theorem strong (D : Koopman.Dynamics ν ψ) (hp : ∀ t, MeasurePreserving (φ t) μ μ) :
    Koopman.StronglyContinuous hp := by
  intro a
  have hi := Lp.isometry_compMeasurePreserving (E := ℂ) (p := 2) P.preserve
  apply hi.isEmbedding.isInducing.continuous_iff.mpr
  have he : (Lp.compMeasurePreserving P.fold P.preserve) ∘
      (fun t => Lp.compMeasurePreserving (φ t) (hp t) a) =
      fun t => Lp.compMeasurePreserving (ψ t) (D.preserve t)
        (Lp.compMeasurePreserving P.fold P.preserve a) :=
    funext fun t => P.pull_intertwines D hp t a
  rw [he]
  exact D.strong _

theorem zero_upstairs (D : Koopman.Dynamics ν ψ) :
    ∀ᵐ x ∂ν, φ 0 (P.fold x) = P.fold x := by
  filter_upwards [P.intertwine 0, D.zero] with x h hx
  rw [← h, hx]

theorem add_upstairs (D : Koopman.Dynamics ν ψ) (s t : ℝ) :
    ∀ᵐ x ∂ν, φ (s + t) (P.fold x) = φ s (φ t (P.fold x)) := by
  filter_upwards [P.intertwine (s + t), D.add s t,
    (D.preserve t).quasiMeasurePreserving.ae (P.intertwine s),
    P.intertwine t] with x h hst hs ht
  rw [← h, hst, hs, ht]

/-- Descent on a phase space with measurable diagonal. Only equality of
the physical time maps requires this condition. -/
theorem dynamics [MeasurableEq S] (D : Koopman.Dynamics ν ψ)
    (hm : ∀ t, Measurable (φ t)) : Koopman.Dynamics μ φ := by
  have hp := P.preserve_time D hm
  refine ⟨hp, ?_, ?_, P.strong D hp⟩
  · rw [← P.preserve.map_eq]
    exact (ae_map_iff P.preserve.measurable.aemeasurable
      (measurableSet_eq_fun (hm 0) measurable_id)).mpr (P.zero_upstairs D)
  · intro s t
    rw [← P.preserve.map_eq]
    exact (ae_map_iff P.preserve.measurable.aemeasurable
      (measurableSet_eq_fun (hm (s + t)) ((hm s).comp (hm t)))).mpr (P.add_upstairs D s t)

/-- An a.e. right inverse pulling null sets back to null sets removes even
the measurable-diagonal assumption. This is supplied by the first sheet. -/
theorem dynamics_of_section (D : Koopman.Dynamics ν ψ)
    (hm : ∀ t, Measurable (φ t)) {first : S → X}
    (hfirst : Measure.QuasiMeasurePreserving first μ ν)
    (hsec : ∀ᵐ y ∂μ, P.fold (first y) = y) : Koopman.Dynamics μ φ := by
  have hp := P.preserve_time D hm
  refine ⟨hp, ?_, ?_, P.strong D hp⟩
  · filter_upwards [hfirst.ae (P.zero_upstairs D), hsec] with y h he
    rwa [he] at h
  · intro s t
    filter_upwards [hfirst.ae (P.add_upstairs D s t), hsec] with y h he
    rwa [he] at h

end

end Billiards.Polygon.Folding

namespace Billiards.Polygon.Charts

/-- In the chart formulation the physical flow inherits its Koopman
dynamics directly from the double, without any extra assumptions on the
measurable spaces. -/
theorem dynamics {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure S} {ν : Measure X} {η : Measure Y}
    {φ : ℝ → S → S} {ψ : ℝ → X → X} {P : Folding ν μ ψ φ}
    {n : ℕ} {a : Fin (n + 1) → ℝ} {v : S → Direction}
    (B : Charts P η v a) (D : Koopman.Dynamics ν ψ) (hm : ∀ t, Measurable (φ t)) :
    Koopman.Dynamics μ φ :=
  P.dynamics_of_section D hm B.first_qmp B.section_ae

end Billiards.Polygon.Charts
