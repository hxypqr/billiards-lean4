import Billiards.Twist
import Billiards.ZeroJet
import Billiards.Polygon
import Billiards.Product

/-!
# External results used at the spectral step

This exposition follows OpenAI's argument, which applies without
modification to polygonal billiards and the Euclidean cone surfaces
considered here. Both cited results are explicit hypotheses in Lean.
The graph and the holonomy group must belong to the same flat surface.
-/

noncomputable section
open MeasureTheory Filter Topology
namespace Billiards.Literature

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ : ℝ → X → X}

/-- The general spectral lemma in the final section of OpenAI,
*Weak mixing of triangular billiards with an irrational angle*.
The Koopman hypotheses include strong continuity. Eigenfunction
equalities hold for each fixed time with its own null set. -/
def ProductLemma (μ : Measure X) (φ : ℝ → X → X) : Prop :=
  StandardBorelSpace X → IsProbabilityMeasure μ → Koopman.Dynamics μ φ →
    (∀ (ω : ℝ) (f : Lp ℂ 2 μ), Eigenfunction μ φ ω f →
      ∃ c : ℂ, ∀ᵐ x ∂μ, f x = c) → WeaklyMixing μ φ

/-- The nonzero-frequency conclusion of either manuscript can be paired
with the cited product lemma on its own physical phase space. -/
theorem mixing_iff_of_product [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (prod : ProductLemma μ φ) (D : Koopman.Dynamics μ φ)
    (hz : ∀ ω : ℝ, ω ≠ 0 → ∀ f : Lp ℂ 2 μ, Eigenfunction μ φ ω f → f = 0) :
    WeaklyMixing μ φ ↔ Velocity.ErgodicFlow μ φ := by
  refine ⟨WeaklyMixing.ergodic, fun h => prod inferInstance inferInstance D ?_⟩
  intro ω f hf
  by_cases hw : ω = 0
  · apply h.ae_constant (Lp.stronglyMeasurable f).measurable
    intro t
    simpa only [hw, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
      using hf t
  · rw [hz ω hw f hf]
    exact ⟨0, Lp.coeFn_zero ℂ 2 μ⟩

/-- The unrotated case of Forni and Moll, arXiv 2510.18128, Corollary 4.2.
Here H is the holonomy image and G is the horizontal Sobolev graph of
triples (u, Xu, Yu) on the regular unit tangent bundle.
Only the constancy conclusion is needed. -/
def RegularKernel (μ : Measure X) (H : AddSubgroup Polygon.Direction)
    (G : Submodule ℂ (Graph.Jet (Lp ℂ 2 μ))) : Prop :=
  (∃ a ∈ H, ¬ IsOfFinAddOrder a) →
    ∀ (u y : Lp ℂ 2 μ), (u, 0, y) ∈ G → ∃ c : ℂ, ∀ᵐ x ∂μ, u x = c

variable {H : AddSubgroup Polygon.Direction} {G : Submodule ℂ (Graph.Jet (Lp ℂ 2 μ))}
    {τ : ℝ} [Fact (0 < τ)] {R : Fourier.Action τ (Lp ℂ 2 μ)}
    {D : Koopman.Dynamics μ φ} {r : X → ℝ} {hr : Measurable r} {L C : ℝ}

/-- Applying the external criterion requires a graph inclusion.
The two-scale argument provides the joint zero jet. -/
theorem constant_of_flat (fm : RegularKernel μ H G) (irr : ∃ a ∈ H, ¬ IsOfFinAddOrder a)
    (closed : IsClosed (G : Set (Graph.Jet (Lp ℂ 2 μ))))
    (M : Smoothing (D.flow 0) (Cutoff.projection μ hr L) 0 R)
    (core : M.core ⊆ G) {f : Lp ℂ 2 μ} (hf : M.koopman.Flat f) :
    ∃ c : ℂ, ∀ᵐ x ∂μ, f x = c := by
  have hin := (Submodule.span ℂ M.core).topologicalClosure_minimal
    (Submodule.span_le.mpr core) closed
  exact fm irr f 0 (hin (M.zero_jet (hb := fun p => p.support_derivative) hf))

/-- A shorter path to weak mixing on a surface with non-rational holonomy.
Both citations are separate from the geometric and analytic inputs.
The nonzero frequencies are handled by the internal argument. -/
theorem weakMixing_of_nonrational [StandardBorelSpace X] [IsProbabilityMeasure μ]
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]
    (prod : ProductLemma μ φ) (fm : RegularKernel μ H G)
    (irr : ∃ a ∈ H, ¬ IsOfFinAddOrder a)
    (closed : IsClosed (G : Set (Graph.Jet (Lp ℂ 2 μ))))
    (hlip : ∀ᵐ x ∂μ, ∀ t u, |r (φ t x) - r (φ u x)| ≤ |t - u|)
    (hC : 0 ≤ C)
    (htube : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      μ {x | r x ≤ (L + 1) * ε} ≤ ENNReal.ofReal (C * ε ^ 2))
    (M : Smoothing (D.flow 0) (Cutoff.projection μ hr L) 0 R)
    (core : M.core ⊆ G) : WeaklyMixing μ φ := by
  apply prod inferInstance inferInstance D
  intro ω f hf
  by_cases h : ω = 0
  · subst ω
    have hz := eigenfunction_rigidity D.preserve hr (D.twisted 0) hlip hC htube M.koopman hf
    exact constant_of_flat fm irr closed M core hz.1
  · have hn := eigenfunction_rigidity D.preserve hr (D.twisted ω) hlip hC htube
      (M.twist ω).koopman hf
    rw [hn.2 h]
    exact ⟨0, Lp.coeFn_zero ℂ 2 μ⟩

end Billiards.Literature
