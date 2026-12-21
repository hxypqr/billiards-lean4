import Billiards.Smoothing
import Billiards.Spectral

/-!
# The joint kernel in the closed graph

Separate from a closed subspace of triples by a continuous functional on
the quotient. Its restrictions to the two derivative slots give the test
vectors in the definition of flatness. This lets us pass from flatness to
a single graph limit with both horizontal derivatives zero.
-/

noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace Billiards
open Averages Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Flow E} {cut : ℝ → E →L[ℝ] E} {ω : ℝ}

namespace Calculus

/-- The unprojected triple corresponding to one regularized mode. -/
def modeJet (D : Calculus F cut ω) (p : Packet F cut) (j : ℤ) : Jet E :=
  let m := D.modes p
  (m.u j, m.P j + m.Q j, Complex.I • (m.P j - m.Q j))

private theorem represent (L : E →L[ℂ] ℂ) : ∃ z : E, ∀ v, ⟪v, z⟫_ℂ = conj (L v) := by
  obtain ⟨z, hz⟩ := (InnerProductSpace.toDual ℂ E).surjective L
  exact ⟨z, fun v => by rw [← hz, InnerProductSpace.toDual_apply_apply, inner_conj_symm]⟩

variable {D : Calculus F cut ω} {w : E}

theorem Flat.annihilate (hw : D.Flat w) (L : Jet E →L[ℂ] ℂ)
    (h : ∀ p j, L (D.modeJet p j) = 0) : L (w, 0, 0) = 0 := by
  let A : E →L[ℂ] Jet E := ContinuousLinearMap.inl ℂ E (E × E)
  let J : E →L[ℂ] E := ContinuousLinearMap.id ℂ E
  let B : E →L[ℂ] Jet E := (0 : E →L[ℂ] E).prod (J.prod (Complex.I • J))
  let C : E →L[ℂ] Jet E := (0 : E →L[ℂ] E).prod (J.prod (-Complex.I • J))
  obtain ⟨z, hz⟩ := represent (L.comp B)
  obtain ⟨t, ht⟩ := represent (L.comp C)
  obtain ⟨y, hy⟩ := represent (-(L.comp A))
  have hz' (j : ℤ) : L (A (D.proj j w)) = 0 := by
    have htest (p : Packet F cut) :
        ⟪(D.modes p).P j, z⟫_ℂ + ⟪(D.modes p).Q j, t⟫_ℂ =
          ⟪(D.modes p).u j, y⟫_ℂ := by
      rw [hz, ht, hy, ← map_add]
      apply congrArg
      simp only [ContinuousLinearMap.comp_apply, neg_apply,
        eq_neg_iff_add_eq_zero, ← map_add]
      have he : B ((D.modes p).P j) + C ((D.modes p).Q j) +
          A ((D.modes p).u j) = D.modeJet p j := by
        ext <;> simp [A, B, C, J, modeJet, sub_eq_add_neg]
      rw [he, h]
    have hr := hw j z t y htest
    simpa only [hy, neg_apply, ContinuousLinearMap.comp_apply,
      map_eq_zero_iff _ (starRingEnd ℂ).injective, neg_eq_zero] using hr
  have hsum : HasSum (fun _ : ℤ => (0 : ℂ)) (L (A w)) := by
    apply ((L.comp A).hasSum (D.reconstruct w)).congr_fun
    exact fun i => (hz' i).symm
  exact hsum.unique hasSum_zero

theorem Flat.zero_jet (hw : D.Flat w) (H : Submodule ℂ (Jet E))
    (hclosed : IsClosed (H : Set (Jet E)))
    (hm : ∀ p j, D.modeJet p j ∈ H) : (w, 0, 0) ∈ H := by
  letI : IsClosed (H : Set (Jet E)) := hclosed
  rw [← Submodule.Quotient.mk_eq_zero H]
  by_contra hn
  obtain ⟨L, hL⟩ := SeparatingDual.exists_eq_one (R := ℂ) hn
  have h0 := hw.annihilate (L.comp H.mkQL) fun p j => by
    change L (Submodule.Quotient.mk (D.modeJet p j)) = 0
    rw [(Submodule.Quotient.mk_eq_zero H).mpr (hm p j), map_zero]
  exact zero_ne_one (h0.symm.trans hL)

end Calculus

namespace Smoothing

variable {T : ℝ} [Fact (0 < T)] {R : Fourier.Action T E} (M : Smoothing F cut ω R)

theorem zero_jet {hb : ∀ p : Packet F cut, cut p.r p.b = 0}
    {w : E} (hw : (M.calculus hb).Flat w) :
    (w, 0, 0) ∈ (Submodule.span ℂ M.core).topologicalClosure := by
  apply hw.zero_jet _ (Submodule.span ℂ M.core).isClosed_topologicalClosure
  intro p j
  apply closure_mono (t := (Submodule.span ℂ M.core : Set (Jet E)))
    (show M.core ⊆ _ from Submodule.subset_span)
  exact M.membership p j

end Smoothing
end Billiards
