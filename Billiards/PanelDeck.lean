import Billiards.Panel

/-!
# The deck involution in panel coordinates

On the interior panels the involution exchanges the sheets and keeps
the coordinates. In a facet disk it acts by a single affine reflection
on position and by its linear part on both frame vectors.
-/

noncomputable section
open Set Metric

namespace Billiards.Polytope.Wall.Panel

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [Nonempty ι] {Ω : Set E} {n : ι → E} {W : Wall Ω n}
    (f : Frame E) (h : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (hw : W.region ⊆ Ω)

/-- One rigid coordinate change works on the entire panel, including
the contact hyperplane of an unfolded disk. -/
theorem deck (P : Panel W) :
    ∃ (L : E ≃ₗᵢ[ℝ] E) (b : E), ∀ x ∈ range (win f h hb hw P).place,
      W.deck x ∈ range (win f h hb hw P.flip).place ∧
      (win f h hb hw P.flip).coord (W.deck x) =
        (L ((win f h hb hw P).coord x).1 + b,
          Frame.map L.toLinearIsometry ((win f h hb hw P).coord x).2) := by
  cases P with
  | front =>
    refine ⟨LinearIsometryEquiv.refl ℝ E, 0, ?_⟩
    rintro _ ⟨z, rfl⟩
    have he : W.deck ((win f h hb hw front).place z) =
        (win f h hb hw front.flip).place z := W.deck_first z
    rw [he]
    refine ⟨mem_range_self _, ?_⟩
    rw [Window.coord_place, Window.coord_place, add_zero]
    rfl
  | back =>
    refine ⟨LinearIsometryEquiv.refl ℝ E, 0, ?_⟩
    rintro _ ⟨z, rfl⟩
    have he : W.deck ((win f h hb hw back).place z) =
        (win f h hb hw back.flip).place z := W.deck_second z
    rw [he]
    refine ⟨mem_range_self _, ?_⟩
    rw [Window.coord_place, Window.coord_place, add_zero]
    rfl
  | face i p s D =>
    obtain ⟨L, b, hpair⟩ := D.paired
    refine ⟨L, b, ?_⟩
    rintro _ ⟨z, rfl⟩
    obtain ⟨hy, he⟩ := hpair z.1
    have hdeck : W.deck ((win f h hb hw (face i p s D)).place z) =
        (win f h hb hw (face i p s D).flip).place
          (⟨L z.1.val + b, hy⟩, Frame.map L.toLinearIsometry z.2) := he z.2
    rw [hdeck]
    refine ⟨mem_range_self _, ?_⟩
    rw [Window.coord_place, Window.coord_place]

end Billiards.Polytope.Wall.Panel
