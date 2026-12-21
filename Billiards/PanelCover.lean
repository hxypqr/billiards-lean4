import Billiards.Panel

/-!
# A countable panel cover with clearance in physical coordinates
-/

noncomputable section
open Metric Set
open scoped RealInnerProductSpace
namespace Billiards.Polytope.Wall

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {Ω : Set E} {n : ι → E} {c : ι → ℝ}
    (hΩ : Ω = {x : E | ∀ i, ⟪n i, x⟫ ≤ c i}) (hn : ∀ i, ‖n i‖ = 1)
    (hne : (interior Ω).Nonempty) (hir : ∀ i, Ω ⊂ {y | ∀ j, j ≠ i → ⟪n j, y⟫ ≤ c j})

/-- The projection of either sheet or any of their seams avoids the skeleton. -/
theorem position_regular (x : (ofPresentation hΩ hn hne hir).State) :
    (ofPresentation hΩ hn hne hir).position x ∈ Ω \ skeleton Ω n c := by
  rw [regularFace_cover hΩ hn hne hir]
  obtain ⟨z, hz, f, he⟩ := x.property
  have h : (ofPresentation hΩ hn hne hir).position x = z := by
    rcases he with h | h <;> exact congrArg Prod.fst h
  rw [h]
  exact hz

variable [FiniteDimensional ℝ E] (hdim : 1 < Module.finrank ℝ E) (hb : Bornology.IsBounded Ω)

include hdim hb in
theorem radius_pos (x : (ofPresentation hΩ hn hne hir).State) :
    0 < (ofPresentation hΩ hn hne hir).radius c x :=
  regular_radius_pos hΩ hn hne hdim hb (position_regular hΩ hn hne hir x)

include hdim hb in
/-- A countable family closed under sheet exchange, with a uniform fraction
of the distance to the skeleton available around each physical position. -/
theorem countable_panels :
    let W := ofPresentation hΩ hn hne hir
    ∃ ε : ℝ, 0 < ε ∧ ∃ S : Set (Panel W), S.Countable ∧
      Panel.front ∈ S ∧ Panel.back ∈ S ∧ (∀ P ∈ S, P.flip ∈ S) ∧
      ∀ x : W.State, ball (W.position x) (ε * W.radius c x) ⊆ interior Ω ∨
        ∃ (i : ι) (p : E) (s : ℝ) (D : W.Disk i p s),
          Panel.face i p s D ∈ S ∧ dist (W.position x) p + ε * W.radius c x < s := by
  intro W
  obtain ⟨ε, hε, K, hK, hd, hcover⟩ := countable_disks hΩ hn hne hir hdim hb
  letI : Countable K := hK.to_subtype
  let f : K → Panel W := fun u =>
    .face u.val.1 u.val.2.1 u.val.2.2 (hd u.val u.property).1
  let S : Set (Panel W) := insert .front (insert .back (range f))
  have hf : Panel.front ∈ S := mem_insert _ _
  have hback : Panel.back ∈ S := mem_insert_of_mem _ (mem_insert _ _)
  have he (u : K) : f u ∈ S :=
    mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self _))
  refine ⟨ε, hε, S, ((countable_range f).insert _).insert _, hf, hback, ?_, ?_⟩
  · intro P hP
    rcases mem_insert_iff.mp hP with rfl | hP
    · exact hback
    rcases mem_insert_iff.mp hP with rfl | ⟨u, rfl⟩
    · exact hf
    · exact he u
  · intro x
    rcases hcover _ (position_regular hΩ hn hne hir x) with hi | ⟨u, hu, hm⟩
    · exact .inl hi
    · exact .inr ⟨u.1, u.2.1, u.2.2, (hd u hu).1, he ⟨u, hu⟩, hm⟩

end Billiards.Polytope.Wall
