import Billiards.RegularFaces

/-!
# Clearance on a regular supporting face

The open disk in the supporting plane centered at a regular point, with
radius equal to its distance to the singular skeleton, stays on the same
face. In particular the chord through two regular points can be extended
in the opposite direction up to this clearance.
-/

noncomputable section

open Set Metric
open scoped RealInnerProductSpace

namespace Billiards.Polytope

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Finite ι]
    {Ω : Set E} {n : ι → E} {c : ι → ℝ} {i : ι}

/-- The disk in the active hyperplane avoids every edge. It is connected,
and its intersections with the regular face and the exterior of the table
are relatively open and disjoint. The center belongs to the face. -/
theorem regularFace_disk (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i})
    (hn : ∀ i, ‖n i‖ = 1) {p : E} (hp : p ∈ regularFace Ω n c i) :
    {y | ⟪n i, y⟫ = c i} ∩ ball p (infDist p (skeleton Ω n c)) ⊆
      regularFace Ω n c i := by
  obtain ⟨_, P⟩ := regularFace_patch hΩ hn hp
  have hne : (interior Ω).Nonempty := P.left_nonempty.mono P.left_base
  let D := {y | ⟪n i, y⟫ = c i} ∩ ball p (infDist p (skeleton Ω n c))
  have hconn : IsPreconnected D :=
    ((convex_hyperplane (innerSL ℝ (n i)).isLinear (c i)).inter (convex_ball p _)).isPreconnected
  have hclosed : IsClosed Ω := by
    rw [hΩ, setOf_forall]
    exact isClosed_iInter fun _ =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hface (y : E) (hy : y ∈ D) (h : y ∈ Ω) : y ∈ regularFace Ω n c i := by
    apply regularFace_of_active hΩ hn hne ⟨p, hp⟩ h _ hy.1
    intro hs
    have hd := mem_ball.mp hy.2
    rw [dist_comm] at hd
    exact hd.not_ge (infDist_le_dist_of_mem hs)
  have hcov : D ⊆ faceRegion n c i ∪ Ωᶜ := by
    intro y hy
    by_cases h : y ∈ Ω
    · exact Or.inl (hface y hy h).2.2
    · exact Or.inr h
  intro y hy
  apply hface y hy
  by_contra h
  have hpos : 0 < infDist p (skeleton Ω n c) :=
    dist_nonneg.trans_lt (mem_ball.mp hy.2)
  have hstart : (D ∩ faceRegion n c i).Nonempty :=
    ⟨p, ⟨hp.2.1, mem_ball_self hpos⟩, hp.2.2⟩
  obtain ⟨z, hz, hr, hout⟩ := hconn _ _ (isOpen_faceRegion n c i)
    hclosed.isOpen_compl hcov hstart ⟨y, hy, h⟩
  have hz' : z ∈ regularFace Ω n c i := by
    rw [regularFace_relative hΩ]
    exact ⟨hz.1, hr⟩
  exact hout hz'.1

/-- Extend a chord in the direction away from the second endpoint. -/
theorem regularFace_ray (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i})
    (hn : ∀ i, ‖n i‖ = 1) {p q : E} (hp : p ∈ regularFace Ω n c i)
    (hq : q ∈ regularFace Ω n c i) {t : ℝ} (ht : 0 ≤ t)
    (hd : t * dist p q < infDist p (skeleton Ω n c)) :
    p + t • (p - q) ∈ regularFace Ω n c i := by
  apply regularFace_disk hΩ hn hp
  constructor
  · change ⟪n i, p + t • (p - q)⟫ = c i
    rw [inner_add_right, real_inner_smul_right, inner_sub_right, hp.2.1, hq.2.1,
      sub_self, mul_zero, add_zero]
  · rw [mem_ball, add_comm p, dist_add_self_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht, ← dist_eq_norm]
    exact hd

end Billiards.Polytope
