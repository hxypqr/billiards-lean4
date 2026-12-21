import Billiards.RegularFaces

/-!
# Finding a regular facet near an interior point

A ball reaching the boundary before the singular skeleton meets a single
regular face at some point. The distance comparison quantifies how much
smaller the interior ball must be to fit in a disk about that point.
-/

open Metric Set
open scoped RealInnerProductSpace

namespace Billiards.Polytope

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} {n : ι → E} {c : ι → ℝ} {x p : E} {ε : ℝ}


/-- A connected ball that reaches out of the interior must meet the
boundary. The radius may be arbitrary, including zero. -/
theorem interior_ball_or_frontier (hx : x ∈ interior Ω) (r : ℝ) :
    ball x r ⊆ interior Ω ∨ ∃ p ∈ frontier Ω, dist x p < r := by
  by_cases h : ball x r ⊆ interior Ω
  · exact Or.inl h
  right
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp h
  by_contra hnone
  have outside (z : E) (hz : z ∈ ball x r) (hi : z ∉ interior Ω) :
      z ∈ (closure Ω)ᶜ := fun hc =>
    hnone ⟨z, ⟨hc, hi⟩, (dist_comm x z).trans_lt (mem_ball.mp hz)⟩
  have hcov : ball x r ⊆ interior Ω ∪ (closure Ω)ᶜ := by
    intro z hz
    exact or_iff_not_imp_left.mpr (outside z hz)
  have hr := dist_nonneg.trans_lt (mem_ball.mp hy)
  obtain ⟨z, _, hi, ho⟩ := Metric.isPreconnected_ball _ _ isOpen_interior
    isClosed_closure.isOpen_compl hcov ⟨x, mem_ball_self hr, hx⟩ ⟨y, hy, outside y hy hy'⟩
  exact ho (subset_closure (interior_subset hi))

omit [InnerProductSpace ℝ E] in
/-- A point within a strict fraction of the skeleton distance remains
quantitatively far from that skeleton, by the triangle inequality. -/
theorem infDist_lower_of_near {K : Set E} (h : dist x p < ε * infDist x K) :
    (1 - ε) * infDist x K < infDist p K := by
  linarith [infDist_le_infDist_add_dist (s := K) (x := x) (y := p)]

variable [Finite ι]

/-- At any boundary point strictly closer than the distance to the
singular set, exactly one defining facet is active. -/
theorem regularFace_of_near_frontier
    (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i}) (hn : ∀ i, ‖n i‖ = 1)
    (hne : (interior Ω).Nonempty)
    (hir : ∀ i, Ω ⊂ {y | ∀ j, j ≠ i → ⟪n j, y⟫ ≤ c j})
    (hp : p ∈ frontier Ω) (hd : dist x p < infDist x (skeleton Ω n c)) :
    ∃ i, p ∈ regularFace Ω n c i := by
  have hc : IsClosed Ω := by
    rw [hΩ, Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_le (continuous_const.inner continuous_id) continuous_const
  rw [hc.frontier_eq] at hp
  have hreg : p ∈ Ω \ skeleton Ω n c :=
    ⟨hp.1, fun hs => hd.not_ge (infDist_le_dist_of_mem hs)⟩
  rw [regularFace_cover hΩ hn hne hir] at hreg
  exact Set.mem_iUnion.mp (hreg.resolve_left hp.2)

/-- Either the ball stays in the physical interior, or a regular facet can
be reached inside the same ball. No dimension or boundedness hypothesis
is needed for this dichotomy. -/
theorem interior_ball_or_regularFace
    (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i}) (hn : ∀ i, ‖n i‖ = 1)
    (hne : (interior Ω).Nonempty)
    (hir : ∀ i, Ω ⊂ {y | ∀ j, j ≠ i → ⟪n j, y⟫ ≤ c j})
    (hx : x ∈ interior Ω) (hε : ε ≤ 1) :
    ball x (ε * infDist x (skeleton Ω n c)) ⊆ interior Ω ∨
      ∃ i p, p ∈ regularFace Ω n c i ∧ dist x p < ε * infDist x (skeleton Ω n c) := by
  rcases interior_ball_or_frontier hx (ε * infDist x (skeleton Ω n c)) with hi | ⟨p, hp, hd⟩
  · exact Or.inl hi
  obtain ⟨i, hpi⟩ := regularFace_of_near_frontier hΩ hn hne hir hp
    (hd.trans_le (mul_le_of_le_one_left infDist_nonneg hε))
  exact Or.inr ⟨i, p, hpi, hd⟩

/-- If the regular facet disks have relative radius a, then the smaller
relative radius a/(2+a) suffices to contain the entire ball at an interior
point in a single chart. -/
theorem interior_ball_or_regularFace_ball
    (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i}) (hn : ∀ i, ‖n i‖ = 1)
    (hne : (interior Ω).Nonempty)
    (hir : ∀ i, Ω ⊂ {y | ∀ j, j ≠ i → ⟪n j, y⟫ ≤ c j})
    (hx : x ∈ interior Ω) {a : ℝ} (ha : 0 < a) :
    let K := skeleton Ω n c
    let r := a / (2 + a) * infDist x K
    ball x r ⊆ interior Ω ∨
      ∃ i p, p ∈ regularFace Ω n c i ∧ dist x p < r ∧
        closedBall x r ⊆ ball p (a * infDist p K) := by
  let K := skeleton Ω n c
  let ε := a / (2 + a)
  have hden : 0 < 2 + a := by positivity
  have he : ε ≤ 1 := (div_le_one hden).mpr (by linarith)
  rcases interior_ball_or_regularFace hΩ hn hne hir hx he with hi | ⟨i, p, hp, hd⟩
  · exact Or.inl hi
  refine Or.inr ⟨i, p, hp, hd, ?_⟩
  have hrad : 2 * (ε * infDist x K) < a * infDist p K := by
    have heq : 2 * ε = a * (1 - ε) := by
      unfold ε
      field_simp
      ring
    rw [← mul_assoc, heq, mul_assoc]
    exact mul_lt_mul_of_pos_left (infDist_lower_of_near hd) ha
  intro y hy
  refine (dist_triangle y x p).trans_lt ?_
  exact (add_lt_add_of_le_of_lt (mem_closedBall.mp hy) hd).trans
    (by rwa [← two_mul])

end Billiards.Polytope
