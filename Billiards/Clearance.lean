import Billiards.WallMeasure
import Billiards.FaceRay
import Billiards.InteriorBall

/-!
# A uniform linear scale for regular polytope charts

From a reference point q on each facet extend the ray through p by a
fraction of the distance to the skeleton. The extended point still lies
in the facet. Affinity gives a uniform lower bound for every other slack.
-/

noncomputable section
open Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace Billiards.Polytope

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι]
    {Ω : Set E} {n : ι → E} {c : ι → ℝ}
    (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i}) (hn : ∀ i, ‖n i‖ = 1)
    (hne : (interior Ω).Nonempty) (hir : ∀ i, Ω ⊂ {y | ∀ j, j ≠ i → ⟪n j, y⟫ ≤ c j})
    (hdim : 1 < Module.finrank ℝ E) (hb : Bornology.IsBounded Ω)

include hΩ hn hne hdim hb in
theorem regular_radius_pos {x : E} (hx : x ∈ Ω \ skeleton Ω n c) :
    0 < infDist x (skeleton Ω n c) := by
  have hc : IsClosed Ω := by
    rw [hΩ, setOf_forall]
    exact isClosed_iInter fun _ => isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hs : IsClosed (skeleton Ω n c) := by
    apply isClosed_iUnion_of_finite
    intro ij
    exact hc.inter ((isClosed_eq (continuous_const.inner continuous_id) continuous_const).inter
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const))
  rw [← infDist_pos_iff_notMem_closure
    (skeleton_nonempty hΩ hdim hn hb (hne.mono interior_subset)), hs.closure_eq]
  exact hx.2

include hΩ hn hne hir hdim hb in
theorem uniform_slack :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i p, p ∈ regularFace Ω n c i → ∀ j, j ≠ i →
      δ * infDist p (skeleton Ω n c) < c j - ⟪n j, p⟫ := by
  choose q hq using fun i => regularFace_nonempty hΩ hn hne (hir i)
  have hs : ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ i j, j ≠ i → m < c j - ⟪n j, q i⟫ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : j ≠ i
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
        (sub_pos.mpr ((hq i).2.2 j hij)))] with m h _
      exact h
    · exact Eventually.of_forall fun _ h => (hij h).elim
  obtain ⟨m, hm, hu⟩ := ((show ∀ᶠ m in 𝓝[>] (0 : ℝ), 0 < m from self_mem_nhdsWithin).and hs).exists
  obtain ⟨D, hD, hd⟩ := (isBounded_iff_exists_ge 1).mp hb
  have hD' : 0 < D := by linarith
  refine ⟨m / (4 * D), by positivity, ?_⟩
  intro i p hp j hij
  let ρ := infDist p (skeleton Ω n c)
  have hρ : 0 < ρ := regular_radius_pos hΩ hn hne hdim hb
    ⟨hp.1, disjoint_left.mp (regularFace_disjoint_skeleton Ω n c i) hp⟩
  obtain ⟨z, hz⟩ := skeleton_nonempty hΩ hdim hn hb (hne.mono interior_subset)
  have hρ' : ρ ≤ D := (infDist_le_dist_of_mem hz).trans
    (hd hp.1 ((mem_skeleton_iff hΩ hn hne).mp hz).1)
  let t := ρ / (2 * D)
  have ht : 0 < t := by unfold t; positivity
  have hte : t * D = ρ / 2 := by unfold t; field_simp
  have ht' : t ≤ 1 := by unfold t; rw [div_le_iff₀ (by positivity : 0 < 2 * D)]; linarith
  have hstep : t * dist p (q i) < ρ := by
    apply (mul_le_mul_of_nonneg_left (hd hp.1 (hq i).1) ht.le).trans_lt
    linarith
  have hy := (regularFace_ray hΩ hn hp (hq i) ht.le hstep).2.2 j hij
  rw [inner_add_right, real_inner_smul_right, inner_sub_right] at hy
  have hscale : 2 * (m / (4 * D) * ρ) = t * m := by unfold t; field_simp; norm_num
  change m / (4 * D) * ρ < _
  nlinarith [mul_lt_mul_of_pos_left (hu i j hij) ht,
    mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr (hp.2.2 j hij).le)]

namespace Wall

include hdim hb in
/-- A facet patch with a uniform radius factor, and no second facet even
on its closed ball. -/
theorem uniform_disks :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i p, p ∈ regularFace Ω n c i →
      let R := δ * infDist p (skeleton Ω n c)
      (ofPresentation hΩ hn hne hir).Disk i p R ∧ closedBall p R ⊆ faceRegion n c i := by
  obtain ⟨δ, hδ, hs⟩ := uniform_slack hΩ hn hne hir hdim hb
  refine ⟨δ, hδ, ?_⟩
  intro i p hp R
  have hpos : 0 < R := mul_pos hδ (regular_radius_pos hΩ hn hne hdim hb
    ⟨hp.1, disjoint_left.mp (regularFace_disjoint_skeleton Ω n c i) hp⟩)
  have hu : closedBall p R ⊆ faceRegion n c i := by
    intro y hy j hij
    have ht := real_inner_le_norm (n j) (y - p)
    rw [inner_sub_right, hn j, one_mul, ← dist_eq_norm_sub] at ht
    have hv : ⟪n j, y⟫ - ⟪n j, p⟫ < c j - ⟪n j, p⟫ :=
      (ht.trans (mem_closedBall.mp hy)).trans_lt (hs i p hp j hij)
    linarith
  refine ⟨⟨⟨hn i, hpos, ?_⟩, ?_⟩, hu⟩
  · intro y hy
    rw [hΩ, hp.2.1]
    refine ⟨fun h => h i, fun h j => ?_⟩
    by_cases he : j = i
    · exact he.symm ▸ h
    · exact (hu (ball_subset_closedBall hy) j he).le
  · intro y hy he
    change y ∈ regularFace Ω n c i
    rw [regularFace_relative hΩ]
    exact ⟨he.trans hp.2.1, hu (ball_subset_closedBall hy)⟩

include hdim hb in
/-- One countable family of disks has a common scale at all regular points,
including the seams. The whole interior can serve as the other chart. -/
theorem countable_disks :
    ∃ ε : ℝ, 0 < ε ∧ ∃ S : Set (ι × E × ℝ), S.Countable ∧
      (∀ u ∈ S, (ofPresentation hΩ hn hne hir).Disk u.1 u.2.1 u.2.2 ∧
        closedBall u.2.1 u.2.2 ⊆ faceRegion n c u.1) ∧
      ∀ x ∈ Ω \ skeleton Ω n c,
        let R := ε * infDist x (skeleton Ω n c)
        ball x R ⊆ interior Ω ∨ ∃ u ∈ S, dist x u.2.1 + R < u.2.2 := by
  let K := skeleton Ω n c
  obtain ⟨δ, hd, hh⟩ := uniform_disks hΩ hn hne hir hdim hb
  let ε := δ / (2 + δ)
  have he : ε ≤ 1 := (div_le_one (by positivity : 0 < 2 + δ)).mpr (by linarith)
  have he' : 0 < ε := by unfold ε; positivity
  let I := {u : ι × E // u.2 ∈ regularFace Ω n c u.1}
  let U := fun u : I => {x | dist x u.val.2 < ε * infDist x K}
  let B := {x | x ∈ Ω \ K ∧ ¬ ball x (ε * infDist x K) ⊆ interior Ω}
  have ho (u : I) : IsOpen (U u) :=
    isOpen_lt (continuous_id.dist continuous_const)
      (continuous_const.mul (continuous_infDist_pt K))
  have hcov : B ⊆ ⋃ u, U u := by
    rintro x ⟨hx, hnot⟩
    by_cases h : x ∈ interior Ω
    · obtain ⟨i, p, hp, hs⟩ :=
        (interior_ball_or_regularFace hΩ hn hne hir h he).resolve_left hnot
      exact mem_iUnion.mpr ⟨⟨(i, p), hp⟩, hs⟩
    · have hu := (regularFace_cover hΩ hn hne hir).subset hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hu.resolve_left h)
      have hp := regular_radius_pos hΩ hn hne hdim hb hx
      exact mem_iUnion.mpr ⟨⟨(i, x), hi⟩, by
        change dist x x < ε * infDist x K
        rw [dist_self]
        exact mul_pos he' hp⟩
  obtain ⟨s, hs, hsub⟩ :=
    (HereditarilyLindelofSpace.isLindelof B).elim_countable_subcover U ho hcov
  let v := fun u : I => (u.val.1, u.val.2, δ * infDist u.val.2 K)
  refine ⟨ε, he', v '' s, hs.image v, ?_, ?_⟩
  · rintro _ ⟨u, _, rfl⟩
    exact hh _ _ u.property
  intro x hx R
  by_cases hi : ball x R ⊆ interior Ω
  · exact Or.inl hi
  obtain ⟨u, hu, hp⟩ := mem_iUnion₂.mp (hsub (show x ∈ B from ⟨hx, hi⟩))
  refine Or.inr ⟨v u, ⟨u, hu, rfl⟩, ?_⟩
  change dist x u.val.2 < ε * infDist x K at hp
  have hrad : 2 * (ε * infDist x K) < δ * infDist u.val.2 K := by
    have heq : 2 * ε = δ * (1 - ε) := by
      unfold ε
      have : 0 < 2 + δ := by positivity
      field_simp
      ring
    rw [← mul_assoc, heq, mul_assoc]
    exact mul_lt_mul_of_pos_left (infDist_lower_of_near hp) hd
  change dist x u.val.2 + ε * infDist x K < δ * infDist u.val.2 K
  linarith

end Wall
end Billiards.Polytope
