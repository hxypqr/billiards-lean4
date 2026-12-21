import Billiards.Facet
import Billiards.Skeleton

/-!
# The regular faces of a half-space polytope

A point of a regular face activates a single defining constraint. Such
points are separated from every other closed face and from the singular
skeleton. For an irredundant presentation, they exhaust the nonsingular
boundary.
-/

noncomputable section

open Set Metric
open scoped RealInnerProductSpace

namespace Billiards.Polytope

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} {n : ι → E} {c : ι → ℝ} {i j : ι} {x : E}

/-- The relatively open face cut out by the `i`th supporting hyperplane. -/
def regularFace (Ω : Set E) (n : ι → E) (c : ι → ℝ) (i : ι) : Set E :=
  {x | x ∈ Ω ∧ ⟪n i, x⟫ = c i ∧ ∀ j, j ≠ i → ⟪n j, x⟫ < c j}

theorem regularFace_nonempty [Finite ι]
    (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i}) (hn : ∀ i, ‖n i‖ = 1)
    (hne : (interior Ω).Nonempty)
    (hi : Ω ⊂ {y | ∀ j, j ≠ i → ⟪n j, y⟫ ≤ c j}) :
    (regularFace Ω n c i).Nonempty := by
  obtain ⟨p, _, hp, hs, A⟩ := Facet.exists_patch_of_irredundant hΩ hn hne hi
  exact ⟨p, (A.halfspace p (mem_ball_self A.pos)).mpr le_rfl, hp, hs⟩

theorem regularFace_bounded (hb : Bornology.IsBounded Ω) (n : ι → E) (c : ι → ℝ) (i : ι) :
    Bornology.IsBounded (regularFace Ω n c i) :=
  hb.subset fun _ hx => hx.1

theorem regularFace_outside (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i})
    (hn : ∀ i, ‖n i‖ = 1) (i : ι) : Disjoint (regularFace Ω n c i) (interior Ω) :=
  Set.disjoint_left.mpr fun _ hx hy => (strict_of_interior hΩ hn hy i).ne hx.2.1

theorem regularFace_separate (hij : i ≠ j) :
    Disjoint (regularFace Ω n c i) (closure (regularFace Ω n c j)) := by
  have hcl : closure (regularFace Ω n c j) ⊆ {y | ⟪n j, y⟫ = c j} :=
    closure_minimal (fun _ hx => hx.2.1)
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  exact Set.disjoint_left.mpr fun _ hx hy => (hx.2.2 j hij.symm).ne (hcl hy)

theorem regularFace_disjoint_skeleton (Ω : Set E) (n : ι → E) (c : ι → ℝ) (i : ι) :
    Disjoint (regularFace Ω n c i) (skeleton Ω n c) := by
  apply Set.disjoint_left.mpr
  intro y hy hs
  obtain ⟨⟨⟨j, k⟩, hjk⟩, _, hj, hk⟩ := mem_iUnion.mp hs
  have hji : j = i := by_contra fun h => (hy.2.2 j h).ne hj
  have hki : k = i := by_contra fun h => (hy.2.2 k h).ne hk
  subst j k
  exact hjk (Submodule.mem_span_singleton_self _)

theorem regularFace_patch [Finite ι] (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i})
    (hn : ∀ i, ‖n i‖ = 1) (hx : x ∈ regularFace Ω n c i) :
    ∃ r, Facet.Patch Ω (n i) x r :=
  Facet.exists_patch hΩ (hn i) hx.2.1 hx.2.2

/-- At any boundary point at least one half-space inequality is tight. -/
theorem exists_active_of_not_interior [Finite ι]
    (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i}) (hx : x ∈ Ω) (ho : x ∉ interior Ω) :
    ∃ i, ⟪n i, x⟫ = c i := by
  have hxle : ∀ i, ⟪n i, x⟫ ≤ c i := by rwa [hΩ] at hx
  by_contra! h
  have hs : {y : E | ∀ i, ⟪n i, y⟫ < c i} ⊆ Ω := by
    rw [hΩ]
    exact fun y hy i => (hy i).le
  have hop : IsOpen {y : E | ∀ i, ⟪n i, y⟫ < c i} := by
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_const.inner continuous_id) continuous_const
  exact ho (interior_maximal hs hop fun i => (hxle i).lt_of_ne (h i))

/-- At a nonsingular point only one normal can be active. A point of the
open face rules out another index describing the same supporting plane. -/
theorem regularFace_of_active
    (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i}) (hn : ∀ i, ‖n i‖ = 1)
    (hne : (interior Ω).Nonempty) (hi : (regularFace Ω n c i).Nonempty)
    (hx : x ∈ Ω) (hs : x ∉ skeleton Ω n c) (he : ⟪n i, x⟫ = c i) :
    x ∈ regularFace Ω n c i := by
  refine ⟨hx, he, fun j hj => ?_⟩
  have hxle : ∀ k, ⟪n k, x⟫ ≤ c k := by rwa [hΩ] at hx
  apply (hxle j).lt_of_ne
  intro he'
  apply hs
  refine (mem_skeleton_iff hΩ hn hne).mpr ⟨hx, i, j, ?_, he, he'⟩
  intro heq
  obtain ⟨p, _, hp, hstrict⟩ := hi
  have hp' := hstrict j hj
  rw [← heq, hp] at hp'
  rw [← heq, he] at he'
  exact hp'.ne he'

theorem interior_disjoint_skeleton
    (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i}) (hn : ∀ i, ‖n i‖ = 1) :
    Disjoint (interior Ω) (skeleton Ω n c) := by
  apply Set.disjoint_left.mpr
  intro y hy hs
  obtain ⟨ij, _, he, _⟩ := mem_iUnion.mp hs
  exact (strict_of_interior hΩ hn hy ij.val.1).ne he

theorem regularFace_cover [Finite ι]
    (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i}) (hn : ∀ i, ‖n i‖ = 1)
    (hne : (interior Ω).Nonempty)
    (hir : ∀ i, Ω ⊂ {y | ∀ j, j ≠ i → ⟪n j, y⟫ ≤ c j}) :
    Ω \ skeleton Ω n c = interior Ω ∪ ⋃ i, regularFace Ω n c i := by
  ext y
  constructor
  · rintro ⟨hy, hs⟩
    by_cases ho : y ∈ interior Ω
    · exact Or.inl ho
    obtain ⟨i, he⟩ := exists_active_of_not_interior hΩ hy ho
    exact Or.inr (mem_iUnion.mpr ⟨i, regularFace_of_active hΩ hn hne
      (regularFace_nonempty hΩ hn hne (hir i)) hy hs he⟩)
  · rintro (hy | hy)
    · exact ⟨interior_subset hy, Set.disjoint_left.mp (interior_disjoint_skeleton hΩ hn) hy⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact ⟨hi.1, Set.disjoint_left.mp (regularFace_disjoint_skeleton Ω n c i) hi⟩

/-- Strict satisfaction of the other inequalities cuts out an open
neighborhood of the face in ambient space. -/
def faceRegion (n : ι → E) (c : ι → ℝ) (i : ι) : Set E :=
  {y | ∀ j, j ≠ i → ⟪n j, y⟫ < c j}

theorem isOpen_faceRegion [Finite ι] (n : ι → E) (c : ι → ℝ) (i : ι) :
    IsOpen (faceRegion n c i) := by
  have he : faceRegion n c i = ⋂ j : {k // k ≠ i}, {y | ⟪n j.val, y⟫ < c j.val} := by
    ext y
    exact ⟨fun h => mem_iInter.mpr fun j => h j.val j.property,
      fun h j hj => mem_iInter.mp h ⟨j, hj⟩⟩
  rw [he]
  exact isOpen_iInter_of_finite fun _ =>
    isOpen_lt (continuous_const.inner continuous_id) continuous_const

theorem regularFace_relative (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i}) (i : ι) :
    regularFace Ω n c i = {y | ⟪n i, y⟫ = c i} ∩ faceRegion n c i := by
  ext y
  refine ⟨fun hy => hy.2, fun hy => ⟨?_, hy⟩⟩
  rw [hΩ]
  intro j
  by_cases h : j = i
  · subst j
    exact le_of_eq hy.1
  exact (hy.2 j h).le

private theorem table_closed (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i}) : IsClosed Ω := by
  rw [hΩ, setOf_forall]
  exact isClosed_iInter fun _ => isClosed_le (continuous_const.inner continuous_id)
    continuous_const

/-- The same open region cuts out the face in the boundary of the table. -/
theorem regularFace_frontier [Finite ι]
    (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i}) (hn : ∀ i, ‖n i‖ = 1) (i : ι) :
    regularFace Ω n c i = frontier Ω ∩ faceRegion n c i := by
  rw [(table_closed hΩ).frontier_eq]
  ext y
  refine ⟨fun hy => ⟨⟨hy.1, Set.disjoint_left.mp (regularFace_outside hΩ hn i) hy⟩,
    hy.2.2⟩, fun hy => ⟨hy.1.1, ?_, hy.2⟩⟩
  obtain ⟨j, hj⟩ := exists_active_of_not_interior hΩ hy.1.1 hy.1.2
  have he : j = i := by_contra fun h => (hy.2 j h).ne hj
  exact he ▸ hj

theorem convex_regularFace (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i}) (i : ι) :
    Convex ℝ (regularFace Ω n c i) := by
  rw [regularFace_relative hΩ]
  refine (convex_hyperplane (innerSL ℝ (n i)).isLinear (c i)).inter ?_
  intro x hx y hy a b ha hb hab j hj
  exact convex_halfSpace_lt (innerSL ℝ (n j)).isLinear (c j)
    (hx j hj) (hy j hj) ha hb hab

theorem regularFace_connected [Finite ι]
    (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i}) (hn : ∀ i, ‖n i‖ = 1)
    (hne : (interior Ω).Nonempty)
    (hi : Ω ⊂ {y | ∀ j, j ≠ i → ⟪n j, y⟫ ≤ c j}) :
    IsConnected (regularFace Ω n c i) :=
  (convex_regularFace hΩ i).isConnected (regularFace_nonempty hΩ hn hne hi)

/-- Every point of the closed face is a limit of regular points. Move
from it towards one fixed regular point along the supporting hyperplane. -/
theorem regularFace_closure (hΩ : Ω = {x | ∀ i, ⟪n i, x⟫ ≤ c i})
    (hi : (regularFace Ω n c i).Nonempty) :
    closure (regularFace Ω n c i) = Ω ∩ {y | ⟪n i, y⟫ = c i} := by
  refine Subset.antisymm (closure_minimal (fun _ hy => ⟨hy.1, hy.2.1⟩)
    ((table_closed hΩ).inter (isClosed_eq (continuous_const.inner continuous_id)
      continuous_const))) ?_
  obtain ⟨p, _, hp, hs⟩ := hi
  rintro y ⟨hy, he⟩
  have hle : ∀ k, ⟪n k, y⟫ ≤ c k := by rwa [hΩ] at hy
  change ⟪n i, y⟫ = c i at he
  have hseg : openSegment ℝ p y ⊆ regularFace Ω n c i := by
    rw [regularFace_relative hΩ, openSegment_subset_iff]
    intro a b ha hb hab
    constructor
    · change ⟪n i, a • p + b • y⟫ = c i
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hp, he,
        ← add_mul, hab, one_mul]
    · intro j hj
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hs j hj) ha)
        (mul_le_mul_of_nonneg_left (hle j) hb.le)
      rwa [← add_mul, hab, one_mul] at h
  exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ℝ p y))

end Billiards.Polytope
