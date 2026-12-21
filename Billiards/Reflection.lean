import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The facet graph and the reflection representation

The reflection criterion in *Weak Mixing of Billiards in Convex Polytopes*.
Here the graph uses every pair of distinct facets, including disjoint facets.
-/

open scoped RealInnerProductSpace InnerProductSpace
open Submodule

namespace Billiards.Reflection

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reflection in the hyperplane orthogonal to the normal. -/
def mirror (v : E) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ v)ᗮ.reflection

theorem mirror_apply (v x : E) (hv : ‖v‖ = 1) :
    mirror v x = x - (2 * ⟪v, x⟫) • v := by
  unfold mirror
  rw [reflection_orthogonal_apply, reflection_singleton_apply, neg_sub, hv]
  simp [mul_smul, two_smul]

/-- The rank-one dichotomy behind the graph criterion. -/
theorem mirror_invariant_iff {v : E} (hv : ‖v‖ = 1) (W : Submodule ℝ E) :
    Set.MapsTo (mirror v) W W ↔ v ∈ W ∨ v ∈ Wᗮ := by
  constructor
  · intro h
    by_cases hperp : v ∈ Wᗮ
    · exact Or.inr hperp
    left
    rw [mem_orthogonal'] at hperp
    push Not at hperp
    obtain ⟨x, hx, hn⟩ := hperp
    have hsub := W.sub_mem hx (h hx)
    rw [mirror_apply _ _ hv, sub_sub_cancel] at hsub
    exact (W.smul_mem_iff (mul_ne_zero two_ne_zero hn)).mp hsub
  · intro h x hx
    rw [mirror_apply _ _ hv]
    rcases h with h | h
    · exact W.sub_mem hx (W.smul_mem _ h)
    · rw [inner_left_of_mem_orthogonal hx h, mul_zero, zero_smul, sub_zero]
      exact hx

/-- The normals are indexed by facets, with edges for nonorthogonal pairs. -/
def facetGraph (n : ι → E) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ⟪n i, n j⟫ ≠ 0
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The linear reflection group of the table. -/
def reflectionGroup (n : ι → E) : Subgroup (E ≃ₗᵢ[ℝ] E) :=
  Subgroup.closure (Set.range fun i => mirror (n i))

/-- No assumption on the order of a word of reflections is needed. -/
theorem invariant_iff_generators (n : ι → E) (W : Submodule ℝ E) :
    (∀ g ∈ reflectionGroup n, Set.MapsTo g W W) ↔
    ∀ i, Set.MapsTo (mirror (n i)) W W := by
  constructor
  · exact fun h i => h _ (Subgroup.subset_closure ⟨i, rfl⟩)
  · intro h g hg
    suffices Set.MapsTo g W W ∧ Set.MapsTo (g⁻¹ : E ≃ₗᵢ[ℝ] E) W W from this.1
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      have hmirror : (mirror (n i))⁻¹ = mirror (n i) := reflection_inv
      exact ⟨h i, by rw [hmirror]; exact h i⟩
    | one => exact ⟨fun _ hx => hx, fun _ hx => hx⟩
    | mul g f _ _ hg hf =>
      rw [mul_inv_rev]
      exact ⟨fun _ hx => hg.1 (hf.1 hx), fun _ hx => hf.2 (hg.2 hx)⟩
    | inv g _ hg => rw [inv_inv]; exact hg.symm

/-- The span of the connected component of the facet `i`. -/
def componentSpan (n : ι → E) (i : ι) : Submodule ℝ E :=
  span ℝ (n '' {j | (facetGraph n).Reachable i j})

theorem mem_componentSpan {n : ι → E} {i j : ι}
    (h : (facetGraph n).Reachable i j) : n j ∈ componentSpan n i :=
  subset_span ⟨j, h, rfl⟩

theorem orthogonal_of_not_reachable {n : ι → E} {i j : ι}
    (h : ¬(facetGraph n).Reachable i j) : n j ∈ (componentSpan n i)ᗮ := by
  have hle : componentSpan n i ≤ (ℝ ∙ n j)ᗮ := by
    apply span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    apply mem_orthogonal_singleton_iff_inner_left.mpr
    by_contra hn
    have hkj : k ≠ j := fun e => h (e ▸ hk)
    have he : (facetGraph n).Adj k j := ⟨hkj, hn⟩
    exact h ((show (facetGraph n).Reachable i k from hk).trans he.reachable)
  exact orthogonal_le hle ((ℝ ∙ n j).le_orthogonal_orthogonal (mem_span_singleton_self _))

theorem componentSpan_invariant {n : ι → E} (hn : ∀ j, ‖n j‖ = 1) (i : ι) :
    ∀ g ∈ reflectionGroup n, Set.MapsTo g (componentSpan n i) (componentSpan n i) := by
  rw [invariant_iff_generators]
  intro j
  rw [mirror_invariant_iff (hn j)]
  by_cases h : (facetGraph n).Reachable i j
  · exact Or.inl (mem_componentSpan h)
  · exact Or.inr (orthogonal_of_not_reachable h)

/-- An invariant subspace containing one normal contains its entire component. -/
theorem mem_of_reachable {n : ι → E} {W : Submodule ℝ E} {i j : ι}
    (hn : ∀ k, ‖n k‖ = 1) (hW : ∀ g ∈ reflectionGroup n, Set.MapsTo g W W)
    (hi : n i ∈ W) (h : (facetGraph n).Reachable i j) : n j ∈ W := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hi
  | @tail a b _ hab ha =>
    rcases (mirror_invariant_iff (hn b) W).mp
      ((invariant_iff_generators n W).mp hW b) with hb | hb
    · exact hb
    · exact (hab.2 (inner_right_of_mem_orthogonal ha hb)).elim

/-- The graph characterization of irreducibility. It holds even for infinitely many
normals in a real inner product space, provided they span algebraically. -/
theorem connected_iff_irreducible [Nonempty ι] {n : ι → E}
    (hn : ∀ k, ‖n k‖ = 1) (hspan : span ℝ (Set.range n) = ⊤) :
    (facetGraph n).Connected ↔
      ∀ W : Submodule ℝ E, (∀ g ∈ reflectionGroup n, Set.MapsTo g W W) → W = ⊥ ∨ W = ⊤ := by
  constructor
  · intro hc W hW
    by_cases he : ∃ i, n i ∈ W
    · obtain ⟨i, hi⟩ := he
      right
      apply top_unique
      rw [← hspan]
      apply span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact mem_of_reachable hn hW hi (hc.preconnected i j)
    · left
      apply (orthogonal_eq_top_iff W).mp
      apply top_unique
      rw [← hspan]
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ((mirror_invariant_iff (hn i) W).mp
        ((invariant_iff_generators n W).mp hW i)).resolve_left (fun hi => he ⟨i, hi⟩)
  · intro hirr
    refine ⟨fun i j => ?_⟩
    have hne (k : ι) : n k ≠ 0 := norm_ne_zero_iff.mp (by rw [hn k]; exact one_ne_zero)
    have hnt : componentSpan n i ≠ ⊥ :=
      (Submodule.ne_bot_iff _).mpr ⟨n i, mem_componentSpan (.refl i), hne i⟩
    have ht := (hirr _ (componentSpan_invariant hn i)).resolve_left hnt
    by_contra h
    have hp := orthogonal_of_not_reachable h
    rw [ht, top_orthogonal_eq_bot, mem_bot] at hp
    exact hne j hp

/-- A nonempty bounded intersection of half-spaces has spanning normals.
A nonzero vector perpendicular to their span would give a line in the intersection. -/
theorem span_eq_top_of_bounded [FiniteDimensional ℝ E] {n : ι → E} {c : ι → ℝ}
    (hne : {x : E | ∀ i, ⟪n i, x⟫ ≤ c i}.Nonempty)
    (hb : Bornology.IsBounded {x : E | ∀ i, ⟪n i, x⟫ ≤ c i}) :
    span ℝ (Set.range n) = ⊤ := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨R, hR, hr⟩ := hb.exists_pos_norm_le
  apply orthogonal_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro y hy
  by_contra hn
  let t := (R + ‖x‖ + 1) / ‖y‖
  have ht : 0 ≤ t := div_nonneg (by positivity) (norm_nonneg _)
  have hline : ‖x + t • y‖ ≤ R := by
    apply hr
    intro i
    have hp : ⟪n i, y⟫ = 0 :=
      inner_right_of_mem_orthogonal (subset_span (Set.mem_range_self i)) hy
    rw [inner_add_right, real_inner_smul_right, hp, mul_zero, add_zero]
    exact hx i
  have hdist := (norm_sub_le (x + t • y) x).trans (add_le_add_left hline ‖x‖)
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
    show t * ‖y‖ = R + ‖x‖ + 1 from div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)] at hdist
  exact (not_le_of_gt (lt_add_one _)) hdist

/-- Pointwise closure of the velocity action of the reflection group. -/
def closedAction (n : ι → E) : Set (E → E) :=
  closure (Set.range fun g : reflectionGroup n => (g.val : E → E))

theorem invariant_iff_closedAction [FiniteDimensional ℝ E] (n : ι → E) (W : Submodule ℝ E) :
    (∀ g ∈ reflectionGroup n, Set.MapsTo g W W) ↔
    ∀ f ∈ closedAction n, Set.MapsTo f W W := by
  constructor
  · intro h f hf x hx
    have hclosed : IsClosed {u : E → E | u x ∈ W} :=
      W.closed_of_finiteDimensional.preimage (continuous_apply x)
    refine closure_minimal ?_ hclosed hf
    rintro _ ⟨g, rfl⟩
    exact h g.val g.property hx
  · intro h g hg
    exact h _ (subset_closure ⟨⟨g, hg⟩, rfl⟩)

/-- The closed velocity action can send any unit vector to any other one. -/
def SphereTransitive (n : ι → E) : Prop :=
  ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∃ f ∈ closedAction n, f x = y

theorem connected_of_transitive [FiniteDimensional ℝ E] [Nonempty ι]
    {n : ι → E} (hn : ∀ i, ‖n i‖ = 1) (ht : SphereTransitive n) :
    (facetGraph n).Connected := by
  refine ⟨fun i j => ?_⟩
  obtain ⟨f, hf, he⟩ := ht _ _ (hn i) (hn j)
  have h := (invariant_iff_closedAction n _).mp (componentSpan_invariant hn i)
  have hj : n j ∈ componentSpan n i := he ▸ h f hf (mem_componentSpan (.refl i))
  by_contra hnr
  have hz := inner_self_eq_zero.mp
    (inner_right_of_mem_orthogonal hj (orthogonal_of_not_reachable hnr))
  exact one_ne_zero ((hn j).symm.trans (norm_eq_zero.mpr hz))

/-- The unit sphere in dimension at least two is connected and contains antipodal points,
hence it cannot be a finite orbit. -/
theorem infinite_sphere_of_unit {x : E} (hx : ‖x‖ = 1) (hdim : 1 < Module.rank ℝ E) :
    (Metric.sphere (0 : E) 1).Infinite := by
  intro hfin
  let S := Metric.sphere (0 : E) 1
  letI : DiscreteTopology S := isDiscrete_iff_discreteTopology.mp hfin.isDiscrete
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere hdim 0 1)
  have h : (Set.univ : Set S).Subsingleton := isPreconnected_univ.subsingleton
  have hx' : x ∈ S := by simp [S, hx]
  have hnx : -x ∈ S := by simp [S, hx]
  have he : x = -x := congrArg Subtype.val
    (h (Set.mem_univ (⟨x, hx'⟩ : S)) (Set.mem_univ (⟨-x, hnx⟩ : S)))
  have hsum := congrArg (x + ·) he
  rw [add_neg_cancel, ← two_smul ℝ] at hsum
  have hz := (smul_eq_zero.mp hsum).resolve_left two_ne_zero
  exact one_ne_zero (hx.symm.trans (norm_eq_zero.mpr hz))

/-- The implication (3) → (5) of the point spectrum and weak mixing theorem. -/
theorem infinite_and_connected_of_transitive [FiniteDimensional ℝ E] [Nonempty ι]
    {n : ι → E} (hn : ∀ i, ‖n i‖ = 1) (hdim : 1 < Module.rank ℝ E)
    (ht : SphereTransitive n) :
    Infinite (reflectionGroup n) ∧ (facetGraph n).Connected := by
  refine ⟨⟨fun hfin => ?_⟩, connected_of_transitive hn ht⟩
  letI := hfin
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hk : (closedAction n).Finite := by
    unfold closedAction
    rw [(Set.finite_range _).isClosed.closure_eq]
    exact Set.finite_range _
  refine infinite_sphere_of_unit (hn i) hdim ((hk.image (fun f => f (n i))).subset ?_)
  intro y hy
  exact ht _ y (hn i) (by simpa [Metric.mem_sphere] using hy)

/-- If the closed action contains the full orthogonal group then a single reflection
in the difference of the vectors suffices for transitivity. -/
theorem transitive_of_full {n : ι → E}
    (h : ∀ g : E ≃ₗᵢ[ℝ] E, (g : E → E) ∈ closedAction n) :
    SphereTransitive n := by
  intro x y hx hy
  exact ⟨_, h (mirror (x - y)), reflection_sub (hx.trans hy.symm)⟩

/-- For finitely many spanning normals an infinite group has an infinite normal orbit.
Indeed the tuple of images of the normals determines the entire linear map. -/
theorem exists_infinite_normal_orbit [Finite ι] {n : ι → E}
    (hspan : span ℝ (Set.range n) = ⊤) (hinf : Infinite (reflectionGroup n)) :
    ∃ i, (Set.range fun g : reflectionGroup n => g.val (n i)).Infinite := by
  by_contra h
  push Not at h
  let O (i : ι) := Set.range fun g : reflectionGroup n => g.val (n i)
  letI : ∀ i, Finite (O i) := fun i => (h i).to_subtype
  let tuple : reflectionGroup n → ∀ i, O i := fun g i => ⟨_, Set.mem_range_self g⟩
  apply hinf.not_finite
  apply Finite.of_injective tuple
  intro f g he
  have hl : f.val.toLinearEquiv.toLinearMap = g.val.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext_on hspan
    rintro _ ⟨i, rfl⟩
    exact congrArg Subtype.val (congrFun he i)
  exact Subtype.ext (LinearIsometryEquiv.ext fun x => LinearMap.congr_fun hl x)

/-- Conjugacy turns an orbit of normal vectors into a family of reflections. -/
theorem mirror_conjugate (g : E ≃ₗᵢ[ℝ] E) (x : E) :
    mirror (g x) = g * mirror x * g⁻¹ := by
  have h : (ℝ ∙ x)ᗮ.map g.toLinearEquiv.toLinearMap = (ℝ ∙ g x)ᗮ := by
    rw [map_orthogonal_equiv, map_span, Set.image_singleton]
    rfl
  have hm := reflection_map g (ℝ ∙ x)ᗮ
  simp only [h] at hm
  exact hm

theorem mirror_orbit_mem {n : ι → E} (i : ι) (g : reflectionGroup n) :
    mirror (g.val (n i)) ∈ reflectionGroup n := by
  rw [mirror_conjugate]
  exact (reflectionGroup n).mul_mem
    ((reflectionGroup n).mul_mem g.property (Subgroup.subset_closure ⟨i, rfl⟩))
    ((reflectionGroup n).inv_mem g.property)

/-- Every limit of a normal orbit still gives a reflection in the closed action.
The normalized rank-one formula is used on the sphere to avoid dividing by the norm. -/
theorem mirror_mem_of_mem_orbit_closure {n : ι → E} (hn : ∀ i, ‖n i‖ = 1)
    {i : ι} {a : E} (ha : a ∈ closure (Set.range fun g : reflectionGroup n => g.val (n i))) :
    (mirror a : E → E) ∈ closedAction n := by
  have hu : ‖a‖ = 1 := by
    have hc : IsClosed {x : E | ‖x‖ = 1} := isClosed_eq continuous_norm continuous_const
    refine closure_minimal ?_ hc ha
    rintro _ ⟨g, rfl⟩
    exact (g.val.norm_map _).trans (hn i)
  let F : E → E → E := fun v x => x - (2 * ⟪v, x⟫) • v
  have hF : Continuous F := by
    unfold F
    apply continuous_pi
    intro x
    exact continuous_const.sub
      ((continuous_const.mul (continuous_id.inner continuous_const)).smul continuous_id)
  have hF' (v : E) (hv : ‖v‖ = 1) : F v = (mirror v : E → E) :=
    funext fun x => (mirror_apply _ _ hv).symm
  rw [← hF' a hu]
  have hc : IsClosed (F ⁻¹' closedAction n) := isClosed_closure.preimage hF
  refine closure_minimal ?_ hc ha
  rintro _ ⟨g, rfl⟩
  change F (g.val (n i)) ∈ closedAction n
  rw [hF' _ ((g.val.norm_map _).trans (hn i))]
  exact subset_closure ⟨⟨_, mirror_orbit_mem i g⟩, rfl⟩

/-- Compactness step in the infinite-group direction. Distinct normals from one
orbit converge to a unit vector, and its reflection belongs to the closed action. -/
theorem exists_convergent_orbit [Finite ι] [FiniteDimensional ℝ E] {n : ι → E}
    (hn : ∀ i, ‖n i‖ = 1) (hspan : span ℝ (Set.range n) = ⊤)
    (hinf : Infinite (reflectionGroup n)) :
    ∃ (i : ι) (u : ℕ → E) (a : E),
      Function.Injective u ∧
      (∀ k, ∃ g : reflectionGroup n, g.val (n i) = u k) ∧
      Filter.Tendsto u Filter.atTop (nhds a) ∧ ‖a‖ = 1 ∧
      (mirror a : E → E) ∈ closedAction n := by
  obtain ⟨i, hi⟩ := exists_infinite_normal_orbit hspan hinf
  let O := Set.range fun g : reflectionGroup n => g.val (n i)
  let j := Set.Infinite.natEmbedding O hi
  let x : ℕ → E := fun k => (j k).val
  have hx (k : ℕ) : x k ∈ Metric.sphere (0 : E) 1 := by
    obtain ⟨g, hg⟩ := (j k).property
    change g.val (n i) = x k at hg
    rw [← hg]
    simp [hn i]
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_sphere _ _).tendsto_subseq hx
  refine ⟨i, x ∘ φ, a, ?_, fun k => (j (φ k)).property, hlim, by simpa using ha, ?_⟩
  · exact (Subtype.val_injective.comp j.injective).comp hφ.injective
  · have hall : a ∈ closure O :=
      mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun k => (j (φ k)).property)
    exact mirror_mem_of_mem_orbit_closure hn hall

end

end Billiards.Reflection
