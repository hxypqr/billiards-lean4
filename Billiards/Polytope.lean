import Billiards.Rotation
import Billiards.Velocity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The velocity criterion on the Euclidean sphere

Use the pointwise topology on real linear isometries. It identifies the closure
used in the reflection argument with the compact group acting on velocities in
the measure-theoretic argument. The action and its topology are scoped here.
-/

open scoped RealInnerProductSpace InnerProductSpace Topology Pointwise
open MeasureTheory Measure Filter Set Function MulAction Metric
open Billiards.Reflection

namespace Billiards.Polytope
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "O" => E ≃ₗᵢ[ℝ] E
local notation "X" => (Metric.sphere (0 : E) 1)

/-- The topology of convergence on individual velocity vectors. -/
scoped instance orthogonalTopology : TopologicalSpace O :=
  TopologicalSpace.induced (fun g : O => (g : E → E)) inferInstance

theorem embedding_action : Topology.IsEmbedding (fun g : O => (g : E → E)) :=
  Topology.IsEmbedding.induced (fun _ _ h => LinearIsometryEquiv.ext (congrFun h))

scoped instance orthogonalT2 : T2Space O := embedding_action.t2Space

theorem continuous_evaluation (x : E) : Continuous (fun g : O => g x) :=
  (continuous_apply x).comp embedding_action.continuous

/-- Joint continuity follows from pointwise continuity and the uniform Lipschitz bound. -/
theorem continuous_action : Continuous (fun p : O × E => p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := half_pos hε
  filter_upwards [Metric.tendsto_nhds.mp (continuous_snd.continuousAt (x := p)) _ h,
    Metric.tendsto_nhds.mp (((continuous_evaluation p.2).comp continuous_fst).continuousAt
      (x := p)) _ h] with q hx hg
  apply lt_of_le_of_lt (dist_triangle _ (q.1 p.2) _)
  rw [q.1.isometry.dist_eq]
  exact (add_lt_add hx hg).trans_eq (add_halves ε)

scoped instance orthogonalGroup : IsTopologicalGroup O where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    exact continuous_action.comp
      (continuous_fst.prodMk ((continuous_evaluation x).comp continuous_snd))
  continuous_inv := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    apply continuous_iff_continuousAt.mpr
    intro g
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ((continuous_evaluation (g.symm x)).continuousAt
      (x := g)) ε hε] with f hf
    change dist (f.symm x) (g.symm x) < ε
    rw [← f.isometry.dist_eq, f.apply_symm_apply, dist_comm]
    simpa using hf

/-- The concrete function-space realization of the group closure. -/
theorem closedAction_eq (n : ι → E) :
    closedAction n = closure ((fun g : O => (g : E → E)) '' (reflectionGroup n : Set O)) := by
  unfold closedAction
  congr 1
  ext f
  exact ⟨fun ⟨g, hg⟩ => ⟨g.val, g.property, hg⟩, fun ⟨g, hg, he⟩ => ⟨⟨g, hg⟩, he⟩⟩

theorem mem_group_closure {n : ι → E} {g : O} :
    g ∈ (reflectionGroup n).topologicalClosure ↔ (g : E → E) ∈ closedAction n := by
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, closedAction_eq]
  exact closure_induced

/-- Restriction of an orthogonal map to the unit sphere. -/
scoped instance sphereAction : MulAction O X where
  smul g x := ⟨g x.val, by simp⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

scoped instance sphereIsometric : IsIsometricSMul O X :=
  ⟨fun g => Isometry.of_dist_eq (fun x y => g.isometry.dist_eq x.val y.val)⟩

scoped instance sphereContinuous : ContinuousSMul O X :=
  ⟨(continuous_action.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

variable [FiniteDimensional ℝ E]

/-- Tychonoff compactness for the orthogonal group. Use generation by all
reflections to reuse closedness in the pointwise topology. -/
scoped instance orthogonalCompact : CompactSpace O := by
  have htop : reflectionGroup (id : E → E) = ⊤ :=
    LinearIsometryEquiv.reflections_generate
  have hclosed : IsClosed (Set.range fun g : O => (g : E → E)) := by
    have h := closedAction_subset_orthogonal (n := (id : E → E))
    rw [closedAction_eq, htop, Subgroup.coe_top, image_univ] at h
    exact isClosed_of_closure_subset h
  apply isCompact_univ_iff.mp
  rw [embedding_action.isCompact_iff, image_univ]
  have hcompact : IsCompact {f : E → E | ∀ x, f x ∈ sphere (0 : E) ‖x‖} :=
    isCompact_pi_infinite (fun x => isCompact_sphere (0 : E) ‖x‖)
  apply hcompact.of_isClosed_subset hclosed
  rintro _ ⟨g, rfl⟩ x
  simp

/-- Pointwise evaluation on a countable dense sequence separates the group. -/
scoped instance orthogonalSecondCountable : SecondCountableTopology O := by
  let F : O → ℕ → E := fun g k => g (TopologicalSpace.denseSeq E k)
  have hF : Continuous F := continuous_pi fun _ => continuous_evaluation _
  have hi : Injective F := by
    intro g h he
    exact LinearIsometryEquiv.ext (congrFun
      ((TopologicalSpace.denseRange_denseSeq E).equalizer g.continuous h.continuous he))
  exact (hF.isClosedEmbedding hi).isEmbedding.isInducing.secondCountableTopology

/-- Every function in the pointwise closure is the action of a member of
the compact group closure, and conversely. -/
theorem pointwise_closure_eq (n : ι → E) :
    closedAction n = Set.range
      (fun g : (reflectionGroup n).topologicalClosure => (g.val : E → E)) := by
  ext f
  constructor
  · intro hf
    obtain ⟨g, rfl⟩ := closedAction_subset_orthogonal hf
    exact ⟨⟨g, mem_group_closure.mpr hf⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact mem_group_closure.mp g.property

theorem closure_transitive_iff (n : ι → E) :
    IsPretransitive (reflectionGroup n).topologicalClosure X ↔ SphereTransitive n := by
  constructor
  · intro ht x y hx hy
    obtain ⟨g, he⟩ := ht.exists_smul_eq (⟨x, by simp [hx]⟩ : X) (⟨y, by simp [hy]⟩ : X)
    exact ⟨_, mem_group_closure.mp g.property, congrArg Subtype.val he⟩
  · intro ht
    constructor
    intro x y
    obtain ⟨f, hf, he⟩ := ht x.val y.val (by simp) (by simp)
    rw [pointwise_closure_eq] at hf
    obtain ⟨g, rfl⟩ := hf
    exact ⟨g, Subtype.ext he⟩

theorem closure_eq_top_iff (n : ι → E) :
    (reflectionGroup n).topologicalClosure = ⊤ ↔
    closedAction n = Set.range (fun g : O => (g : E → E)) := by
  constructor
  · intro ht
    apply Set.Subset.antisymm closedAction_subset_orthogonal
    rintro _ ⟨g, rfl⟩
    exact mem_group_closure.mp (by rw [ht]; trivial)
  · intro he
    apply top_unique
    intro g _
    rw [mem_group_closure, he]
    exact ⟨g, rfl⟩

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The sector construction of spherical area commutes with orthogonal maps. -/
theorem sector_preimage (g : O) (s : Set X) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' ((fun x : X => g • x) ⁻¹' s)) =
      g ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext y
  rw [Set.mem_smul, Set.mem_preimage, Set.mem_smul]
  constructor
  · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨t, ht, _, ⟨g • x, hx, rfl⟩, (map_smul g t x.val).symm⟩
  · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, he⟩
    refine ⟨t, ht, _, ⟨g⁻¹ • x, ?_, rfl⟩, ?_⟩
    · change g • g⁻¹ • x ∈ s
      rwa [smul_inv_smul]
    · apply g.injective
      rw [map_smul]
      change t • g (g.symm x.val) = g y
      rwa [g.apply_symm_apply]

scoped instance invariant_area :
    SMulInvariantMeasure O X (volume : Measure E).toSphere := by
  constructor
  intro g s hs
  rw [toSphere_apply' _ (hs.preimage (measurable_const_smul g)),
      toSphere_apply' _ hs, sector_preimage]
  rw [g.measurePreserving.measure_preimage_emb g.toHomeomorph.measurableEmbedding]

/-- Surface area normalized to a probability measure. -/
def sphericalProbability (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure (Metric.sphere (0 : E) 1) :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

instance sphericalProbability_probability [Nontrivial E] :
    IsProbabilityMeasure (sphericalProbability E) := by
  letI : NeZero (volume : Measure E).toSphere := ⟨toSphere_ne_zero _⟩
  unfold sphericalProbability
  infer_instance

instance sphericalProbability_fullSupport : (sphericalProbability E).IsOpenPosMeasure :=
  isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

scoped instance sphericalProbability_invariant :
    SMulInvariantMeasure O X (sphericalProbability E) := by
  unfold sphericalProbability
  infer_instance

section Dynamics

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν]
    {Φ : ℝ → S → S} {n : ι → E}

/-- At each fixed time, almost every velocity has changed by a finite word of
facet reflections. The word may depend on the time and the starting state. -/
def VelocityWords (n : ι → E) (ν : Measure S) (Φ : ℝ → S → S) (v : S → X) : Prop :=
  ∀ t, ∀ᵐ s ∂ν, ∃ g ∈ reflectionGroup n, (v (Φ t s)).val = g (v s).val

/-- The analytical input at time frequency zero. Only invariance under
individual facet reflections is required of the velocity function. -/
def VelocityFactorization (n : ι → E) (ν : Measure S) (Φ : ℝ → S → S) (v : S → X) : Prop :=
  ∀ f : S → ℂ, MemLp f 2 ν → (∀ t, ∀ᵐ s ∂ν, f (Φ t s) = f s) →
    ∃ a : X → ℂ, MemLp a 2 (sphericalProbability E) ∧ f =ᵐ[ν] a ∘ v ∧
      ∀ j : ι, ∀ᵐ x ∂sphericalProbability E, a (mirror (n j) • x) = a x

omit [IsFiniteMeasure ν] in
/-- The necessary direction needs no factorization theorem. -/
theorem sphereTransitive_of_ergodic [Finite ι] [Nontrivial E]
    {v : S → Metric.sphere (0 : E) 1} (hv : MeasurePreserving v ν (sphericalProbability E))
    (hword : VelocityWords n ν Φ v)
    (herg : Velocity.ErgodicFlow ν Φ) : SphereTransitive n := by
  let U := Set.range fun i => mirror (n i)
  have hU : U.Countable := (Set.finite_range _).countable
  apply (closure_transitive_iff n).mp
  refine Velocity.transitive_of_ergodicFlow (G := O) («X» := X) (μ := sphericalProbability E)
    (Φ := Φ) hU hv ?_ herg
  intro t
  filter_upwards [hword t] with s hs
  obtain ⟨g, hg, he⟩ := hs
  exact ⟨g, hg, Subtype.ext he⟩

/-- Concrete form of the compact-action criterion on the unit sphere. -/
theorem ergodic_iff_sphereTransitive [Finite ι] [Nontrivial E]
    {v : S → Metric.sphere (0 : E) 1} (hv : MeasurePreserving v ν (sphericalProbability E))
    (hword : VelocityWords n ν Φ v)
    (hflat : VelocityFactorization n ν Φ v) :
    Velocity.ErgodicFlow ν Φ ↔ SphereTransitive n := by
  let U := Set.range fun i => mirror (n i)
  have hU : U.Countable := (Set.finite_range _).countable
  refine (Velocity.ergodicFlow_iff_transitive (G := O) («X» := X) (μ := sphericalProbability E)
    (Φ := Φ) hU hv ?_ ?_).trans
    (closure_transitive_iff n)
  · intro t
    filter_upwards [hword t] with s hs
    obtain ⟨g, hg, he⟩ := hs
    exact ⟨g, hg, Subtype.ext he⟩
  · intro f hf hi
    obtain ⟨a, ha, heq, hinv⟩ := hflat f hf hi
    refine ⟨a, ha, heq, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hinv i

/-- Conditions (2)–(5) of the polytope theorem under the velocity projection,
collision-word and zero-frequency factorization hypotheses. The direction
measure is normalized Euclidean surface area. No transitivity, density or
irreducibility assumption is imposed. -/
theorem ergodicity_criterion [Finite ι] [Nonempty ι]
    (hdim : 1 < Module.rank ℝ E) (hn : ∀ j, ‖n j‖ = 1) {c : ι → ℝ}
    (hne : {x : E | ∀ j, ⟪n j, x⟫ ≤ c j}.Nonempty)
    (hb : Bornology.IsBounded {x : E | ∀ j, ⟪n j, x⟫ ≤ c j})
    {v : S → Metric.sphere (0 : E) 1} (hv : MeasurePreserving v ν (sphericalProbability E))
    (hword : VelocityWords n ν Φ v)
    (hflat : VelocityFactorization n ν Φ v) :
    (Velocity.ErgodicFlow ν Φ ↔ SphereTransitive n) ∧
    (Velocity.ErgodicFlow ν Φ ↔ (reflectionGroup n).topologicalClosure = ⊤) ∧
    (Velocity.ErgodicFlow ν Φ ↔ Infinite (reflectionGroup n) ∧ (facetGraph n).Connected) := by
  letI : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).mp (zero_lt_one.trans hdim)
  obtain ⟨hfull, hgraph⟩ := reflection_criterion hdim hn hne hb
  have herg := ergodic_iff_sphereTransitive hv hword hflat
  exact ⟨herg, herg.trans (hfull.trans (closure_eq_top_iff n).symm), herg.trans hgraph⟩

end Dynamics

section PhaseVolume

/-- The normalized position distribution inside the table. -/
def positionProbability (Ω : Set E) : Measure (interior Ω) :=
  (volume (interior Ω))⁻¹ • Measure.comap Subtype.val volume

theorem positionProbability_probability {Ω : Set E} (hne : (interior Ω).Nonempty)
    (hb : Bornology.IsBounded Ω) : IsProbabilityMeasure (positionProbability Ω) := by
  constructor
  rw [positionProbability, Measure.smul_apply,
      (MeasurableEmbedding.subtype_coe isOpen_interior.measurableSet).comap_apply,
      image_univ, Subtype.range_val]
  exact ENNReal.inv_mul_cancel (isOpen_interior.measure_ne_zero volume hne)
    (hb.subset interior_subset).measure_lt_top.ne

/-- Product of normalized volume in the interior with uniform measure on velocities. -/
def phaseProbability (Ω : Set E) : Measure (↥(interior Ω) × ↥(Metric.sphere (0 : E) 1)) :=
  (positionProbability Ω).prod (sphericalProbability E)

/-- Compose collisions in chronological order. -/
def bounce (n : ι → E) (u : E) (word : List ι) : E :=
  word.foldl (fun x j => mirror (n j) x) u

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem bounce_in_group (n : ι → E) (u : E) (word : List ι) :
    ∃ g ∈ reflectionGroup n, bounce n u word = g u := by
  induction word generalizing u with
  | nil => exact ⟨1, (reflectionGroup n).one_mem, rfl⟩
  | cons j l ih =>
    obtain ⟨g, hg, he⟩ := ih (mirror (n j) u)
    exact ⟨g * mirror (n j), (reflectionGroup n).mul_mem hg
      (Subgroup.subset_closure ⟨j, rfl⟩), he⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A finite collision itinerary implies the velocity-word condition. -/
theorem words_of_finite_collisions {S : Type*} [MeasurableSpace S]
    {n : ι → E} {ν : Measure S} {Φ : ℝ → S → S} {v : S → Metric.sphere (0 : E) 1}
    (h : ∀ t, ∀ᵐ s ∂ν, ∃ word : List ι, (v (Φ t s)).val = bounce n (v s).val word) :
    VelocityWords n ν Φ v := by
  intro t
  filter_upwards [h t] with s hs
  obtain ⟨w, he⟩ := hs
  obtain ⟨g, hg, hvel⟩ := bounce_in_group n (v s).val w
  exact ⟨g, hg, he.trans hvel⟩

/-- Specialization to the actual product space and its normalized Liouville measure.
The projection hypothesis is proved by the product construction. The first input
about the dynamics allows a different finite collision list for every trajectory
and time. The second is the analytical factorization of invariant functions. -/
theorem phase_ergodicity_criterion [Finite ι] [Nonempty ι]
    {n : ι → E} {c : ι → ℝ} {Ω : Set E}
    (hdim : 1 < Module.rank ℝ E) (hn : ∀ j, ‖n j‖ = 1)
    (hΩ : Ω = {x : E | ∀ j, ⟪n j, x⟫ ≤ c j})
    (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    {Φ : ℝ → (↥(interior Ω) × ↥(Metric.sphere (0 : E) 1)) →
      (↥(interior Ω) × ↥(Metric.sphere (0 : E) 1))}
    (hcollision : ∀ t, ∀ᵐ p ∂phaseProbability Ω,
      ∃ word : List ι, (Φ t p).2.val = bounce n p.2.val word)
    (hflat : VelocityFactorization n (phaseProbability Ω) Φ Prod.snd) :
    (Velocity.ErgodicFlow (phaseProbability Ω) Φ ↔ SphereTransitive n) ∧
    (Velocity.ErgodicFlow (phaseProbability Ω) Φ ↔ (reflectionGroup n).topologicalClosure = ⊤) ∧
    (Velocity.ErgodicFlow (phaseProbability Ω) Φ ↔
      Infinite (reflectionGroup n) ∧ (facetGraph n).Connected) := by
  letI : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).mp (zero_lt_one.trans hdim)
  letI := positionProbability_probability hne hb
  letI : IsProbabilityMeasure (phaseProbability Ω) := by
    unfold phaseProbability
    infer_instance
  have hv : MeasurePreserving Prod.snd (phaseProbability Ω) (sphericalProbability E) :=
    measurePreserving_snd
  have hw : VelocityWords n (phaseProbability Ω) Φ Prod.snd :=
    words_of_finite_collisions hcollision
  exact ergodicity_criterion (c := c) hdim hn
    (by rw [← hΩ]; exact hne.mono interior_subset) (by rwa [← hΩ]) hv hw hflat

end PhaseVolume

end

end Billiards.Polytope
