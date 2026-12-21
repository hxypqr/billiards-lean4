import Mathlib.Dynamics.Ergodic.Action.OfMinimal
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.IsometricSMul

noncomputable section
open MeasureTheory Measure Filter Set Function MulAction Metric
open scoped Pointwise
namespace Billiards.Velocity

/-!
# Directional invariants for compact symmetry groups

The direction-space step of the convex polytope paper. Take a compact group
of isometries and a set of generators whose generated subgroup is dense in
that group. Invariance is an almost-everywhere equality for each generator.
There is no assumption of a common exceptional set for the whole group.
-/

section Seams

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} [SFinite μ] {ν : Measure Y} {ρ : Measure Z} [NeZero ν] [NeZero ρ]

/-- Two angular descriptions of the same function on a positive-volume
product chart agree as angular functions, without taking a trace. -/
theorem agree_on_product {a b : X → ℂ} {F : Y × X → ℂ}
    (ha : ∀ᵐ p ∂ν.prod μ, F p = a p.2) (hb : ∀ᵐ p ∂ν.prod μ, F p = b p.2) :
    a =ᵐ[μ] b := by
  obtain ⟨_, h⟩ := (ae_ae_of_ae_prod (ha.and hb)).exists
  exact h.mono fun _ hp => hp.1.symm.trans hp.2

/-- On the two sides of an unfolded facet the same chart datum `b` is seen.
The physical datum is `a` on one side and `a ∘ R` on the other. Both
half-charts have positive volume, so `a` is fixed by the reflection `R`. -/
theorem fixed_of_unfolded_facet {a b : X → ℂ} {R : X → X}
    {F : Y × X → ℂ} {F' : Z × X → ℂ}
    (h₁ : ∀ᵐ p ∂ν.prod μ, F p = a p.2) (h₂ : ∀ᵐ p ∂ρ.prod μ, F' p = a (R p.2))
    (h₁' : ∀ᵐ p ∂ν.prod μ, F p = b p.2) (h₂' : ∀ᵐ p ∂ρ.prod μ, F' p = b p.2) :
    a ∘ R =ᵐ[μ] a :=
  (agree_on_product (a := a ∘ R) h₂ h₂').trans (agree_on_product h₁' h₁)

end Seams

section CountableGenerators

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    {μ : Measure X} [SMulInvariantMeasure G X μ] {U : Set G}

/-- Every word in a countable alphabet of generators and their inverses
belongs to a countable list image. -/
theorem countable_generated (hU : U.Countable) : Countable ↥(Subgroup.closure U) := by
  have hi : (U⁻¹ : Set G).Countable := by
    refine (hU.image Inv.inv).mono ?_
    intro x hx
    exact ⟨x⁻¹, hx, inv_inv x⟩
  let A := U ∪ U⁻¹
  letI : Countable A := (hU.union hi).to_subtype
  have hw := Set.countable_range (fun w : List A => (w.map Subtype.val).prod)
  refine Set.Countable.to_subtype (s := (Subgroup.closure U : Set G)) (hw.mono ?_)
  intro x hx
  have hx' : x ∈ (Subgroup.closure U).toSubmonoid := hx
  rw [Subgroup.closure_toSubmonoid] at hx'
  obtain ⟨w, hmem, hw'⟩ := Submonoid.exists_list_of_mem_closure hx'
  refine ⟨w.attach.map (fun z => (⟨z.val, hmem z.val z.property⟩ : A)), ?_⟩
  simpa [List.map_map, Function.comp_def] using hw'

/-- A separate null set is permitted for each generator. -/
theorem ae_fixed_generated {f : X → ℂ} (hinv : ∀ g ∈ U, ∀ᵐ x ∂μ, f (g • x) = f x)
    {g : G} (hg : g ∈ Subgroup.closure U) : ∀ᵐ x ∂μ, f (g • x) = f x := by
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact hinv g hg
  | one => simp
  | mul g h _ _ ig ih =>
    filter_upwards [(tendsto_smul_ae μ h).eventually ig, ih] with x hx hy
    rw [mul_smul, hx, hy]
  | inv g _ ig =>
    filter_upwards [(tendsto_smul_ae μ g⁻¹).eventually ig] with x hx
    rw [smul_inv_smul] at hx
    exact hx.symm

/-- For countably many generators, one can choose a single measurable
representative invariant pointwise under every finite collision word.
Its exceptional set is made invariant before assigning the value zero. -/
theorem invariant_representative [MeasurableConstSMul G X] (hU : U.Countable)
    {f : X → ℂ} (hf : AEMeasurable f μ)
    (hinv : ∀ g ∈ U, ∀ᵐ x ∂μ, f (g • x) = f x) :
    ∃ F : X → ℂ, Measurable F ∧ f =ᵐ[μ] F ∧
      ∀ g ∈ Subgroup.closure U, ∀ x, F (g • x) = F x := by
  let H := Subgroup.closure U
  letI : Countable H := countable_generated hU
  let u := hf.mk f
  let A := {x : X | ∀ h : H, u ((h : G) • x) = u x}
  have hm : MeasurableSet A := by
    unfold A
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun g =>
      measurableSet_eq_fun (hf.measurable_mk.comp (measurable_const_smul (g : G))) hf.measurable_mk
  have hA : ∀ᵐ x ∂μ, x ∈ A := by
    apply ae_all_iff.mpr
    intro g
    filter_upwards [ae_fixed_generated hinv g.property, hf.ae_eq_mk,
      (tendsto_smul_ae μ (g : G)).eventually hf.ae_eq_mk] with x hx hy hz
    exact hz.symm.trans (hx.trans hy)
  have hstable (g : H) {x : X} (hx : x ∈ A) : (g : G) • x ∈ A := by
    intro k
    rw [← mul_smul]
    exact (hx (k * g)).trans (hx g).symm
  refine ⟨A.indicator u, hf.measurable_mk.indicator hm, ?_, ?_⟩
  · filter_upwards [hf.ae_eq_mk, hA] with x hx hax
    rw [Set.indicator_of_mem hax]
    exact hx
  · intro g hg x
    let k : H := ⟨g, hg⟩
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem (show g • x ∈ A from hstable k hx), Set.indicator_of_mem hx]
      exact hx k
    · have hy : g • x ∉ A := by
        intro hy
        have hback : g⁻¹ • g • x ∈ A := hstable k⁻¹ hy
        exact hx (by simpa using hback)
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]

end CountableGenerators

section OrbitDistance

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- Distance to the orbit of a chosen direction, as a complex observable. -/
def orbitDistance (G : Type*) [Group G] [MulAction G X] (x y : X) : ℂ :=
  (infDist y (orbit G x) : ℂ)

theorem orbitDistance_invariant (x y : X) (g : G) :
    orbitDistance G x (g • y) = orbitDistance G x y := by
  have h := infDist_image (t := orbit G x) (x := y) (isometry_smul X g)
  change infDist (g • y) (g • orbit G x) = _ at h
  rw [smul_orbit] at h
  exact congrArg Complex.ofReal h

end OrbitDistance

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
    {μ : Measure X} [IsFiniteMeasure μ]

section Transitive

variable [SMulInvariantMeasure G X μ]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- A direction function fixed a.e. by the side reflections is fixed a.e.
by every element of the closed reflection group. For each measurable level set,
the parameter values preserving it modulo null sets form a closed set. -/
theorem ae_fixed_closure {U : Set G} {f : X → ℂ} (hf : AEMeasurable f μ)
    (hinv : ∀ g ∈ U, ∀ᵐ x ∂μ, f (g • x) = f x)
    {g : G} (hg : g ∈ (Subgroup.closure U).topologicalClosure) :
    ∀ᵐ x ∂μ, f (g • x) = f x := by
  change (fun x => f (g • x)) =ᵐ[μ] f
  apply Filter.EventuallyEq.of_forall_separating_preimage MeasurableSet
  intro V hV
  let a : C(G × X, X) := ⟨(· • ·).uncurry, continuous_smul⟩
  have hclosed := isClosed_setOf_preimage_ae_eq a.curry.continuous
    (fun g => measurePreserving_smul g μ) (f ⁻¹' V) (hf.nullMeasurable hV) (measure_ne_top _ _)
  refine (closure_minimal ?_ hclosed) hg
  intro k hk
  filter_upwards [ae_fixed_generated hinv hk] with x hx
  exact propext (show f (k • x) ∈ V ↔ f x ∈ V by rw [hx])

/-- Transitivity implies ergodicity of the group action. Fubini first fixes
a direction for which almost every group element preserves set membership.
Right translation of that Haar-conull set then compares any two such directions. -/
theorem ergodic_of_transitive (htr : IsPretransitive G X) : ErgodicSMul G X μ := by
  borelize G
  refine ⟨fun {s} hs hinv => ?_⟩
  have hgood : ∀ᵐ x ∂μ, ∀ᵐ g ∂(haar : Measure G), g • x ∈ s ↔ x ∈ s := by
    rw [ae_ae_comm]
    · exact ae_of_all _ fun g => (hinv g).mem_iff
    · exact ((hs.preimage (measurable_snd.smul measurable_fst)).mem.iff
        (hs.preimage measurable_fst).mem).setOf
  suffices (∃ᵐ x ∂μ, x ∈ s) → ∀ᵐ x ∂μ, x ∈ s by
    simp only [eventuallyConst_set, ← not_frequently]
    exact or_not_of_imp this
  intro hpos
  obtain ⟨x, hx, hx'⟩ := (hpos.and_eventually hgood).exists
  filter_upwards [hgood] with y hy
  obtain ⟨k, hk⟩ := htr.exists_smul_eq x y
  have hp := (quasiMeasurePreserving_mul_right (haar : Measure G) k).ae hx'
  obtain ⟨g, hg, hg'⟩ := (hy.and hp).exists
  rw [mul_smul, hk] at hg'
  exact hg.mp (hg'.mpr hx)

/-- For a dense generated subgroup of a transitive compact action,
a.e. measurability suffices for rigidity. -/
theorem ae_constant_of_generators {U : Set G}
    (hd : Dense (Subgroup.closure U : Set G)) (htr : IsPretransitive G X)
    {f : X → ℂ} (hf : AEMeasurable f μ)
    (hinv : ∀ g ∈ U, ∀ᵐ x ∂μ, f (g • x) = f x) :
    ∃ c, f =ᵐ[μ] const X c := by
  letI : ErgodicSMul G X μ := ergodic_of_transitive htr
  apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
  intro V hV
  apply eventuallyConst_set.mp
  refine aeconst_of_forall_preimage_smul_ae_eq G (hf.nullMeasurable hV) ?_
  intro g
  filter_upwards [ae_fixed_closure hf hinv (g := g) (hd g)] with x hx
  exact propext (show f (g • x) ∈ V ↔ f x ∈ V by rw [hx])

end Transitive

/-- The zero-frequency angular criterion in terms of the given set of generators. -/
def OnlyConstants (U : Set G) (μ : Measure X) : Prop :=
  ∀ f : X → ℂ, MemLp f 2 μ → (∀ g ∈ U, ∀ᵐ x ∂μ, f (g • x) = f x) →
    ∃ c, f =ᵐ[μ] const X c

section Orbit

variable [IsIsometricSMul G X]

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] in
/-- If the distance observable is a.e. constant, full support makes it
pointwise constant. A compact orbit is closed, hence that orbit is all of X. -/
theorem transitive_of_onlyConstants [μ.IsOpenPosMeasure] {U : Set G}
    (h : OnlyConstants U μ) : IsPretransitive G X := by
  constructor
  intro x y
  have hc : Continuous (orbitDistance G x) :=
    Complex.continuous_ofReal.comp (continuous_infDist_pt (orbit G x))
  obtain ⟨c, he⟩ := h (orbitDistance G x)
    (hc.memLp_of_hasCompactSupport (.of_compactSpace _))
    (fun g _ => ae_of_all _ fun z => orbitDistance_invariant x z g)
  have heq := Measure.eq_of_ae_eq he hc continuous_const
  have hx : x ∈ orbit G x := mem_orbit_self _
  have hdist : infDist y (orbit G x) = infDist x (orbit G x) :=
    Complex.ofReal_injective ((congrFun heq y).trans (congrFun heq x).symm)
  have hk : IsCompact (orbit G x) :=
    isCompact_range (show Continuous fun g : G => g • x from continuous_id.smul continuous_const)
  exact mem_orbit_iff.mp ((hk.isClosed.mem_iff_infDist_zero ⟨x, hx⟩).mpr
    (hdist.trans (infDist_zero_of_mem hx)))

/-- For a compact isometric action on a compact metric direction space with
a full-support finite invariant measure, it suffices to test the individual
generators of a dense subgroup. -/
theorem onlyConstants_iff_transitive [SMulInvariantMeasure G X μ] [μ.IsOpenPosMeasure]
    {U : Set G} (hd : Dense (Subgroup.closure U : Set G)) :
    OnlyConstants U μ ↔ IsPretransitive G X :=
  ⟨transitive_of_onlyConstants, fun htr _ hf hinv =>
    ae_constant_of_generators hd htr hf.aemeasurable hinv⟩

/-- No density hypothesis on the original generators is needed if the acting
group in the conclusion is the closure of the generated subgroup. In a
polytope one takes `U` to be the individual facet reflections. -/
theorem onlyConstants_iff_closure_transitive [SMulInvariantMeasure G X μ]
    [μ.IsOpenPosMeasure] (U : Set G) :
    OnlyConstants U μ ↔ IsPretransitive (Subgroup.closure U).topologicalClosure X := by
  let K := (Subgroup.closure U).topologicalClosure
  let V : Set K := K.subtype ⁻¹' U
  have hu : U ⊆ (K : Set G) :=
    Subset.trans Subgroup.subset_closure (SetLike.coe_subset_coe.mpr
      (Subgroup.closure U).le_topologicalClosure)
  have heq : K.subtype '' V = U := by
    apply Set.image_preimage_eq_of_subset
    rwa [Subgroup.coe_subtype, Subtype.range_coe]
  have hd : Dense (Subgroup.closure V : Set K) := by
    intro k
    rw [closure_subtype]
    change K.subtype k ∈ closure (K.subtype '' (Subgroup.closure V : Set K))
    rw [← Subgroup.coe_map, MonoidHom.map_closure, heq, ← Subgroup.topologicalClosure_coe]
    exact k.property
  letI : CompactSpace K :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure _).isCompact
  letI : SecondCountableTopology K :=
    Topology.IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  letI : IsIsometricSMul K X := ⟨fun k => isometry_smul X (k : G)⟩
  have hiff : OnlyConstants U μ ↔ OnlyConstants V μ := by
    constructor
    · intro h f hf hinv
      exact h f hf fun g hg => hinv ⟨g, hu hg⟩ hg
    · intro h f hf hinv
      exact h f hf fun k hk => hinv (k : G) hk
  exact hiff.trans (onlyConstants_iff_transitive hd)

end Orbit

section PhaseSpace

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {Φ : ℝ → S → S}

/-- Set-theoretic ergodicity of a time family. Each time has its own
exceptional set. No continuity of the chosen representatives is imposed. -/
def ErgodicFlow (ν : Measure S) (Φ : ℝ → S → S) : Prop :=
  ∀ A : Set S, MeasurableSet A → (∀ t, (Φ t) ⁻¹' A =ᵐ[ν] A) → EventuallyConst A (ae ν)

theorem ErgodicFlow.ae_constant (herg : ErgodicFlow ν Φ) {f : S → ℂ}
    (hf : Measurable f) (hinv : ∀ t, ∀ᵐ s ∂ν, f (Φ t s) = f s) :
    ∃ c, f =ᵐ[ν] const S c := by
  apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
  intro V hV
  refine eventuallyConst_set.mp (herg _ (hf hV) ?_)
  intro t
  filter_upwards [hinv t] with s hs
  exact propext (show f (Φ t s) ∈ V ↔ f s ∈ V by rw [hs])

theorem ergodicFlow_of_L2 [IsFiniteMeasure ν]
    (h : ∀ f : S → ℂ, MemLp f 2 ν → (∀ t, ∀ᵐ s ∂ν, f (Φ t s) = f s) →
      ∃ c, f =ᵐ[ν] const S c) : ErgodicFlow ν Φ := by
  intro A hA hinv
  let f := A.indicator (fun _ => (1 : ℂ))
  have hi (t : ℝ) : ∀ᵐ s ∂ν, f (Φ t s) = f s := by
    filter_upwards [(hinv t).mem_iff] with s hs
    change Φ t s ∈ A ↔ s ∈ A at hs
    unfold f
    by_cases hmem : s ∈ A
    · rw [Set.indicator_of_mem (hs.mpr hmem), Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem (hs.not.mpr hmem), Set.indicator_of_notMem hmem]
  obtain ⟨c, hc⟩ := h f ((memLp_const _).indicator hA) hi
  rw [eventuallyConst_set]
  by_cases hz : c = 0
  · right
    filter_upwards [hc] with s hs
    intro hmem
    exact one_ne_zero (((Set.indicator_of_mem hmem _).symm.trans hs).trans hz)
  · left
    filter_upwards [hc] with s hs
    by_contra hn
    exact hz (hs.symm.trans (Set.indicator_of_notMem hn _))

variable [SMulInvariantMeasure G X μ] [IsIsometricSMul G X] [μ.IsOpenPosMeasure]
    {v : S → X} {U : Set G}

/-- For this implication, it suffices that the velocity at each time differs
from the starting velocity by some word in the generators. No particular
word needs to be geometrically realizable. -/
theorem transitive_of_ergodicFlow (hU : U.Countable)
    (hv : MeasurePreserving v ν μ)
    (hword : ∀ t, ∀ᵐ s ∂ν, ∃ g ∈ Subgroup.closure U, v (Φ t s) = g • v s)
    (herg : ErgodicFlow ν Φ) :
    IsPretransitive (Subgroup.closure U).topologicalClosure X := by
  apply (onlyConstants_iff_closure_transitive (μ := μ) U).mp
  intro f hf hinv
  obtain ⟨F, hF, heq, hfix⟩ := invariant_representative hU hf.aemeasurable hinv
  have hi (t : ℝ) : ∀ᵐ s ∂ν, (F ∘ v) (Φ t s) = (F ∘ v) s := by
    filter_upwards [hword t] with s hs
    obtain ⟨g, hg, he⟩ := hs
    rw [Function.comp_apply, he, hfix g hg]
    rfl
  obtain ⟨c, hc⟩ := herg.ae_constant (hF.comp hv.measurable) hi
  have hconst : ∀ᵐ x ∂ν.map v, F x = c :=
    (ae_map_iff hv.aemeasurable (measurableSet_eq_fun hF measurable_const)).mpr hc
  rw [hv.map_eq] at hconst
  exact ⟨c, heq.trans hconst⟩

/-- The dynamical input in the other direction is the zero-frequency part
of spatial rigidity, including the comparison of angular data across facets.
The other assumptions describe the velocity projection and finite collisions. -/
theorem ergodicFlow_iff_transitive [IsFiniteMeasure ν] (hU : U.Countable)
    (hv : MeasurePreserving v ν μ)
    (hword : ∀ t, ∀ᵐ s ∂ν, ∃ g ∈ Subgroup.closure U, v (Φ t s) = g • v s)
    (hflat : ∀ f : S → ℂ, MemLp f 2 ν → (∀ t, ∀ᵐ s ∂ν, f (Φ t s) = f s) →
      ∃ a : X → ℂ, MemLp a 2 μ ∧ f =ᵐ[ν] a ∘ v ∧
        ∀ g ∈ U, ∀ᵐ x ∂μ, a (g • x) = a x) :
    ErgodicFlow ν Φ ↔ IsPretransitive (Subgroup.closure U).topologicalClosure X := by
  refine ⟨transitive_of_ergodicFlow hU hv hword, fun ht => ergodicFlow_of_L2 ?_⟩
  intro f hf hi
  obtain ⟨a, ha, heq, hfix⟩ := hflat f hf hi
  obtain ⟨c, hc⟩ := (onlyConstants_iff_closure_transitive (μ := μ) U).mpr ht a ha hfix
  exact ⟨c, heq.trans (hv.quasiMeasurePreserving.ae_eq_comp hc)⟩

end PhaseSpace

end Billiards.Velocity
