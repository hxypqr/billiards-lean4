import Billiards.FrameChart
import Billiards.Facet

/-!
# Physical and reflected representatives for the polytope core

The phase law uses normalized position measure on the interior subtype.
Zero extension converts it into a spatial-volume representative. Pullback
to the first frame column and unfolding a facet commute with this change
of representatives up to the corresponding product null sets.
-/

noncomputable section
open MeasureTheory Measure Filter Set Function Metric
open scoped Billiards.Polytope ENNReal RealInnerProductSpace Classical
open Billiards.Reflection Billiards.Graph Billiards.Polygon

namespace Billiards.Polytope.PhaseExtension

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Y]
    {Ω : Set E} {ν : Measure Y}

local notation "S" => (sphere (0 : E) 1)
local notation "σ" => sphericalProbability E

/-- Include the interior subtype in the ambient product. -/
def embed : ↥(interior Ω) × Y → E × Y := Prod.map Subtype.val id

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem embedding : MeasurableEmbedding (embed (Ω := Ω) (Y := Y)) :=
  (MeasurableEmbedding.subtype_coe isOpen_interior.measurableSet).prodMap MeasurableEmbedding.id

/-- The same extension works for velocities and for frames. -/
def zeroExtend (g : ↥(interior Ω) × Y → ℂ) : E × Y → ℂ :=
  Function.extend embed g (fun _ => 0)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem measurable_zeroExtend {g : ↥(interior Ω) × Y → ℂ} (hg : Measurable g) :
    Measurable (zeroExtend g) :=
  embedding.measurable_extend hg measurable_const

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
@[simp] theorem zeroExtend_embed (g : ↥(interior Ω) × Y → ℂ) (z : ↥(interior Ω) × Y) :
    zeroExtend g (embed z) = g z :=
  embedding.injective.extend_apply _ _ _

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Y] in
theorem zeroExtend_outside (g : ↥(interior Ω) × Y → ℂ) {z : E × Y}
    (hz : z.1 ∉ interior Ω) : zeroExtend g z = 0 := by
  apply Function.extend_apply'
  rintro ⟨a, rfl⟩
  exact hz a.1.property

variable [SFinite ν]

/-- Exact conversion from normalized position to chart volume. -/
theorem volume_map (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (ν : Measure Y) [SFinite ν] :
    volume (interior Ω) • (((positionProbability Ω).prod ν).map embed) =
      (volume.restrict (interior Ω)).prod ν := by
  letI := positionProbability_probability hne hb
  rw [embed, ← Measure.map_prod_map _ _ measurable_subtype_coe measurable_id,
    Measure.map_id, positionProbability, Measure.map_smul,
    (MeasurableEmbedding.subtype_coe isOpen_interior.measurableSet).map_comap,
    Subtype.range_val, Measure.prod_smul_left, smul_smul,
    ENNReal.mul_inv_cancel (isOpen_interior.measure_ne_zero volume hne)
      (hb.subset interior_subset).measure_lt_top.ne, one_smul]

theorem memLp_zeroExtend (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    {g : ↥(interior Ω) × Y → ℂ} (hm : Measurable g)
    (hg : MemLp g 2 ((positionProbability Ω).prod ν)) :
    MemLp (zeroExtend g) 2 (volume.prod ν) := by
  have hi : MemLp (zeroExtend g) 2 (((positionProbability Ω).prod ν).map embed) := by
    rw [memLp_map_measure_iff (measurable_zeroExtend hm).aestronglyMeasurable
      embedding.measurable.aemeasurable]
    simpa only [Function.comp_def, zeroExtend_embed] using hg
  have hj := hi.smul_measure (c := volume (interior Ω)) (hb.subset interior_subset).measure_lt_top.ne
  rw [volume_map hne hb, Measure.restrict_prod_eq_prod_univ,
    ← memLp_indicator_iff_restrict (isOpen_interior.measurableSet.prod MeasurableSet.univ)] at hj
  refine hj.ae_eq (Eventually.of_forall fun z => ?_)
  by_cases hz : z.1 ∈ interior Ω
  · exact Set.indicator_of_mem (show z ∈ interior Ω ×ˢ (Set.univ : Set Y) from
      ⟨hz, mem_univ _⟩) _
  · exact (Set.indicator_of_notMem (fun hx => hz hx.1) _).trans (zeroExtend_outside g hz).symm

/-- Equality under the normalized law gives equality under full volume
after zero extension, including off the physical interior. -/
theorem zeroExtend_congr (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    {g h : ↥(interior Ω) × Y → ℂ} (hg : Measurable g) (hh : Measurable h)
    (he : g =ᵐ[(positionProbability Ω).prod ν] h) :
    zeroExtend g =ᵐ[volume.prod ν] zeroExtend h := by
  have he' : zeroExtend g =ᵐ[((positionProbability Ω).prod ν).map embed] zeroExtend h := by
    apply (ae_map_iff embedding.measurable.aemeasurable
      (measurableSet_eq_fun (measurable_zeroExtend hg) (measurable_zeroExtend hh))).mpr
    simp only [zeroExtend_embed]
    exact he
  have ha := he'.filter_mono ((Measure.AbsolutelyContinuous.rfl.smul_left
    (volume (interior Ω))).ae_le)
  rw [volume_map hne hb, Measure.restrict_prod_eq_prod_univ] at ha
  filter_upwards [(ae_restrict_iff'
    (isOpen_interior.measurableSet.prod MeasurableSet.univ)).mp ha] with z hz
  by_cases hy : z.1 ∈ interior Ω
  · exact hz ⟨hy, mem_univ _⟩
  · rw [zeroExtend_outside g hy, zeroExtend_outside h hy]

def extend (f : Lp ℂ 2 (phaseProbability Ω)) : E × ↥S → ℂ := zeroExtend f

theorem measurable_extend (f : Lp ℂ 2 (phaseProbability Ω)) :
    Measurable (extend f) := measurable_zeroExtend (Lp.stronglyMeasurable f).measurable

theorem physical (f : Lp ℂ 2 (phaseProbability Ω)) :
    ∀ᵐ p ∂phaseProbability Ω, f p = extend f (p.1.val, p.2) :=
  Eventually.of_forall fun p => (zeroExtend_embed f p).symm

variable [Nontrivial E]

theorem memLp_extend (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (f : Lp ℂ 2 (phaseProbability Ω)) : MemLp (extend f) 2 (volume.prod σ) :=
  memLp_zeroExtend (ν := σ) hne hb (Lp.stronglyMeasurable f).measurable (Lp.memLp f)

omit [Nontrivial E] in
/-- Chart volume is preserved by simultaneous reflection of position and
the auxiliary variable, for both the sphere and the frame law. -/
theorem reflect_prod (u p : E) {T : Y → Y} (ht : MeasurePreserving T ν ν) :
    MeasurePreserving (Prod.map (Facet.reflect u p) T)
      ((volume : Measure E).prod ν) ((volume : Measure E).prod ν) :=
  (Facet.reflect_preserving u p).prod ht

theorem reflect_phase (u p : E) :
    MeasurePreserving (Prod.map (Facet.reflect u p) (fun v : S => mirror u • v))
      ((volume : Measure E).prod σ) ((volume : Measure E).prod σ) :=
  reflect_prod u p (measurePreserving_smul (mirror u) _)

omit [Nontrivial E] in
theorem reflect_frame (a : Frame E) (u p : E) :
    MeasurePreserving (Prod.map (Facet.reflect u p) (Frame.reflect u))
      ((volume : Measure E).prod (Frame.stiefel a))
      ((volume : Measure E).prod (Frame.stiefel a)) :=
  reflect_prod u p (Frame.reflect_preserving a u)

/-- Restrict the reflected continuation to the chart ball. -/
def unfoldBall (u p : E) (r : ℝ) (T : Y → Y) (F : E × Y → ℂ) : E × Y → ℂ :=
  (ball p r ×ˢ univ).indicator
    ({z : E × Y | ⟪u, p⟫ < ⟪u, z.1⟫}.piecewise
      (F ∘ Prod.map (Facet.reflect u p) T) F)

omit [Nontrivial E] in
theorem memLp_unfoldBall (u p : E) (r : ℝ) {T : Y → Y} (ht : MeasurePreserving T ν ν)
    {F : E × Y → ℂ} (hf : MemLp F 2 (volume.prod ν)) :
    MemLp (unfoldBall u p r T F) 2 (volume.prod ν) := by
  apply MemLp.indicator (isOpen_ball.measurableSet.prod MeasurableSet.univ)
  refine MemLp.piecewise ?_ ((hf.comp_measurePreserving (reflect_prod u p ht)).restrict _)
    (hf.restrict _)
  exact measurableSet_lt measurable_const
    ((continuous_const.inner continuous_id).measurable.comp measurable_fst)

omit [Nontrivial E] in
theorem unfoldBall_congr (u p : E) (r : ℝ) {T : Y → Y} (ht : MeasurePreserving T ν ν)
    {F G : E × Y → ℂ} (he : F =ᵐ[volume.prod ν] G) :
    unfoldBall u p r T F =ᵐ[volume.prod ν] unfoldBall u p r T G := by
  filter_upwards [he, (reflect_prod u p ht).quasiMeasurePreserving.ae he] with z hz hz'
  simp only [unfoldBall, Set.indicator, Set.piecewise, comp_apply, hz, hz']

def facetExtend (u p : E) (r : ℝ) (f : Lp ℂ 2 (phaseProbability Ω)) :=
  unfoldBall u p r (fun v : S => mirror u • v) (extend f)

omit [Nontrivial E] in
theorem facet_eq (u p : E) (r : ℝ) (f : Lp ℂ 2 (phaseProbability Ω)) :
    facetExtend u p r f = (ball p r ×ˢ univ).indicator
      (Facet.Patch.unfolded u p (extend f)) := by
  funext z
  simp only [facetExtend, unfoldBall, Set.indicator, Set.piecewise, Set.mem_setOf_eq,
    comp_apply, Facet.Patch.unfolded]
  rfl

omit [Nontrivial E] in
theorem measurable_facet (u p : E) (r : ℝ) (f : Lp ℂ 2 (phaseProbability Ω)) :
    Measurable (facetExtend u p r f) := by
  rw [facet_eq]
  exact (Facet.Patch.measurable_unfolded u p (measurable_extend f)).indicator
    (isOpen_ball.measurableSet.prod MeasurableSet.univ)

theorem memLp_facet (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (u p : E) (r : ℝ) (f : Lp ℂ 2 (phaseProbability Ω)) :
    MemLp (facetExtend u p r f) 2 (volume.prod σ) :=
  memLp_unfoldBall u p r (measurePreserving_smul (mirror u) _) (memLp_extend hne hb f)

local notation "J" => Lp ℂ 2 (phaseProbability Ω)

omit [Nontrivial E] in
/-- A physical lift in frame coordinates, on the full ambient product. -/
theorem frame_ae (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    {a : Frame E} {g : Lp ℂ 2 (Frame.frameProbability Ω a)} {f : J}
    (he : ⇑g =ᵐ[Frame.frameProbability Ω a] f ∘ Frame.project) :
    zeroExtend g =ᵐ[volume.prod (Frame.stiefel a)] extend f ∘ Frame.project := by
  have hm := (Lp.stronglyMeasurable f).measurable.comp (Frame.project_phase Ω a).measurable
  refine (zeroExtend_congr (ν := Frame.stiefel a) hne hb
    (Lp.stronglyMeasurable g).measurable hm he).trans ?_
  filter_upwards with z
  by_cases hx : z.1 ∈ interior Ω
  · let q : ↥(interior Ω) × Frame E := (⟨z.1, hx⟩, z.2)
    exact (zeroExtend_embed (f ∘ Frame.project) q).trans
      (zeroExtend_embed f (Frame.project q)).symm
  · exact (zeroExtend_outside _ hx).trans
      (zeroExtend_outside f (z := Frame.project z) hx).symm

omit [Nontrivial E] in
theorem frame_facet_ae (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (u p : E) (r : ℝ) {a : Frame E} {g : Lp ℂ 2 (Frame.frameProbability Ω a)} {f : J}
    (he : ⇑g =ᵐ[Frame.frameProbability Ω a] f ∘ Frame.project) :
    unfoldBall u p r (Frame.reflect u) (zeroExtend g) =ᵐ[volume.prod (Frame.stiefel a)]
      facetExtend u p r f ∘ Frame.project := by
  refine (unfoldBall_congr u p r (Frame.reflect_preserving a u)
    (frame_ae hne hb he)).trans ?_
  filter_upwards with z
  simp only [facetExtend, unfoldBall, Set.indicator, Set.piecewise, Set.mem_setOf_eq,
    comp_apply]
  rfl

variable {ι : Type*} {n : ι → E} {a : Frame E}
local notation "H" => Lp ℂ 2 (Frame.frameProbability Ω a)
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {core : Set (Jet G)} {u p : E} {r : ℝ}

/-- Use the geometric patch to supply all the set and transport data. -/
def facetChart (A : Facet.Patch Ω u p r) (B : Frame.Chart a (ball p r) core) :
    CoreFacet Ω core (mirror u) where
  chart := ball p r
  connected := Metric.isConnected_ball A.pos
  isOpen := isOpen_ball
  patch := B.toCoreChart
  left := Facet.left u p r
  right := Facet.right u p r
  left_pos := A.left_volume.ne'
  right_pos := A.right_volume.ne'
  left_chart := inter_subset_left
  right_chart := inter_subset_left
  left_base := A.left_base
  T := Facet.reflect u p
  right_base := fun _ hx => A.left_base (A.right_to_left hx)
  spatial := Facet.reflect_preserving u p

/-- Reading an arbitrary frame vector in the interior chart means taking
its zero extension with respect to ambient spatial volume. -/
def ReadsInterior (pull : H → G) (B : Frame.Chart a (interior Ω) core) : Prop :=
  ∀ g : H, ∀ᵐ x ∂volume, ∀ᵐ k ∂Frame.stiefel a, B.read (pull g) x k = zeroExtend g (x, k)

/-- Reading a facet chart additionally reflects both columns on the
reflected half, then extends by zero off the patch. -/
def ReadsFacet (pull : H → G) (u : E) (B : Frame.Chart a (ball p r) core) : Prop :=
  ∀ g : H, ∀ᵐ x ∂volume, ∀ᵐ k ∂Frame.stiefel a,
    B.read (pull g) x k = unfoldBall u p r (Frame.reflect u) (zeroExtend g) (x, k)

def restrict {pull : H → G} (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    {B : Frame.Chart a (interior Ω) core} (hB : ReadsInterior pull B)
    {g : H} {f : J} (he : ⇑g =ᵐ[Frame.frameProbability Ω a] f ∘ Frame.project) :
    B.toCoreChart.Section (pull g) (extend f) := by
  apply B.sectionOfRepresentative (pull g) (measurable_extend f)
  filter_upwards [hB g, ae_ae_of_ae_prod (frame_ae hne hb he)] with x hx hx'
  filter_upwards [hx, hx'] with k hk hk'
  exact hk.trans hk'

def trace {pull : H → G} (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (A : Facet.Patch Ω u p r) {B : Frame.Chart a (ball p r) core} (hB : ReadsFacet pull u B)
    {g : H} {f : J} (he : ⇑g =ᵐ[Frame.frameProbability Ω a] f ∘ Frame.project) :
    (facetChart A B).Trace (pull g) (extend f) := by
  refine ⟨facetExtend u p r f, B.sectionOfRepresentative (pull g) (measurable_facet u p r f) ?_,
    ?_, ?_⟩
  · filter_upwards [hB g, ae_ae_of_ae_prod (frame_facet_ae hne hb u p r he)] with x hx hx'
    filter_upwards [hx, hx'] with k hk hk'
    exact hk.trans hk'
  · filter_upwards with z hz
    rw [facet_eq, Set.indicator_of_mem (show z ∈ ball p r ×ˢ (univ : Set S) from
      ⟨hz.1, mem_univ _⟩)]
    exact if_neg (not_lt.mpr (le_of_lt hz.2))
  · filter_upwards with z hz
    rw [facet_eq, Set.indicator_of_mem (show z ∈ ball p r ×ˢ (univ : Set S) from
      ⟨hz.1, mem_univ _⟩)]
    exact if_pos hz.2

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ψ : ℝ → X → X}
    {Φ : ℝ → Z Ω → Z Ω}

omit [Nontrivial E] in
/-- A factorization of the folding map through the frame projection
supplies the L² factorization needed below. -/
theorem lift_comp (P : Folding μ (phaseProbability Ω) ψ Φ)
    {q : X → ↥(interior Ω) × Frame E} (hq : MeasurePreserving q μ (Frame.frameProbability Ω a))
    (hp : P.fold =ᵐ[μ] Frame.project ∘ q) (f : J) :
    Lp.compMeasurePreserving P.fold P.preserve f =
      Lp.compMeasurePreserving q hq (Frame.phaseLift Ω a f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving f P.preserve,
    Lp.coeFn_compMeasurePreserving (Frame.phaseLift Ω a f) hq,
    hq.quasiMeasurePreserving.ae (Frame.phaseLift_ae Ω a f), hp] with x hx hy he h
  rw [hx, hy, comp_apply, comp_apply, he, h]
  rfl

omit [Nontrivial E] in
theorem memLp_frame (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (g : H) : MemLp (zeroExtend g) 2 (volume.prod (Frame.stiefel a)) :=
  memLp_zeroExtend (ν := Frame.stiefel a) hne hb
    (Lp.stronglyMeasurable g).measurable (Lp.memLp g)

omit [Nontrivial E] in
theorem memLp_frame_facet (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (u p : E) (r : ℝ) (g : H) :
    MemLp (unfoldBall u p r (Frame.reflect u) (zeroExtend g)) 2
      (volume.prod (Frame.stiefel a)) :=
  memLp_unfoldBall u p r (Frame.reflect_preserving a u) (memLp_frame hne hb g)

/-- Assemble the core atlas for a folding that forgets the second frame
column. The two chart read laws are independent of physical observables,
their moment matrices and the flatness equations. -/
def atlas {core : Set (Jet (Lp ℂ 2 μ))} (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (P : Folding μ (phaseProbability Ω) ψ Φ)
    (pull : H → Lp ℂ 2 μ)
    (hp : ∀ f : J, Lp.compMeasurePreserving P.fold P.preserve f = pull (Frame.phaseLift Ω a f))
    (B : Frame.Chart a (interior Ω) core) (hB : ReadsInterior pull B)
    {centers : ι → E} {radii : ι → ℝ}
    (A : ∀ i, Facet.Patch Ω (n i) (centers i) (radii i))
    (C : ∀ i, Frame.Chart a (ball (centers i) (radii i)) core)
    (hC : ∀ i, ReadsFacet pull (n i) (C i)) : CoreAtlas n Ω P core := by
  exact
    { first := B.toCoreChart
      facet := fun i => facetChart (A i) (C i)
      extend := extend
      physical := physical
      restrict := fun f => by
        rw [hp]
        exact restrict hne hb hB (Frame.phaseLift_ae Ω a f)
      match_facet := fun f i => by
        rw [hp]
        exact trace hne hb (A i) (hC i) (Frame.phaseLift_ae Ω a f) }

end Billiards.Polytope.PhaseExtension
