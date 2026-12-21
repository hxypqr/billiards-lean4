import Billiards.WallTopology
import Billiards.WallVolume
import Billiards.WallTransitions
import Billiards.Clearance
import Billiards.FlatLaunch

/-!
# Measured frame charts of the regular polytope double

Interior sheets and unfolded facet balls have the same coordinate
density. The measurable extensions act as inverses on the chart domains.
-/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace
namespace Billiards.Polytope.Wall
open Development

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] {Ω : Set E} {n : ι → E} {W : Wall Ω n} {f : Frame E}

def density (Ω : Set E) := (2 * volume (interior Ω))⁻¹

structure Window (W : Wall Ω n) (f : Frame E) where
  U : Set E
  opened : IsOpen U
  bounded : Bornology.IsBounded U
  point : ↥U
  place : ↥U × Frame E → W.State
  embedding : IsOpenEmbedding place
  law : MeasurePreserving place (density Ω •
    ((volume.comap (Subtype.val : ↥U → E)).prod (Frame.stiefel f)))
    ((W.measure f).restrict (range place))

namespace Window
variable (B : Window W f)

def embed : ↥B.U × Frame E → E × Frame E := Prod.map Subtype.val id

theorem open_embed : IsOpenEmbedding B.embed :=
  B.opened.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id

def coord : W.State → E × Frame E :=
  Function.extend B.place B.embed (fun _ => (B.point.val, f))

def put : E × Frame E → W.State :=
  Function.extend B.embed B.place (fun z => B.place (B.point, z.2))

@[simp] theorem coord_place (z : ↥B.U × Frame E) : B.coord (B.place z) = (z.1.val, z.2) :=
  B.embedding.injective.extend_apply _ _ _

theorem put_eq (z : E × Frame E) (hz : z.1 ∈ B.U) :
    B.put z = B.place (⟨z.1, hz⟩, z.2) :=
  B.open_embed.injective.extend_apply _ _ (⟨z.1, hz⟩, z.2)

theorem coord_measurable : Measurable B.coord :=
  B.embedding.measurableEmbedding.measurable_extend B.open_embed.continuous.measurable
    measurable_const

theorem put_measurable : Measurable B.put :=
  B.open_embed.measurableEmbedding.measurable_extend B.law.measurable
    (B.law.measurable.comp (measurable_const.prodMk measurable_snd))

theorem continuous_put : ContinuousOn B.put (B.U ×ˢ univ) := by
  rw [continuousOn_iff_continuous_restrict]
  let j := fun z : ↥(B.U ×ˢ (univ : Set (Frame E))) => ((⟨z.val.1, z.property.1⟩ : B.U), z.val.2)
  have hc : Continuous j :=
    (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
  exact (B.embedding.continuous.comp hc).congr fun z => (B.put_eq z.val z.property.1).symm

theorem continuous_coord : ContinuousOn B.coord (range B.place) := by
  rw [continuousOn_iff_continuous_restrict]
  let H := B.embedding.isEmbedding.toHomeomorph
  apply (B.open_embed.continuous.comp H.symm.continuous).congr
  rintro ⟨_, z, rfl⟩
  change B.embed (H.symm (H z)) = B.coord (B.place z)
  rw [H.symm_apply_apply, B.coord_place]
  rfl

def partialMap : PartialEquiv W.State (E × Frame E) where
  toFun := B.coord
  invFun := B.put
  source := range B.place
  target := B.U ×ˢ univ
  map_source' := by
    rintro _ ⟨z, rfl⟩
    rw [B.coord_place]
    exact ⟨z.1.property, mem_univ _⟩
  map_target' := by
    intro z hz
    rw [B.put_eq z hz.1]
    exact mem_range_self _
  left_inv' := by
    rintro _ ⟨z, rfl⟩
    rw [B.coord_place, B.put_eq _ z.1.property]
  right_inv' := by
    intro z hz
    rw [B.put_eq z hz.1, B.coord_place]

theorem preserving :
    MeasurePreserving B.coord ((W.measure f).restrict (range B.place))
      ((density Ω • (volume : Measure E).prod (Frame.stiefel f)).restrict (B.U ×ˢ univ)) := by
  letI : IsFiniteMeasure (volume.comap (Subtype.val : ↥B.U → E)) := by
    constructor
    rw [(MeasurableEmbedding.subtype_coe B.opened.measurableSet).comap_apply, image_univ,
      Subtype.range_val]
    exact B.bounded.measure_lt_top
  refine ⟨B.coord_measurable, ?_⟩
  have he : B.coord ∘ B.place = B.embed := funext B.coord_place
  rw [← B.law.map_eq, Measure.map_map B.coord_measurable B.law.measurable, he,
    Measure.map_smul, embed, ← Measure.map_prod_map _ _ measurable_subtype_coe measurable_id,
    Measure.map_id, (MeasurableEmbedding.subtype_coe B.opened.measurableSet).map_comap,
    Subtype.range_val, Measure.restrict_prod_eq_prod_univ, Measure.restrict_smul]

def chart : Chart (W.measure f) (density Ω • (volume : Measure E).prod (Frame.stiefel f)) where
  e := B.partialMap
  source := B.embedding.isOpen_range.measurableSet
  target := B.opened.measurableSet.prod MeasurableSet.univ
  inverse := B.put_measurable
  law := B.preserving

def facet {i : ι} {p : E} {r : ℝ} (D : W.Disk i p r)
    (hw : W.region ⊆ Ω) (hb : Bornology.IsBounded Ω) (f : Frame E) : Window W f where
  U := ball p r
  opened := isOpen_ball
  bounded := isBounded_ball
  point := ⟨p, mem_ball_self D.patch.pos⟩
  place := D.chart
  embedding := D.openEmbedding_chart hw
  law := by rw [D.range_chart hw]; exact D.chart_preserving f hb

variable [Nonempty ι]

omit [Nonempty ι] in
private theorem sheet_law (W : Wall Ω n) (f : Frame E)
    (g k : ↥(interior Ω) × Frame E → W.State)
    (hg : IsOpenEmbedding g) (hk : Measurable k) (hs : ∀ x y, g x ≠ k y)
    (h : W.measure f = (2 : ℝ≥0∞)⁻¹ • ((Frame.frameProbability Ω f).map g +
      (Frame.frameProbability Ω f).map k)) :
    MeasurePreserving g (density Ω • ((volume.comap (Subtype.val : ↥(interior Ω) → E)).prod
      (Frame.stiefel f))) ((W.measure f).restrict (range g)) := by
  have hm := hg.continuous.measurable
  have hr := hg.isOpen_range.measurableSet
  have he : k ⁻¹' range g = ∅ := eq_empty_of_forall_notMem
    fun y ⟨x, hy⟩ => hs x y hy
  refine ⟨hm, ?_⟩
  rw [h, Measure.restrict_smul, Measure.restrict_add, Measure.restrict_map hm hr,
    Measure.restrict_map hk hr, he, preimage_range, Measure.restrict_univ,
    Measure.restrict_empty, Measure.map_zero, add_zero, Frame.frameProbability,
    positionProbability, Measure.prod_smul_left, Measure.map_smul, Measure.map_smul, smul_smul,
    density, ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num))]

def first (W : Wall Ω n) (f : Frame E) (h : (interior Ω).Nonempty)
    (hb : Bornology.IsBounded Ω) : Window W f where
  U := interior Ω
  opened := isOpen_interior
  bounded := hb.subset interior_subset
  point := ⟨h.choose, h.choose_spec⟩
  place := W.first
  embedding := W.openEmbedding_first
  law := sheet_law W f W.first W.second W.openEmbedding_first W.second_measurable W.disjoint rfl

def second (W : Wall Ω n) (f : Frame E) (h : (interior Ω).Nonempty)
    (hb : Bornology.IsBounded Ω) : Window W f where
  U := interior Ω
  opened := isOpen_interior
  bounded := hb.subset interior_subset
  point := ⟨h.choose, h.choose_spec⟩
  place := W.second
  embedding := W.openEmbedding_second
  law := sheet_law W f W.second W.first W.openEmbedding_second W.first_measurable
    (fun x y => (W.disjoint y x).symm) (by rw [measure, add_comm])

end Window
end Billiards.Polytope.Wall
