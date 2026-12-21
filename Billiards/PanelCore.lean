import Billiards.Panel
import Billiards.PolytopeModel

/-!
# Reading the frame double in the charts of the smooth core

A window reads an arbitrary global vector by evaluation in the chart and
zero extension outside its domain. On a lifted vector the front window
recovers the physical representative. A facet disk recovers its unfolded
continuation with both frame columns reflected on the second half.
-/

noncomputable section
open MeasureTheory Measure Set Filter Function Metric
open scoped ENNReal RealInnerProductSpace
namespace Billiards.Polytope.Wall

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] {Ω : Set E} {n : ι → E} {c : ι → ℝ}
    {W : Wall Ω n} {f : Frame E} {a : ℝ≥0∞} {h : (interior Ω).Nonempty}
    {i : ι} {p : E} {r : ℝ} {K : Set (Graph.Jet (Lp ℂ 2 (W.measure f)))}

namespace Window

variable (B : Window W f)

/-- Ambient representative of the coordinate reading. -/
def value (g : W.State → ℂ) : E × Frame E → ℂ :=
  (B.U ×ˢ univ).indicator (g ∘ B.put)

/-- Change variables from spatial volume times the Stiefel law back to
the doubled probability, on any of the three kinds of window. -/
theorem map_put (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω) :
    (((volume : Measure E).prod (Frame.stiefel f)).restrict (B.U ×ˢ univ)).map B.put =
      (2 * volume (interior Ω)) • (W.measure f).restrict (range B.place) := by
  have he := congrArg (fun m : Measure (E × Frame E) => m.map B.put) B.preserving.map_eq
  rw [Measure.map_map B.put_measurable B.coord_measurable,
    Measure.restrict_smul, Measure.map_smul] at he
  have hi : B.put ∘ B.coord =ᵐ[(W.measure f).restrict (range B.place)] id := by
    filter_upwards [ae_restrict_mem B.embedding.isOpen_range.measurableSet] with x hx
    exact B.partialMap.left_inv hx
  rw [Measure.map_congr hi, Measure.map_id] at he
  rw [he, density, smul_smul, ENNReal.mul_inv_cancel
    (mul_ne_zero (by norm_num) (isOpen_interior.measure_ne_zero volume hne))
    (ENNReal.mul_ne_top (by norm_num) (hb.subset interior_subset).measure_lt_top.ne), one_smul]

theorem value_congr (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    {g k : W.State → ℂ} (he : g =ᵐ[W.measure f] k) :
    B.value g =ᵐ[volume.prod (Frame.stiefel f)] B.value k := by
  have hp : QuasiMeasurePreserving B.put
      (((volume : Measure E).prod (Frame.stiefel f)).restrict (B.U ×ˢ univ)) (W.measure f) :=
    ⟨B.put_measurable, by
      rw [B.map_put hne hb]
      exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _⟩
  filter_upwards [(ae_restrict_iff' (B.opened.measurableSet.prod MeasurableSet.univ)).mp
    (hp.ae he)] with z hz
  by_cases hy : z ∈ B.U ×ˢ univ
  · rw [value, value, Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    exact hz hy
  · rw [value, value, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]

theorem value_memLp (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (g : Lp ℂ 2 (W.measure f)) : MemLp (B.value g) 2 (volume.prod (Frame.stiefel f)) := by
  rw [value, memLp_indicator_iff_restrict (B.opened.measurableSet.prod MeasurableSet.univ)]
  apply MemLp.comp_of_map _ B.put_measurable.aemeasurable
  rw [B.map_put hne hb]
  exact ((Lp.memLp g).restrict _).smul_measure
    (ENNReal.mul_ne_top (by norm_num) (hb.subset interior_subset).measure_lt_top.ne)

/-- The product L² energy on any window recovers the global energy on
its image with the same normalization for the front and facet windows. -/
theorem value_energy (hne : (interior Ω).Nonempty) (hb : Bornology.IsBounded Ω)
    (g : Lp ℂ 2 (W.measure f)) :
    (∫ z, ‖B.value g z‖ ^ 2 ∂volume.prod (Frame.stiefel f)) =
      (2 * volume (interior Ω)).toReal *
        ∫ x in range B.place, ‖g x‖ ^ 2 ∂W.measure f := by
  have he : (fun z => ‖B.value g z‖ ^ 2) =
      (B.U ×ˢ univ).indicator (fun z => ‖g (B.put z)‖ ^ 2) := by
    funext z
    by_cases hz : z ∈ B.U ×ˢ univ
    · simp only [value, Set.indicator_of_mem hz, comp_apply]
    · simp only [value, Set.indicator_of_notMem hz, norm_zero, sq, mul_zero]
  have hm : AEStronglyMeasurable (fun x => ‖g x‖ ^ 2)
      ((((volume : Measure E).prod (Frame.stiefel f)).restrict (B.U ×ˢ univ)).map B.put) :=
    ((Lp.stronglyMeasurable g).norm.pow 2).aestronglyMeasurable
  rw [he, integral_indicator (B.opened.measurableSet.prod MeasurableSet.univ),
    ← integral_map B.put_measurable.aemeasurable hm, B.map_put hne hb,
    integral_smul_measure, smul_eq_mul]

/-- The pointwise reading formula is independent of the model or folding map. -/
def Reads (C : Frame.Chart f B.U K) : Prop :=
  ∀ g : Lp ℂ 2 (W.measure f), ∀ᵐ x ∂volume, ∀ᵐ k ∂Frame.stiefel f,
    C.read g x k = B.value g (x, k)

end Window

namespace Model

open PhaseExtension

variable [Nonempty ι] {A : System κ W c f a} (G : Model A h)
    (hb : Bornology.IsBounded Ω) (hw : W.region ⊆ Ω)

theorem pull_ae (g : Lp ℂ 2 (Frame.frameProbability Ω f)) :
    ⇑(G.pull g) =ᵐ[W.measure f] g ∘ G.frameRead :=
  Lp.coeFn_compMeasurePreserving g G.frameRead_preserve

theorem front_value (g : Lp ℂ 2 (Frame.frameProbability Ω f)) :
    (Window.first W f h hb).value (G.pull g) =ᵐ[volume.prod (Frame.stiefel f)]
      zeroExtend g := by
  let B := Window.first W f h hb
  refine (B.value_congr h hb (G.pull_ae g)).trans ?_
  filter_upwards with z
  by_cases hx : z.1 ∈ interior Ω
  · rw [Window.value, Set.indicator_of_mem
      (show z ∈ B.U ×ˢ univ from ⟨hx, mem_univ _⟩), comp_apply, comp_apply, B.put_eq z hx]
    let q : ↥(interior Ω) × Frame E := (⟨z.1, hx⟩, z.2)
    exact (congrArg g (G.frameRead_first q)).trans (zeroExtend_embed g q).symm
  · rw [Window.value, Set.indicator_of_notMem
      (show z ∉ B.U ×ˢ univ from fun he => hx he.1), zeroExtend_outside g hx]

theorem facet_value (D : W.Disk i p r) (g : Lp ℂ 2 (Frame.frameProbability Ω f)) :
    (Window.facet D hw hb f).value (G.pull g) =ᵐ[volume.prod (Frame.stiefel f)]
      unfoldBall (n i) p r (Frame.reflect (n i)) (zeroExtend g) := by
  let B := Window.facet D hw hb f
  refine (B.value_congr h hb (G.pull_ae g)).trans ?_
  have hn : ∀ᵐ x ∂volume, ⟪n i, x⟫ ≠ ⟪n i, p⟫ := by simpa [ae_iff] using D.plane_null
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn] with z hz
  by_cases hx : z.1 ∈ ball p r
  · have hy : z ∈ ball p r ×ˢ univ := ⟨hx, mem_univ _⟩
    rw [Window.value, Set.indicator_of_mem (show z ∈ B.U ×ˢ univ from hy), comp_apply,
      comp_apply, B.put_eq z hx, unfoldBall, Set.indicator_of_mem hy]
    have he : B.place (⟨z.1, hx⟩, z.2) = D.chart (⟨z.1, hx⟩, z.2) := rfl
    rw [he]
    rcases hz.lt_or_gt with hl | hr
    · rw [D.chart_left (⟨z.1, hx⟩, z.2) hl, G.frameRead_first, Set.piecewise,
        if_neg (show z ∉ {w : E × Frame E | ⟪n i, p⟫ < ⟪n i, w.1⟫} from hl.not_gt)]
      exact (zeroExtend_embed g (⟨z.1, D.left hx hl⟩, z.2)).symm
    · rw [D.chart_right (⟨z.1, hx⟩, z.2) hr, G.frameRead_second, Set.piecewise,
        if_pos (show z ∈ {w : E × Frame E | ⟪n i, p⟫ < ⟪n i, w.1⟫} from hr)]
      exact (zeroExtend_embed g
        (⟨Facet.reflect (n i) p z.1, D.right hx hr⟩, Frame.reflect (n i) z.2)).symm
  · rw [Window.value, Set.indicator_of_notMem
      (show z ∉ B.U ×ˢ univ from fun he => hx he.1), unfoldBall,
      Set.indicator_of_notMem (show z ∉ ball p r ×ˢ univ from fun he => hx he.1)]

theorem readsInterior {C : Frame.Chart f (interior Ω) K}
    (hc : (Window.first W f h hb).Reads C) : ReadsInterior G.pull C := by
  intro g
  filter_upwards [hc (G.pull g), ae_ae_of_ae_prod (G.front_value hb g)] with x hx h'
  filter_upwards [hx, h'] with k hk h''
  exact hk.trans h''

theorem readsFacet (D : W.Disk i p r) {C : Frame.Chart f (ball p r) K}
    (hc : (Window.facet D hw hb f).Reads C) : ReadsFacet G.pull (n i) C := by
  intro g
  filter_upwards [hc (G.pull g), ae_ae_of_ae_prod (G.facet_value hb hw D g)] with x hx h'
  filter_upwards [hx, h'] with k hk h''
  exact hk.trans h''

/-- Assemble the chart readings for the polytope criterion directly from
the coordinate formulas on one front window and one disk per facet. -/
def readings {centers : ι → E} {radii : ι → ℝ}
    (D : ∀ i, W.Disk i (centers i) (radii i))
    (B : Frame.Chart f (interior Ω) K) (hB : (Window.first W f h hb).Reads B)
    (C : ∀ i, Frame.Chart f (ball (centers i) (radii i)) K)
    (hC : ∀ i, (Window.facet (D i) hw hb f).Reads (C i)) : G.Readings K where
  sheet := B
  interior_law := G.readsInterior hb hB
  centers := centers
  radii := radii
  patches i := (D i).patch
  sides := C
  side_law i := G.readsFacet hb hw (D i) (hC i)


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nonempty ι] in
/-- Any family covering the seams by unfolded disks contains a disk
for each facet. A point of a different open facet cannot belong to that
disk, by the half-space description and separation of faces. -/
theorem disks_of_cover (hw : W.region ⊆ Ω) {S : Set (Panel W)}
    (hs : ∀ x : W.State, x ∈ W.seam → ∃ (i : ι) (p : E) (r : ℝ) (D : W.Disk i p r),
      Panel.face i p r D ∈ S ∧ W.position x ∈ ball p r) (f : Frame E) (i : ι) :
    ∃ (p : E) (r : ℝ) (D : W.Disk i p r), Panel.face i p r D ∈ S := by
  obtain ⟨z, hz⟩ := W.nonempty i
  have hout : z ∉ interior Ω := fun h' => disjoint_left.mp (W.outside i) hz h'
  obtain ⟨j, q, s, D, hD, hq⟩ := hs (W.onFace hz f) hout
  change z ∈ ball q s at hq
  have he : ⟪n j, z⟫ = ⟪n j, q⟫ := by
    have hl := (D.patch.halfspace z hq).mp (hw (Or.inr (mem_iUnion.mpr ⟨i, hz⟩)))
    exact hl.eq_or_lt.resolve_right fun ht => hout (D.left hq ht)
  have hij : i = j := by
    by_contra hn
    exact disjoint_left.mp (W.separate i j hn) hz (subset_closure (D.middle z hq he))
  subst j
  exact ⟨q, s, D, hD⟩

/-- Select the data needed by the core criterion from a panel atlas.
There is no separately prescribed list of facet centers or radii. -/
def readingsOfPanels {S : Set (Panel W)} (hf : Panel.front ∈ S)
    (hs : ∀ x : W.State, x ∈ W.seam → ∃ (i : ι) (p : E) (r : ℝ) (D : W.Disk i p r),
      Panel.face i p r D ∈ S ∧ W.position x ∈ ball p r)
    (C : ∀ P : S, Frame.Chart f (Panel.win f h hb hw P.val).U K)
    (hc : ∀ P : S, (Panel.win f h hb hw P.val).Reads (C P)) : G.Readings K := by
  choose centers radii disks hmem using disks_of_cover hw hs f
  let side (i : ι) : S := ⟨.face i (centers i) (radii i) (disks i), hmem i⟩
  exact G.readings hb hw disks (C ⟨.front, hf⟩) (hc ⟨.front, hf⟩)
    (fun i => C (side i)) (fun i => hc (side i))

/-- A covering by the images of the selected windows supplies the seam
condition as well, since the two open sheets miss every seam point. -/
def readingsOfCover {S : Set (Panel W)} (hf : Panel.front ∈ S)
    (cover : ∀ x : W.State, ∃ P ∈ S, x ∈ range (Panel.win f h hb hw P).place)
    (C : ∀ P : S, Frame.Chart f (Panel.win f h hb hw P.val).U K)
    (hc : ∀ P : S, (Panel.win f h hb hw P.val).Reads (C P)) : G.Readings K := by
  refine G.readingsOfPanels hb hw hf ?_ C hc
  intro x hx
  obtain ⟨P, hP, hp⟩ := cover x
  cases P with
  | front =>
    change x ∈ range W.first at hp
    obtain ⟨z, rfl⟩ := hp
    exact (W.first_off z hx).elim
  | back =>
    change x ∈ range W.second at hp
    obtain ⟨z, rfl⟩ := hp
    exact (W.second_off z hx).elim
  | face i p s D =>
    change x ∈ range D.chart at hp
    rw [D.range_chart hw] at hp
    exact ⟨i, p, s, D, hP, hp⟩

end Model
end Billiards.Polytope.Wall
