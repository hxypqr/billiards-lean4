import Billiards.WallMeasure
import Billiards.PhaseExtension

/-!
# The measure on a developed facet disk

Each half of the disk reads one copy of the normalized position and frame
law. Simultaneous reflection identifies the two open halves. The central
hyperplane is negligible for spatial volume and the seam is negligible
for the doubled probability.
-/

noncomputable section
open MeasureTheory Measure Filter Set Function Metric
open scoped ENNReal RealInnerProductSpace

namespace Billiards.Polytope.Wall.Disk

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {n : ι → E} {W : Wall Ω n} {i : ι} {p : E} {r : ℝ}
    (A : W.Disk i p r) (f : Frame E)

/-- Chart volume before the normalization of the two sheets. -/
def raw (U : Set E) : Measure (E × Frame E) :=
  (volume.restrict U).prod (Frame.stiefel f)

include A in
theorem plane_null : volume {x : E | ⟪n i, x⟫ = ⟪n i, p⟫} = 0 := by
  let K := LinearMap.ker (innerSL ℝ (n i)).toLinearMap
  have hk : K ≠ ⊤ := by
    intro h
    have hx : n i ∈ K := h.symm ▸ Submodule.mem_top
    change ⟪n i, n i⟫ = 0 at hx
    rw [real_inner_self_eq_norm_sq, A.patch.unit] at hx
    norm_num at hx
  have he : {x : E | ⟪n i, x⟫ = ⟪n i, p⟫} = (fun x => x - p) ⁻¹' (K : Set E) := by
    ext x
    change ⟪n i, x⟫ = ⟪n i, p⟫ ↔ ⟪n i, x - p⟫ = 0
    rw [inner_sub_right, sub_eq_zero]
  rw [he]
  exact ((measurePreserving_sub_right volume p).measure_preimage
    (K.closed_of_finiteDimensional.measurableSet.nullMeasurableSet)).trans
      (addHaar_submodule volume K hk)

include A in
theorem raw_split : raw f (ball p r) =
    raw f (Facet.left (n i) p r) + raw f (Facet.right (n i) p r) := by
  have he : ball p r =ᵐ[volume]
      (Facet.left (n i) p r ∪ Facet.right (n i) p r : Set E) := by
    have hn : ∀ᵐ x ∂volume, ⟪n i, x⟫ ≠ ⟪n i, p⟫ := by simpa [ae_iff] using A.plane_null
    filter_upwards [hn] with x hx
    apply propext
    change x ∈ ball p r ↔ x ∈ Facet.left (n i) p r ∨ x ∈ Facet.right (n i) p r
    constructor
    · intro h
      rcases hx.lt_or_gt with ht | ht
      · exact .inl ⟨h, ht⟩
      · exact .inr ⟨h, ht⟩
    · exact fun h => h.elim And.left And.left
  have hd : Disjoint (Facet.left (n i) p r) (Facet.right (n i) p r) :=
    disjoint_left.mpr fun x h k => (show ⟪n i, x⟫ < ⟪n i, p⟫ from h.2).not_ge
      (show ⟪n i, p⟫ < ⟪n i, x⟫ from k.2).le
  rw [raw, Measure.restrict_congr_set he, Measure.restrict_union hd
    (Facet.right_open _ _ _).measurableSet, Measure.add_prod]
  rfl

include A in
theorem reflect_halves :
    MeasurePreserving (Prod.map (Facet.reflect (n i) p) (Frame.reflect (n i)))
      (raw f (Facet.left (n i) p r)) (raw f (Facet.right (n i) p r)) := by
  have hp := (Facet.reflect_preserving (n i) p).restrict_preimage
    (Facet.right_open (n i) p r).measurableSet
  have he : (Facet.reflect (n i) p) ⁻¹' Facet.right (n i) p r = Facet.left (n i) p r := by
    rw [← A.patch.preimage_left]
    ext x
    rw [Set.mem_preimage, Set.mem_preimage, Facet.reflect_involutive _ _ x]
  rw [he] at hp
  exact hp.prod (Frame.reflect_preserving f (n i))

variable [Fintype ι]

/-- A total representative of the disk parametrization. Only the values
inside the ball enter its pushforward. -/
def place : E × Frame E → W.State :=
  Function.extend (Prod.map Subtype.val id : ↥(ball p r) × Frame E → E × Frame E)
    A.chart (fun z => A.chart (⟨p, mem_ball_self A.patch.pos⟩, z.2))

omit [FiniteDimensional ℝ E] in
private theorem embedding :
    MeasurableEmbedding (Prod.map Subtype.val id : ↥(ball p r) × Frame E → E × Frame E) :=
  (MeasurableEmbedding.subtype_coe isOpen_ball.measurableSet).prodMap MeasurableEmbedding.id

theorem place_measurable : Measurable A.place :=
  embedding.measurable_extend A.chart_measurable
    (A.chart_measurable.comp (measurable_const.prodMk measurable_snd))

omit [FiniteDimensional ℝ E] in
theorem place_chart (z : E × Frame E) (hz : z.1 ∈ ball p r) :
    A.place z = A.chart (⟨z.1, hz⟩, z.2) :=
  embedding.injective.extend_apply _ _ (⟨z.1, hz⟩, z.2)

omit [FiniteDimensional ℝ E] in
theorem place_left (z : E × Frame E) (hz : z.1 ∈ Facet.left (n i) p r) :
    A.place z = W.first (⟨z.1, A.patch.left_base hz⟩, z.2) := by
  rw [A.place_chart z hz.1]
  exact A.chart_left (⟨z.1, hz.1⟩, z.2) hz.2

omit [FiniteDimensional ℝ E] in
theorem place_reflected (z : E × Frame E) (hz : z.1 ∈ Facet.left (n i) p r) :
    A.place (Facet.reflect (n i) p z.1, Frame.reflect (n i) z.2) =
      W.second (⟨z.1, A.patch.left_base hz⟩, z.2) := by
  have hr := A.patch.left_to_right hz
  rw [A.place_chart _ hr.1, A.chart_right
    (⟨Facet.reflect (n i) p z.1, hr.1⟩, Frame.reflect (n i) z.2) hr.2]
  exact congrArg W.second (Prod.ext (Subtype.ext (Facet.reflect_involutive _ _ _))
    (reflect_twice _ _))

open PhaseExtension

include A in
omit [Fintype ι] in
/-- A single half-disk has the unnormalized position measure on the
corresponding part of the physical table. -/
theorem left_volume (hb : Bornology.IsBounded Ω) :
    raw f (Facet.left (n i) p r) = volume (interior Ω) •
      (((Frame.frameProbability Ω f).restrict {q | q.1.val ∈ ball p r}).map embed) := by
  have hne : (interior Ω).Nonempty := A.patch.left_nonempty.mono A.patch.left_base
  have he : raw f (Facet.left (n i) p r) =
      (raw f (interior Ω)).restrict (ball p r ×ˢ univ) := by
    rw [raw, raw, A.patch.left_interior, Measure.restrict_prod_eq_prod_univ,
      Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict
        (isOpen_ball.measurableSet.prod MeasurableSet.univ)]
    congr 1
    ext z
    simp
  rw [he, raw, ← volume_map hne hb, Measure.restrict_smul,
    Measure.restrict_map PhaseExtension.embedding.measurable
      (isOpen_ball.measurableSet.prod MeasurableSet.univ)]
  have he' : embed (Ω := Ω) (Y := Frame E) ⁻¹' (ball p r ×ˢ univ) =
      {q | q.1.val ∈ ball p r} := by
    ext q
    simp [embed, Prod.map]
  rw [he']
  rfl

include A in
private theorem map_half (hb : Bornology.IsBounded Ω)
    {T : E × Frame E → W.State} (hT : Measurable T)
    {J : ↥(interior Ω) × Frame E → W.State} (hJ : Measurable J)
    (hpos : ∀ q, W.position (J q) = q.1.val)
    (he : ∀ q : ↥(interior Ω) × Frame E, q.1.val ∈ ball p r → T (embed q) = J q) :
    (raw f (Facet.left (n i) p r)).map T = volume (interior Ω) •
      (((Frame.frameProbability Ω f).map J).restrict (W.position ⁻¹' ball p r)) := by
  have hm : MeasurableSet {q : ↥(interior Ω) × Frame E | q.1.val ∈ ball p r} :=
    (measurable_subtype_coe.comp measurable_fst) isOpen_ball.measurableSet
  have hp : J ⁻¹' (W.position ⁻¹' ball p r) = {q | q.1.val ∈ ball p r} := by
    ext q
    simp only [Set.mem_preimage, hpos, Set.mem_setOf_eq]
  rw [A.left_volume f hb, Measure.map_smul, Measure.map_map hT
    PhaseExtension.embedding.measurable, Measure.restrict_map hJ
    (W.position_measurable isOpen_ball.measurableSet), hp]
  exact congrArg (volume (interior Ω) • ·)
    (Measure.map_congr ((ae_restrict_mem hm).mono fun q hq => he q hq))

theorem map_left (hb : Bornology.IsBounded Ω) :
    (raw f (Facet.left (n i) p r)).map A.place = volume (interior Ω) •
      (((Frame.frameProbability Ω f).map W.first).restrict (W.position ⁻¹' ball p r)) := by
  refine A.map_half f hb A.place_measurable W.first_measurable W.position_first ?_
  intro q hq
  have hl : q.1.val ∈ Facet.left (n i) p r := by
    rw [A.patch.left_interior]
    exact ⟨hq, q.1.property⟩
  exact A.place_left (embed q) hl

theorem map_right (hb : Bornology.IsBounded Ω) :
    (raw f (Facet.right (n i) p r)).map A.place = volume (interior Ω) •
      (((Frame.frameProbability Ω f).map W.second).restrict (W.position ⁻¹' ball p r)) := by
  have hR := A.reflect_halves f
  rw [← hR.map_eq, Measure.map_map A.place_measurable hR.measurable]
  refine A.map_half f hb (A.place_measurable.comp hR.measurable)
    W.second_measurable W.position_second ?_
  intro q hq
  have hl : q.1.val ∈ Facet.left (n i) p r := by
    rw [A.patch.left_interior]
    exact ⟨hq, q.1.property⟩
  exact A.place_reflected (embed q) hl

/-- Exact unnormalized pushforward of the developed disk. -/
theorem map_place (hb : Bornology.IsBounded Ω) :
    (raw f (ball p r)).map A.place = (2 * volume (interior Ω)) •
      (W.measure f).restrict (W.position ⁻¹' ball p r) := by
  rw [A.raw_split f, Measure.map_add _ _ A.place_measurable,
    A.map_left f hb, A.map_right f hb, ← smul_add, measure, Measure.restrict_smul,
    Measure.restrict_add, smul_smul, mul_comm (2 : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

/-- In local coordinates the doubled probability has the constant density
1 / (2 vol(int Ω)) relative to spatial volume times the Stiefel law. -/
theorem preserving (hb : Bornology.IsBounded Ω) :
    MeasurePreserving A.place ((2 * volume (interior Ω))⁻¹ • raw f (ball p r))
      ((W.measure f).restrict (W.position ⁻¹' ball p r)) := by
  refine ⟨A.place_measurable, ?_⟩
  have hne := A.patch.left_nonempty.mono A.patch.left_base
  have h₀ := isOpen_interior.measure_ne_zero volume hne
  have h₁ := (hb.subset interior_subset).measure_lt_top (μ := volume)
  rw [Measure.map_smul, A.map_place f hb, smul_smul,
    ENNReal.inv_mul_cancel (mul_ne_zero (by norm_num) h₀)
      (ENNReal.mul_ne_top (by norm_num) h₁.ne), one_smul]

theorem quasi (hb : Bornology.IsBounded Ω) :
    QuasiMeasurePreserving A.place (raw f (ball p r)) (W.measure f) := by
  refine ⟨A.place_measurable, ?_⟩
  rw [A.map_place f hb]
  exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _

/-- The subtype chart itself carries the same measure, with no chosen
values outside the ball. -/
theorem chart_preserving (hb : Bornology.IsBounded Ω) :
    MeasurePreserving A.chart
      ((2 * volume (interior Ω))⁻¹ •
        ((volume.comap (Subtype.val : ↥(ball p r) → E)).prod (Frame.stiefel f)))
      ((W.measure f).restrict (W.position ⁻¹' ball p r)) := by
  letI : IsFiniteMeasure (volume.comap (Subtype.val : ↥(ball p r) → E)) := by
    constructor
    rw [(MeasurableEmbedding.subtype_coe isOpen_ball.measurableSet).comap_apply,
      Set.image_univ, Subtype.range_val]
    exact measure_ball_lt_top
  let j := Prod.map (Subtype.val : ↥(ball p r) → E) (id : Frame E → Frame E)
  have he : A.place ∘ j = A.chart := funext fun q => A.place_chart _ q.1.property
  rw [← he]
  refine (A.preserving f hb).comp ⟨embedding.measurable, ?_⟩
  rw [Measure.map_smul, ← Measure.map_prod_map _ _ measurable_subtype_coe measurable_id,
    Measure.map_id, (MeasurableEmbedding.subtype_coe isOpen_ball.measurableSet).map_comap,
    Subtype.range_val]
  rfl

/-- Read a global vector on this disk, extending the result by zero. -/
def localValue (g : W.State → ℂ) : E × Frame E → ℂ :=
  (ball p r ×ˢ univ).indicator (g ∘ A.place)

theorem localValue_memLp (hb : Bornology.IsBounded Ω) (g : Lp ℂ 2 (W.measure f)) :
    MemLp (A.localValue g) 2 (volume.prod (Frame.stiefel f)) := by
  rw [localValue, memLp_indicator_iff_restrict
    (isOpen_ball.measurableSet.prod MeasurableSet.univ), ← Measure.restrict_prod_eq_prod_univ]
  apply MemLp.comp_of_map _ A.place_measurable.aemeasurable
  change MemLp _ _ ((raw f (ball p r)).map A.place)
  rw [A.map_place f hb]
  exact ((Lp.memLp g).restrict _).smul_measure
    (ENNReal.mul_ne_top (by norm_num) (hb.subset interior_subset).measure_lt_top.ne)

/-- The spatial L² energy in the chart is the localized global energy
multiplied by the reciprocal density. -/
theorem localValue_energy (hb : Bornology.IsBounded Ω) (g : Lp ℂ 2 (W.measure f)) :
    (∫ z, ‖A.localValue g z‖ ^ 2 ∂volume.prod (Frame.stiefel f)) =
      (2 * volume (interior Ω)).toReal *
        ∫ x in W.position ⁻¹' ball p r, ‖g x‖ ^ 2 ∂W.measure f := by
  have he : (fun z => ‖A.localValue g z‖ ^ 2) =
      (ball p r ×ˢ univ).indicator (fun z => ‖g (A.place z)‖ ^ 2) := by
    funext z
    by_cases hz : z ∈ ball p r ×ˢ univ
    · simp only [localValue, Set.indicator_of_mem hz, comp_apply]
    · simp only [localValue, Set.indicator_of_notMem hz, norm_zero, sq, mul_zero]
  have hm : AEStronglyMeasurable (fun x => ‖g x‖ ^ 2) ((raw f (ball p r)).map A.place) :=
    ((Lp.stronglyMeasurable g).norm.pow 2).aestronglyMeasurable
  rw [he, integral_indicator (isOpen_ball.measurableSet.prod MeasurableSet.univ),
    ← Measure.restrict_prod_eq_prod_univ]
  change (∫ z, ‖g (A.place z)‖ ^ 2 ∂raw f (ball p r)) = _
  rw [← integral_map A.place_measurable.aemeasurable hm, A.map_place f hb,
    integral_smul_measure, smul_eq_mul]

variable [Nonempty ι]

/-- The local reading of a folded observable is precisely the unfolded
facet representative used by the core atlas, modulo a product null set. -/
theorem localValue_read (h : (interior Ω).Nonempty) (b : Lp ℂ 2 (phaseProbability Ω)) :
    A.localValue (b ∘ W.read h f) =ᵐ[volume.prod (Frame.stiefel f)]
      facetExtend (n i) p r b ∘ Frame.project := by
  have hn : ∀ᵐ x ∂volume, ⟪n i, x⟫ ≠ ⟪n i, p⟫ := by simpa [ae_iff] using A.plane_null
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn] with z hz
  rw [localValue, comp_apply, facet_eq]
  by_cases hx : z.1 ∈ ball p r
  · rw [Set.indicator_of_mem (show z ∈ ball p r ×ˢ (univ : Set (Frame E)) from
      ⟨hx, mem_univ _⟩), Set.indicator_of_mem
      (show Frame.project z ∈ ball p r ×ˢ univ from ⟨hx, mem_univ _⟩), comp_apply, comp_apply]
    rcases hz.lt_or_gt with hl | hr
    · rw [A.place_left z ⟨hx, hl⟩, W.read_first, Facet.Patch.unfolded, if_neg
        (show ¬⟪n i, p⟫ < ⟪n i, (Frame.project z).1⟫ from hl.not_gt)]
      exact (zeroExtend_embed b (Frame.project (⟨z.1, A.left hx hl⟩, z.2))).symm
    · rw [A.place_chart z hx, A.chart_right (⟨z.1, hx⟩, z.2) hr, W.read_second,
        Facet.Patch.unfolded, if_pos
        (show ⟪n i, p⟫ < ⟪n i, (Frame.project z).1⟫ from hr)]
      exact (zeroExtend_embed b (Frame.project
        (⟨Facet.reflect (n i) p z.1, A.right hx hr⟩, Frame.reflect (n i) z.2))).symm
  · rw [Set.indicator_of_notMem (show z ∉ ball p r ×ˢ univ from fun he => hx he.1),
      Set.indicator_of_notMem (show Frame.project z ∉ ball p r ×ˢ univ from fun he => hx he.1)]

/-- The L² pullback uses the same representative even when the folding
map agrees with the physical reading only almost everywhere. -/
theorem localValue_lift (hb : Bornology.IsBounded Ω) (h : (interior Ω).Nonempty)
    (b : Lp ℂ 2 (phaseProbability Ω)) {g : W.State → ℂ}
    (hg : g =ᵐ[W.measure f] b ∘ W.read h f) :
    A.localValue g =ᵐ[volume.prod (Frame.stiefel f)]
      facetExtend (n i) p r b ∘ Frame.project := by
  refine EventuallyEq.trans ?_ (A.localValue_read f h b)
  have hh := (A.quasi f hb).ae hg
  rw [raw, Measure.restrict_prod_eq_prod_univ] at hh
  filter_upwards [(ae_restrict_iff'
    (isOpen_ball.measurableSet.prod MeasurableSet.univ)).mp hh] with z hz
  by_cases hy : z ∈ ball p r ×ˢ univ
  · rw [localValue, localValue, Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    exact hz hy
  · rw [localValue, localValue, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]

end Billiards.Polytope.Wall.Disk
