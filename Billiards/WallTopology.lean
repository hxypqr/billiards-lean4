import Billiards.WallMeasure

/-!
# Open charts of the glued frame space

An unfolded facet ball covers exactly the states over the corresponding
physical ball. The distance to its center is unchanged by folding. A
smaller closed ball times the compact frame space therefore controls
inverse continuity, even on the seam.
-/

noncomputable section

open MeasureTheory Set Metric Topology
open scoped RealInnerProductSpace

namespace Billiards.Polytope.Wall

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
  {Ω : Set E} {n : ι → E} {i : ι} {p : E} {r : ℝ} {W : Wall Ω n}

omit [Fintype ι] in
/-- The set of ordered orthonormal two-frames is a closed subset of a
product of two compact unit spheres. -/
theorem compact_frames [FiniteDimensional ℝ E] : CompactSpace (Frame E) := by
  apply isCompact_iff_compactSpace.mp
  refine ((isCompact_sphere (0 : E) 1).prod (isCompact_sphere (0 : E) 1)).of_isClosed_subset
    ?_ ?_
  · exact (isClosed_eq (continuous_fst.inner continuous_fst) continuous_const).inter
      ((isClosed_eq (continuous_snd.inner continuous_snd) continuous_const).inter
        (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const))
  · intro x hx
    exact ⟨(Frame.first (⟨x, hx⟩ : Frame E)).property,
      (Frame.second (⟨x, hx⟩ : Frame E)).property⟩

namespace Disk

variable (A : W.Disk i p r)

include A

theorem position_mem_ball (q : ↥(ball p r) × Frame E) (s : ℝ) :
    W.position (A.chart q) ∈ ball p s ↔ q.1.val ∈ ball p s := by
  rw [A.position_chart, Facet.foldPoint]
  split_ifs
  · rfl
  · exact Facet.reflect_mem_ball _ _ _ _

theorem chart_mem (q : ↥(ball p r) × Frame E) : W.position (A.chart q) ∈ ball p r :=
  (A.position_mem_ball q r).mpr q.1.property

/-- The other sheet is represented by reflecting the developed base
point and both frame columns simultaneously. -/
def reverse (_A : W.Disk i p r) (q : ↥(ball p r) × Frame E) : ↥(ball p r) × Frame E :=
  (⟨Facet.reflect (n i) p q.1, (Facet.reflect_mem_ball _ _ _ _).mpr q.1.property⟩,
    Frame.reflect (n i) q.2)

omit [Fintype ι] in
theorem reverse_involutive : Function.Involutive A.reverse := by
  intro q
  exact Prod.ext (Subtype.ext (Facet.reflect_involutive _ _ _)) (reflect_twice _ _)

theorem chart_reverse (q : ↥(ball p r) × Frame E) :
    A.chart (A.reverse q) = W.deck (A.chart q) := by
  rcases lt_trichotomy ⟪n i, q.1.val⟫ ⟪n i, p⟫ with hl | he | hr
  · have hh : ⟪n i, p⟫ < ⟪n i, (A.reverse q).1.val⟫ := by
      change _ < ⟪n i, Facet.reflect (n i) p q.1.val⟫
      rw [Facet.reflect_normal A.patch.unit]
      linarith
    rw [A.chart_left q hl, A.chart_right _ hh, W.deck_first]
    exact congrArg W.second (Prod.ext (Subtype.ext (Facet.reflect_involutive _ _ _))
      (reflect_twice _ _))
  · have hfix : (A.reverse q).1.val = q.1.val := Facet.reflect_fixed A.patch.unit he
    rw [A.chart_middle q he, W.deck_onFace,
      A.chart_middle _ (show ⟪n i, (A.reverse q).1.val⟫ = ⟪n i, p⟫ by rw [hfix, he])]
    exact Subtype.ext (congrArg (fun z => W.positive z (Frame.reflect (n i) q.2)) hfix)
  · have hh : ⟪n i, (A.reverse q).1.val⟫ < ⟪n i, p⟫ := by
      change ⟪n i, Facet.reflect (n i) p q.1.val⟫ < _
      rw [Facet.reflect_normal A.patch.unit]
      linarith
    rw [A.chart_right q hr, A.chart_left _ hh, W.deck_second]
    rfl

variable (hw : W.region ⊆ Ω)
include hw

/-- The whole physical ball is covered, in both sheets and on the seam.
The wall data only need to lie inside the polytope. -/
theorem range_chart : range A.chart = W.position ⁻¹' ball p r := by
  refine Subset.antisymm (by rintro _ ⟨q, rfl⟩; exact A.chart_mem q) ?_
  intro x hx
  obtain ⟨z, hz, f, he⟩ := x.property
  have hpos : W.position x = z := by
    rcases he with h | h <;> exact congrArg Prod.fst h
  have hb : z ∈ ball p r := hpos ▸ (show W.position x ∈ ball p r from hx)
  let q : ↥(ball p r) × Frame E := (⟨z, hb⟩, f)
  have hle := (A.patch.halfspace _ hb).mp (hw hz)
  have hq : (A.chart q).val = W.positive z f := if_pos hle
  rcases he with h | h
  · exact ⟨q, Subtype.ext (hq.trans h.symm)⟩
  · refine ⟨A.reverse q, ?_⟩
    rw [A.chart_reverse]
    exact Subtype.ext ((congrArg swap hq).trans h.symm)

theorem open_range_chart : IsOpen (range A.chart) := by
  rw [A.range_chart hw]
  exact isOpen_ball.preimage W.position_continuous

variable [FiniteDimensional ℝ E]

omit A hw [Fintype ι] in
private theorem compact_inner {s : ℝ} (hs : s < r) :
    IsCompact ({q : ↥(ball p r) | q.val ∈ closedBall p s} ×ˢ
      (univ : Set (Frame E))) := by
  letI := compact_frames (E := E)
  refine IsCompact.prod ?_ isCompact_univ
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  change IsCompact (Subtype.val '' (Subtype.val ⁻¹' closedBall p s : Set ↥(ball p r)))
  rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right (closedBall_subset_ball hs)]
  exact isCompact_closedBall _ _

/-- Work strictly inside the radius of the chart. A compact set of
excluded developed points has a closed image, so its complement gives
an open neighborhood in the glued space. -/
theorem openMap_chart : IsOpenMap A.chart := by
  intro U hU
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨s, hqs, hs⟩ := exists_between (mem_ball.mp q.1.property)
  let K := {u : ↥(ball p r) | u.val ∈ closedBall p s} ×ˢ (univ : Set (Frame E))
  have hK : IsCompact K := compact_inner hs
  have he : IsClosed (A.chart '' (K ∩ Uᶜ)) :=
    ((hK.inter_right hU.isClosed_compl).image A.continuous_chart).isClosed
  refine ⟨W.position ⁻¹' ball p s \ A.chart '' (K ∩ Uᶜ), ?_,
    (isOpen_ball.preimage W.position_continuous).sdiff he,
    (A.position_mem_ball q s).mpr (mem_ball.mpr hqs), ?_⟩
  · rintro y ⟨hy, hn⟩
    have hr : y ∈ range A.chart := by
      rw [A.range_chart hw]
      exact ball_subset_ball hs.le hy
    obtain ⟨u, rfl⟩ := hr
    refine ⟨u, ?_, rfl⟩
    by_contra hu
    have hb := (A.position_mem_ball u s).mp hy
    exact hn ⟨u, ⟨⟨ball_subset_closedBall hb, mem_univ _⟩, hu⟩, rfl⟩
  · rintro ⟨u, hu, heq⟩
    exact hu.2 (A.chart_injective heq ▸ hq)

theorem openEmbedding_chart : IsOpenEmbedding A.chart :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap A.continuous_chart A.chart_injective
    (A.openMap_chart hw)

/-- The unfolded chart as a homeomorphism onto the exact physical patch. -/
def homeomorph (A : W.Disk i p r) (hw : W.region ⊆ Ω) :
    (↥(ball p r) × Frame E) ≃ₜ ↥(W.position ⁻¹' ball p r) :=
  (A.openEmbedding_chart hw).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (A.range_chart hw))

@[simp] theorem homeomorph_apply (q : ↥(ball p r) × Frame E) :
    (A.homeomorph hw q).val = A.chart q := rfl

end Disk

section Presentation

variable {c : ι → ℝ}
    (hΩ : Ω = {x : E | ∀ j, ⟪n j, x⟫ ≤ c j}) (hn : ∀ j, ‖n j‖ = 1)
    (hi : (interior Ω).Nonempty)
    (hir : ∀ j, Ω ⊂ {y : E | ∀ k, k ≠ j → ⟪n k, y⟫ ≤ c k})

theorem region_subset : (ofPresentation hΩ hn hi hir).region ⊆ Ω := by
  rintro y (hy | hy)
  · exact interior_subset hy
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact hj.1

/-- The entire central hyperplane section of a single-facet ball
consists of regular points of the same facet. A second active normal
would agree with the first one, contradicting strictness at the center. -/
theorem disk_of_patch (hp : p ∈ regularFace Ω n c i) (A : Facet.Patch Ω (n i) p r) :
    (ofPresentation hΩ hn hi hir).Disk i p r := by
  refine ⟨A, ?_⟩
  intro y hy he
  have hmem := (A.halfspace y hy).mpr he.le
  refine ⟨hmem, he.trans hp.2.1, ?_⟩
  intro j hj
  have hs : ∀ z ∈ Ω, ⟪n j, z⟫ ≤ c j := fun _ hz => by rw [hΩ] at hz; exact hz j
  apply (hs _ hmem).lt_of_ne
  intro he'
  have heq : n j = n i := A.normal_unique hy hmem (hn j) fun z hz => (hs z hz).trans_eq he'.symm
  have hstrict := hp.2.2 j hj
  rw [heq] at hstrict he'
  exact hstrict.ne (he.symm.trans he')

theorem disk_exists (hp : p ∈ regularFace Ω n c i) :
    ∃ r, (ofPresentation hΩ hn hi hir).Disk i p r := by
  obtain ⟨s, A⟩ := regularFace_patch hΩ hn hp
  exact ⟨s, disk_of_patch hΩ hn hi hir hp A⟩

/-- The actual chart on an irredundant half-space presentation. Every
single-facet patch centered on the regular face qualifies. -/
def homeomorphOfPatch [FiniteDimensional ℝ E] (hp : p ∈ regularFace Ω n c i)
    (A : Facet.Patch Ω (n i) p r) :
    (↥(ball p r) × Frame E) ≃ₜ ↥((ofPresentation hΩ hn hi hir).position ⁻¹' ball p r) :=
  (disk_of_patch hΩ hn hi hir hp A).homeomorph (region_subset hΩ hn hi hir)

@[simp] theorem homeomorphOfPatch_apply [FiniteDimensional ℝ E] (hp : p ∈ regularFace Ω n c i)
    (A : Facet.Patch Ω (n i) p r) (q : ↥(ball p r) × Frame E) :
    (homeomorphOfPatch hΩ hn hi hir hp A q).val = (disk_of_patch hΩ hn hi hir hp A).chart q :=
  rfl

end Presentation

section Interior

variable (W : Wall Ω n)

/-- The involution interchanging the sheets is a global homeomorphism. -/
def deckHomeomorph : W.State ≃ₜ W.State where
  toFun := W.deck
  invFun := W.deck
  left_inv := W.deck_involutive
  right_inv := W.deck_involutive
  continuous_toFun := W.deck_continuous
  continuous_invFun := W.deck_continuous

variable [Nonempty ι]

theorem range_first : range W.first = {x : W.State | 0 < x.val.2.2.1} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact W.height_pos p.1.property
  · intro hx
    obtain ⟨y, _, f, he | he⟩ := x.property
    · have hp : 0 < height Ω y := by
        change 0 < x.val.2.2.1 at hx
        rwa [he] at hx
      have hy : y ∈ interior Ω := by
        by_contra h
        exact hp.ne' (Metric.infDist_zero_of_mem h)
      exact ⟨(⟨y, hy⟩, f), Subtype.ext he.symm⟩
    · change 0 < x.val.2.2.1 at hx
      rw [he] at hx
      exact (not_lt_of_ge (neg_nonpos.mpr (Metric.infDist_nonneg : 0 ≤ height Ω y)) hx).elim

/-- On an open sheet the signed height is nonzero. Dividing the
weighted frame by this height continuously recovers both columns. -/
theorem openEmbedding_first : IsOpenEmbedding W.first := by
  let e : ↥(interior Ω) × Frame E → E × E × E := Prod.map Subtype.val Subtype.val
  have he : IsEmbedding e := IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  let f : W.State → E × E × E := fun x => (W.position x, x.val.2.2.1⁻¹ • x.val.2.1)
  have hf (q : ↥(interior Ω) × Frame E) : f (W.first q) = e q := by
    change (q.1.val, (height Ω q.1)⁻¹ • height Ω q.1 • q.2.val) = _
    rw [inv_smul_smul₀ (W.height_pos q.1.property).ne']
    rfl
  have hopen : IsOpen (range W.first) := by
    rw [W.range_first]
    exact isOpen_lt continuous_const continuous_subtype_val.snd.snd.fst
  have hfc : ContinuousOn f (range W.first) := by
    refine W.position_continuous.continuousOn.prodMk
      ((continuous_subtype_val.snd.snd.fst.continuousOn.inv₀ ?_).smul
        continuous_subtype_val.snd.fst.continuousOn)
    rintro _ ⟨q, rfl⟩
    exact (W.height_pos q.1.property).ne'
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap W.first_continuous
    (fun x y h => he.injective (by rw [← hf, ← hf, h])) ?_
  intro U hu
  obtain ⟨V, hv, rfl⟩ := he.isInducing.isOpen_iff.mp hu
  have him : W.first '' (e ⁻¹' V) = range W.first ∩ f ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, rfl⟩, show f (W.first q) ∈ V by rwa [hf]⟩
    · rintro ⟨⟨q, rfl⟩, h⟩
      exact ⟨q, show e q ∈ V by rwa [← hf], rfl⟩
  rw [him]
  exact hfc.isOpen_inter_preimage hopen hv

theorem openEmbedding_second : IsOpenEmbedding W.second :=
  W.deckHomeomorph.isOpenEmbedding.comp W.openEmbedding_first

end Interior

section LocalCompactness

variable [FiniteDimensional ℝ E]

omit [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] in
private theorem compact_neighborhood {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [WeaklyLocallyCompactSpace X] {f : X → Y} (hf : IsOpenEmbedding f) (x : X) :
    ∃ K, IsCompact K ∧ K ∈ 𝓝 (f x) := by
  obtain ⟨s, hs, hx⟩ := exists_compact_mem_nhds x
  exact ⟨_, hs.image hf.continuous, hf.isOpenMap.image_mem_nhds hx⟩

/-- The open interior embeddings and the regular facet charts cover the
state space. In particular, a deleted skeleton does not prevent local
compactness of the double. -/
theorem locallyCompact [Nonempty ι] (hw : W.region ⊆ Ω)
    (hd : ∀ j y, y ∈ W.face j → ∃ s, W.Disk j y s) :
    LocallyCompactSpace W.State := by
  letI := compact_frames (E := E)
  haveI : WeaklyLocallyCompactSpace W.State := by
    constructor
    intro x
    by_cases hx : x ∈ W.seam
    · obtain ⟨j, y, hy, f, rfl⟩ := (W.mem_seam_iff x).mp hx
      obtain ⟨s, A⟩ := hd j y hy
      letI := (isOpen_ball (x := y) (ε := s)).locallyCompactSpace
      have hm : W.onFace hy f ∈ range A.chart := by
        rw [A.range_chart hw]
        exact mem_ball_self A.patch.pos
      obtain ⟨q, hq⟩ := hm
      rw [← hq]
      exact compact_neighborhood (A.openEmbedding_chart hw) q
    · letI := (isOpen_interior (s := Ω)).locallyCompactSpace
      obtain ⟨q, rfl | rfl⟩ := W.off_cases hx
      · exact compact_neighborhood W.openEmbedding_first q
      · exact compact_neighborhood W.openEmbedding_second q
  infer_instance

theorem locallyCompact_ofPresentation [Nonempty ι] {c : ι → ℝ}
    (hΩ : Ω = {x : E | ∀ j, ⟪n j, x⟫ ≤ c j}) (hn : ∀ j, ‖n j‖ = 1)
    (hi : (interior Ω).Nonempty)
    (hir : ∀ j, Ω ⊂ {y : E | ∀ k, k ≠ j → ⟪n k, y⟫ ≤ c k}) :
    LocallyCompactSpace (ofPresentation hΩ hn hi hir).State :=
  locallyCompact (region_subset hΩ hn hi hir) fun _ _ hp => disk_exists hΩ hn hi hir hp

end LocalCompactness

end Billiards.Polytope.Wall
