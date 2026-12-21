import Billiards.FacetFlight

/-!
# The doubled frame space of a polytope

A signed height separates the two interiors in a finite product of
Euclidean spaces. The weighted coordinates at an open facet retain
precisely its two readings of the ordered frame. Thus the two sheets
meet by simultaneous reflection of both columns, including tangent
velocities. The lower-dimensional skeleton is omitted.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Classical RealInnerProductSpace

namespace Billiards.Polytope

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} {n : ι → E}

/-- Regular faces, with their lower-dimensional boundaries removed. -/
structure Wall (Ω : Set E) (n : ι → E) where
  face : ι → Set E
  nonempty : ∀ i, (face i).Nonempty
  outside : ∀ i, Disjoint (face i) (interior Ω)
  separate : ∀ i j, i ≠ j → Disjoint (face i) (closure (face j))

namespace Wall

variable (W : Wall Ω n) {i j : ι} {z : E}

def height (Ω : Set E) (z : E) := Metric.infDist z (interior Ω)ᶜ

include W in
omit [InnerProductSpace ℝ E] in
theorem height_pos [Nonempty ι] (hz : z ∈ interior Ω) : 0 < height Ω z := by
  obtain ⟨k⟩ := ‹Nonempty ι›
  obtain ⟨p, hp⟩ := W.nonempty k
  have h : (interior Ω)ᶜ.Nonempty := ⟨p, fun he => disjoint_left.mp (W.outside k) hp he⟩
  apply (Metric.infDist_pos_iff_notMem_closure h).mp
  rw [isOpen_interior.isClosed_compl.closure_eq]
  exact fun hh => hh hz

omit [InnerProductSpace ℝ E] in
theorem height_zero (hz : z ∈ W.face i) : height Ω z = 0 :=
  Metric.infDist_zero_of_mem fun h => disjoint_left.mp (W.outside i) hz h

theorem reflect_twice (u : E) (f : Frame E) : Frame.reflect u (Frame.reflect u f) = f := by
  apply Frame.ext
  · exact Submodule.reflection_reflection _ _
  · exact Submodule.reflection_reflection _ _

theorem continuous_reflect (u : E) : Continuous (Frame.reflect u) :=
  Frame.continuous_map _

variable [Fintype ι]

/-- Only weight i is positive on the open i-th facet. -/
def weight (i : ι) (z : E) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, Metric.infDist z (W.face j)

omit [InnerProductSpace ℝ E] in
theorem weight_pos (hz : z ∈ W.face i) : 0 < W.weight i z := by
  apply Finset.prod_pos
  intro j hj
  apply (Metric.infDist_pos_iff_notMem_closure (W.nonempty j)).mp
  exact fun h => disjoint_left.mp (W.separate i j (Finset.mem_erase.mp hj).1.symm) hz h

omit [InnerProductSpace ℝ E] in
theorem weight_zero (hz : z ∈ W.face i) (hne : i ≠ j) : W.weight j z = 0 :=
  Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    (Metric.infDist_zero_of_mem hz)

omit [InnerProductSpace ℝ E] in
theorem continuous_weight (i : ι) : Continuous (W.weight i) :=
  continuous_finsetProd _ fun j _ => Metric.continuous_infDist_pt (W.face j)

abbrev Ambient (E ι : Type*) := E × (E × E) × ℝ × (ι → E × E) × (ι → E × E)

/-- Raw coordinates on the first sheet, defined also over each open facet. -/
def positive (z : E) (f : Frame E) : Ambient E ι :=
  (z, height Ω z • f.val, height Ω z, fun i => W.weight i z • f.val,
    fun i => W.weight i z • (Frame.reflect (n i) f).val)

def swap (p : Ambient E ι) : Ambient E ι :=
  (p.1, p.2.1, -p.2.2.1, p.2.2.2.2, p.2.2.2.1)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] in
@[simp] theorem swap_swap (p : Ambient E ι) : swap (swap p) = p := by simp [swap]

omit [InnerProductSpace ℝ E] [Fintype ι] in
theorem continuous_swap : Continuous (swap (E := E) (ι := ι)) := by
  unfold swap
  fun_prop

theorem continuous_positive : Continuous (fun p : E × Frame E => W.positive p.1 p.2) := by
  have hh : Continuous (height Ω) := Metric.continuous_infDist_pt _
  have hf : Continuous (fun p : E × Frame E => p.2.val) := continuous_subtype_val.comp continuous_snd
  exact continuous_fst.prodMk (((hh.comp continuous_fst).smul hf).prodMk
    ((hh.comp continuous_fst).prodMk
      ((continuous_pi fun i => ((W.continuous_weight i).comp continuous_fst).smul hf).prodMk
      (continuous_pi fun i => ((W.continuous_weight i).comp continuous_fst).smul
        (continuous_subtype_val.comp ((continuous_reflect (n i)).comp continuous_snd))))))

theorem glued (hz : z ∈ W.face i) (f : Frame E) :
    W.positive z f = swap (W.positive z (Frame.reflect (n i) f)) := by
  simp only [swap, positive, W.height_zero hz, zero_smul, neg_zero, Prod.mk.injEq, true_and]
  constructor <;> funext j <;> by_cases hj : i = j
  · subst j
    rw [reflect_twice]
  · rw [W.weight_zero hz hj, zero_smul, zero_smul]
  · subst j
    rfl
  · rw [W.weight_zero hz hj, zero_smul, zero_smul]

theorem face_injective (hz : z ∈ W.face i) : Function.Injective (W.positive z) := by
  intro f g h
  apply Subtype.ext
  apply smul_right_injective (E × E) (W.weight_pos hz).ne'
  exact congrArg (fun p : Ambient E ι => p.2.2.2.1 i) h

/-- No additional frame identifications occur at an open facet. -/
theorem glued_iff (hz : z ∈ W.face i) (f g : Frame E) :
    W.positive z f = swap (W.positive z g) ↔ g = Frame.reflect (n i) f := by
  rw [W.glued hz f]
  exact ⟨fun h => (W.face_injective hz ((Function.Involutive.injective swap_swap) h)).symm,
    fun h => by rw [h]⟩

def region : Set E := interior Ω ∪ ⋃ i, W.face i

/-- Metric subspace realizing the two open sheets and their shared seams. -/
abbrev State := {p : Ambient E ι // ∃ z ∈ W.region, ∃ v,
  p = W.positive z v ∨ p = swap (W.positive z v)}

def first (p : ↥(interior Ω) × Frame E) : W.State :=
  ⟨W.positive p.1 p.2, p.1, .inl p.1.property, p.2, .inl rfl⟩

def deck (p : W.State) : W.State :=
  ⟨swap p.val, by
    obtain ⟨z, hz, v, h | h⟩ := p.property
    · exact ⟨z, hz, v, .inr (congrArg swap h)⟩
    · exact ⟨z, hz, v, .inl ((congrArg swap h).trans (swap_swap _))⟩⟩

theorem deck_involutive : Function.Involutive W.deck :=
  fun _ => Subtype.ext (swap_swap _)

theorem deck_continuous : Continuous W.deck :=
  (continuous_swap.comp continuous_subtype_val).subtype_mk _

theorem first_continuous : Continuous W.first :=
  (W.continuous_positive.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    continuous_snd)).subtype_mk _

def second (p : ↥(interior Ω) × Frame E) : W.State := W.deck (W.first p)

@[simp] theorem deck_first (p) : W.deck (W.first p) = W.second p := rfl
@[simp] theorem deck_second (p) : W.deck (W.second p) = W.first p := W.deck_involutive _

theorem second_continuous : Continuous W.second := W.deck_continuous.comp W.first_continuous

def position (x : W.State) : E := x.val.1

theorem position_continuous : Continuous W.position := continuous_fst.comp continuous_subtype_val

@[simp] theorem position_first (p) : W.position (W.first p) = p.1.val := rfl
@[simp] theorem position_second (p) : W.position (W.second p) = p.1.val := rfl
@[simp] theorem position_deck (x) : W.position (W.deck x) = W.position x := rfl

def seam : Set W.State := {x | W.position x ∉ interior Ω}

theorem seam_closed : IsClosed W.seam :=
  isOpen_interior.isClosed_compl.preimage W.position_continuous

theorem first_off (p) : W.first p ∉ W.seam := fun h => h p.1.property
theorem second_off (p) : W.second p ∉ W.seam := fun h => h p.1.property

theorem disjoint [Nonempty ι] (p q) : W.first p ≠ W.second q := by
  intro he
  have hs : height Ω p.1 = -height Ω q.1 := congrArg (fun x : W.State => x.val.2.2.1) he
  exact (W.height_pos p.1.property).not_ge
    (hs.le.trans (neg_nonpos.mpr (W.height_pos q.1.property).le))

theorem off_cases {x : W.State} (hx : x ∉ W.seam) :
    ∃ p, x = W.first p ∨ x = W.second p := by
  have hp : W.position x ∈ interior Ω := not_not.mp hx
  obtain ⟨y, _, f, h | h⟩ := x.property
  · have he : W.position x = y := congrArg Prod.fst h
    exact ⟨(⟨y, he ▸ hp⟩, f), .inl (Subtype.ext h)⟩
  · have he : W.position x = y := congrArg Prod.fst h
    exact ⟨(⟨y, he ▸ hp⟩, f), .inr (Subtype.ext h)⟩

/-- A point of a gluing facet carries its unfolded frame. -/
def onFace (hz : z ∈ W.face i) (f : Frame E) : W.State :=
  ⟨W.positive z f, z, .inr (mem_iUnion.mpr ⟨i, hz⟩), f, .inl rfl⟩

theorem deck_onFace (hz : z ∈ W.face i) (f : Frame E) :
    W.deck (W.onFace hz f) = W.onFace hz (Frame.reflect (n i) f) :=
  Subtype.ext ((congrArg swap (W.glued hz f)).trans (swap_swap _))

theorem mem_seam_iff (x : W.State) :
    x ∈ W.seam ↔ ∃ i z, ∃ hz : z ∈ W.face i, ∃ f, x = W.onFace hz f := by
  constructor
  · intro hx
    obtain ⟨z, hz, f, h | h⟩ := x.property
    · have he : W.position x = z := congrArg Prod.fst h
      have ho : z ∉ interior Ω := he ▸ (show W.position x ∉ interior Ω from hx)
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hz.resolve_left ho)
      exact ⟨i, z, hi, f, Subtype.ext h⟩
    · have he : W.position x = z := congrArg Prod.fst h
      have ho : z ∉ interior Ω := he ▸ (show W.position x ∉ interior Ω from hx)
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hz.resolve_left ho)
      exact ⟨i, z, hi, Frame.reflect (n i) f,
        (show x = W.deck (W.onFace hi f) from Subtype.ext h).trans (W.deck_onFace hi f)⟩
  · rintro ⟨i, _, hz, f, rfl⟩
    exact fun h => disjoint_left.mp (W.outside i) hz h

section Measurability

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option synthInstance.maxSize 2048 in
instance stateBorel : BorelSpace W.State := by infer_instance

set_option synthInstance.maxSize 2048 in
instance stateSecondCountable : SecondCountableTopology W.State := by infer_instance

theorem first_measurable : Measurable W.first := W.first_continuous.measurable
theorem second_measurable : Measurable W.second := W.second_continuous.measurable
theorem position_measurable : Measurable W.position := W.position_continuous.measurable
theorem deck_measurable : Measurable W.deck := W.deck_continuous.measurable
theorem seam_measurable : MeasurableSet W.seam := W.seam_closed.measurableSet

end Measurability

private def select {Y : Type*} (s : Set Y) (d : ↥s) (x : Y) : ↥s :=
  if h : x ∈ s then ⟨x, h⟩ else d

private theorem select_measurable {Y : Type*} [MeasurableSpace Y]
    {s : Set Y} (hs : MeasurableSet s) (d : ↥s) : Measurable (select s d) :=
  measurable_id.dite measurable_const hs

variable (h : (interior Ω).Nonempty) (f : Frame E)

/-- Read the velocity in physical coordinates. A fixed fallback state
is used on seams, independently of the incident chart and the frame. -/
def read (x : W.State) : Z Ω :=
  (select (interior Ω) ⟨h.choose, h.choose_spec⟩ (W.position x),
    select (Metric.sphere (0 : E) 1) (Frame.first f)
      ((height Ω (W.position x))⁻¹ • x.val.2.1.1))

@[simp] theorem read_deck (x : W.State) : W.read h f (W.deck x) = W.read h f x := rfl

@[simp] theorem read_first [Nonempty ι] (p) : W.read h f (W.first p) = Frame.project p := by
  have hh := W.height_pos p.1.property
  change (select _ _ p.1.val,
    select _ _ ((height Ω p.1)⁻¹ • height Ω p.1 • Frame.v p.2)) = _
  rw [inv_smul_smul₀ hh.ne']
  have hv : Frame.v p.2 ∈ Metric.sphere (0 : E) 1 := (Frame.first p.2).property
  simp only [select, dif_pos p.1.property, dif_pos hv]
  rfl

@[simp] theorem read_second [Nonempty ι] (p) : W.read h f (W.second p) = Frame.project p :=
  W.read_first h f p

theorem read_seam {x : W.State} (hx : x ∈ W.seam) :
    W.read h f x = (⟨h.choose, h.choose_spec⟩, Frame.first f) := by
  have ho : W.position x ∉ interior Ω := hx
  have hz : height Ω (W.position x) = 0 := Metric.infDist_zero_of_mem ho
  simp [read, select, ho, hz]

theorem read_measurable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measurable (W.read h f) :=
  ((select_measurable isOpen_interior.measurableSet _).comp W.position_measurable).prodMk
    ((select_measurable Metric.isClosed_sphere.measurableSet _).comp
      (((Metric.continuous_infDist_pt _).measurable.comp W.position_measurable).inv.smul
        measurable_subtype_coe.snd.fst.fst))

section Facets

variable {p : E} {r : ℝ}

/-- A single-facet ball, including its central hyperplane. -/
structure Disk (W : Wall Ω n) (i : ι) (p : E) (r : ℝ) : Prop where
  patch : Facet.Patch Ω (n i) p r
  middle : ∀ y ∈ Metric.ball p r, ⟪n i, y⟫ = ⟪n i, p⟫ → y ∈ W.face i

namespace Disk

variable {W} (A : W.Disk i p r)
include A

omit [Fintype ι] in
theorem left {y : E} (hy : y ∈ Metric.ball p r)
    (he : ⟪n i, y⟫ < ⟪n i, p⟫) : y ∈ interior Ω := by
  have h : y ∈ Facet.left (n i) p r := ⟨hy, he⟩
  rw [A.patch.left_interior] at h
  exact h.2

omit [Fintype ι] in
theorem right {y : E} (hy : y ∈ Metric.ball p r)
    (he : ⟪n i, p⟫ < ⟪n i, y⟫) : Facet.reflect (n i) p y ∈ interior Ω := by
  have h := A.patch.right_to_left (show y ∈ Facet.right (n i) p r from ⟨hy, he⟩)
  rw [A.patch.left_interior] at h
  exact h.2

/-- A developed ball with its original ordered frame. The right half
uses the affine reflection on positions and its linear part on frames. -/
def chart (q : ↥(Metric.ball p r) × Frame E) : W.State :=
  ⟨if ⟪n i, q.1.val⟫ ≤ ⟪n i, p⟫ then W.positive q.1 q.2
    else swap (W.positive (Facet.reflect (n i) p q.1) (Frame.reflect (n i) q.2)), by
    split_ifs with hh
    · have hreg : q.1.val ∈ W.region := by
        rcases hh.eq_or_lt with he | hl
        · exact .inr (mem_iUnion.mpr ⟨i, A.middle _ q.1.property he⟩)
        · exact .inl (A.left q.1.property hl)
      exact ⟨_, hreg, _, .inl rfl⟩
    · exact ⟨_, .inl (A.right q.1.property (not_le.mp hh)), _, .inr rfl⟩⟩

theorem continuous_chart : Continuous A.chart := by
  have hy : Continuous (fun q : ↥(Metric.ball p r) × Frame E => q.1.val) :=
    continuous_subtype_val.comp continuous_fst
  apply Continuous.subtype_mk
  refine Continuous.if_le (W.continuous_positive.comp (hy.prodMk continuous_snd))
    (continuous_swap.comp (W.continuous_positive.comp
      (((Facet.reflect (n i) p).continuous.comp hy).prodMk
        ((continuous_reflect (n i)).comp continuous_snd))))
    (continuous_const.inner hy) continuous_const ?_
  intro q he
  change ⟪n i, q.1.val⟫ = ⟪n i, p⟫ at he
  change W.positive q.1 q.2 =
    swap (W.positive (Facet.reflect (n i) p q.1) (Frame.reflect (n i) q.2))
  rw [Facet.reflect_fixed A.patch.unit he]
  exact W.glued (A.middle _ q.1.property he) _

theorem chart_left (q : ↥(Metric.ball p r) × Frame E) (hl : ⟪n i, q.1.val⟫ < ⟪n i, p⟫) :
    A.chart q = W.first (⟨q.1, A.left q.1.property hl⟩, q.2) :=
  Subtype.ext (if_pos hl.le)

theorem chart_right (q : ↥(Metric.ball p r) × Frame E) (hr : ⟪n i, p⟫ < ⟪n i, q.1.val⟫) :
    A.chart q = W.second
      (⟨Facet.reflect (n i) p q.1, A.right q.1.property hr⟩, Frame.reflect (n i) q.2) :=
  Subtype.ext (if_neg hr.not_ge)

theorem chart_middle (q : ↥(Metric.ball p r) × Frame E) (he : ⟪n i, q.1.val⟫ = ⟪n i, p⟫) :
    A.chart q = W.onFace (A.middle _ q.1.property he) q.2 :=
  Subtype.ext (if_pos he.le)

theorem position_chart (q : ↥(Metric.ball p r) × Frame E) :
    W.position (A.chart q) = Facet.foldPoint (n i) p q.1 := by
  simp only [chart, position, Facet.foldPoint, Facet.height, sub_nonpos]
  split_ifs <;> rfl

theorem chart_seam (q : ↥(Metric.ball p r) × Frame E) :
    A.chart q ∈ W.seam ↔ ⟪n i, q.1.val⟫ = ⟪n i, p⟫ := by
  change W.position (A.chart q) ∉ interior Ω ↔ _
  rw [A.position_chart, Facet.foldPoint_interior_iff A.patch q.1.property,
    not_not, Facet.height, sub_eq_zero]

/-- A developed local frame line has the prescribed folded base path,
including at the instant of contact. -/
theorem straight {γ : ℝ → W.State} (x : E) (g : Frame E)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ ht : Facet.line x (Frame.v g) t ∈ Metric.ball p r,
      γ t = A.chart (⟨Facet.line x (Frame.v g) t, ht⟩, g)) :
    Facet.StraightAt Ω n (W.position ∘ γ) := by
  refine .inr ⟨i, p, r, x, Frame.v g, A.patch, Frame.norm_v g, ?_⟩
  filter_upwards [hs] with t h
  obtain ⟨ht, he⟩ := h
  exact ⟨ht, (congrArg W.position he).trans (A.position_chart _)⟩

theorem chart_measurable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measurable A.chart := A.continuous_chart.measurable

private theorem positive_eq {y w : E} {f g : Frame E} (hy : y ∈ Metric.ball p r)
    (hp : ⟪n i, y⟫ ≤ ⟪n i, p⟫) (he : W.positive y f = W.positive w g) :
    y = w ∧ f = g := by
  have hw : y = w := congrArg Prod.fst he
  subst w
  refine ⟨rfl, ?_⟩
  rcases hp.eq_or_lt with heq | hlt
  · exact W.face_injective (A.middle _ hy heq) he
  · letI : Nonempty ι := ⟨i⟩
    apply Subtype.ext
    apply smul_right_injective (E × E) (W.height_pos (A.left hy hlt)).ne'
    exact congrArg (fun x : Ambient E ι => x.2.1) he

/-- Both columns of the developed frame remain distinguishable on the
central hyperplane. The parametrization is injective on the whole disk. -/
theorem chart_injective : Function.Injective A.chart := by
  letI : Nonempty ι := ⟨i⟩
  rintro ⟨⟨y, hy⟩, f⟩ ⟨⟨w, hw⟩, g⟩ he
  have h := congrArg Subtype.val he
  simp only [chart] at h
  change y ∈ Metric.ball p r at hy
  change w ∈ Metric.ball p r at hw
  split_ifs at h with h₁ h₂ h₂
  · obtain ⟨rfl, rfl⟩ := A.positive_eq hy h₁ h
    rfl
  · have hn : height Ω y = -height Ω (Facet.reflect (n i) p w) :=
      congrArg (fun x : Ambient E ι => x.2.2.1) h
    have hp := W.height_pos (A.right hw (not_le.mp h₂))
    exact ((neg_neg_of_pos hp).not_ge (hn ▸ Metric.infDist_nonneg)).elim
  · have hn : height Ω w = -height Ω (Facet.reflect (n i) p y) :=
      congrArg (fun x : Ambient E ι => x.2.2.1) h.symm
    have hp := W.height_pos (A.right hy (not_le.mp h₁))
    exact ((neg_neg_of_pos hp).not_ge (hn ▸ Metric.infDist_nonneg)).elim
  · have hle : ⟪n i, Facet.reflect (n i) p y⟫ ≤ ⟪n i, p⟫ := by
      rw [Facet.reflect_normal A.patch.unit]
      linarith
    obtain ⟨hpos, hframe⟩ := A.positive_eq
      ((Facet.reflect_mem_ball _ _ _ _).mpr hy) hle ((Function.Involutive.injective swap_swap) h)
    have hyw := (Facet.reflect (n i) p).injective hpos
    have hfg := Function.Involutive.injective (reflect_twice (n i)) hframe
    exact Prod.ext (Subtype.ext hyw) hfg

end Disk
end Facets
end Wall
end Billiards.Polytope
