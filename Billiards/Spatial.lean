import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Compactness.Lindelof

/-!
# Gluing angular coefficients on a connected sheet

Representatives agree on overlaps of positive spatial volume. A locally
constant map into angular L² therefore has one value, and a countable
subcover bounds the exceptional set in the product. The same argument
in a chart crossing a facet gives invariance under its reflection.
-/

open MeasureTheory Measure Filter Topology Set

namespace Billiards.Spatial

variable {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
  {μ : Measure X} {ν : Measure V} {F : X × V → ℂ}
  {U W Ω : Set X} {a b : V → ℂ}

/-- The ambient product measure is used to allow different null sets
on different spatial patches. -/
def Represents (μ : Measure X) (ν : Measure V) (F : X × V → ℂ)
    (U : Set X) (a : V → ℂ) : Prop :=
  ∀ᵐ p ∂μ.prod ν, p.1 ∈ U → F p = a p.2

theorem Represents.mono (h : Represents μ ν F U a) (hs : W ⊆ U) :
    Represents μ ν F W a :=
  Eventually.mono h fun _ hp hw => hp (hs hw)

theorem represents_iff_restrict [SFinite μ] [SFinite ν] (hU : MeasurableSet U) :
    Represents μ ν F U a ↔
      ∀ᵐ p ∂(μ.restrict U).prod ν, F p = a p.2 := by
  have he : (μ.restrict U).prod ν = (μ.prod ν).restrict (U ×ˢ univ) := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := μ) (ν := ν) U univ)
  rw [he, ae_restrict_iff' (hU.prod MeasurableSet.univ)]
  simp only [Represents, mem_prod, mem_univ, and_true]

variable [SFinite ν]

/-- Fubini on the overlap identifies the angular data. No spatial point
is fixed before the almost-everywhere statements are combined. -/
theorem agree (ha : Represents μ ν F U a) (hb : Represents μ ν F W b)
    (hpos : μ (U ∩ W) ≠ 0) : a =ᵐ[ν] b := by
  obtain ⟨x, hx, he⟩ := exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae (ae_ae_of_ae_prod (ha.and hb)))
  exact he.mono fun _ h => (h.1 hx.1).symm.trans (h.2 hx.2)

/-- A given patch of positive volume determines at most one angular L² class. -/
theorem unique {a b : Lp ℂ 2 ν} (ha : Represents μ ν F U a)
    (hb : Represents μ ν F U b) (hpos : μ U ≠ 0) : a = b :=
  Lp.ext (agree ha hb (by simpa only [inter_self] using hpos))

section Patches

variable [TopologicalSpace X]

/-- A local angular L² class near each point of the spatial region. -/
def LocallyAngular (μ : Measure X) (ν : Measure V) (F : X × V → ℂ) (Ω : Set X) : Prop :=
  ∀ x : Ω, ∃ (U : Set X) (a : Lp ℂ 2 ν),
    IsOpen U ∧ x.val ∈ U ∧ U ⊆ Ω ∧ Represents μ ν F U a

omit [SFinite ν] in
/-- Countably many exceptional null sets can be discarded after choosing
a subcover. This does not require connectedness. -/
theorem glue [HereditarilyLindelofSpace X] {ι : Type*} (patch : ι → Set X)
    (ho : ∀ i, IsOpen (patch i)) (hc : Ω ⊆ ⋃ i, patch i)
    (ha : ∀ i, Represents μ ν F (patch i) a) : Represents μ ν F Ω a := by
  obtain ⟨s, hs, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover patch ho hc
  have h : ∀ᵐ p ∂μ.prod ν, ∀ i ∈ s, p.1 ∈ patch i → F p = a p.2 :=
    (ae_ball_iff hs).mpr fun i _ => ha i
  filter_upwards [h] with p hp hΩ
  obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp (hcover hΩ)
  exact hp i hi hpi

variable [HereditarilyLindelofSpace X] [μ.IsOpenPosMeasure]

/-- Local angular factorization on any connected open sheet gives a single
angular class globally. The local neighborhoods are allowed to vary. -/
theorem factor (hΩ : IsConnected Ω) (h : LocallyAngular μ ν F Ω) :
    ∃! a : Lp ℂ 2 ν, Represents μ ν F Ω a := by
  choose U c ho hx hs hc using h
  letI : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp hΩ.isPreconnected
  have hl : IsLocallyConstant c := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hu := (continuous_subtype_val.tendsto x).eventually ((ho x).eventually_mem (hx x))
    filter_upwards [hu] with y hy
    exact Lp.ext (agree (hc y) (hc x)
      (((ho y).inter (ho x)).measure_ne_zero μ ⟨y.val, hx y, hy⟩))
  obtain ⟨z, hz⟩ := hΩ.nonempty
  let x₀ : Ω := ⟨z, hz⟩
  have hcover : Ω ⊆ ⋃ i, U i := fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩
  have ha : Represents μ ν F Ω (c x₀) := by
    apply glue U ho hcover
    intro i
    rw [← hl.apply_eq_of_preconnectedSpace i x₀]
    exact hc i
  refine ⟨c x₀, ha, fun b hb => unique hb ha ?_⟩
  exact ne_of_gt (((ho x₀).measure_pos μ ⟨z, hx x₀⟩).trans_le (measure_mono (hs x₀)))

end Patches

/-- The ball formulation, with local hypotheses expressed for the restricted
product measure on the ball times velocity space. -/
theorem factor_balls [PseudoMetricSpace X] [SecondCountableTopology X]
    [OpensMeasurableSpace X] [μ.IsOpenPosMeasure] [SFinite μ] (hΩ : IsConnected Ω)
    (h : ∀ x ∈ Ω, ∃ (r : ℝ) (a : Lp ℂ 2 ν), 0 < r ∧ Metric.ball x r ⊆ Ω ∧
      ∀ᵐ p ∂(μ.restrict (Metric.ball x r)).prod ν, F p = a p.2) :
    ∃! a : Lp ℂ 2 ν, Represents μ ν F Ω a := by
  apply factor hΩ
  intro x
  obtain ⟨r, a, hr, hs, ha⟩ := h x.val x.property
  exact ⟨_, a, Metric.isOpen_ball, Metric.mem_ball_self hr, hs,
    (represents_iff_restrict Metric.isOpen_ball.measurableSet).mpr ha⟩

section TestFunctions

variable [SFinite μ]

/-- A countable dense family of scalar velocity tests identifies the angular
coefficient. Fubini supplies L² slices and the countable intersection makes
all test identities valid for the same almost-everywhere set of base points. -/
theorem from_scalar_tests [NeZero μ] (hf : Measurable F) (hm : MemLp F 2 (μ.prod ν))
    {test : ℕ → Lp ℂ 2 ν} (hd : DenseRange test)
    (ht : ∀ n, ∃ c : ℂ, ∀ᵐ x ∂μ, (∫ v, inner ℂ (F (x, v)) (test n v) ∂ν) = c) :
    ∃ a : Lp ℂ 2 ν, ∀ᵐ p ∂μ.prod ν, F p = a p.2 := by
  choose c hc using ht
  have hs : ∀ᵐ x ∂μ, MemLp (fun v => F (x, v)) 2 ν := by
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    filter_upwards [hi.prod_right_ae] with x hx
    exact (memLp_two_iff_integrable_sq_norm
      (hf.comp measurable_prodMk_left).aestronglyMeasurable).mpr hx
  have hs' : ∀ᵐ x ∂μ, ∃ y : Lp ℂ 2 ν, (⇑y =ᵐ[ν] fun v => F (x, v)) ∧
      ∀ n, inner ℂ y (test n) = c n := by
    filter_upwards [hs, ae_all_iff.mpr hc] with x hx hxc
    refine ⟨hx.toLp _, hx.coeFn_toLp, fun n => ?_⟩
    rw [L2.inner_def, ← hxc n]
    apply integral_congr_ae
    filter_upwards [hx.coeFn_toLp] with v hv
    rw [hv]
  obtain ⟨_, a, _, ha⟩ := hs'.exists
  refine ⟨a, ?_⟩
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun hf ((Lp.stronglyMeasurable a).measurable.comp measurable_snd))).mpr
  filter_upwards [hs'] with x hx
  obtain ⟨y, hy, hc'⟩ := hx
  have he : y = a := by
    apply ext_inner_right ℂ
    have heq : inner ℂ y = inner ℂ a := by
      apply hd.equalizer (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id)
      exact funext fun n => (hc' n).trans (ha n).symm
    exact congrFun heq
  rw [he] at hy
  exact hy.symm

/-- The local hypotheses can be formulated entirely as scalar integral
identities on balls. The same angular L² class then works on the sheet. -/
theorem factor_of_scalar_tests [PseudoMetricSpace X] [SecondCountableTopology X]
    [OpensMeasurableSpace X] [μ.IsOpenPosMeasure] (hΩ : IsConnected Ω)
    (hf : Measurable F) (hm : MemLp F 2 ((μ.restrict Ω).prod ν))
    {test : ℕ → Lp ℂ 2 ν} (hd : DenseRange test)
    (ht : ∀ x ∈ Ω, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Ω ∧
      ∀ n, ∃ c : ℂ, ∀ᵐ y ∂μ.restrict (Metric.ball x r),
        (∫ v, inner ℂ (F (y, v)) (test n v) ∂ν) = c) :
    ∃! a : Lp ℂ 2 ν, Represents μ ν F Ω a := by
  apply factor_balls hΩ
  intro x hx
  obtain ⟨r, hr, hs, ht'⟩ := ht x hx
  haveI : NeZero (μ.restrict (Metric.ball x r)) :=
    ⟨mt Measure.restrict_eq_zero.mp
      (Metric.isOpen_ball.measure_ne_zero μ ⟨x, Metric.mem_ball_self hr⟩)⟩
  have hm' : MemLp F 2 ((μ.restrict (Metric.ball x r)).prod ν) :=
    hm.mono_measure (Measure.prod_mono (Measure.restrict_mono hs le_rfl) le_rfl)
  obtain ⟨a, ha⟩ := from_scalar_tests hf hm' hd ht'
  exact ⟨r, a, hr, hs, ha⟩

end TestFunctions

section Facet

variable [TopologicalSpace X] [HereditarilyLindelofSpace X] [μ.IsOpenPosMeasure]
  [SFinite μ]

/-- An unfolded chart with a positive-volume patch on each side. On the
second side, the spatial folding `T` and velocity reflection `R` preserve
the ambient measures. The chart itself only has local angular data. -/
structure Unfolding (μ : Measure X) (ν : Measure V) (F : X × V → ℂ) (Ω : Set X)
    (R : V → V) where
  chart : Set X
  connected : IsConnected chart
  G : X × V → ℂ
  angular : LocallyAngular μ ν G chart
  left : Set X
  right : Set X
  left_pos : μ left ≠ 0
  right_pos : μ right ≠ 0
  left_chart : left ⊆ chart
  right_chart : right ⊆ chart
  left_base : left ⊆ Ω
  T : X → X
  right_base : MapsTo T right Ω
  spatial : MeasurePreserving T μ μ
  velocity : MeasurePreserving R ν ν
  left_eq : ∀ᵐ p ∂μ.prod ν, p.1 ∈ left → G p = F p
  right_eq : ∀ᵐ p ∂μ.prod ν, p.1 ∈ right → G p = F (T p.1, R p.2)

/-- Transport the product null set before comparing the second side.
The representative is never evaluated on the facet itself. -/
theorem fixed_of_unfolding {R : V → V} (A : Unfolding μ ν F Ω R)
    (ha : Represents μ ν F Ω a) : a ∘ R =ᵐ[ν] a := by
  obtain ⟨b, hb, _⟩ := factor A.connected A.angular
  have hleft : Represents μ ν A.G A.left a := by
    filter_upwards [A.left_eq, ha] with p he h hp
    exact (he hp).trans (h (A.left_base hp))
  have hright : Represents μ ν A.G A.right (a ∘ R) := by
    have hmap := (A.spatial.prod A.velocity).quasiMeasurePreserving.ae ha
    filter_upwards [A.right_eq, hmap] with p he h hp
    exact (he hp).trans (h (A.right_base hp))
  have hl : a =ᵐ[ν] b := agree hleft hb (by
    rw [inter_eq_self_of_subset_left A.left_chart]
    exact A.left_pos)
  have hr : a ∘ R =ᵐ[ν] b := agree hright hb (by
    rw [inter_eq_self_of_subset_left A.right_chart]
    exact A.right_pos)
  exact hr.trans hl.symm

/-- The same global angular vector is fixed in L² by every facet reflection.
The exceptional set in velocity space is allowed to depend on the facet. -/
theorem factor_with_facets {ι : Type*} (hΩ : IsConnected Ω)
    (h : LocallyAngular μ ν F Ω) {R : ι → V → V}
    (A : ∀ i, Unfolding μ ν F Ω (R i)) :
    ∃! a : Lp ℂ 2 ν, Represents μ ν F Ω a ∧
      ∀ i, Lp.compMeasurePreserving (R i) (A i).velocity a = a := by
  obtain ⟨a, ha, hua⟩ := factor hΩ h
  refine ⟨a, ⟨ha, fun i => ?_⟩, fun b hb => hua b hb.1⟩
  exact Lp.ext ((Lp.coeFn_compMeasurePreserving a (A i).velocity).trans
    (fixed_of_unfolding (A i) ha))

end Facet

end Billiards.Spatial

